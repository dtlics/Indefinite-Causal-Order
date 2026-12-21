import Indefinite.OTSemCall
import Indefinite.OTBinom

/-!
# Proposition 13 blueprint: semantics of one run and of the repetition

* The preparation produces the block state with blocks `(r^t d^r)⁻¹ 1` (`otPrep_map`).
* The calls turn it into the block state with blocks `otChainCross N [(α_s, α'_s)]_s (…)`
  (`otCallsMap_block`), whose address marginal is `otAddrState d r t N`.
* The measurement yields `true` with weight `Tr(E ρ_N)` (`otMeas_map`, `otLiftAddr_trace_block`).
So one run is a coin with bias `otAcc d r t N` (`otTest_map`), and the repetition circuit
accepts with probability `otBinom (otAcc …) m [thr ≤ ·] 0` (`otRep_accept`).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.InstrumentCompression

namespace Indefinite
namespace OrdTest

noncomputable section

variable (d r t : ℕ)

/-- The blocks of the initial state: `(r^t d^r)⁻¹ 1` for every address pair. -/
def otInitF : (Fin t → Fin r) → (Fin t → Fin r) → OTListM d r :=
  fun _ _ => (((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹) • (1 : OTListM d r)

/-! ### Auxiliary lemmas -/

/-- The channel of an instrument node is the outcome-weighted sum of its continuations. -/
private theorem node_map {H O B C L : Type} [Fintype H] [Fintype O] [DecidableEq H]
    [DecidableEq O] [Fintype B] [Fintype C] [Fintype L] [DecidableEq B] [DecidableEq C]
    [DecidableEq L] {q : ℕ} (I : Instrument B C L) (next : L → ICO.BudgetQueryTree.Tree H O q C)
    (first second : Channel H H) (X : Matrix B B ℂ) :
    ((ICO.BudgetQueryTree.Tree.node I next).channel first second).map X =
      ∑ l, ((next l).channel first second).map (I.op l * X * (I.op l)ᴴ) :=
  adaptiveMap_apply I (fun l => (next l).channel first second) X

/-- A linear map on `1 × 1` matrices is determined by its value at `1`. -/
private theorem map_punit {O : Type} [Fintype O] [DecidableEq O] (Φ : MatrixMap PUnit.{1} O)
    (M : Matrix PUnit.{1} PUnit.{1} ℂ) : Φ M = M PUnit.unit PUnit.unit • Φ 1 := by
  have hM : M = M PUnit.unit PUnit.unit • (1 : Matrix PUnit.{1} PUnit.{1} ℂ) := by
    ext i j
    cases i
    cases j
    simp
  exact (congrArg Φ hM).trans (map_smul Φ _ _)

/-- `Σ_k (row k of S) Y (row k of S)† = Tr(S† S Y)`. -/
private theorem rows_trace {n : Type} [Fintype n] (A : n → Matrix PUnit.{1} n ℂ)
    (S Y : Matrix n n ℂ) (hA : ∀ k u, A k PUnit.unit u = S k u) :
    ∑ k, (A k * Y * (A k)ᴴ) PUnit.unit PUnit.unit = trace (Sᴴ * S * Y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, Matrix.trace, Matrix.diag_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The lift to the address register commutes with `ᴴ`. -/
private theorem lift_conjTranspose (E : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) :
    (otLiftAddr d r t E)ᴴ = otLiftAddr d r t Eᴴ := by
  ext ⟨x, j, α⟩ ⟨x', j', α'⟩
  simp only [Matrix.conjTranspose_apply, otLiftAddr]
  by_cases h : x = x' ∧ j = j'
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

/-- The lift to the address register is multiplicative. -/
private theorem lift_mul (E F : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) :
    otLiftAddr d r t E * otLiftAddr d r t F = otLiftAddr d r t (E * F) := by
  ext ⟨x, j, α⟩ ⟨x', j', α'⟩
  simp only [Matrix.mul_apply, otLiftAddr, Fintype.sum_prod_type, ite_and, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The lift to the address register is additive (subtraction). -/
private theorem lift_sub (E F : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) :
    otLiftAddr d r t (E - F) = otLiftAddr d r t E - otLiftAddr d r t F := by
  ext u u'
  simp only [otLiftAddr, Matrix.sub_apply]
  split_ifs <;> simp

/-- The lift to the address register is unital. -/
private theorem lift_one :
    otLiftAddr d r t (1 : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) = 1 := by
  ext ⟨x, j, α⟩ ⟨x', j', α'⟩
  simp only [otLiftAddr, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The outcomes `(true, k)` of the measurement add up to `Tr(Ê Y)`. -/
private theorem meas_sum_true (Y : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    ∑ k : OTReg d r t, ((otMeasInstr d r t).op (true, k) * Y *
        ((otMeasInstr d r t).op (true, k))ᴴ) PUnit.unit PUnit.unit =
      trace (otLiftAddr d r t (otEffect r t) * Y) := by
  have h := rows_trace (fun k => (otMeasInstr d r t).op (true, k))
    (otLiftAddr d r t (cfc otSqrtClamp (otZ r t))) Y (fun _ _ => rfl)
  rw [lift_conjTranspose, lift_mul, (otMeas_roots (otZ_posSemidef (r := r) t).isHermitian).1]
    at h
  exact h

/-- The outcomes `(false, k)` of the measurement add up to `Tr((1 - Ê) Y)`. -/
private theorem meas_sum_false (Y : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    ∑ k : OTReg d r t, ((otMeasInstr d r t).op (false, k) * Y *
        ((otMeasInstr d r t).op (false, k))ᴴ) PUnit.unit PUnit.unit =
      trace ((1 - otLiftAddr d r t (otEffect r t)) * Y) := by
  have h := rows_trace (fun k => (otMeasInstr d r t).op (false, k))
    (otLiftAddr d r t (cfc otSqrtCo (otZ r t))) Y (fun _ _ => rfl)
  rw [lift_conjTranspose, lift_mul, (otMeas_roots (otZ_posSemidef (r := r) t).isHermitian).2,
    lift_sub, lift_one] at h
  exact h

/-- The squared amplitude of the preparation: `(1/√(r^t d^r))² = (r^t d^r)⁻¹`. -/
private theorem prep_scalar :
    (((Real.sqrt ((r : ℝ) ^ t * (d : ℝ) ^ r))⁻¹ : ℝ) : ℂ) *
        star (((Real.sqrt ((r : ℝ) ^ t * (d : ℝ) ^ r))⁻¹ : ℝ) : ℂ) =
      ((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ := by
  have hX : (0 : ℝ) ≤ (r : ℝ) ^ t * (d : ℝ) ^ r := by positivity
  have h1 : star (((Real.sqrt ((r : ℝ) ^ t * (d : ℝ) ^ r))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((r : ℝ) ^ t * (d : ℝ) ^ r))⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [h1, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hX]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- The entries of one preparation branch `|0, j₁, +⟩⟨0, j₁, +|`. -/
private theorem prep_entry [NeZero d] (j₁ : Fin r → Fin d) (x x' : Fin d)
    (j j' : Fin r → Fin d) (α α' : Fin t → Fin r) :
    (otPrepOp d r t j₁ * (otPrepOp d r t j₁)ᴴ) (x, j, α) (x', j', α') =
      if j = j₁ then (if x = 0 ∧ x' = 0 ∧ j' = j₁ then ((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ else 0)
        else 0 := by
  have hs := prep_scalar d r t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, otPrepOp, Finset.univ_unique,
    Finset.sum_singleton]
  split_ifs <;> first | exact hs | (clear hs; simp_all)

/-- The preparation branches add up to the initial block state. -/
private theorem prep_sum [NeZero d] [NeZero r] :
    ∑ j : Fin r → Fin d, (otPrepInstr d r t).op j * (1 : Matrix PUnit.{1} PUnit.{1} ℂ) *
        ((otPrepInstr d r t).op j)ᴴ = otBlock d r t (otInitF d r t) := by
  ext ⟨x, jj, α⟩ ⟨x', jj', α'⟩
  have h : ∀ j₁ : Fin r → Fin d, ((otPrepInstr d r t).op j₁ *
      (1 : Matrix PUnit.{1} PUnit.{1} ℂ) * ((otPrepInstr d r t).op j₁)ᴴ) (x, jj, α) (x', jj', α') =
      if jj = j₁ then (if x = 0 ∧ x' = 0 ∧ jj' = j₁ then ((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ else 0)
        else 0 := by
    intro j₁
    rw [Matrix.mul_one]
    exact prep_entry d r t j₁ x x' jj jj' α α'
  rw [Matrix.sum_apply, Finset.sum_congr rfl (fun j₁ _ => h j₁), Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _)]
  simp only [otBlock, otInitF, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  clear h
  by_cases hxx : x = 0 ∧ x' = 0
  · by_cases hj : jj = jj'
    · rw [if_pos (show x = 0 ∧ x' = 0 ∧ jj' = jj from ⟨hxx.1, hxx.2, hj.symm⟩), if_pos hxx,
        if_pos hj, mul_one]
    · rw [if_neg (show ¬(x = 0 ∧ x' = 0 ∧ jj' = jj) from fun h' => hj h'.2.2.symm), if_pos hxx,
        if_neg hj, mul_zero]
  · rw [if_neg (show ¬(x = 0 ∧ x' = 0 ∧ jj' = jj) from fun h' => hxx ⟨h'.1, h'.2.1⟩),
      if_neg hxx]

/-- The preparation node produces the initial block state. -/
theorem otPrep_map [NeZero d] [NeZero r] (first second : Channel (OTReg d r t) (OTReg d r t))
    {q : ℕ} (T : ICO.BudgetQueryTree.Tree (OTReg d r t) Bool q (OTReg d r t)) :
    ((ICO.BudgetQueryTree.Tree.node (otPrepInstr d r t) (fun _ => T)).channel first second).map 1 =
      (T.channel first second).map (otBlock d r t (otInitF d r t)) := by
  rw [node_map, ← prep_sum d r t, map_sum]

/-- The measurement node: outcome `true` with weight `Tr(Ê Y)`, `false` with `Tr((1 - Ê) Y)`,
where `Ê = otLiftAddr (otEffect r t)`. -/
theorem otMeas_map (first second : Channel (OTReg d r t) (OTReg d r t)) {q : ℕ}
    (cont : Bool → ICO.BudgetQueryTree.Tree (OTReg d r t) Bool q PUnit.{1})
    (Y : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    ((ICO.BudgetQueryTree.Tree.node (otMeasInstr d r t) (fun bk => cont bk.1)).channel
        first second).map Y =
      trace (otLiftAddr d r t (otEffect r t) * Y) • ((cont true).channel first second).map 1 +
        trace ((1 - otLiftAddr d r t (otEffect r t)) * Y) •
          ((cont false).channel first second).map 1 := by
  rw [node_map]
  have h1 : ∀ bk : Bool × OTReg d r t, ((cont bk.1).channel first second).map
      ((otMeasInstr d r t).op bk * Y * ((otMeasInstr d r t).op bk)ᴴ) =
      ((otMeasInstr d r t).op bk * Y * ((otMeasInstr d r t).op bk)ᴴ) PUnit.unit PUnit.unit •
        ((cont bk.1).channel first second).map 1 :=
    fun bk => map_punit _ _
  simp only [h1]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only
  rw [← Finset.sum_smul, ← Finset.sum_smul, meas_sum_true, meas_sum_false]

/-- Traces against block states only see the address marginal `ρ(α,α') = Tr F(α,α')`. -/
theorem otLiftAddr_trace_block [NeZero d] (E : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ)
    (F : (Fin t → Fin r) → (Fin t → Fin r) → OTListM d r) :
    trace (otLiftAddr d r t E * otBlock d r t F) =
        trace (E * Matrix.of (fun α α' => trace (F α α'))) ∧
      trace (otBlock d r t F) = ∑ α, trace (F α α) := by
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, otLiftAddr, otBlock,
      Matrix.of_apply, Fintype.sum_prod_type, ite_and, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · simp only [Matrix.trace, Matrix.diag_apply, otBlock, Fintype.sum_prod_type, and_self,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_comm

/-- The address marginal of the blocks `otChainCross N […] (otInitF …)` is `otAddrState`. -/
private theorem of_trace_chain (N : MatrixMap (Fin d) (Fin d)) :
    Matrix.of (fun α α' : Fin t → Fin r =>
        trace (otChainCross N ((List.finRange t).map fun s => (α s, α' s)) (otInitF d r t α α'))) =
      otAddrState d r t N := by
  ext α α'
  simp only [Matrix.of_apply, otInitF, map_smul, Matrix.trace_smul, smul_eq_mul, otAddrState]

/-- `otAddrState` is a sum of principal submatrices of the block state after the calls. -/
private theorem addr_eq_sum [NeZero d] (N : MatrixMap (Fin d) (Fin d)) :
    otAddrState d r t N = ∑ j : Fin r → Fin d,
      (otBlock d r t (fun α α' => otChainCross N ((List.finRange t).map fun s => (α s, α' s))
        (otInitF d r t α α'))).submatrix (fun α => ((0 : Fin d), (j, α)))
          (fun α => ((0 : Fin d), (j, α))) := by
  rw [← of_trace_chain]
  ext α α'
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply, otBlock, Matrix.trace,
    Matrix.diag_apply, and_self, if_true]

/-- The block state after the calls of a trace-preserving `N` has trace `1`. -/
private theorem block_trace_one [NeZero d] [NeZero r] (N : MatrixMap (Fin d) (Fin d))
    (hN : MatrixMap.IsTracePreserving N) :
    trace (otBlock d r t (fun α α' =>
      otChainCross N ((List.finRange t).map fun s => (α s, α' s)) (otInitF d r t α α'))) = 1 := by
  rw [(otLiftAddr_trace_block d r t 1 _).2]
  refine Eq.trans ?_ (otAddrState_trace N hN (Nat.pos_of_ne_zero (NeZero.ne d))
    (Nat.pos_of_ne_zero (NeZero.ne r)) t)
  rw [← of_trace_chain]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]

/-- The address state of the circuit is positive semidefinite: it is a partial trace of the
state after the calls, which is positive (`otCallMap_posSemidef`, `otHalfMap_eq_ofKraus`). -/
theorem otAddrState_posSemidef [NeZero d] [NeZero r] {I J : Type} [Fintype I] [Fintype J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d)) :
    (otAddrState d r t (otHalfMap KA KB)).PosSemidef := by
  rw [otHalfMap_eq_ofKraus, addr_eq_sum]
  have h0 : (otBlock d r t (otInitF d r t)).PosSemidef := by
    rw [← prep_sum d r t]
    exact Matrix.posSemidef_sum _ fun j _ => by
      rw [Matrix.mul_one]
      exact Matrix.posSemidef_self_mul_conjTranspose _
  have hcalls : ∀ (l : List (Fin t)) (X : Matrix (OTReg d r t) (OTReg d r t) ℂ), X.PosSemidef →
      (otCallsMap d r t (MatrixMap.ofKraus (otHalfKraus KA KB)) l X).PosSemidef := by
    intro l
    induction l with
    | nil => intro X hX; exact hX
    | cons s l ih =>
      intro X hX
      simp only [otCallsMap]
      exact ih _ (otCallMap_posSemidef d r t _ s hX)
  have h1 := hcalls (List.finRange t) _ h0
  rw [otCallsMap_block] at h1
  exact Matrix.posSemidef_sum _ fun j _ => h1.submatrix _

/-- `Tr(E ρ_N)` is real and equals `otAcc`. -/
private theorem acc_eq [NeZero d] [NeZero r] {I J : Type} [Fintype I] [Fintype J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d)) :
    trace (otEffect r t * otAddrState d r t (otHalfMap KA KB)) =
      ((otAcc d r t (otHalfMap KA KB) : ℝ) : ℂ) := by
  have him := (otClampTrace_bounds (otZ_posSemidef (r := r) t).isHermitian
    (otAddrState_posSemidef d r t KA KB)).2.2
  apply Complex.ext
  · rfl
  · exact him

/-- One run is a biased coin: `true` with weight `a = Tr(E ρ_N)`, `false` with `1 - a`. -/
theorem otTest_map [NeZero d] [NeZero r] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) {q : ℕ}
    (cont : Bool → ICO.BudgetQueryTree.Tree (OTReg d r t) Bool q PUnit.{1}) :
    ((otTest d r t cont).channel
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map 1 =
      trace (otEffect r t * otAddrState d r t (otHalfMap KA KB)) •
          ((cont true).channel (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
            (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map 1 +
        (1 - trace (otEffect r t * otAddrState d r t (otHalfMap KA KB))) •
          ((cont false).channel (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
            (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map 1 := by
  rw [otTest, otPrep_map, otCalls_map, otCallsMap_block, otMeas_map, Matrix.sub_mul,
    Matrix.one_mul, Matrix.trace_sub, (otLiftAddr_trace_block d r t _ _).1, of_trace_chain,
    block_trace_one d r t _ (otHalfMap_tp KA KB hKA hKB)]

/-- The repetition: the `true` entry of the output after `k` more runs, with `c` accepting runs
so far, is `otBinom a k [thr ≤ ·] c` (`a = otAcc` is real by `otClampTrace_bounds`). -/
theorem otRep_map_one [NeZero d] [NeZero r] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (thr k c : ℕ) :
    ((otRep d r t thr k c).channel
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map 1 true true =
      ((otBinom (otAcc d r t (otHalfMap KA KB)) k (fun n => if thr ≤ n then (1 : ℝ) else 0) c :
        ℝ) : ℂ) := by
  induction k generalizing c with
  | zero =>
    have key : ((otRep d r t thr 0 c).channel
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map 1 =
        (otOutChannel (decide (thr ≤ c))).map 1 := rfl
    rw [key]
    by_cases h : thr ≤ c
    · simp [h, otOutChannel, ICO.EmbeddingChannels.krausChannel, MatrixMap.ofKraus, otOutKraus,
        otBinom, Matrix.mul_apply]
    · simp [h, otOutChannel, ICO.EmbeddingChannels.krausChannel, MatrixMap.ofKraus, otOutKraus,
        otBinom, Matrix.mul_apply]
  | succ k ih =>
    have key : ((otRep d r t thr (k + 1) c).channel
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map 1 =
        ((otTest d r t (fun b => otRep d r t thr k (c + if b then 1 else 0))).channel
          (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
          (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map 1 := rfl
    rw [key, otTest_map, acc_eq]
    have e1 : (c + if true = true then 1 else 0) = c + 1 := rfl
    have e0 : (c + if false = true then 1 else 0) = c := rfl
    rw [e1, e0]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ih]
    simp only [otBinom]
    push_cast
    ring

/-- The acceptance probability of the repetition circuit. -/
theorem otRep_accept [NeZero d] [NeZero r] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) (thr k : ℕ) :
    acceptProbability (otRep d r t thr k 0) KA KB hKA hKB =
      otBinom (otAcc d r t (otHalfMap KA KB)) k (fun n => if thr ≤ n then (1 : ℝ) else 0) 0 := by
  have h := otRep_map_one d r t KA KB hKA hKB thr k 0
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

end

end OrdTest
end Indefinite
