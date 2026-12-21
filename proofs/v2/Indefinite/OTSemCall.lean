import Indefinite.OTCircuit

/-!
# Proposition 13 blueprint: semantics of the calls

With boxes `A = Σ_i KA_i · KA_i†` and `B = Σ_j KB_j · KB_j†`, one call (coin, box, swap back)
acts on the whole register as
`X ↦ CSWAP_s · (N ⊗ id)(CSWAP_s X CSWAP_s) · CSWAP_s` with `N = (A + B)/2` (`otCallMap`).
On block states (slot in `|0⟩`, blocks `F(α, α')` on the list register) this is
`otListCross N α_s α'_s` blockwise (`otCallMap_block`).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.InstrumentCompression

namespace Indefinite

/-! Helper lemmas of this file: the permutation matrix `CSWAP_s`, the lift `N ⊗ id`, the map of
a `node` of a budget tree, and one call written out. -/
namespace OTSemCallAux

open OrdTest

variable {d r t : ℕ}

/-- `otSwap s` is an involution. -/
theorem swap_invol (s : Fin t) (u : OTReg d r t) : otSwap d r t s (otSwap d r t s u) = u := by
  obtain ⟨x, j, α⟩ := u
  simp [otSwap]

/-- Left multiplication by `CSWAP_s` permutes the rows. -/
theorem swapMat_mul_apply (s : Fin t) (Y : Matrix (OTReg d r t) (OTReg d r t) ℂ)
    (u u' : OTReg d r t) :
    (otSwapMat d r t s * Y) u u' = Y (otSwap d r t s u) u' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (otSwap d r t s u)]
  · simp [otSwapMat]
  · intro w _ hw
    simp [otSwapMat, hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Right multiplication by `CSWAP_s` permutes the columns. -/
theorem mul_swapMat_apply (s : Fin t) (Y : Matrix (OTReg d r t) (OTReg d r t) ℂ)
    (u u' : OTReg d r t) :
    (Y * otSwapMat d r t s) u u' = Y u (otSwap d r t s u') := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (otSwap d r t s u')]
  · simp [otSwapMat, swap_invol]
  · intro w _ hw
    have hne : u' ≠ otSwap d r t s w := by
      rintro rfl
      exact hw (swap_invol s w).symm
    simp [otSwapMat, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Conjugation by `CSWAP_s` relabels rows and columns. -/
theorem swapMat_conj_apply (s : Fin t) (Y : Matrix (OTReg d r t) (OTReg d r t) ℂ)
    (u u' : OTReg d r t) :
    (otSwapMat d r t s * Y * otSwapMat d r t s) u u' =
      Y (otSwap d r t s u) (otSwap d r t s u') := by
  rw [mul_swapMat_apply, swapMat_mul_apply]

/-- `CSWAP_s` is self-adjoint. -/
theorem swapMat_conjTranspose (s : Fin t) : (otSwapMat d r t s)ᴴ = otSwapMat d r t s := by
  ext u u'
  simp only [Matrix.conjTranspose_apply, otSwapMat]
  by_cases h : u' = otSwap d r t s u
  · have h' : u = otSwap d r t s u' := by rw [h, swap_invol]
    rw [if_pos h', if_pos h, star_one]
  · have h' : ¬ u = otSwap d r t s u' := by
      intro h'
      apply h
      rw [h', swap_invol]
    rw [if_neg h', if_neg h, star_zero]

/-- `CSWAP_s` squares to the identity. -/
theorem swapMat_mul_self (s : Fin t) : otSwapMat d r t s * otSwapMat d r t s = 1 := by
  ext u u'
  rw [swapMat_mul_apply]
  simp only [otSwapMat, swap_invol, Matrix.one_apply]
  by_cases h : u = u'
  · subst h
    simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- Entries of the lift `N ⊗ id`. -/
theorem liftMap_apply {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]
    (f : MatrixMap A A) (X : Matrix (A × M) (A × M) ℂ) (p q : A × M) :
    ICO.OracleLift.liftMap (M := M) f X p q = f (fun a b => X (a, p.2) (b, q.2)) p.1 q.1 :=
  rfl

/-- The lift is homogeneous in the map. -/
theorem liftMap_smul {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]
    (a : ℂ) (f : MatrixMap A A) :
    ICO.OracleLift.liftMap (M := M) (a • f) = a • ICO.OracleLift.liftMap (M := M) f :=
  rfl

/-- The lift is additive in the map. -/
theorem liftMap_add {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]
    (f g : MatrixMap A A) :
    ICO.OracleLift.liftMap (M := M) (f + g) =
      ICO.OracleLift.liftMap (M := M) f + ICO.OracleLift.liftMap (M := M) g :=
  rfl

/-- The lift of a trace-preserving map is trace preserving. -/
theorem liftMap_tp {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]
    (f : MatrixMap A A) (hf : MatrixMap.IsTracePreserving f) (X : Matrix (A × M) (A × M) ℂ) :
    Matrix.trace (ICO.OracleLift.liftMap (M := M) f X) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag_apply, liftMap_apply]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h := hf (fun a b => X (a, m) (b, m))
  simp only [Matrix.trace, Matrix.diag_apply] at h
  simpa only using h

/-- The coin amplitude: `|1/√2|² = 1/2`. -/
theorem coin_sq :
    star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hs, ← Complex.ofReal_mul, h2]
  norm_num

/-- One coin outcome: `(c CSWAP_s) X (c CSWAP_s)† = (1/2) CSWAP_s X CSWAP_s`. -/
theorem coin_conj (s : Fin t) (X : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s) * X *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s)ᴴ =
      (1 / 2 : ℂ) • (otSwapMat d r t s * X * otSwapMat d r t s) := by
  rw [Matrix.conjTranspose_smul, swapMat_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul, coin_sq]

/-- The map of a `node` of a budget tree. -/
theorem node_map {H O B C L : Type} [Fintype H] [Fintype O] [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq H] [DecidableEq O] [DecidableEq B] [DecidableEq C] [DecidableEq L] {q : ℕ}
    (I : Instrument B C L) (next : L → ICO.BudgetQueryTree.Tree H O q C)
    (F G : Channel H H) (X : CMatrix B) :
    ((ICO.BudgetQueryTree.Tree.node I next).channel F G).map X =
      ∑ l, ((next l).channel F G).map (I.op l * X * (I.op l)ᴴ) :=
  adaptiveMap_apply I (fun l => (next l).channel F G) X

/-- One call (fair coin with `CSWAP_s`, box, swap back) followed by `T'`, for boxes `F`, `G`
that are the lifts of `ΦA`, `ΦB`. -/
theorem call_node_map {q : ℕ} (F G : Channel (OTReg d r t) (OTReg d r t))
    (ΦA ΦB : MatrixMap (Fin d) (Fin d))
    (hF : F.map = ICO.OracleLift.liftMap (M := OTMem d r t) ΦA)
    (hG : G.map = ICO.OracleLift.liftMap (M := OTMem d r t) ΦB)
    (s : Fin t) (T' : ICO.BudgetQueryTree.Tree (OTReg d r t) Bool q (OTReg d r t))
    (X : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    ((ICO.BudgetQueryTree.Tree.node (otCoinInstr d r t s) (fun b =>
        ICO.BudgetQueryTree.Tree.query b (ICO.BudgetQueryTree.Tree.node (otUnswapInstr d r t s)
          (fun _ => T')))).channel F G).map X =
      (T'.channel F G).map
        (otSwapMat d r t s *
          ICO.OracleLift.liftMap (M := OTMem d r t) ((1 / 2 : ℂ) • (ΦA + ΦB))
            (otSwapMat d r t s * X * otSwapMat d r t s) * otSwapMat d r t s) := by
  have hsum :
      otSwapMat d r t s * G.map ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s * X *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s)ᴴ) * (otSwapMat d r t s)ᴴ +
        otSwapMat d r t s * F.map ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s * X *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • otSwapMat d r t s)ᴴ) * (otSwapMat d r t s)ᴴ =
      otSwapMat d r t s *
          ICO.OracleLift.liftMap (M := OTMem d r t) ((1 / 2 : ℂ) • (ΦA + ΦB))
            (otSwapMat d r t s * X * otSwapMat d r t s) * otSwapMat d r t s := by
    rw [hF, hG, coin_conj, swapMat_conjTranspose, LinearMap.map_smul, LinearMap.map_smul,
      liftMap_smul, liftMap_add, LinearMap.smul_apply, LinearMap.add_apply, smul_add,
      Matrix.mul_add, Matrix.add_mul]
    exact add_comm _ _
  rw [node_map]
  simp only [ICO.BudgetQueryTree.Tree.query_map, LinearMap.comp_apply, node_map]
  rw [Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique, ← hsum, map_add]
  rfl

/-- Entries of one call written out: `CSWAP_s (N ⊗ id)(CSWAP_s X CSWAP_s) CSWAP_s`. -/
theorem call_apply (N : MatrixMap (Fin d) (Fin d)) (s : Fin t)
    (X : Matrix (OTReg d r t) (OTReg d r t) ℂ) (x x' : Fin d) (j j' : Fin r → Fin d)
    (α α' : Fin t → Fin r) :
    (otSwapMat d r t s * ICO.OracleLift.liftMap (M := OTMem d r t) N
        (otSwapMat d r t s * X * otSwapMat d r t s) * otSwapMat d r t s) (x, j, α) (x', j', α') =
      N (fun a b => X (x, Function.update j (α s) a, α) (x', Function.update j' (α' s) b, α'))
        (j (α s)) (j' (α' s)) := by
  rw [swapMat_conj_apply, liftMap_apply]
  simp only [swapMat_conj_apply, otSwap, Function.update_self, Function.update_idem]

/-- Entries of `otListCross` as one application of `N`. -/
theorem listCross_apply (N : MatrixMap (Fin d) (Fin d)) (c c' : Fin r) (Y : OTListM d r)
    (j j' : Fin r → Fin d) :
    otListCross N c c' Y j j' =
      N (fun a b => Y (Function.update j c a) (Function.update j' c' b)) (j c) (j' c') := by
  rw [MatrixMap.map_eq_sum_single N]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  show (∑ y : Fin d, ∑ y' : Fin d, N (Matrix.single y y' 1) (j c) (j' c') *
      Y (Function.update j c y) (Function.update j' c' y')) = _
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => mul_comm _ _))

/-- A linear map sends the zero matrix to zero. -/
theorem map_zero_apply (N : MatrixMap (Fin d) (Fin d)) (a b : Fin d) :
    N (fun _ _ => (0 : ℂ)) a b = 0 := by
  have h0 : (fun (_ : Fin d) (_ : Fin d) => (0 : ℂ)) = (0 : Matrix (Fin d) (Fin d) ℂ) := rfl
  rw [h0, map_zero, Matrix.zero_apply]

end OTSemCallAux

namespace OrdTest

noncomputable section

section Half

variable {d : ℕ} {I J : Type} [Fintype I] [Fintype J]

/-- The averaged channel `N = (A + B)/2` seen by a call (the coin is fair). -/
def otHalfMap (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d)) :
    MatrixMap (Fin d) (Fin d) :=
  (1 / 2 : ℂ) • (MatrixMap.ofKraus KA + MatrixMap.ofKraus KB)

/-- A Kraus family of `N`. -/
def otHalfKraus (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d)) : I ⊕ J → CMatrix (Fin d) :=
  Sum.elim (fun i => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • KA i)
    (fun j => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • KB j)

/-- `N = Σ_k L_k · L_k†` for `L = otHalfKraus KA KB`. -/
theorem otHalfMap_eq_ofKraus (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d)) :
    otHalfMap KA KB = MatrixMap.ofKraus (otHalfKraus KA KB) := by
  apply LinearMap.ext
  intro X
  have hs : ∀ K : CMatrix (Fin d),
      (((Real.sqrt (1 / 2) : ℝ) : ℂ) • K) * X * (((Real.sqrt (1 / 2) : ℝ) : ℂ) • K)ᴴ =
        (1 / 2 : ℂ) • (K * X * Kᴴ) := by
    intro K
    rw [ICO.OracleLift.scaled_sandwich (1 / 2) (by norm_num) K X]
    norm_num
  show (1 / 2 : ℂ) • ((∑ i, KA i * X * (KA i)ᴴ) + ∑ j, KB j * X * (KB j)ᴴ) =
    ∑ k, otHalfKraus KA KB k * X * (otHalfKraus KA KB k)ᴴ
  rw [Fintype.sum_sum_type]
  simp only [otHalfKraus, Sum.elim_inl, Sum.elim_inr, hs]
  rw [← Finset.smul_sum, ← Finset.smul_sum, smul_add]

/-- `N` is trace preserving. -/
theorem otHalfMap_tp (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    MatrixMap.IsTracePreserving (otHalfMap KA KB) := by
  intro X
  have hA : (MatrixMap.ofKraus KA X).trace = X.trace :=
    MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one KA
      (by simpa [MatrixMap.krausAdjoint] using hKA) X
  have hB : (MatrixMap.ofKraus KB X).trace = X.trace :=
    MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one KB
      (by simpa [MatrixMap.krausAdjoint] using hKB) X
  show ((1 / 2 : ℂ) • (MatrixMap.ofKraus KA X + MatrixMap.ofKraus KB X)).trace = X.trace
  rw [Matrix.trace_smul, Matrix.trace_add, hA, hB, smul_eq_mul]
  ring

end Half

section Calls

variable (d r t : ℕ)

/-- One call on the whole register: `CSWAP_s · (N ⊗ id)(CSWAP_s X CSWAP_s) · CSWAP_s`. -/
def otCallMap (N : MatrixMap (Fin d) (Fin d)) (s : Fin t)
    (X : Matrix (OTReg d r t) (OTReg d r t) ℂ) : Matrix (OTReg d r t) (OTReg d r t) ℂ :=
  otSwapMat d r t s *
    ICO.OracleLift.liftMap (M := OTMem d r t) N (otSwapMat d r t s * X * otSwapMat d r t s) *
      otSwapMat d r t s

/-- The calls for the positions `l`, the head first. -/
def otCallsMap (N : MatrixMap (Fin d) (Fin d)) :
    List (Fin t) → Matrix (OTReg d r t) (OTReg d r t) ℂ → Matrix (OTReg d r t) (OTReg d r t) ℂ
  | [], X => X
  | s :: l, X => otCallsMap N l (otCallMap d r t N s X)

/-- A block state: slot in `|0⟩`, block `F(α, α')` (an operator on the list register) at the
address pair `(α, α')`. -/
def otBlock [NeZero d] (F : (Fin t → Fin r) → (Fin t → Fin r) → OTListM d r) :
    Matrix (OTReg d r t) (OTReg d r t) ℂ :=
  fun u u' => if u.1 = 0 ∧ u'.1 = 0 then F u.2.2 u'.2.2 u.2.1 u'.2.1 else 0

/-- The calls subtree: the coin, the two possible boxes and the swap back average to
`otCallMap (otHalfMap KA KB)`.  (Induction on `l`, `adaptiveMap_apply`, `Tree.query_map`,
`ICO.OracleLift.oracleMap_lift`, linearity of the channel maps.) -/
theorem otCalls_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    {q : ℕ} (l : List (Fin t)) (T : ICO.BudgetQueryTree.Tree (OTReg d r t) Bool q (OTReg d r t))
    (X : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    ((otCalls d r t l T).channel (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map X =
      (T.channel (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
        (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)).map
        (otCallsMap d r t (otHalfMap KA KB) l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons s l ih =>
    simp only [otCallsMap]
    exact (OTSemCallAux.call_node_map
      (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KA hKA)
      (ICO.AllChannelDilation.oracleChannel (M := OTMem d r t) KB hKB)
      (MatrixMap.ofKraus KA) (MatrixMap.ofKraus KB)
      (ICO.OracleLift.oracleMap_lift (M := OTMem d r t) KA)
      (ICO.OracleLift.oracleMap_lift (M := OTMem d r t) KB) s (otCalls d r t l T) X).trans
      (ih _)

/-- One call on a block state acts blockwise by `otListCross N α_s α'_s`
(the slot returns to `|0⟩`). -/
theorem otCallMap_block [NeZero d] (N : MatrixMap (Fin d) (Fin d)) (s : Fin t)
    (F : (Fin t → Fin r) → (Fin t → Fin r) → OTListM d r) :
    otCallMap d r t N s (otBlock d r t F) =
      otBlock d r t (fun α α' => otListCross N (α s) (α' s) (F α α')) := by
  ext ⟨x, j, α⟩ ⟨x', j', α'⟩
  unfold otCallMap
  rw [OTSemCallAux.call_apply]
  simp only [otBlock]
  by_cases h : x = 0 ∧ x' = 0
  · simp only [if_pos h]
    exact (OTSemCallAux.listCross_apply N (α s) (α' s) (F α α') j j').symm
  · simp only [if_neg h]
    exact OTSemCallAux.map_zero_apply N _ _

/-- The calls for the positions `l` act blockwise by `otChainCross N [(α_s, α'_s)]_{s ∈ l}`. -/
theorem otCallsMap_block [NeZero d] (N : MatrixMap (Fin d) (Fin d)) (l : List (Fin t))
    (F : (Fin t → Fin r) → (Fin t → Fin r) → OTListM d r) :
    otCallsMap d r t N l (otBlock d r t F) =
      otBlock d r t (fun α α' => otChainCross N (l.map fun s => (α s, α' s)) (F α α')) := by
  induction l generalizing F with
  | nil => rfl
  | cons s l ih =>
    show otCallsMap d r t N l (otCallMap d r t N s (otBlock d r t F)) = _
    rw [otCallMap_block, ih]
    rfl

/-- A call of a trace-preserving `N` preserves the trace. -/
theorem otCallMap_trace (N : MatrixMap (Fin d) (Fin d)) (hN : MatrixMap.IsTracePreserving N)
    (s : Fin t) (X : Matrix (OTReg d r t) (OTReg d r t) ℂ) :
    trace (otCallMap d r t N s X) = trace X := by
  unfold otCallMap
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, OTSemCallAux.swapMat_mul_self, Matrix.one_mul,
    OTSemCallAux.liftMap_tp N hN, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    OTSemCallAux.swapMat_mul_self, Matrix.one_mul]

/-- A call of a Kraus map preserves positivity (`liftMap (ofKraus K) = ofKraus (K ⊗ 1)`,
`CSWAP_s` is self-adjoint). -/
theorem otCallMap_posSemidef {κ : Type} [Fintype κ] (K : κ → CMatrix (Fin d)) (s : Fin t)
    {X : Matrix (OTReg d r t) (OTReg d r t) ℂ} (hX : X.PosSemidef) :
    (otCallMap d r t (MatrixMap.ofKraus K) s X).PosSemidef := by
  classical
  have hP := OTSemCallAux.swapMat_conjTranspose (d := d) (r := r) (t := t) s
  have h1 : (otSwapMat d r t s * X * otSwapMat d r t s).PosSemidef := by
    have h := hX.mul_mul_conjTranspose_same (otSwapMat d r t s)
    rwa [hP] at h
  have h2 : (ICO.OracleLift.liftMap (M := OTMem d r t) (MatrixMap.ofKraus K)
      (otSwapMat d r t s * X * otSwapMat d r t s)).PosSemidef := by
    rw [← ICO.OracleLift.oracleMap_lift (M := OTMem d r t) K]
    exact MatrixMap.ofKraus_mapsPositive _ _ h1
  have h3 := h2.mul_mul_conjTranspose_same (otSwapMat d r t s)
  rw [hP] at h3
  exact h3

end Calls

end

end OrdTest
end Indefinite
