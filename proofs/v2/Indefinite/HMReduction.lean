import Indefinite.HMAssembly
import Indefinite.HMAbsorb
import ICO.AdaptiveSequentialProtocol
import ICO.ProtocolSchedule
import ICO.RecordingDistance
import ICO.MHHaarRecordingTrivial

/-!
# Lemma 7 blueprint: from adaptive trees to sequential circuits

* `seqRun_tail`, `circuitState_budget`: the ICO budget conversion (`budget`, `budget_map`,
  `heading_map`, `tailEvolution_output`) writes the final state of a tree with `q + 1` calls as a
  terminal channel applied to the sequential evolution `seqRun` with memories `tailMemory`,
  isometries `tailKnown` and the initial pure state of `heading.pre`;
* `integral_ofKraus`, `td_terminal`: the Haar average commutes with the terminal channel, which
  contracts the trace distance (`distance_contract`);
* degenerate cases: without calls (`q = 0`) or with an empty memory the state does not depend on
  the boxes; for `d < 10⁴ (q+1)²` the bound is trivial (`positive_distance_le_one`);
* `circuit_bound`: Lemma 7 with `C = 30000`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite.HM

noncomputable section

/-- The tail evolution of an ICO protocol is `seqRun`. -/
theorem seqRun_tail {d : ℕ} [NeZero d] {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] {q : ℕ} (p : ICO.SequentialIsometry.Protocol (Fin d) (Fin d × M) O q)
    {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d)) (X : CMatrix (Fin d × M))
    (t : ℕ) : seqRun p.tailMemory p.tailKnown K X t = p.tailEvolution K X t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show p.tailKnown t * ICO.AllChannelDilation.oracleMap (M := p.tailMemory t) K
        (seqRun p.tailMemory p.tailKnown K X t) * (p.tailKnown t)ᴴ =
      p.tailKnown t * ICO.AllChannelDilation.oracleMap (M := p.tailMemory t) K
        (p.tailEvolution K X t) * (p.tailKnown t)ᴴ
    rw [ih]

/-- Final states of a tree with `q + 1` calls through the budget conversion. -/
theorem circuitState_budget {d q : ℕ} [NeZero d] {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O (q + 1) PUnit)
    (a₀ : Fin d) (m₀ : M) (o₀ : O) {I : Type} [Fintype I] [DecidableEq I]
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    circuitState tree K K hK hK =
      MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus
          (ICO.AdaptiveSequentialProtocol.budget a₀ m₀ o₀ tree).heading.tail.tailFinal)
        ((ICO.AdaptiveSequentialProtocol.budget a₀ m₀ o₀ tree).heading.tail.tailEvolution K
          ((ICO.AdaptiveSequentialProtocol.budget a₀ m₀ o₀ tree).heading.pre *
            (1 : Matrix PUnit.{1} PUnit.{1} ℂ) *
            ((ICO.AdaptiveSequentialProtocol.budget a₀ m₀ o₀ tree).heading.pre)ᴴ) (q + 1)) := by
  have h := ICO.AdaptiveSequentialProtocol.budget_map a₀ m₀ o₀ tree K hK
    (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  rw [ICO.SequentialIsometry.Protocol.heading_map] at h
  simp only [LinearMap.comp_apply, ICO.SequentialIsometry.singleMap_apply] at h
  rw [ICO.SequentialIsometry.Protocol.tailEvolution_output]
  exact h.symm

/-- The initial state of the sequential circuit is pure. -/
theorem pre_rankOne {X : Type} [Fintype X] [DecidableEq X] (pre : Matrix X PUnit.{1} ℂ)
    (hpre : preᴴ * pre = 1) :
    ∃ ψ : EuclideanSpace ℂ X, ‖ψ‖ = 1 ∧
      rankOneV ψ = pre * (1 : Matrix PUnit.{1} PUnit.{1} ℂ) * preᴴ := by
  refine ⟨WithLp.toLp 2 (fun x => pre x PUnit.unit), ?_, ?_⟩
  · have h1 : ∑ x, star (pre x PUnit.unit) * pre x PUnit.unit = 1 := by
      have h := congrFun (congrFun hpre PUnit.unit) PUnit.unit
      simpa [Matrix.mul_apply] using h
    have h2 : (∑ x, ‖pre x PUnit.unit‖ ^ 2 : ℝ) = 1 := by
      have h3 : ((∑ x, ‖pre x PUnit.unit‖ ^ 2 : ℝ) : ℂ) =
          ∑ x, star (pre x PUnit.unit) * pre x PUnit.unit := by
        push_cast
        exact Finset.sum_congr rfl fun x _ => (Complex.conj_mul' _).symm
      rw [h1] at h3
      exact_mod_cast h3
    rw [EuclideanSpace.norm_eq]
    simp only
    rw [h2, Real.sqrt_one]
  · ext a b
    simp [rankOneV, Matrix.mul_apply]

/-! ### Auxiliary facts on Haar averages of matrices (private) -/

/-- Continuous functions on `U(d)` are Haar integrable. -/
private theorem red_integrable {d : ℕ} [NeZero d] {Z : Type*} [NormedAddCommGroup Z]
    {f : UG d → Z} (hf : Continuous f) : Integrable f (haar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Entries of a Kraus map are linear in the entries of the input. -/
private theorem red_ofKraus_entry {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype J] (F : J → Matrix Y X ℂ) (Z : CMatrix X) (a b : Y) :
    MatrixMap.ofKraus F Z a b =
      ∑ x, ∑ y, Z x y * MatrixMap.ofKraus F (Matrix.single x y 1) a b := by
  rw [MatrixMap.map_eq_sum_single (MatrixMap.ofKraus F) Z]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Entries of a Kraus map of a continuous family are continuous. -/
private theorem red_ofKraus_cont {d : ℕ} {X Y J : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J] (F : J → Matrix Y X ℂ) {ρ : UG d → CMatrix X}
    (hρ : ∀ a b, Continuous fun U => ρ U a b) (a b : Y) :
    Continuous fun U => MatrixMap.ofKraus F (ρ U) a b := by
  refine Continuous.congr (f := fun U => ∑ x, ∑ y, ρ U x y *
    MatrixMap.ofKraus F (Matrix.single x y 1) a b) ?_
    fun U => (red_ofKraus_entry F (ρ U) a b).symm
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (hρ x y).mul continuous_const

/-- Entrywise Haar averages commute with Kraus maps. -/
theorem integral_ofKraus {d : ℕ} [NeZero d] {X Y J : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype J]
    (F : J → Matrix Y X ℂ) (ρ : UG d → CMatrix X) (hρ : ∀ a b, Continuous fun U => ρ U a b) :
    (Matrix.of fun a b => ∫ U, MatrixMap.ofKraus F (ρ U) a b ∂haar d) =
      MatrixMap.ofKraus F (Matrix.of fun a b => ∫ U, ρ U a b ∂haar d) := by
  have hint : ∀ x y, Integrable (fun U => ρ U x y) (haar d) := fun x y =>
    red_integrable (hρ x y)
  ext a b
  simp only [Matrix.of_apply]
  rw [red_ofKraus_entry F (Matrix.of fun a b => ∫ U, ρ U a b ∂haar d) a b]
  simp only [Matrix.of_apply]
  calc ∫ U, MatrixMap.ofKraus F (ρ U) a b ∂haar d
      = ∫ U, ∑ x, ∑ y, ρ U x y * MatrixMap.ofKraus F (Matrix.single x y 1) a b ∂haar d :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => red_ofKraus_entry F (ρ U) a b)
    _ = ∑ x, ∑ y, (∫ U, ρ U x y ∂haar d) * MatrixMap.ofKraus F (Matrix.single x y 1) a b := by
        rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
          (hint x y).mul_const (MatrixMap.ofKraus F (Matrix.single x y 1) a b)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum _ fun y _ =>
          (hint x y).mul_const (MatrixMap.ofKraus F (Matrix.single x y 1) a b)]
        exact Finset.sum_congr rfl fun y _ => integral_mul_const _ _

/-- An isometric terminal channel contracts the trace distance between positive matrices. -/
theorem td_terminal {X O Env : Type} [Fintype X] [DecidableEq X] [Fintype O] [DecidableEq O]
    [Fintype Env] [DecidableEq Env] (F : Matrix (O × Env) X ℂ) (hF : Fᴴ * F = 1)
    (ρ σ : CMatrix X) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    normalizedTraceDistance (MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus F) ρ)
        (MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus F) σ) ≤
      normalizedTraceDistance ρ σ := by
  exact ICO.RecordingDistance.distance_contract _
    (ICO.SequentialIsometry.erasureChannel_TNI F hF) ρ σ hρ hσ

/-! ### Degenerate trees (private) -/

/-- Without calls the channel of a tree does not depend on the boxes. -/
private theorem red_channel_zero {H O : Type} [Fintype H] [Fintype O] [DecidableEq H]
    [DecidableEq O] {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (tree : ICO.BudgetQueryTree.Tree H O q B) (f s f' s' : Channel H H) (hq : q = 0) :
    tree.channel f s = tree.channel f' s' := by
  revert hq
  induction tree with
  | stop after => intro _; rfl
  | query b after ih => intro hq; exact absurd hq (by omega)
  | node I next ih =>
    intro hq
    exact congrArg (ICO.InstrumentCompression.adaptiveChannel I) (funext fun l => ih l hq)

/-- Channels with the same map are equal. -/
private theorem red_channel_ext {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {Φ Ψ : Channel a b} (h : Φ.map = Ψ.map) : Φ = Ψ := by
  obtain ⟨m, cp, tp, mp⟩ := Φ
  obtain ⟨m', cp', tp', mp'⟩ := Ψ
  change m = m' at h
  subst h
  rfl

/-- With an empty memory the oracle channel does not depend on the box. -/
private theorem red_oracleChannel_empty {d : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    [IsEmpty M] {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (K : I → CMatrix (Fin d)) (K' : I' → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hK' : ∑ i, (K' i)ᴴ * K' i = 1) :
    ICO.AllChannelDilation.oracleChannel (M := M) K hK =
      ICO.AllChannelDilation.oracleChannel (M := M) K' hK' :=
  red_channel_ext (LinearMap.ext fun _ => Matrix.ext fun a _ => isEmptyElim a.2)

/-- Degenerate cases: without calls, or with an empty memory, the final state does not depend
on the boxes. -/
theorem circuitState_indep {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (hdeg : q = 0 ∨ IsEmpty M)
    {I J I' J' : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (KA' : I' → CMatrix (Fin d)) (KB' : J' → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (hKA' : ∑ i, (KA' i)ᴴ * KA' i = 1) (hKB' : ∑ j, (KB' j)ᴴ * KB' j = 1) :
    circuitState tree KA KB hKA hKB = circuitState tree KA' KB' hKA' hKB' := by
  rcases hdeg with hq | hM
  · exact congrArg (fun Φ : Channel PUnit.{1} O => Φ.map 1)
      (red_channel_zero tree (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA)
        (ICO.AllChannelDilation.oracleChannel (M := M) KB hKB)
        (ICO.AllChannelDilation.oracleChannel (M := M) KA' hKA')
        (ICO.AllChannelDilation.oracleChannel (M := M) KB' hKB') hq)
  · haveI := hM
    unfold circuitState
    rw [red_oracleChannel_empty KA KA' hKA hKA', red_oracleChannel_empty KB KB' hKB hKB']

/-! ### Final states with the hidden basis measurement (private) -/

/-- The final state with the basis measurement of `U` in both boxes. -/
private def hidState {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (U : UG d) :
    CMatrix O :=
  circuitState tree (basisProjection (U : CMatrix (Fin d)))
    (basisProjection (U : CMatrix (Fin d)))
    (hidden_basis_kraus_complete _ U.2.1 U.2.2) (hidden_basis_kraus_complete _ U.2.1 U.2.2)

/-- The map of a protocol with `n + 1` calls in the sequential form `seqRun`. -/
private theorem red_map_seq {d n : ℕ} [NeZero d] {O : Type} [Fintype O] [DecidableEq O]
    (p : ICO.SequentialIsometry.Protocol (Fin d) PUnit.{1} O (n + 1))
    (ψ : Vis d (p.heading.tail.tailMemory 0))
    (hψ : rankOneV ψ = p.heading.pre * (1 : Matrix PUnit.{1} PUnit.{1} ℂ) * p.heading.preᴴ)
    {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d)) :
    p.map K 1 = MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus p.heading.tail.tailFinal)
      (seqRun p.heading.tail.tailMemory p.heading.tail.tailKnown K (rankOneV ψ) (n + 1)) := by
  rw [seqRun_tail, hψ, ICO.SequentialIsometry.Protocol.tailEvolution_output,
    ICO.SequentialIsometry.Protocol.heading_map]
  simp only [LinearMap.comp_apply, ICO.SequentialIsometry.singleMap_apply]

/-- Rank-one matrices are positive. -/
private theorem red_rankOneV_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : (rankOneV v).PosSemidef := by
  have h : rankOneV v = Matrix.vecMulVec (fun i => v i) (star fun i => v i) := by
    ext a b
    simp [rankOneV, Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- The density evolution preserves positivity. -/
private theorem red_seqRun_psd {d : ℕ} [NeZero d] (E : ℕ → Type) [∀ t, Fintype (E t)]
    [∀ t, DecidableEq (E t)] (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ)
    {I : Type} [Fintype I] (K : I → CMatrix (Fin d)) (X : CMatrix (Fin d × E 0))
    (hX : X.PosSemidef) (t : ℕ) : (seqRun E V K X t).PosSemidef := by
  induction t with
  | zero => exact hX
  | succ t ih =>
    exact (MatrixMap.ofKraus_mapsPositive _ _ ih).mul_mul_conjTranspose_same (V t)

/-- Entries of the Lüders evolution are continuous in the hidden basis. -/
private theorem red_seqRun_cont {d : ℕ} [NeZero d] (E : ℕ → Type) [∀ t, Fintype (E t)]
    [∀ t, DecidableEq (E t)] (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ)
    (ψ : Vis d (E 0)) (t : ℕ) (x y : Fin d × E t) :
    Continuous fun U : UG d =>
      seqRun E V (basisProjection (U : CMatrix (Fin d))) (rankOneV ψ) t x y := by
  refine Continuous.congr (f := fun U : UG d => ∑ h : Fin t → Fin d,
    (trueVec E V ψ t h U) x * star ((trueVec E V ψ t h U) y)) ?_ fun U => ?_
  · refine continuous_finsetSum _ fun h _ => ?_
    have hc := (trueVec_props E V ψ t h).1
    exact ((PiLp.continuous_apply 2 _ x).comp hc).mul
      ((PiLp.continuous_apply 2 _ y).comp hc).star
  · dsimp only
    rw [seqRun_luders E V ψ U t]
    simp only [Matrix.sum_apply, rankOneV]

/-- Entrywise Haar averages of continuous positive matrices are positive. -/
private theorem red_integral_psd {d : ℕ} [NeZero d] {X : Type} [Fintype X] [DecidableEq X]
    (ρ : UG d → CMatrix X) (hc : ∀ a b, Continuous fun U => ρ U a b)
    (hρ : ∀ U, (ρ U).PosSemidef) :
    (Matrix.of fun a b => ∫ U, ρ U a b ∂haar d).PosSemidef := by
  have hint : ∀ x y, Integrable (fun U => ρ U x y) (haar d) := fun x y =>
    red_integrable (hc x y)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine Matrix.IsHermitian.ext fun a b => ?_
    show (starRingEnd ℂ) (∫ U, ρ U b a ∂haar d) = ∫ U, ρ U a b ∂haar d
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => (hρ U).isHermitian.apply a b)
  · have hq : star v ⬝ᵥ ((Matrix.of fun a b => ∫ U, ρ U a b ∂haar d) *ᵥ v) =
        ∫ U, star v ⬝ᵥ (ρ U *ᵥ v) ∂haar d := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        ((hint a b).mul_const (v b)).const_mul ((star v) a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => ((hint a b).mul_const (v b)).const_mul ((star v) a)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, integral_mul_const]
    rw [hq]
    have hf : ∀ U, 0 ≤ star v ⬝ᵥ (ρ U *ᵥ v) := fun U => (hρ U).dotProduct_mulVec_nonneg v
    have hfeq : (fun U => star v ⬝ᵥ (ρ U *ᵥ v)) =
        fun U => (((star v ⬝ᵥ (ρ U *ᵥ v)).re : ℝ) : ℂ) := by
      funext U
      refine Complex.ext rfl ?_
      rw [Complex.ofReal_im]
      exact ((Complex.nonneg_iff.mp (hf U)).2).symm
    rw [hfeq, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr (integral_nonneg fun U => (Complex.nonneg_iff.mp (hf U)).1)

/-- The trace of an entrywise Haar average. -/
private theorem red_integral_trace {d : ℕ} [NeZero d] {X : Type} [Fintype X] [DecidableEq X]
    (ρ : UG d → CMatrix X) (hc : ∀ a b, Continuous fun U => ρ U a b) :
    (Matrix.of fun a b => ∫ U, ρ U a b ∂haar d).trace = ∫ U, (ρ U).trace ∂haar d := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun a _ => red_integrable (hc a a)]

/-- Continuity of the final states through a sequential protocol with the same map. -/
private theorem red_hidState_cont_seq {d n : ℕ} [NeZero d] {M O : Type} [Fintype M]
    [DecidableEq M] [Fintype O] [DecidableEq O]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O (n + 1) PUnit)
    (p : ICO.SequentialIsometry.Protocol (Fin d) PUnit.{1} O (n + 1))
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
      (hK : ∑ i, (K i)ᴴ * K i = 1), p.map K 1 = circuitState tree K K hK hK) (a b : O) :
    Continuous fun U : UG d => hidState tree U a b := by
  obtain ⟨ψ, -, hψ⟩ := pre_rankOne (X := Fin d × p.heading.tail.tailMemory 0) p.heading.pre
    p.heading.isometry
  refine Continuous.congr (red_ofKraus_cont
    (ICO.SequentialIsometry.erasedKraus p.heading.tail.tailFinal)
    (red_seqRun_cont p.heading.tail.tailMemory p.heading.tail.tailKnown ψ (n + 1)) a b)
    fun U => ?_
  show _ = circuitState tree _ _ _ _ a b
  rw [← hp, red_map_seq p ψ hψ]

/-- The entries of the final states are continuous in the hidden basis. -/
private theorem red_hidState_cont {d q : ℕ} [NeZero d] {M O : Type} [Fintype M]
    [DecidableEq M] [Fintype O] [DecidableEq O]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (a b : O) :
    Continuous fun U : UG d => hidState tree U a b := by
  by_cases hdeg : q = 0 ∨ IsEmpty M
  · have h1 : ∑ _i : Unit, (1 : CMatrix (Fin d))ᴴ * (1 : CMatrix (Fin d)) = 1 := by simp
    have hc : ∀ U : UG d, hidState tree U = circuitState tree
        (fun _ : Unit => (1 : CMatrix (Fin d))) (fun _ : Unit => (1 : CMatrix (Fin d))) h1 h1 :=
      fun U => circuitState_indep tree hdeg _ _ _ _ _ _ _ _
    simp only [hc]
    exact continuous_const
  · rw [not_or, not_isEmpty_iff] at hdeg
    obtain ⟨hq, ⟨m₀⟩⟩ := hdeg
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    exact red_hidState_cont_seq tree (ICO.AdaptiveSequentialProtocol.budget (0 : Fin d) m₀ a tree)
      (fun K hK => ICO.AdaptiveSequentialProtocol.budget_map (0 : Fin d) m₀ a tree K hK 1) a b

/-- Final states and their Haar averages are positive with trace one. -/
theorem state_facts {d q : ℕ} [NeZero d] {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
    {I : Type} [Fintype I] [DecidableEq I] (L : I → CMatrix (Fin d))
    (hL : ∑ i, (L i)ᴴ * L i = 1) :
    (circuitState tree L L hL hL).PosSemidef ∧ (circuitState tree L L hL hL).trace.re ≤ 1 ∧
    (Matrix.of fun a b => ∫ U, circuitState tree (basisProjection (U : CMatrix (Fin d)))
        (basisProjection (U : CMatrix (Fin d)))
        (hidden_basis_kraus_complete _ U.2.1 U.2.2)
        (hidden_basis_kraus_complete _ U.2.1 U.2.2) a b ∂unitaryHaarMeasure (a := Fin d)).PosSemidef ∧
    (Matrix.of fun a b => ∫ U, circuitState tree (basisProjection (U : CMatrix (Fin d)))
        (basisProjection (U : CMatrix (Fin d)))
        (hidden_basis_kraus_complete _ U.2.1 U.2.2)
        (hidden_basis_kraus_complete _ U.2.1 U.2.2) a b
          ∂unitaryHaarMeasure (a := Fin d)).trace.re ≤ 1 := by
  have key : ∀ {J : Type} [Fintype J] [DecidableEq J] (K : J → CMatrix (Fin d))
      (hK : ∑ i, (K i)ᴴ * K i = 1),
      (circuitState tree K K hK hK).PosSemidef ∧ (circuitState tree K K hK hK).trace = 1 := by
    intro J _ _ K hK
    have hT := (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) K hK)
      (ICO.AllChannelDilation.oracleChannel (M := M) K hK)).tracePreserving 1
    refine ⟨(tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) K hK)
      (ICO.AllChannelDilation.oracleChannel (M := M) K hK)).mapsPositive 1
        Matrix.PosSemidef.one, ?_⟩
    unfold circuitState
    rw [hT]
    simp
  have hc : ∀ a b, Continuous fun U : UG d => hidState tree U a b := red_hidState_cont tree
  have hpsd : ∀ U : UG d, (hidState tree U).PosSemidef := fun U =>
    (key (basisProjection (U : CMatrix (Fin d))) (hidden_basis_kraus_complete _ U.2.1 U.2.2)).1
  have htr : ∀ U : UG d, (hidState tree U).trace = 1 := fun U =>
    (key (basisProjection (U : CMatrix (Fin d))) (hidden_basis_kraus_complete _ U.2.1 U.2.2)).2
  have hint := red_integral_trace (hidState tree) hc
  simp only [htr] at hint
  refine ⟨(key L hL).1, ?_, red_integral_psd (hidState tree) hc hpsd, ?_⟩
  · rw [(key L hL).2]
    simp
  · show (Matrix.of fun a b => ∫ U, hidState tree U a b ∂haar d).trace.re ≤ 1
    rw [hint]
    simp

/-! ### The bound (private) -/

/-- The output chain for a sequential circuit followed by a terminal isometry. -/
private theorem red_bound_seq {d n : ℕ} [NeZero d] (E : ℕ → Type) [∀ t, Fintype (E t)]
    [∀ t, DecidableEq (E t)] (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ)
    (hV : ∀ s, (V s)ᴴ * V s = 1) (ψ : Vis d (E 0)) (hψ : ‖ψ‖ = 1) {O Env : Type} [Fintype O]
    [DecidableEq O] [Fintype Env] [DecidableEq Env]
    (F : Matrix (O × Env) (Fin d × E (n + 1)) ℂ) (hF : Fᴴ * F = 1) (σ : UG d → CMatrix O)
    (hσ : ∀ U : UG d, σ U = MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus F)
      (seqRun E V (basisProjection (U : CMatrix (Fin d))) (rankOneV ψ) (n + 1)))
    {I : Type} [Fintype I] [DecidableEq I] (L : I → CMatrix (Fin d))
    (hΛ : MatrixMap.ofKraus L = twirledDephasing) (τ : CMatrix O)
    (hτ : τ = MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus F)
      (seqRun E V L (rankOneV ψ) (n + 1)))
    (hsmall : Small d (n + 1)) :
    normalizedTraceDistance (Matrix.of fun a b => ∫ U, σ U a b ∂haar d) τ ≤
      26000 * ((n + 1 : ℕ) : ℝ) / Real.sqrt d := by
  have hc : ∀ x y, Continuous fun U : UG d =>
      seqRun E V (basisProjection (U : CMatrix (Fin d))) (rankOneV ψ) (n + 1) x y :=
    red_seqRun_cont E V ψ (n + 1)
  have havg : (Matrix.of fun a b => ∫ U, σ U a b ∂haar d) =
      MatrixMap.ofKraus (ICO.SequentialIsometry.erasedKraus F)
        (Matrix.of fun a b => ∫ U, seqRun E V (basisProjection (U : CMatrix (Fin d)))
          (rankOneV ψ) (n + 1) a b ∂haar d) := by
    rw [← integral_ofKraus (ICO.SequentialIsometry.erasedKraus F) _ hc]
    simp only [hσ]
  have hX := red_rankOneV_psd ψ
  rw [havg, hτ]
  refine le_trans (td_terminal F hF _ _
    (red_integral_psd _ hc fun U => red_seqRun_psd E V _ _ hX _)
    (red_seqRun_psd E V L _ hX _)) ?_
  exact seq_bound E V ψ hV hψ L hΛ (n + 1) hsmall

/-- The bound through an ICO sequential protocol with the same map as the tree. -/
private theorem red_bound_protocol {d n : ℕ} [NeZero d] {M O : Type} [Fintype M]
    [DecidableEq M] [Fintype O] [DecidableEq O]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O (n + 1) PUnit)
    (p : ICO.SequentialIsometry.Protocol (Fin d) PUnit.{1} O (n + 1))
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
      (hK : ∑ i, (K i)ᴴ * K i = 1), p.map K 1 = circuitState tree K K hK hK)
    {I : Type} [Fintype I] [DecidableEq I] (L : I → CMatrix (Fin d))
    (hL : ∑ i, (L i)ᴴ * L i = 1) (hΛ : MatrixMap.ofKraus L = twirledDephasing)
    (hsmall : Small d (n + 1)) :
    normalizedTraceDistance (Matrix.of fun a b => ∫ U, hidState tree U a b ∂haar d)
        (circuitState tree L L hL hL) ≤ 26000 * ((n + 1 : ℕ) : ℝ) / Real.sqrt d := by
  obtain ⟨ψ, hψn, hψ⟩ := pre_rankOne (X := Fin d × p.heading.tail.tailMemory 0) p.heading.pre
    p.heading.isometry
  exact red_bound_seq p.heading.tail.tailMemory p.heading.tail.tailKnown
    p.heading.tail.tailKnown_isometry ψ hψn p.heading.tail.tailFinal
    p.heading.tail.tailFinal_isometry (hidState tree)
    (fun U => by rw [hidState, ← hp, red_map_seq p ψ hψ]) L hΛ _
    (by rw [← hp L hL, red_map_seq p ψ hψ]) hsmall

/-- Outside `Small d (n + 1)` the bound exceeds one. -/
private theorem red_trivial {d n : ℕ} [NeZero d] (h : ¬ Small d (n + 1)) :
    (1 : ℝ) ≤ 30000 * ((n + 1 : ℕ) : ℝ) / Real.sqrt d := by
  unfold Small at h
  have h' : d < 10000 * (n + 1 + 1) ^ 2 := Nat.lt_of_not_le h
  have h'' : (d : ℝ) < 10000 * ((n : ℝ) + 1 + 1) ^ 2 := by exact_mod_cast h'
  have hlt : (d : ℝ) < (100 * ((n : ℝ) + 1 + 1)) ^ 2 := by
    calc (d : ℝ) < 10000 * ((n : ℝ) + 1 + 1) ^ 2 := h''
      _ = (100 * ((n : ℝ) + 1 + 1)) ^ 2 := by ring
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have h2 : Real.sqrt d ≤ 100 * ((n : ℝ) + 1 + 1) := by
    calc Real.sqrt d ≤ Real.sqrt ((100 * ((n : ℝ) + 1 + 1)) ^ 2) := Real.sqrt_le_sqrt hlt.le
      _ = 100 * ((n : ℝ) + 1 + 1) := Real.sqrt_sq (by positivity)
  rw [le_div_iff₀ hsd, one_mul]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **Lemma 7** with the explicit constant `30000`. -/
theorem circuit_bound {d : ℕ} [NeZero d] {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
    {I : Type} [Fintype I] [DecidableEq I] (L : I → CMatrix (Fin d))
    (hL : ∑ i, (L i)ᴴ * L i = 1) (hΛ : MatrixMap.ofKraus L = twirledDephasing) :
    normalizedTraceDistance
        (Matrix.of fun a b => ∫ U, circuitState tree (basisProjection (U : CMatrix (Fin d)))
            (basisProjection (U : CMatrix (Fin d)))
            (hidden_basis_kraus_complete _ U.2.1 U.2.2)
            (hidden_basis_kraus_complete _ U.2.1 U.2.2) a b ∂unitaryHaarMeasure (a := Fin d))
        (circuitState tree L L hL hL) ≤
      30000 * q / Real.sqrt d := by
  show normalizedTraceDistance (Matrix.of fun a b => ∫ U, hidState tree U a b ∂haar d)
    (circuitState tree L L hL hL) ≤ 30000 * q / Real.sqrt d
  have hrhs : (0 : ℝ) ≤ 30000 * q / Real.sqrt d := by positivity
  rcases isEmpty_or_nonempty O with hO | hO
  · have h : (Matrix.of fun a b => ∫ U, hidState tree U a b ∂haar d) =
        circuitState tree L L hL hL := Matrix.ext fun a => isEmptyElim a
    rw [h, normalizedTraceDistance_self]
    exact hrhs
  by_cases hdeg : q = 0 ∨ IsEmpty M
  · have hc : ∀ U : UG d, hidState tree U = circuitState tree L L hL hL := fun U =>
      circuitState_indep tree hdeg _ _ _ _ _ _ _ _
    have h : (Matrix.of fun a b => ∫ U, hidState tree U a b ∂haar d) =
        circuitState tree L L hL hL := by
      ext a b
      simp only [Matrix.of_apply, hc, integral_const, probReal_univ, one_smul]
    rw [h, normalizedTraceDistance_self]
    exact hrhs
  rw [not_or, not_isEmpty_iff] at hdeg
  obtain ⟨hq, ⟨m₀⟩⟩ := hdeg
  obtain ⟨o₀⟩ := hO
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  by_cases hsmall : Small d (n + 1)
  · refine le_trans (red_bound_protocol tree
      (ICO.AdaptiveSequentialProtocol.budget (0 : Fin d) m₀ o₀ tree)
      (fun K hK => ICO.AdaptiveSequentialProtocol.budget_map (0 : Fin d) m₀ o₀ tree K hK 1)
      L hL hΛ hsmall) ?_
    have h1 : (26000 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 30000 * ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
  · have hf := state_facts tree L hL
    calc normalizedTraceDistance (Matrix.of fun a b => ∫ U, hidState tree U a b ∂haar d)
          (circuitState tree L L hL hL) ≤ 1 :=
        ICO.MHHaarRecordingTrivial.positive_distance_le_one _ _ hf.2.2.1 hf.1 hf.2.2.2 hf.2.1
      _ ≤ 30000 * ((n + 1 : ℕ) : ℝ) / Real.sqrt d := red_trivial hsmall

end

end Indefinite.HM
