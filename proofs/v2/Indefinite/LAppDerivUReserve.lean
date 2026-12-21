import Indefinite.LAppDerivUSupport

/-! # Reserve densities, counter sectors and tensor identities -/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
namespace LAppDerivUVAAux
section DerivUHSqLe
variable {k D : ℕ}
/-- Continuity of `QIT.psdSqrt` composed with a continuous family of PSD matrices (via compactness
of closed balls and uniqueness of the PSD square root). -/
theorem continuous_psdSqrt_comp {X a : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [Fintype a] [DecidableEq a] (A : X → CMatrix a) (hcont : Continuous A)
    (hpsd : ∀ x, (A x).PosSemidef) : Continuous (fun x => QIT.psdSqrt (A x)) := by
  have hnorm_sqrt : ∀ M : CMatrix a, M.PosSemidef → ‖QIT.psdSqrt M‖ ≤ Real.sqrt ‖M‖ := fun M hM => by
    let R := QIT.psdSqrt M
    have hRh : R.IsHermitian := QIT.psdSqrt_isHermitian M
    have hsq : R * R = M := QIT.psdSqrt_mul_self_of_posSemidef hM
    have hR2 : ‖R‖ ^ 2 ≤ ‖M‖ := by
      have hle : ‖R‖ ≤ Real.sqrt ‖M‖ := by
        rw [norm_le_iff_mulVec_normSq_uva R (Real.sqrt_nonneg _)]; intro v
        have hdot : (∑ i, ‖(R *ᵥ v) i‖ ^ 2 : ℝ) = (star v ⬝ᵥ (M *ᵥ v)).re := by
          have h1 : (∑ i, ‖(R *ᵥ v) i‖ ^ 2 : ℝ) = (star (R *ᵥ v) ⬝ᵥ (R *ᵥ v)).re := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hRh.eq, hsq]
        rw [hdot, Real.sq_sqrt (norm_nonneg M)]
        calc (star v ⬝ᵥ (M *ᵥ v)).re
            ≤ ‖star v ⬝ᵥ (M *ᵥ v)‖ := Complex.re_le_norm _
          _ = ‖inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 (M *ᵥ v))‖ := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          _ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (M *ᵥ v)‖ := norm_inner_le_norm _ _
          _ ≤ ‖WithLp.toLp 2 v‖ * (‖M‖ * ‖WithLp.toLp 2 v‖) :=
              mul_le_mul_of_nonneg_left (TC.norm_mulVec_le M v) (norm_nonneg _)
          _ = ‖M‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
          _ = ‖M‖ * ∑ i, ‖v i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      have := pow_le_pow_left₀ (norm_nonneg R) hle 2
      rwa [Real.sq_sqrt (norm_nonneg M)] at this
    exact (Real.le_sqrt_of_sq_le hR2)
  have hisClosed_psd : IsClosed {M : CMatrix a | M.PosSemidef} := by
    have heq : {M : CMatrix a | M.PosSemidef} =
        {M : CMatrix a | Mᴴ = M} ∩ ⋂ v : a → ℂ, {M : CMatrix a | 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re} := by
      ext M; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h; exact ⟨h.isHermitian.eq, fun v => (Complex.le_def.1 (Matrix.PosSemidef.dotProduct_mulVec_nonneg h v)).1⟩
      · rintro ⟨hh, hnn⟩
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh fun v => ?_
        have him : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
          have hc : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
            simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have he : star (M j i) = M i j := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh i) j
            rw [he]; ring
          exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hc)
        exact Complex.le_def.2 ⟨hnn v, him.symm⟩
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_iInter fun v => isClosed_le continuous_const ?_)
    · exact isClosed_eq (continuous_matrix fun i j => by
        simp only [Matrix.conjTranspose_apply]; exact continuous_star.comp (continuous_apply_apply j i))
        continuous_id
    · exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (continuous_apply_apply i j).mul continuous_const))
  rw [continuous_iff_seqContinuous]; intro u x₀ hu
  have hAu : Filter.Tendsto (fun n => A (u n)) Filter.atTop (nhds (A x₀)) :=
    (hcont.tendsto x₀).comp hu
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hAu).subset_closedBall (0 : CMatrix a)
  have hmem : ∀ n, QIT.psdSqrt (A (u n)) ∈ Metric.closedBall (0 : CMatrix a) (Real.sqrt (max M 0)) := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn : ‖A (u n)‖ ≤ M := by
      have := hM (Set.mem_range_self n)
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    exact (hnorm_sqrt _ (hpsd _)).trans (Real.sqrt_le_sqrt (hn.trans (le_max_left _ _)))
  by_contra hnot
  rw [Filter.tendsto_iff_forall_eventually_mem] at hnot
  push_neg at hnot
  obtain ⟨s, hs_nhds, hs_freq⟩ := hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs_nhds
  have hfreq : ∃ᶠ n in Filter.atTop, ε ≤ dist (QIT.psdSqrt (A (u n))) (QIT.psdSqrt (A x₀)) :=
    hs_freq.mono fun n hn => by by_contra hlt; exact hn (hball (lt_of_not_ge hlt))
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hcomp_pi : IsCompact (Set.pi Set.univ fun _ : a => Set.pi Set.univ fun _ : a =>
      Metric.closedBall (0 : ℂ) (Real.sqrt (max M 0))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) _
  have hmem_pi : ∀ n, (fun i j => QIT.psdSqrt (A (u (φ n))) i j) ∈
      Set.pi Set.univ fun _ : a => Set.pi Set.univ fun _ : a =>
        Metric.closedBall (0 : ℂ) (Real.sqrt (max M 0)) := fun n i _ j _ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖QIT.psdSqrt (A (u (φ n)))‖ ≤ Real.sqrt (max M 0) := by
      have := hmem (φ n); rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc ‖QIT.psdSqrt (A (u (φ n))) i j‖
        ≤ ‖WithLp.toLp 2 (QIT.psdSqrt (A (u (φ n))) *ᵥ Pi.single j (1 : ℂ))‖ := by
            have heq : QIT.psdSqrt (A (u (φ n))) i j =
                (QIT.psdSqrt (A (u (φ n))) *ᵥ Pi.single j (1 : ℂ)) i := by
              simp [Matrix.mulVec_single]
            rw [heq, EuclideanSpace.norm_eq]
            refine Real.le_sqrt_of_sq_le ?_
            exact Finset.single_le_sum (f := fun x => ‖(QIT.psdSqrt (A (u (φ n))) *ᵥ Pi.single j (1 : ℂ)) x‖ ^ 2)
              (fun x _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ ‖QIT.psdSqrt (A (u (φ n)))‖ * ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : a → ℂ)‖ :=
            TC.norm_mulVec_le (QIT.psdSqrt (A (u (φ n)))) (Pi.single j (1 : ℂ) : a → ℂ)
      _ ≤ ‖QIT.psdSqrt (A (u (φ n)))‖ := by
            have : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : a → ℂ)‖ = 1 := by
              rw [show (1 : ℝ) = Real.sqrt 1 by norm_num, EuclideanSpace.norm_eq]
              congr 1; rw [Finset.sum_eq_single j]
              · simp
              · intro x _ hx; simp [Pi.single_eq_of_ne hx]
              · intro hm; exact absurd (Finset.mem_univ j) hm
            rw [this, mul_one]
      _ ≤ Real.sqrt (max M 0) := hnorm
  obtain ⟨R_fn, _, ψ, hψ_mono, hψ_pi⟩ := hcomp_pi.tendsto_subseq hmem_pi
  let R : CMatrix a := Matrix.of R_fn
  have hψ : Filter.Tendsto (fun n => QIT.psdSqrt (A (u (φ (ψ n))))) Filter.atTop (nhds R) := by
    have hpi : Filter.Tendsto (fun n => fun i j => QIT.psdSqrt (A (u (φ (ψ n)))) i j)
        Filter.atTop (nhds R_fn) := hψ_pi
    have hmat_cont : Continuous (fun f : a → a → ℂ => (Matrix.of f : CMatrix a)) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact (hmat_cont.tendsto R_fn).comp hpi
  have hR_psd : R.PosSemidef := hisClosed_psd.mem_of_tendsto hψ
    (Filter.Eventually.of_forall fun n => QIT.psdSqrt_pos _)
  have hR_sq : R * R = A x₀ := by
    have h1 : Filter.Tendsto (fun n => QIT.psdSqrt (A (u (φ (ψ n)))) * QIT.psdSqrt (A (u (φ (ψ n)))))
        Filter.atTop (nhds (R * R)) := hψ.mul hψ
    have h2 : (fun n => QIT.psdSqrt (A (u (φ (ψ n)))) * QIT.psdSqrt (A (u (φ (ψ n))))) =
        fun n => A (u (φ (ψ n))) := funext fun n => QIT.psdSqrt_mul_self_of_posSemidef (hpsd _)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hAu.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
  have hR_eq : R = QIT.psdSqrt (A x₀) := (CFC.sqrt_unique hR_sq hR_psd.nonneg).symm
  rw [hR_eq] at hψ
  have hsmall := (Metric.tendsto_atTop.1 hψ) ε hε
  obtain ⟨n, hn⟩ := hsmall
  exact not_lt_of_ge (hφ (ψ n)) (hn n le_rfl)

theorem continuous_cfc_sqrt_comp {X a : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [Fintype a] [DecidableEq a] (A : X → CMatrix a) (hcont : Continuous A)
    (hpsd : ∀ x, (A x).PosSemidef) : Continuous (fun x => cfc Real.sqrt (A x)) := by
  have heq : (fun x => cfc Real.sqrt (A x)) = fun x => QIT.psdSqrt (A x) := funext fun x => by
    have h1 : (cfc Real.sqrt (A x)).PosSemidef := TC.cfc_sqrt_posSemidef (A x)
    have h2 : cfc Real.sqrt (A x) * cfc Real.sqrt (A x) = A x := TC.cfc_sqrt_mul_self (hpsd x)
    exact (CFC.sqrt_unique h2 h1.nonneg).symm
  rw [heq]; exact continuous_psdSqrt_comp A hcont hpsd

theorem quad_submatrix_equiv_uva {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix n n ℂ) (e : m ≃ n) (u : n → ℂ) :
    star (u ∘ e) ⬝ᵥ (M.submatrix e e *ᵥ (u ∘ e)) = star u ⬝ᵥ (M *ᵥ u) := by
  have hu : (u ∘ e) ∘ e.symm = u := funext fun j => by simp
  rw [Matrix.submatrix_mulVec_equiv, hu]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun x => star (u x) * (M *ᵥ u) x

def permAvg_uva {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {m : ℕ} (ρ : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ) :
    Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ :=
  ((Fintype.card (Equiv.Perm (Fin m)) : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin m),
      ρ.submatrix (sitePermEquiv (Z := Z) (ι := c) σ) (sitePermEquiv (Z := Z) (ι := c) σ)

theorem permAvg_posSemidef_uva {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c]
    [DecidableEq c] {m : ℕ} {ρ : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ}
    (hρ : ρ.PosSemidef) : (permAvg_uva ρ).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((Fintype.card (Equiv.Perm (Fin m)) : ℂ))⁻¹ := by
    rw [show ((Fintype.card (Equiv.Perm (Fin m)) : ℂ))⁻¹ =
        (((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun σ _ => hρ.submatrix _) hc

theorem permAvg_invariant_uva {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c]
    [DecidableEq c] {m : ℕ} (ρ : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ) :
    SitePermInvariant (permAvg_uva ρ) := by
  intro τ; ext ⟨z, x⟩ ⟨z', x'⟩
  simp only [permAvg_uva, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    sitePermEquiv_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  have hmul : ∀ (y : QIT.TensorPower c m),
      QIT.permEquiv m σ (QIT.permEquiv m τ y) = QIT.permEquiv m (σ * τ) y := fun y =>
    (mul_smul σ τ y).symm
  simp [hmul]

theorem trace_mul_permAvg_uva {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c]
    [DecidableEq c] {m : ℕ} {O : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ}
    (hO : SitePermInvariant O) (ρ : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ) :
    (O * permAvg_uva ρ).trace = (O * ρ).trace := by
  have h1 : ∀ σ : Equiv.Perm (Fin m),
      (O * ρ.submatrix (sitePermEquiv (Z := Z) (ι := c) σ)
        (sitePermEquiv (Z := Z) (ι := c) σ)).trace = (O * ρ).trace := fun σ => by
    rw [show (O * ρ.submatrix (sitePermEquiv (Z := Z) (ι := c) σ) (sitePermEquiv (Z := Z) (ι := c) σ)) =
        (O.submatrix (sitePermEquiv (Z := Z) (ι := c) σ) (sitePermEquiv (Z := Z) (ι := c) σ) *
          ρ.submatrix (sitePermEquiv (Z := Z) (ι := c) σ) (sitePermEquiv (Z := Z) (ι := c) σ)) by
      rw [hO σ], Matrix.submatrix_mul_equiv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (sitePermEquiv (Z := Z) (ι := c) σ) (fun i => (O * ρ) i i)
  have hcard : ((Fintype.card (Equiv.Perm (Fin m)) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [permAvg_uva, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

def purif_uva {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {m : ℕ} (R : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ) (z' : Z) :
    Z × QIT.TensorPower (c × c) m → ℂ :=
  (fun q : (Z × QIT.TensorPower c m) × QIT.TensorPower c m => R q.1 (z', q.2)) ∘ pairSplit Z c m

theorem purif_mem_uva {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {m : ℕ} {R : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ}
    (hR : SitePermInvariant R) (z' z : Z) :
    (fun w => purif_uva R z' (z, w)) ∈ symmetricSubspace (a := c × c) m := by
  rw [mem_symmetric]; intro σ; funext w
  have he := congrFun (congrFun (hR σ) (z, (pairSplit Z c m (z, w)).1.2)) (z', (pairSplit Z c m (z, w)).2)
  have hfst : ∀ {a b : Type} (n : ℕ) (x : QIT.TensorPower (a × b) n) (i : Fin n),
      tensorPowerEquiv n (tensorPowerProdEquiv a b n x).1 i = (tensorPowerEquiv n x i).1 := by
    intro a b n; induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ n ih =>
      intro ⟨⟨xa, xb⟩, rest⟩ i
      refine Fin.cases rfl (fun j => ?_) i
      exact ih rest j
  have hsnd : ∀ {a b : Type} (n : ℕ) (x : QIT.TensorPower (a × b) n) (i : Fin n),
      tensorPowerEquiv n (tensorPowerProdEquiv a b n x).2 i = (tensorPowerEquiv n x i).2 := by
    intro a b n; induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ n ih =>
      intro ⟨⟨xa, xb⟩, rest⟩ i
      refine Fin.cases rfl (fun j => ?_) i
      exact ih rest j
  have hsp : pairSplit Z c m (z, QIT.permEquiv m σ w) =
      ((z, QIT.permEquiv m σ (pairSplit Z c m (z, w)).1.2),
       QIT.permEquiv m σ (pairSplit Z c m (z, w)).2) := by
    simp only [pairSplit_apply]; refine Prod.ext (Prod.ext rfl ?_) ?_
    · apply (tensorPowerEquiv m).injective; funext i
      rw [hfst]; simp [QIT.permEquiv, QIT.precompPerm, hfst]
    · apply (tensorPowerEquiv m).injective; funext i
      rw [hsnd]; simp [QIT.permEquiv, QIT.precompPerm, hsnd]
  simpa only [purif_uva, Function.comp_apply, hsp, Matrix.submatrix_apply, sitePermEquiv_apply] using he

theorem purif_sum_uva {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {m : ℕ} (R O : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ) :
    ∑ z', star (purif_uva R z') ⬝ᵥ (pairLift O *ᵥ purif_uva R z') = (Rᴴ * O * R).trace := by
  have hcol : ∀ z' : Z, star (purif_uva R z') ⬝ᵥ (pairLift O *ᵥ purif_uva R z') =
      ∑ y : QIT.TensorPower c m,
        star (fun x => R x (z', y)) ⬝ᵥ (O *ᵥ fun x => R x (z', y)) := fun z' => by
    rw [purif_uva, pairLift, quad_submatrix_equiv_uva]
    have hslice : ∀ x y, ((O ⊗ₖ (1 : Matrix (QIT.TensorPower c m) (QIT.TensorPower c m) ℂ)) *ᵥ
        fun q => R q.1 (z', q.2)) (x, y) = (O *ᵥ fun x' => R x' (z', y)) x := fun x y => by
      simp only [Matrix.mulVec, dotProduct]
      rw [show (∑ q : (Z × QIT.TensorPower c m) × QIT.TensorPower c m, _) =
          ∑ x' : Z × QIT.TensorPower c m, ∑ y' : QIT.TensorPower c m, _ from Fintype.sum_prod_type _]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single y]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
      · intro y' _ hy'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hy']
      · intro hm; exact absurd (Finset.mem_univ y) hm
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by simp only [dotProduct, Pi.star_apply, hslice]
  simp_rw [hcol]
  rw [← Fintype.sum_prod_type (f := fun j : Z × QIT.TensorPower c m =>
    star (fun x => R x j) ⬝ᵥ (O *ᵥ fun x => R x j))]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Explicit, continuous symmetric-extension vector family. -/
def symExtVec {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {m : ℕ} (ξ : Z × QIT.TensorPower c m → ℂ) (z' : Z) :
    Z × TensorPowerProfile (c × c) m → ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) m)ᴴ *ᵥ
    purif_uva (QIT.psdSqrt (permAvg_uva (Matrix.vecMulVec ξ (star ξ)))) z'

theorem symExtVec_quad {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {m : ℕ} (ξ : Z × QIT.TensorPower c m → ℂ)
    (O : Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ) (hO : SitePermInvariant O) :
    star ξ ⬝ᵥ (O *ᵥ ξ) = ∑ z' : Z, star (symExtVec ξ z') ⬝ᵥ (symExtComp O *ᵥ symExtVec ξ z') := by
  let ρ := Matrix.vecMulVec ξ (star ξ)
  have hρ : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ξ
  let ρb := permAvg_uva ρ
  have hρb_psd : ρb.PosSemidef := permAvg_posSemidef_uva hρ
  have hρb_inv : SitePermInvariant ρb := permAvg_invariant_uva ρ
  let R := QIT.psdSqrt ρb
  have hR_inv : SitePermInvariant R := fun σ => by
    have hSpos : (R.submatrix (sitePermEquiv (Z := Z) (ι := c) σ)
        (sitePermEquiv (Z := Z) (ι := c) σ)).PosSemidef := (QIT.psdSqrt_pos ρb).submatrix _
    have hSsq : R.submatrix (sitePermEquiv (Z := Z) (ι := c) σ)
          (sitePermEquiv (Z := Z) (ι := c) σ) *
        R.submatrix (sitePermEquiv (Z := Z) (ι := c) σ)
          (sitePermEquiv (Z := Z) (ι := c) σ) = ρb := by
      rw [Matrix.submatrix_mul_equiv, QIT.psdSqrt_mul_self_of_posSemidef hρb_psd, hρb_inv σ]
    exact (CFC.sqrt_unique hSsq hSpos.nonneg).symm
  have htr_vec : (O * ρ).trace = star ξ ⬝ᵥ (O *ᵥ ξ) := by
    simp only [ρ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← htr_vec, ← trace_mul_permAvg_uva hO ρ]
  change (O * ρb).trace = _
  rw [← QIT.psdSqrt_mul_self_of_posSemidef hρb_psd, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    show (R * O * R).trace = (Rᴴ * O * R).trace by rw [(QIT.psdSqrt_isHermitian ρb).eq],
    ← purif_sum_uva R O]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [symExtComp_eq, symExtVec]
  let F := (1 : Matrix Z Z ℂ) ⊗ₖ ICO.MHSymmetric.occupationEmbedding (a := c × c) m
  let v := purif_uva R z'
  have hEE : ICO.MHSymmetric.occupationEmbedding (a := c × c) m *
      (ICO.MHSymmetric.occupationEmbedding (a := c × c) m)ᴴ =
      symmetricProjectionMatrix (a := c × c) m :=
    ICO.MHSymmetric.occupationEmbedding_projection (a := c × c) m
  have hFF : (F * Fᴴ) *ᵥ v = v := by
    have hmul : F * Fᴴ = (1 : Matrix Z Z ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) m := by
      dsimp only [F]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, hEE]
    rw [hmul]; ext ⟨z, p⟩
    have hslice : (((1 : Matrix Z Z ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) m) *ᵥ v) (z, p) =
        (symmetricProjectionMatrix (a := c × c) m *ᵥ fun w => v (z, w)) p := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z]
      · simp [Matrix.kronecker_apply]
      · intro y _ hy; simp [Matrix.kronecker_apply, Ne.symm hy]
      · intro hm; exact absurd (Finset.mem_univ z) hm
    rw [hslice, (mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self m _).1 (purif_mem_uva hR_inv z' z)]
  have hv' : F *ᵥ (Fᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hFF]
  have hquad : star (Fᴴ *ᵥ v) ⬝ᵥ ((Fᴴ * pairLift O * F) *ᵥ (Fᴴ *ᵥ v)) = star v ⬝ᵥ (pairLift O *ᵥ v) := by
    have hmov : ∀ u w, star u ⬝ᵥ (Fᴴ *ᵥ w) = star (F *ᵥ u) ⬝ᵥ w := fun u w => by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rw [show (Fᴴ * pairLift O * F) *ᵥ (Fᴴ *ᵥ v) = Fᴴ *ᵥ (pairLift O *ᵥ (F *ᵥ (Fᴴ *ᵥ v))) by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc],
      hv', hmov, hv']
  exact hquad.symm

theorem continuous_symExtVec {X Z c : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c] {m : ℕ}
    (ξ : X → Z × QIT.TensorPower c m → ℂ) (hξ : Continuous ξ) (z' : Z) :
    Continuous (fun x => symExtVec (ξ x) z') := by
  let A : X → Matrix (Z × QIT.TensorPower c m) (Z × QIT.TensorPower c m) ℂ :=
    fun x => permAvg_uva (Matrix.vecMulVec (ξ x) (star (ξ x)))
  have hA_cont : Continuous A := continuous_matrix fun p q => by
    simp only [A, permAvg_uva, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.submatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_finsetSum _ fun σ _ =>
      ((continuous_apply _).comp hξ).mul (continuous_star.comp ((continuous_apply _).comp hξ)))
  have hR_cont : Continuous (fun x => QIT.psdSqrt (A x)) :=
    continuous_psdSqrt_comp A hA_cont fun x =>
      permAvg_posSemidef_uva (Matrix.posSemidef_vecMulVec_self_star (ξ x))
  exact continuous_pi fun p => by
    simp only [symExtVec, purif_uva, Function.comp_apply, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun q _ => continuous_const.mul
      ((continuous_apply_apply _ _).comp hR_cont)

/-- Explicit, continuous two-factor symmetric-extension vector family (mirroring
`LAppSignedLA.exists_symExt2_vector`). -/
def symExt2Vec {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {k₁ k₂ : ℕ} (ξ : Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂ → ℂ)
    (a : (Z × QIT.TensorPower c k₂) × (Z × TensorPowerProfile (c × c) k₁)) :
    Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂ → ℂ :=
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  symExtVec (symExtVec (ξ ∘ e₁.symm) a.1 ∘ e₂.symm) a.2 ∘ e₃.symm

theorem symExt2Vec_quad {Z c : Type} [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c]
    {k₁ k₂ : ℕ} (ξ : Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂ → ℂ)
    (O : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ)
    (hO : DoublySitePermInvariant O) :
    star ξ ⬝ᵥ (O *ᵥ ξ) = ∑ a, star (symExt2Vec ξ a) ⬝ᵥ (symExtComp2 O *ᵥ symExt2Vec ξ a) := by
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  have hquad1 := symExtVec_quad (ξ ∘ e₁.symm) (O.reindex e₁ e₁) hO.1
  rw [show star ξ ⬝ᵥ (O *ᵥ ξ) =
      star (ξ ∘ e₁.symm) ⬝ᵥ ((O.reindex e₁ e₁) *ᵥ (ξ ∘ e₁.symm)) from
      (quad_submatrix_equiv_uva O e₁.symm ξ).symm, hquad1]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  have hquad2 := symExtVec_quad (symExtVec (ξ ∘ e₁.symm) a₁ ∘ e₂.symm)
    ((symExtComp (O.reindex e₁ e₁)).reindex e₂ e₂) hO.2
  rw [show star (symExtVec (ξ ∘ e₁.symm) a₁) ⬝ᵥ
        (symExtComp (O.reindex e₁ e₁) *ᵥ symExtVec (ξ ∘ e₁.symm) a₁) =
      star (symExtVec (ξ ∘ e₁.symm) a₁ ∘ e₂.symm) ⬝ᵥ
        (((symExtComp (O.reindex e₁ e₁)).reindex e₂ e₂) *ᵥ
          (symExtVec (ξ ∘ e₁.symm) a₁ ∘ e₂.symm)) from
      (quad_submatrix_equiv_uva _ e₂.symm _).symm, hquad2]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  exact (quad_submatrix_equiv_uva (symExtComp ((symExtComp (O.reindex e₁ e₁)).reindex e₂ e₂)) e₃.symm _).symm

theorem continuous_symExt2Vec {X Z c : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [Fintype Z] [DecidableEq Z] [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (ξ : X → Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂ → ℂ) (hξ : Continuous ξ)
    (a : (Z × QIT.TensorPower c k₂) × (Z × TensorPowerProfile (c × c) k₁)) :
    Continuous (fun x => symExt2Vec (ξ x) a) := by
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  have h1 : Continuous (fun x => ξ x ∘ e₁.symm) := continuous_pi fun p => (continuous_apply _).comp hξ
  have h2 : Continuous (fun x => symExtVec (ξ x ∘ e₁.symm) a.1 ∘ e₂.symm) :=
    continuous_pi fun p => (continuous_apply (e₂.symm p)).comp (continuous_symExtVec _ h1 a.1)
  exact continuous_pi fun p => (continuous_apply (e₃.symm p)).comp (continuous_symExtVec _ h2 a.2)

/-! ### Piece A: `signedLDirDevice` process on the `A`-supply run -/

theorem supA_norm_slot_eq_of_inv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m) (i : Fin P.L)
    {v : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hinv : ∀ ω, v ω ≠ 0 →
      (ω.2.1.2.1 : ℕ) ≤ countSideBefore P false i.1 ∧ ∀ j : Fin P.L, i.1 ≤ j.1 → ω.2.2 j = none) :
    ∑ ω, ‖(supA_slots P S p h₀ θ m i *ᵥ v) ω‖ ^ 2 = ∑ ω, ‖v ω‖ ^ 2 := by
  have hC : ((∑ ω, ‖(supA_slots P S p h₀ θ m i *ᵥ v) ω‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ω, ‖v ω‖ ^ 2 : ℝ) : ℂ) := by
    have hre_eq : ∀ u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ((∑ ω, ‖u ω‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hre_eq, hre_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    calc ∑ ω₁, star (v ω₁) * ∑ ω₂, ((supA_slots P S p h₀ θ m i)ᴴ * supA_slots P S p h₀ θ m i) ω₁ ω₂ * v ω₂
        = ∑ ω₁, ∑ ω₂, star (v ω₁) *
            (((supA_slots P S p h₀ θ m i)ᴴ * supA_slots P S p h₀ θ m i) ω₁ ω₂ * v ω₂) :=
          Finset.sum_congr rfl fun ω₁ _ => Finset.mul_sum _ _ _
      _ = ∑ ω₁, ∑ ω₂, star (v ω₁) * (if ω₁ = ω₂ then v ω₂ else 0) := by
          refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
          by_cases hv1 : v ω₁ = 0
          · simp [hv1]
          · by_cases hv2 : v ω₂ = 0
            · simp [hv2]
            · have h1 := hinv ω₁ hv1
              have h2 := hinv ω₂ hv2
              rw [supSlotMatrix_iso_of_lt P S hp false h₀ θ m i ω₁ ω₂
                (fun hpi => lt_of_le_of_lt h1.1 ((countSideBefore_lt_countSide P false i.2 hpi).trans_le hm))
                (fun hpi => lt_of_le_of_lt h2.1 ((countSideBefore_lt_countSide P false i.2 hpi).trans_le hm))]
              by_cases he : ω₁ = ω₂
              · subst he; simp [LC.blankProj, Matrix.diagonal_apply, h1.2 i le_rfl]
              · simp [LC.blankProj, Matrix.diagonal_apply, he]
      _ = ∑ ω₁, star (v ω₁) * v ω₁ := Finset.sum_congr rfl fun _ _ => by simp
  exact_mod_cast hC

theorem signedLDirKraus_survHit_adj_mul_uva {L : ℕ} (des : Design (TC.Dat k))
    (pat : Fin L → Bool) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin L → Bool)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) (s : Fin L) (r : Fin L → SignedLDirRec des) (b f : Fin 2) :
    let rs : SampleSeq L des := fun j => (r j).sample
    let Ku := signedLKrausU des pat a M s rs b
    let Fv := (2⁻¹ : ℂ) • Cv des pat a s rs
    let Pw := Matrix.vecMulVec w (star w)
    (signedLDirKraus des pat a M mask w s r (.survHit b f))ᴴ *
        signedLDirKraus des pat a M mask w s r (.survHit b f) =
      if mask s then
        ((2⁻¹ : ℝ) : ℂ) • (ordSignProj k (pat s) f *
          ordPairOp (pat s) ((Kuᴴ * Ku) ⊗ₖ (Fvᴴ * Pw * Fv)))
      else 0 := by
  intro rs Ku Fv Pw
  by_cases hm : mask s = true
  · rw [if_pos hm]
    have hPwH : Pwᴴ = Pw := (Matrix.posSemidef_vecMulVec_self_star w).isHermitian.eq
    have hPw2 : Pw * Pw = Pw := by
      dsimp only [Pw]; rw [Matrix.vecMulVec_mul_vecMulVec, hw, one_smul]
    have hK_eq : signedLDirKraus des pat a M mask w s r (.survHit b f) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (ordSignProj k (pat s) f * ordPairOp (pat s) (Ku ⊗ₖ (Pw * Fv))) := by
      change signedLDirStepKraus des pat w s (.survHit b f) *
          (signedLStepKraus des pat a M mask s rs (.survive b f) * regKraus des none) = _
      simp only [signedLDirStepKraus, signedLStepKraus, hm, if_true, Matrix.mul_assoc,
        ordPairOp_mul_regKraus_none, Matrix.mul_smul, liftList]
      rw [← Matrix.mul_assoc, (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).symm.eq,
        Matrix.mul_assoc, ← ordPairOp_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hsq2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hK_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
    congr 1
    rw [Matrix.conjTranspose_mul, (ordSignProj_isHermitian k (pat s) f).eq,
      ordPairOp_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.mul_assoc, ← Matrix.mul_assoc (ordSignProj k (pat s) f),
      ordSignProj_mul_ordSignProj, if_pos rfl,
      (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).eq,
      ← Matrix.mul_assoc (ordPairOp (pat s) _), ← ordPairOp_mul, ← Matrix.mul_kronecker_mul,
      (commute_ordSignProj_ordPairOp (pat s) (pat s) f _).symm.eq]
    congr 2; congr 1
    rw [Matrix.conjTranspose_mul, hPwH, Matrix.mul_assoc, ← Matrix.mul_assoc Pw, hPw2,
      ← Matrix.mul_assoc]
  · rw [if_neg hm]
    simp [signedLDirKraus, signedLKraus, signedLStepKraus, SignedLDirRec.toSignedL, hm]

/-- Record-projected history of `signedLDirDevice` running on `supA_slots`. -/
def supA_dir_recHist (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (rd : Fin P.L → SignedLDirRec des) (t : ℕ) :
    LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  LC.historyWith P (fun j =>
    envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j
      (signedLDirKraus des P.pattern a M mask w_dir j rd (rd j)) *
      supA_slots P S p h₀ θ m j) ψ t

theorem historyWith_congr_lt_uva {R : Type} [Fintype R] [DecidableEq R]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (F₁ F₂ : Fin P.L → CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
    (ψ : (Fin 2 × Fin D) × R → ℂ) :
    ∀ t : ℕ, (∀ j : Fin P.L, j.1 < t → F₁ j = F₂ j) →
      LC.historyWith P F₁ ψ t = LC.historyWith P F₂ ψ t := by
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    by_cases ht : t < P.L
    · rw [LC.historyWith_succ P F₁ ψ ht, LC.historyWith_succ P F₂ ψ ht,
        h ⟨t, ht⟩ (Nat.lt_succ_self t), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    · rw [LC.historyWith_succ_of_le P F₁ ψ (not_lt.mp ht),
        LC.historyWith_succ_of_le P F₂ ψ (not_lt.mp ht)]
      exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))

theorem supA_dir_recHist_congr (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    {r₁ r₂ : Fin P.L → SignedLDirRec des} :
    ∀ t : ℕ, (∀ j : Fin P.L, j.1 < t → r₁ j = r₂ j) →
      supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ r₁ t =
        supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ r₂ t := fun t h => by
  unfold supA_dir_recHist
  refine historyWith_congr_lt_uva P _ _ ψ t fun j hj => ?_
  have hrt : r₁ j = r₂ j := h j hj
  have hlt : ∀ q : Fin P.L, q < j → (r₁ q).sample = (r₂ q).sample :=
    fun q hq => congrArg SignedLDirRec.sample (h q (lt_trans hq hj))
  have hCu := Cu_dependsBefore des P.pattern a j (fun q => (r₁ q).sample) (fun q => (r₂ q).sample) hlt
  have hCv := Cv_dependsBefore des P.pattern a j (fun q => (r₁ q).sample) (fun q => (r₂ q).sample) hlt
  have hstep : signedLStepKraus des P.pattern a M mask j (fun q => (r₁ q).sample) (r₂ j).toSignedL =
      signedLStepKraus des P.pattern a M mask j (fun q => (r₂ q).sample) (r₂ j).toSignedL := by
    cases (r₂ j).toSignedL <;> simp [signedLStepKraus, signedLKrausU, signedAlpha, Ui, hCu, hCv]
  have hkr : signedLDirKraus des P.pattern a M mask w_dir j r₁ (r₁ j) =
      signedLDirKraus des P.pattern a M mask w_dir j r₂ (r₂ j) := by
    rw [hrt]; unfold signedLDirKraus signedLKraus
    exact congrArg (signedLDirStepKraus des P.pattern w_dir j (r₂ j) * ·)
      (congrArg (· * regKraus des (r₂ j).toSignedL.sample) hstep)
  exact congrArg (fun X => envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j X *
    supA_slots P S p h₀ θ m j) hkr

theorem supA_dir_recHist_inv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (rd : Fin P.L → SignedLDirRec des) (t : ℕ)
    (ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (hne : supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd t ω ≠ 0) :
    (ω.2.1.2.1 : ℕ) ≤ countSideBefore P false t ∧
      ∀ j : Fin P.L, t ≤ j.1 → ω.2.2 j = none := by
  induction t generalizing ω with
  | zero =>
    rw [supA_dir_recHist, LC.historyWith_zero, LC.initVec] at hne
    split_ifs at hne with hκ
    · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rcases hψ_sup (i, ω.2.1) with h0 | h0
      · exact ⟨by rw [h0]; simp [countSideBefore], fun j _ => by rw [hκ]; rfl⟩
      · exact absurd h0 (right_ne_zero_of_mul hi)
    · exact absurd rfl hne
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [supA_dir_recHist, LC.historyWith_succ P _ _ ht] at hne
      obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using hne)
      have hmid_eq : ω.2 = ω₁.2 := by
        have hm := left_ne_zero_of_mul h1
        simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm
        by_contra h; rw [if_neg h, mul_zero] at hm; exact hm rfl
      obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
      obtain ⟨ω₃, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        have := left_ne_zero_of_mul h2; simpa [Matrix.mul_apply] using this)
      obtain ⟨hcnt3, hblk3⟩ := ih ω₂ (right_ne_zero_of_mul h2)
      obtain ⟨hcnt_e, _, _, hupd_e⟩ := supA_envRegOp_counter P m ⟨t, ht⟩ _ ω₁ ω₃ (left_ne_zero_of_mul h3)
      have hslot := right_ne_zero_of_mul h3
      have hstep : (ω₃.2.1.2.1 : ℕ) ≤ (ω₂.2.1.2.1 : ℕ) + if P.pattern ⟨t, ht⟩ = false then 1 else 0 := by
        simp only [supA_slots, supSlotMatrix, Matrix.of_apply] at hslot
        by_cases hbase : ω₃.1.2 = ω₂.1.2 ∧ ω₃.2.1.1 = ω₂.2.1.1 ∧ ω₂.2.2 ⟨t, ht⟩ = none ∧
            Function.update ω₃.2.2 ⟨t, ht⟩ none = Function.update ω₂.2.2 ⟨t, ht⟩ none
        · rw [if_pos hbase] at hslot
          by_cases hpf : P.pattern ⟨t, ht⟩ = false
          · rw [if_pos hpf]; simp only [hpf, ne_eq, not_true_eq_false, if_false] at hslot
            by_cases hm : (ω₂.2.1.2.1 : ℕ) < m
            · rw [dif_pos hm] at hslot
              by_cases hs : ω₃.2.1.2 = ω₂.2.1.2
              · rw [hs]; omega
              · rw [if_neg hs] at hslot
                by_cases hsc : ω₃.2.1.2 =
                    ⟨⟨ω₂.2.1.2.1.1 + 1, by omega⟩,
                      (by omega : 2 * m - (ω₂.2.1.2.1 : ℕ) - 1 = 2 * m - (ω₂.2.1.2.1.1 + 1)) ▸
                        (splitFirstEquiv k (2 * m - ω₂.2.1.2.1) (by omega) ω₂.2.1.2.2).2⟩
                · rw [hsc]
                · rw [if_neg hsc] at hslot; exact absurd rfl hslot
            · rw [dif_neg hm] at hslot
              by_cases hs : ω₃.2.1.2 = ω₂.2.1.2
              · rw [hs]; omega
              · rw [if_neg hs] at hslot; exact absurd rfl hslot
          · rw [if_neg hpf]; simp only [ne_eq, hpf, not_false_eq_true, if_true] at hslot
            by_cases hs : ω₃.2.1.2 = ω₂.2.1.2
            · rw [hs]; omega
            · rw [if_neg hs] at hslot; exact absurd rfl hslot
        · rw [if_neg hbase] at hslot; exact absurd rfl hslot
      have hupd_s : Function.update ω₃.2.2 ⟨t, ht⟩ none = Function.update ω₂.2.2 ⟨t, ht⟩ none := by
        by_contra h; simp [supA_slots, supSlotMatrix, h] at hslot
      have hcnt_eq : countSideBefore P false (t + 1) =
          countSideBefore P false t + if P.pattern ⟨t, ht⟩ = false then 1 else 0 := by
        unfold countSideBefore
        have hfilt : Finset.univ.filter (fun j : Fin P.L => P.pattern j = false ∧ j.1 < t + 1) =
            (Finset.univ.filter fun j : Fin P.L => P.pattern j = false ∧ j.1 < t) ∪
            (if P.pattern ⟨t, ht⟩ = false then {⟨t, ht⟩} else ∅) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs with hpf
          · simp only [Finset.mem_singleton]; constructor
            · rintro ⟨hp', hj⟩; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
              · exact Or.inl ⟨hp', h⟩
              · exact Or.inr (Fin.ext h)
            · rintro (⟨hp', hj⟩ | rfl)
              · exact ⟨hp', Nat.lt_succ_of_lt hj⟩
              · exact ⟨hpf, Nat.lt_succ_self t⟩
          · simp only [Finset.notMem_empty, or_false]; constructor
            · rintro ⟨hp', hj⟩; refine ⟨hp', ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
              · exact h
              · exact absurd ((Fin.ext h : j = ⟨t, ht⟩) ▸ hp') hpf
            · rintro ⟨hp', hj⟩; exact ⟨hp', Nat.lt_succ_of_lt hj⟩
        rw [hfilt, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · split_ifs
          · simp [Finset.disjoint_singleton_right]
          · exact Finset.disjoint_empty_right _
      refine ⟨by rw [show ω.2.1.2.1 = ω₁.2.1.2.1 from congrArg (fun q => q.1.2.1) hmid_eq,
        show ω₁.2.1.2.1 = ω₃.2.1.2.1 from congrArg Sigma.fst hcnt_e, hcnt_eq]; omega, fun j hj => ?_⟩
      have hne_j : j ≠ ⟨t, ht⟩ := fun h => by have : j.1 = t := congrArg Fin.val h; omega
      have he1 : ω.2.2 j = ω₁.2.2 j := congrFun (congrArg Prod.snd hmid_eq) j
      have he2 : ω₁.2.2 j = ω₃.2.2 j := by simpa [hne_j] using congrFun hupd_e j
      have he3 : ω₃.2.2 j = ω₂.2.2 j := by simpa [hne_j] using congrFun hupd_s j
      rw [he1, he2, he3]; exact hblk3 j (by have : j.1 ≠ t := fun h => hne_j (Fin.ext h); omega)
    · rw [supA_dir_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)] at hne
      obtain ⟨hc', hb'⟩ := ih ω hne
      have hcnt_eq : countSideBefore P false (t + 1) = countSideBefore P false t := by
        unfold countSideBefore; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun _ => by have := j.2; omega
      exact ⟨hcnt_eq ▸ hc', fun j hj => hb' j (by omega)⟩

set_option maxHeartbeats 2400000 in
theorem supA_dir_sum_norm_succ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) {w_dir : TC.Dat k → ℂ} (hw_dir : star w_dir ⬝ᵥ w_dir = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (i : Fin P.L) (rd : Fin P.L → SignedLDirRec des) :
    ∑ x : SignedLDirRec des, ∑ ω,
        ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ (Function.update rd i x) (i.1 + 1) ω‖ ^ 2 =
      ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1 ω‖ ^ 2 := by
  let dev := signedLDirDevice des P.pattern a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir
  have hmid : ∀ u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω‖ ^ 2 =
        ∑ ω, ‖u ω‖ ^ 2 := fun u => by
    rw [← re_star_dot_self_supA, ← re_star_dot_self_supA]
    exact congrArg Complex.re (by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        supA_midOp_isometry' P m i, Matrix.one_mulVec])
  have hterm : ∀ x : SignedLDirRec des,
      ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ (Function.update rd i x) (i.1 + 1) ω‖ ^ 2 =
        ∑ ω, ‖(envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
            (dev.kraus i rd x) *ᵥ
          (supA_slots P S p h₀ θ m i *ᵥ
            supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1)) ω‖ ^ 2 := fun x => by
    rw [supA_dir_recHist, LC.historyWith_succ P _ _ i.2, hmid, Function.update_self,
      show LC.historyWith P _ ψ i.1 =
        supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ (Function.update rd i x) i.1 from rfl,
      supA_dir_recHist_congr P S des p h₀ θ m a M mask w_dir ψ i.1
        (r₁ := Function.update rd i x) (r₂ := rd)
        (fun j hj => by rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]),
      Matrix.mulVec_mulVec]
    have hlt : ∀ j : Fin P.L, j < i → (Function.update rd i x j).sample = (rd j).sample :=
      fun j hj => congrArg SignedLDirRec.sample (Function.update_of_ne (ne_of_lt hj) x rd)
    have hCu := Cu_dependsBefore des P.pattern a i _ _ hlt
    have hCv := Cv_dependsBefore des P.pattern a i _ _ hlt
    have hstep : signedLStepKraus des P.pattern a M mask i (fun q => (Function.update rd i x q).toSignedL.sample) x.toSignedL =
        signedLStepKraus des P.pattern a M mask i (fun q => (rd q).toSignedL.sample) x.toSignedL := by
      have hlt' : ∀ j : Fin P.L, j < i → (Function.update rd i x j).toSignedL.sample = (rd j).toSignedL.sample :=
        fun j hj => by simpa [SignedLDirRec.toSignedL, SignedLDirRec.sample] using hlt j hj
      have hCu' := Cu_dependsBefore des P.pattern a i _ _ hlt'
      have hCv' := Cv_dependsBefore des P.pattern a i _ _ hlt'
      cases x.toSignedL <;> simp [signedLStepKraus, signedLKrausU, signedAlpha, Ui, hCu', hCv']
    rw [show signedLDirKraus des P.pattern a M mask w_dir i (Function.update rd i x) x = dev.kraus i rd x by
      simp only [dev, signedLDirDevice, signedLDirKraus, signedLKraus]
      rw [hstep]]
  simp_rw [hterm]
  have hcomp_env : ∑ x : SignedLDirRec des,
      (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
        (dev.kraus i rd x))ᴴ *
      envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
        (dev.kraus i rd x) = 1 := by
    have h1 : ∀ x, (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
        (dev.kraus i rd x))ᴴ *
      envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
        (dev.kraus i rd x) =
      envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
        ((dev.kraus i rd x)ᴴ *
          dev.kraus i rd x) := fun x => by
      rw [envRegOp_conjTranspose, envRegOp_mul]
    simp_rw [h1]
    have hsum : ∑ x, envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
        ((dev.kraus i rd x)ᴴ *
          dev.kraus i rd x) =
        envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
          (∑ x, (dev.kraus i rd x)ᴴ *
            dev.kraus i rd x) := by
      ext a b; simp [envRegOp_apply, Matrix.sum_apply]
    rw [hsum, dev.complete, envRegOp_one]
  set v := supA_slots P S p h₀ θ m i *ᵥ supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1
  calc ∑ x, ∑ ω, ‖(envRegOp i (dev.kraus i _ x) *ᵥ v) ω‖ ^ 2
      = (star v ⬝ᵥ ((∑ x, (envRegOp i (dev.kraus i _ x))ᴴ * envRegOp i (dev.kraus i _ x)) *ᵥ v)).re := by
        simp_rw [← re_star_dot_self_supA]
        rw [← Complex.re_sum, Matrix.sum_mulVec, dotProduct_sum]
        refine congrArg Complex.re (Finset.sum_congr rfl fun x _ => ?_)
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = ∑ ω, ‖v ω‖ ^ 2 := by rw [hcomp_env, Matrix.one_mulVec, re_star_dot_self_supA]
    _ = ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1 ω‖ ^ 2 :=
        supA_norm_slot_eq_of_inv P S p h₀ θ m hp hm i fun ω hω =>
          supA_dir_recHist_inv P S des p h₀ θ m a M mask w_dir ψ hψ_sup rd i.1 ω hω

theorem supA_dir_mass_sum (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) {w_dir : TC.Dat k → ℂ} (hw_dir : star w_dir ⬝ᵥ w_dir = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∑ rd : Fin P.L → SignedLDirRec des,
      ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd P.L ω‖ ^ 2 = 1 := by
  have hprefix : ∀ t : ℕ, t ≤ P.L →
      ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, t ≤ j.1 → rd j = .discard),
        ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd t ω‖ ^ 2 = 1 := by
    intro t; induction t with
    | zero =>
      intro _
      let r0 : Fin P.L → SignedLDirRec des := fun _ => .discard
      rw [Finset.sum_eq_single r0]
      · simp only [supA_dir_recHist, LC.historyWith_zero]
        have hnorm0 : ∑ ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
            ‖LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
          have hC : ((∑ ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
                ‖LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω‖ ^ 2 : ℝ) : ℂ) =
              ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
            simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul']
            simp only [LC.initVec]
            rw [Fintype.sum_prod_type]
            have h1 : ∀ (x : Fin D × P.Mem) (r : LC.Ref k × SupRem k m),
                ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                  (starRingEnd ℂ) (if κ = TC.Env.blank then ∑ i, P.pre x i * ψ (i, r) else 0) *
                    (if κ = TC.Env.blank then ∑ i, P.pre x i * ψ (i, r) else 0) =
                  (starRingEnd ℂ) (∑ i, P.pre x i * ψ (i, r)) * (∑ i, P.pre x i * ψ (i, r)) := fun x r => by
              rw [Finset.sum_eq_single TC.Env.blank]
              · simp
              · intro κ _ hκ; simp [hκ]
              · intro hm'; exact absurd (Finset.mem_univ _) hm'
            trans ∑ x : Fin D × P.Mem, ∑ r : LC.Ref k × SupRem k m,
                (starRingEnd ℂ) (∑ i, P.pre x i * ψ (i, r)) * (∑ i, P.pre x i * ψ (i, r))
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun r _ => h1 x r
            rw [Finset.sum_comm]
            rw [Fintype.sum_prod_type_right (f := fun a : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) =>
              (starRingEnd ℂ) (ψ a) * ψ a)]
            refine Finset.sum_congr rfl fun r _ => ?_
            let vr : Fin 2 × Fin D → ℂ := fun i => ψ (i, r)
            have hdot := congrArg (fun M : Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ => star vr ⬝ᵥ (M *ᵥ vr)) P.pre_iso
            dsimp only at hdot
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.one_mulVec] at hdot
            exact hdot
          exact_mod_cast hC
        exact hnorm0.trans hψ
      · intro rd hrd hne; exfalso; apply hne; funext j
        exact (Finset.mem_filter.mp hrd).2 j (Nat.zero_le _)
      · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
    | succ t ih =>
      intro ht; have htl : t < P.L := ht; let i : Fin P.L := ⟨t, htl⟩
      let S_prev := Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, t ≤ j.1 → rd j = .discard)
      let S_curr := Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, t + 1 ≤ j.1 → rd j = .discard)
      have hbij : ∑ rd ∈ S_curr, ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd (t + 1) ω‖ ^ 2 =
          ∑ rd ∈ S_prev, ∑ x : SignedLDirRec des,
            ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ (Function.update rd i x) (t + 1) ω‖ ^ 2 := by
        rw [← Finset.sum_product' (s := S_prev) (t := Finset.univ)
          (f := fun rd x => ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ (Function.update rd i x) (t + 1) ω‖ ^ 2)]
        refine (Finset.sum_bij (fun (p : (Fin P.L → SignedLDirRec des) × SignedLDirRec des) _ =>
          Function.update p.1 i p.2) ?_ ?_ ?_ ?_).symm
        · intro ⟨rd, x⟩ h; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
            have hne : j ≠ i := fun he => by have : j.1 = t := congrArg Fin.val he; omega
            dsimp only; rw [Function.update_of_ne hne]; exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2 j (by omega)⟩
        · intro ⟨rd₁, x₁⟩ h₁ ⟨rd₂, x₂⟩ h₂ he
          refine Prod.ext (funext fun j => ?_) (by simpa using congrFun he i)
          by_cases hj : j = i
          · subst hj
            rw [(Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2 i le_rfl,
              (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2 i le_rfl]
          · simpa [hj] using congrFun he j
        · intro rd hrd; refine ⟨(Function.update rd i .discard, rd i),
            Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
              by_cases hji : j = i; · subst hji; simp
              · dsimp only; rw [Function.update_of_ne hji]; exact (Finset.mem_filter.mp hrd).2 j (by have : j.1 ≠ t := fun h => hji (Fin.ext h); omega)⟩,
              Finset.mem_univ _⟩, by funext j; by_cases hj : j = i <;> simp [hj]⟩
        · intro ⟨_, _⟩ _; rfl
      rw [hbij]
      trans ∑ rd ∈ S_prev, ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd t ω‖ ^ 2
      · exact Finset.sum_congr rfl fun rd _ =>
          supA_dir_sum_norm_succ P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup i rd
      · exact ih htl.le
  have hfilt : Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, P.L ≤ j.1 → rd j = .discard) = Finset.univ := by
    ext rd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; intro j hj; omega
  rw [← hfilt]; exact hprefix P.L le_rfl

def supA_dir_law (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) {w_dir : TC.Dat k → ℂ} (hw_dir : star w_dir ⬝ᵥ w_dir = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : Records P.L (fun _ => SignedLDirRec des) :=
  Records.ofMass
    (fun rd => ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd P.L ω‖ ^ 2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (supA_dir_mass_sum P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ)

theorem supA_dir_law_prefixMass (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) {w_dir : TC.Dat k → ℂ} (hw_dir : star w_dir ⬝ᵥ w_dir = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℕ) (rd : Fin P.L → SignedLDirRec des) :
    (supA_dir_law P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ).prefixMass t rd =
      ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd t ω‖ ^ 2 := by
  have hL : ∀ r', ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ r' P.L ω‖ ^ 2 =
      (supA_dir_law P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ).mass r' :=
    fun r' => by simp [supA_dir_law, Records.ofMass, Records.mass, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  by_cases ht : t ≤ P.L
  · exact (supA_dir_law P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ).prefixMass_eq_of_marginal
      (fun s r' => ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ r' s ω‖ ^ 2)
      hL (fun i r' => supA_dir_sum_norm_succ P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup i r') ht rd
  · have hge : P.L ≤ t := le_of_not_ge ht
    have hhist : supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd t =
        supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd P.L := by
      have : ∀ d : ℕ, supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd (P.L + d) =
          supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd P.L := fun d => by
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [show P.L + (d + 1) = (P.L + d) + 1 by omega, supA_dir_recHist,
            LC.historyWith_succ_of_le P _ _ (by omega)]; exact ih
      rw [show t = P.L + (t - P.L) by omega]; exact this (t - P.L)
    rw [hhist, Records.prefixMass_of_le _ hge, hL]

theorem supA_dir_prefixMass_succ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) {w_dir : TC.Dat k → ℂ} (hw_dir : star w_dir ⬝ᵥ w_dir = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (rd : Fin P.L → SignedLDirRec des)
    (x : SignedLDirRec des) :
    let Q := supA_dir_law P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ
    let K := signedLDirKraus des P.pattern a M mask w_dir i rd x
    let v := supA_slots P S p h₀ θ m i *ᵥ supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1
    Q.prefixMass (i.1 + 1) (Function.update rd i x) =
      (Kᴴ * K * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v).trace.re := by
  intro Q K v
  have hmid : ∀ u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) ω‖ ^ 2 =
        ∑ ω, ‖u ω‖ ^ 2 := fun u => by
    rw [← re_star_dot_self_supA, ← re_star_dot_self_supA]
    exact congrArg Complex.re (by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        supA_midOp_isometry' P m i, Matrix.one_mulVec])
  have hlt : ∀ j : Fin P.L, j < i → (Function.update rd i x j).sample = (rd j).sample :=
    fun j hj => congrArg SignedLDirRec.sample (Function.update_of_ne (ne_of_lt hj) x rd)
  have hCu := Cu_dependsBefore des P.pattern a i _ _ hlt
  have hCv := Cv_dependsBefore des P.pattern a i _ _ hlt
  have hstep : signedLStepKraus des P.pattern a M mask i (fun q => (Function.update rd i x q).sample) x.toSignedL =
      signedLStepKraus des P.pattern a M mask i (fun q => (rd q).sample) x.toSignedL := by
    cases x.toSignedL <;> simp [signedLStepKraus, signedLKrausU, signedAlpha, Ui, hCu, hCv]
  rw [supA_dir_law_prefixMass, supA_dir_recHist, LC.historyWith_succ P _ _ i.2, hmid, Function.update_self,
    show LC.historyWith P _ ψ i.1 =
      supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ (Function.update rd i x) i.1 from rfl,
    supA_dir_recHist_congr P S des p h₀ θ m a M mask w_dir ψ i.1
      (r₁ := Function.update rd i x) (r₂ := rd)
      (fun j hj => by rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]),
    ← Matrix.mulVec_mulVec,
    show signedLDirKraus des P.pattern a M mask w_dir i (Function.update rd i x) x = K by
      simp only [K, signedLDirKraus, signedLKraus]
      exact congrArg (signedLDirStepKraus des P.pattern w_dir i x * ·)
        (congrArg (· * regKraus des x.toSignedL.sample) hstep),
    norm_envRegOp_mulVec]

theorem supA_dir_hasDesignMarginal_v (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) {w_dir : TC.Dat k → ℂ} (hw_dir : star w_dir ⬝ᵥ w_dir = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    HasDesignMarginal des
      (supA_dir_law P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ)
      (fun _ x => x.sample) P.pattern .v := by
  classical
  let Q := supA_dir_law P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ
  intro i rd hin
  let v := supA_slots P S p h₀ θ m i *ᵥ supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1
  let Z := Q.prefixMass i.1 rd
  let ρ : CMatrix (TC.Dat k) := ((Z⁻¹ : ℝ) : ℂ) • QIT.partialTraceA (envPairState P i v)
  have hv_blk : ∀ ω, ω.2.2 i ≠ none → supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1 ω = 0 :=
    fun ω hω => by
      by_contra hne
      exact hω ((supA_dir_recHist_inv P S des p h₀ θ m a M mask w_dir ψ hψ_sup rd i.1 ω hne).2 i le_rfl)
  have hv_norm : ∑ ω, ‖v ω‖ ^ 2 = Z := by
    rw [show Z = ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1 ω‖ ^ 2 from
      supA_dir_law_prefixMass P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ i.1 rd]
    exact supA_norm_slot_eq_of_inv P S p h₀ θ m hp hm i fun ω hω =>
      supA_dir_recHist_inv P S des p h₀ θ m a M mask w_dir ψ hψ_sup rd i.1 ω hω
  have hpair_psd : (envPairState P i v).PosSemidef :=
    Matrix.posSemidef_sum _ fun f _ => pairState_posSemidef P i f v
  have hρ_psd : ρ.PosSemidef :=
    (QIT.partialTraceA_posSemidef hpair_psd).smul (Complex.zero_le_real.2 (inv_nonneg.2 (Q.prefixMass_nonneg i.1 rd)))
  have hρ_tr : ρ.trace.re ≤ 1 := by
    rw [show ρ.trace = ((Z⁻¹ : ℝ) : ℂ) * (envPairState P i v).trace by
      simp only [ρ, Matrix.trace_smul, smul_eq_mul, QIT.partialTraceA, Matrix.trace, Matrix.diag_apply,
        Matrix.smul_apply, Fintype.sum_prod_type]
      rw [← Finset.mul_sum]; exact congrArg (((Z⁻¹ : ℝ) : ℂ) * ·) Finset.sum_comm]
    rw [Complex.re_ofReal_mul]
    have htr_le : (envPairState P i v).trace.re ≤ Z := by
      have h1 : (envPairState P i v).trace.re ≤ ∑ ω, ‖v ω‖ ^ 2 := by
        rw [envPairState, Matrix.trace_sum, Complex.re_sum]
        have hsum_ord : ∑ f : Fin 2, (pairState P i f v).trace.re ≤
            (regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v).trace.re := by
          rw [← Complex.re_sum]
          change (∑ f : Fin 2, (pairState P i f v).trace).re ≤
            (∑ q : Option (LC.Lab2 k ⊕ LC.Lab2 k), regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v q q).re
          have hpos : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
              0 ≤ (regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v c c).re := fun c => by
            exact (RCLike.nonneg_iff.mp ((regState_posSemidef i v).dotProduct_mulVec_nonneg (Pi.single c 1))).1 |> fun h => by
              simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
          let emb : Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
            fun q => some (sideLab (P.pattern i) (.ord q.1 q.2.1 q.2.2))
          have hinj : Function.Injective emb := by
            rintro ⟨f₁, u₁, v₁⟩ ⟨f₂, u₂, v₂⟩ h
            cases hp' : P.pattern i <;> simp [emb, sideLab, hp'] at h
            all_goals exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
          rw [show ∑ f : Fin 2, (pairState P i f v).trace =
              ∑ q ∈ Finset.univ.image emb, regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v q q by
            rw [Finset.sum_image fun _ _ _ _ h => hinj h]
            simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, pairState, Matrix.of_apply, emb]]
          rw [Complex.re_sum, Complex.re_sum]
          exact Finset.sum_le_univ_sum_of_nonneg hpos
        exact hsum_ord.trans_eq (by
          rw [trace_regState, Complex.ofReal_re])
      linarith
    rcases (Q.prefixMass_nonneg i.1 rd).eq_or_lt with h0 | hpos
    · have : Z = 0 := h0.symm; simp [this]
    · rw [inv_mul_le_iff₀ hpos, mul_one]; exact htr_le
  refine ⟨ρ, hρ_psd, hρ_tr, fun kv => ?_⟩
  have hprob : Q.condProb i {r' | match SampleList.v, (r' i).sample with
        | .uA, some (ku, _) => ku = kv | .uB, some (ku, _) => ku = kv | .v, some (_, kv') => kv' = kv | _, none => False} rd =
      (∑ ku : Fin des.K, Q.prefixMass (i.1 + 1) (Function.update rd i (.sampled ku kv))) / Z := by
    have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
        (({r' : Fin P.L → SignedLDirRec des | match SampleList.v, (r' i).sample with
          | .uA, some (ku, _) => ku = kv | .uB, some (ku, _) => ku = kv
          | .v, some (_, kv') => kv' = kv | _, none => False}).indicator (fun _ => (1 : ℝ))) :=
      fun r₁ r₂ h => by simp only [Set.indicator, Set.mem_setOf_eq, h i le_rfl]
    unfold Records.condProb; rw [Q.condExp_eq_sum_update had rd]; congr 1; symm
    rw [← Finset.sum_image (f := fun x => Q.prefixMass (i.1 + 1) (Function.update rd i x))
      (g := fun ku : Fin des.K => SignedLDirRec.sampled ku kv) (fun _ _ _ _ h => by cases h; rfl)]
    calc ∑ x ∈ Finset.univ.image (fun ku => SignedLDirRec.sampled ku kv), Q.prefixMass (i.1 + 1) (Function.update rd i x)
        = ∑ x ∈ Finset.univ.image (fun ku => SignedLDirRec.sampled ku kv), Q.prefixMass (i.1 + 1) (Function.update rd i x) *
            ({r' | match SampleList.v, (r' i).sample with
              | .uA, some (ku, _) => ku = kv | .uB, some (ku, _) => ku = kv
              | .v, some (_, kv') => kv' = kv | _, none => False}).indicator (fun _ => (1 : ℝ))
              (Function.update rd i x) :=
          Finset.sum_congr rfl fun x hx => by
            obtain ⟨ku, _, rfl⟩ := Finset.mem_image.mp hx
            simp [Set.indicator, SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
      _ = ∑ x : SignedLDirRec des, Q.prefixMass (i.1 + 1) (Function.update rd i x) *
            ({r' | match SampleList.v, (r' i).sample with
              | .uA, some (ku, _) => ku = kv | .uB, some (ku, _) => ku = kv
              | .v, some (_, kv') => kv' = kv | _, none => False}).indicator (fun _ => (1 : ℝ))
              (Function.update rd i x) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          cases x with
          | sampled ku kv' =>
            by_cases he : kv' = kv
            · subst he; exact absurd (Finset.mem_image.2 ⟨ku, Finset.mem_univ _, rfl⟩) hx
            · simp [Set.indicator, SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample, he]
          | discard => simp [Set.indicator, SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
          | survMiss _ _ => simp [Set.indicator, SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
          | survHit _ _ => simp [Set.indicator, SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
  dsimp only [Q] at hprob ⊢
  trans (∑ ku : Fin des.K, Q.prefixMass (i.1 + 1) (Function.update rd i (.sampled ku kv))) / Q.prefixMass i.1 rd
  · exact hprob
  have hsome : ∀ ku : Fin des.K, Q.prefixMass (i.1 + 1) (Function.update rd i (.sampled ku kv)) =
      2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace.re := fun ku => by
    rw [supA_dir_prefixMass_succ]
    simp only [signedLDirKraus, signedLDirStepKraus, signedLKraus, signedLStepKraus,
      SignedLDirRec.toSignedL, Matrix.one_mul]
    haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
    have hreg_of_ord : ∀ c₁ c₂ (s : Bool) (f : Fin 2) (u₁ v₁ : TC.Dat k),
        ordPart c₁ = some (s, f, u₁, v₁) → s ≠ P.pattern i →
        regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v c₁ c₂ = 0 := by
      intro c₁ c₂ s f u₁ v₁ hc1 hs
      simp only [regState, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hκ
      · have hv0 : v (x.1, x.2.1, Function.update x.2.2 i c₁) = 0 := by
          have hc1' : c₁ = some (sideLab s (.ord f u₁ v₁)) := by
            cases c₁ with
            | none => simp [ordPart] at hc1
            | some l => cases l with
              | inl a => cases a <;> simp [ordPart] at hc1; rcases hc1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
              | inr b => cases b <;> simp [ordPart] at hc1; rcases hc1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
          rw [hc1']
          exact supA_slot_side P S p h₀ θ m i _ _ (fun l => by
            intro heq; cases hpi : P.pattern i <;> cases s <;> simp [sideLab, hpi] at hs heq)
        rw [hv0, zero_mul]
      · rfl
    let emb : Bool × Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
      fun q => some (sideLab q.1 (.ord q.2.1 q.2.2.1 q.2.2.2))
    have hinj : Function.Injective emb := by
      rintro ⟨s₁, f₁, u₁, v₁⟩ ⟨s₂, f₂, u₂, v₂⟩ h
      cases s₁ <;> cases s₂ <;> simp [emb, sideLab] at h
      · exact Prod.ext rfl (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
      · exact Prod.ext rfl (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    have hsum_emb : ∀ (g : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
        (∀ c, ordPart c = none → g c = 0) →
        ∑ c, g c = ∑ s : Bool, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k, g (emb (s, f, u, v')) := by
      intro g hg; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image fun _ _ _ _ h => hinj h]; simp only [Fintype.sum_prod_type]
      · intro c _ hnot; apply hg; cases hc : ordPart c with
        | none => rfl
        | some q => exfalso; apply hnot; rcases q with ⟨s, f, u, v'⟩
                    have hcq : c = emb (s, f, u, v') := by
                      cases c with
                      | none => simp [ordPart] at hc
                      | some l => cases l with
                        | inl a => cases a <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
                        | inr b => cases b <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
                    exact Finset.mem_image.2 ⟨(s, f, u, v'), Finset.mem_univ _, hcq.symm⟩
    have hC : ((regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) *
          regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v).trace =
        (2 : ℂ)⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace := by
      rw [Matrix.trace]; simp_rw [Matrix.diag_apply,
        Matrix.mul_apply (M := (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))),
        regKraus_some_conjTranspose_mul]
      rw [hsum_emb _ (fun c₁ hc₁ => Finset.sum_eq_zero fun c₂ _ => by simp [hc₁])]
      have hinner : ∀ (s : Bool) (f : Fin 2) (u₁ v₁ : TC.Dat k),
          ∑ c₂, (match ordPart (emb (s, f, u₁, v₁)), ordPart c₂ with
            | some (s₁, f₁, u₁', v₁'), some (s₂, f₂, u₂, v₂) =>
                if s₁ = s₂ ∧ f₁ = f₂ then (2 : ℂ)⁻¹ * des.povm ku u₁' u₂ * des.povm kv v₁' v₂ else 0
            | _, _ => 0) * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v c₂ (emb (s, f, u₁, v₁)) =
          ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
            ((2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂) *
              regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v (emb (s, f, u₂, v₂)) (emb (s, f, u₁, v₁)) := by
        intro s f u₁ v₁; rw [hsum_emb _ (fun c₂ hc₂ => by simp [emb, ordPart_sideLab, hc₂])]
        simp only [emb, ordPart_sideLab]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single f]; · simp
          · intro f₂ _ hf₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf₂]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · intro s₂ _ hs₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hs₂]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      trans (∑ s : Bool, ∑ f : Fin 2, ∑ u₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
            ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
              ((2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂) *
                regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v (emb (s, f, u₂, v₂)) (emb (s, f, u₁, v₁)))
      · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun f _ =>
          Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => hinner s f u₁ v₁
      rw [Finset.sum_eq_single (P.pattern i)]
      · rw [envPairState, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
          Fintype.sum_prod_type, pairState, Matrix.of_apply, emb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ =>
          Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => by ring
      · intro s _ hs; exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u₁ _ =>
          Finset.sum_eq_zero fun v₁ _ => Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => by
            rw [hreg_of_ord _ _ s f u₂ v₂ (ordPart_sideLab s f u₂ v₂) hs, mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hC' : ((regKraus des (SignedLRec.sampled ku kv).sample)ᴴ * regKraus des (SignedLRec.sampled ku kv).sample *
          regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
            (supA_slots P S p h₀ θ m i *ᵥ supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1)).trace =
        (2 : ℂ)⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace := hC
    rw [hC', show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp_rw [hsome, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
  rw [show ∑ ku : Fin des.K, (des.povm ku ⊗ₖ des.povm kv) * envPairState P i v =
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ des.povm kv) * envPairState P i v by
    rw [← Finset.sum_mul]; congr 1; ext ⟨u, v'⟩ ⟨u', v''⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.sum_mul]
    have h := congrFun (congrFun des.povm_sum u) u'; rw [Matrix.sum_apply] at h; rw [h]]
  rw [supA_trace_kron_one_left]
  simp only [ρ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

theorem supA_dir_hit_prob_eq_quarter_condExp (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (i : Fin P.L) (rd : Fin P.L → SignedLDirRec des) :
    let w_dir : TC.Dat k → ℂ := star (WithLp.ofLp z)
    let hw_dir : star w_dir ⬝ᵥ w_dir = 1 := by
      simp only [w_dir, dotProduct, Pi.star_apply, star_star]
      have h1 : (∑ x, (WithLp.ofLp z x) * star (WithLp.ofLp z x)) = ((∑ x, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, ← EuclideanSpace.norm_sq_eq, hz]; norm_num
    let z_bar : EuclideanSpace ℂ (TC.Dat k) := WithLp.toLp 2 (star (WithLp.ofLp z))
    let Q := supA_dir_law P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ
    Q.condExp i (fun r' => (if ∃ b f : Fin 2, r' i = .survHit b f then (1 : ℝ) else 0)) rd ≤
      4⁻¹ * Q.condExp i (fun r' => weightedEstQuad des P.pattern a .v z_bar i (fun j => (r' j).sample)) rd := by
  intro w_dir hw_dir z_bar Q
  classical
  have hprob_eq : Q.condExp i (fun r' => if ∃ b f : Fin 2, r' i = .survHit b f then (1 : ℝ) else 0) rd =
      (∑ bf : Fin 2 × Fin 2, Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit bf.1 bf.2))) /
        Q.prefixMass i.1 rd := by
    have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
        (fun r' => if ∃ b f : Fin 2, r' i = .survHit b f then (1 : ℝ) else 0) :=
      fun r₁ r₂ h => by simp [h i le_rfl]
    rw [Q.condExp_eq_sum_update had rd]; congr 1; symm
    rw [← Finset.sum_image (f := fun x => Q.prefixMass (i.1 + 1) (Function.update rd i x))
      (g := fun bf : Fin 2 × Fin 2 => SignedLDirRec.survHit bf.1 bf.2)
      (by rintro ⟨b₁, f₁⟩ _ ⟨b₂, f₂⟩ _ h; cases h; rfl)]
    calc ∑ x ∈ Finset.univ.image (fun bf : Fin 2 × Fin 2 => SignedLDirRec.survHit bf.1 bf.2),
            Q.prefixMass (i.1 + 1) (Function.update rd i x)
        = ∑ x ∈ Finset.univ.image (fun bf : Fin 2 × Fin 2 => SignedLDirRec.survHit bf.1 bf.2),
            Q.prefixMass (i.1 + 1) (Function.update rd i x) *
              (if ∃ b f : Fin 2, Function.update rd i x i = .survHit b f then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x hx => by
            obtain ⟨⟨b, f⟩, _, rfl⟩ := Finset.mem_image.mp hx; simp
      _ = ∑ x : SignedLDirRec des, Q.prefixMass (i.1 + 1) (Function.update rd i x) *
            (if ∃ b f : Fin 2, Function.update rd i x i = .survHit b f then (1 : ℝ) else 0) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          cases x with
          | sampled _ _ => simp
          | discard => simp
          | survMiss _ _ => simp
          | survHit b f => exact absurd (Finset.mem_image.2 ⟨(b, f), Finset.mem_univ _, rfl⟩) hx
  rw [hprob_eq]
  by_cases hm_i : mask i = true
  · have hpi : P.pattern i = false := hmask i hm_i
    have hin : inList P.pattern .v i = true := by simp [inList, hpi]
    let rs : SampleSeq P.L des := fun j => (rd j).sample
    let Cv_i := Cv des P.pattern a i rs
    let Fv := (2⁻¹ : ℂ) • Cv_i
    let Pw := Matrix.vecMulVec w_dir (star w_dir)
    have hsum_KK : ∑ bf : Fin 2 × Fin 2,
        (signedLDirKraus des P.pattern a M mask w_dir i rd (.survHit bf.1 bf.2))ᴴ *
          signedLDirKraus des P.pattern a M mask w_dir i rd (.survHit bf.1 bf.2) =
        ((8⁻¹ : ℝ) : ℂ) • ordPairOp (P.pattern i) ((1 : CMatrix (TC.Dat k)) ⊗ₖ (Cv_i * Pw * Cv_i)) := by
      have hterm : ∀ bf : Fin 2 × Fin 2,
          (signedLDirKraus des P.pattern a M mask w_dir i rd (.survHit bf.1 bf.2))ᴴ *
            signedLDirKraus des P.pattern a M mask w_dir i rd (.survHit bf.1 bf.2) =
          ((2⁻¹ : ℝ) : ℂ) • (ordSignProj k (P.pattern i) bf.2 *
            ordPairOp (P.pattern i) (((signedLKrausU des P.pattern a M i rs bf.1)ᴴ *
              signedLKrausU des P.pattern a M i rs bf.1) ⊗ₖ (Fvᴴ * Pw * Fv))) := fun bf => by
        simpa only [if_pos hm_i] using
          signedLDirKraus_survHit_adj_mul_uva des P.pattern a M mask hw_dir i rd bf.1 bf.2
      simp_rw [hterm, ← Finset.smul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ f : Fin 2,
          ∑ b : Fin 2, ordSignProj k (P.pattern i) f *
            ordPairOp (P.pattern i) (((signedLKrausU des P.pattern a M i rs b)ᴴ *
              signedLKrausU des P.pattern a M i rs b) ⊗ₖ (Fvᴴ * Pw * Fv)) =
          ordSignProj k (P.pattern i) f * ordPairOp (P.pattern i) (1 ⊗ₖ (Fvᴴ * Pw * Fv)) := fun f => by
        rw [← Finset.mul_sum]; congr 1
        rw [Fin.sum_univ_two, ← ordPairOp_add, ← Matrix.add_kronecker,
          show (signedLKrausU des P.pattern a M i rs 0)ᴴ * signedLKrausU des P.pattern a M i rs 0 +
              (signedLKrausU des P.pattern a M i rs 1)ᴴ * signedLKrausU des P.pattern a M i rs 1 = 1 by
            rw [← Fin.sum_univ_two (f := fun b : Fin 2 =>
              (signedLKrausU des P.pattern a M i rs b)ᴴ * signedLKrausU des P.pattern a M i rs b)]
            exact signedLKrausU_complete des P.pattern a ha hlam0 hlam8 hbd hM hM_norm i rs]
      simp_rw [hinner]
      rw [← Finset.sum_mul, Fin.sum_univ_two, ordSignProj_add, ordPairOp_one_mul]
      have hFv : Fvᴴ * Pw * Fv = ((4⁻¹ : ℝ) : ℂ) • (Cv_i * Pw * Cv_i) := by
        dsimp only [Fv]; rw [Matrix.conjTranspose_smul, (Cv_posDef des P.pattern a i rs).isHermitian.eq,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; norm_num
      rw [hFv, Matrix.kronecker_smul, ordPairOp_smul, smul_smul]; congr 1; norm_num
    set v := supA_slots P S p h₀ θ m i *ᵥ supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1
    have hnum : (∑ bf : Fin 2 × Fin 2, Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit bf.1 bf.2))) =
        8⁻¹ * (Pw * (Cv_i * QIT.partialTraceA (envPairState P i v) * Cv_i)).trace.re := by
      have hterm_m : ∀ bf : Fin 2 × Fin 2,
          Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit bf.1 bf.2)) =
            ((signedLDirKraus des P.pattern a M mask w_dir i rd (.survHit bf.1 bf.2))ᴴ *
              signedLDirKraus des P.pattern a M mask w_dir i rd (.survHit bf.1 bf.2) *
              regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v).trace.re := fun bf =>
        supA_dir_prefixMass_succ P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ i rd _
      simp_rw [hterm_m]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum_KK,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        trace_ordPairOp_mul_regState]
      have htr := QIT.trace_kronecker_one_mul_eq_trace_mul_partialTraceA (envPairState P i v) (Cv_i * Pw * Cv_i)
      change 8⁻¹ * (Matrix.kronecker 1 (Cv_i * Pw * Cv_i) * envPairState P i v).trace.re = _
      rw [htr]; congr 2
      calc (Cv_i * Pw * Cv_i * QIT.partialTraceA (envPairState P i v)).trace
          = ((Cv_i * Pw) * (Cv_i * QIT.partialTraceA (envPairState P i v))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Cv_i * QIT.partialTraceA (envPairState P i v)) * (Cv_i * Pw)).trace := Matrix.trace_mul_comm _ _
        _ = ((Cv_i * QIT.partialTraceA (envPairState P i v) * Cv_i) * Pw).trace := by simp only [Matrix.mul_assoc]
        _ = (Pw * (Cv_i * QIT.partialTraceA (envPairState P i v) * Cv_i)).trace := Matrix.trace_mul_comm _ _
    have htr_eq : (Pw * (Cv_i * QIT.partialTraceA (envPairState P i v) * Cv_i)).trace.re =
        (Cv_i * Matrix.vecMulVec (WithLp.ofLp z_bar) (star (WithLp.ofLp z_bar)) * Cv_i *
          QIT.partialTraceA (envPairState P i v)).trace.re := by
      have hPw : Matrix.vecMulVec (WithLp.ofLp z_bar) (star (WithLp.ofLp z_bar)) = Pw := rfl
      rw [hPw]; congr 1
      calc (Pw * (Cv_i * QIT.partialTraceA (envPairState P i v) * Cv_i)).trace
          = ((Pw * Cv_i) * (QIT.partialTraceA (envPairState P i v) * Cv_i)).trace := by simp only [Matrix.mul_assoc]
        _ = ((QIT.partialTraceA (envPairState P i v) * Cv_i) * (Pw * Cv_i)).trace := Matrix.trace_mul_comm _ _
        _ = (QIT.partialTraceA (envPairState P i v) * (Cv_i * Pw * Cv_i)).trace := by simp only [Matrix.mul_assoc]
        _ = (Cv_i * Pw * Cv_i * QIT.partialTraceA (envPairState P i v)).trace := Matrix.trace_mul_comm _ _
    rw [hnum, htr_eq]
    have hmar := supA_dir_hasDesignMarginal_v P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ
    have hce_w : Q.condExp i (fun r' => weightedEstQuad des P.pattern a .v z_bar i (fun j => (r' j).sample)) rd =
        2⁻¹ * ((Cv_i * Matrix.vecMulVec (WithLp.ofLp z_bar) (star (WithLp.ofLp z_bar)) * Cv_i *
          QIT.partialTraceA (envPairState P i v)).trace.re / Q.prefixMass i.1 rd) := by
      have hquad : ∀ r' : Fin P.L → SignedLDirRec des,
          (∀ j : Fin P.L, j < i → (r' j).sample = (rd j).sample) →
          weightedEstQuad des P.pattern a .v z_bar i (fun j => (r' j).sample) =
            ∑ kv : Fin des.K,
              (if match (r' i).sample with | some (_, kv') => kv' = kv | none => False then (1 : ℝ) else 0) *
                reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar := fun r' hlt => by
        have hCi_eq : Ci des P.pattern a .v i (fun j => (r' j).sample) = Cv_i :=
          Cv_dependsBefore des P.pattern a i _ _ hlt
        unfold weightedEstQuad
        rw [hCi_eq]
        cases hs : (r' i).sample with
        | none => simp [est, estV, reQuad, hs]
        | some kukv =>
          rw [Finset.sum_eq_single kukv.2]
          · simp [est, estV, hpi, hs]
          · intro kv _ hne; simp [hne.symm]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
      have hsome_v : ∀ kv : Fin des.K,
          (∑ ku : Fin des.K, Q.prefixMass (i.1 + 1) (Function.update rd i (.sampled ku kv))) /
            Q.prefixMass i.1 rd =
          2⁻¹ * ((des.povm kv * QIT.partialTraceA (envPairState P i v)).trace.re / Q.prefixMass i.1 rd) := by
        intro kv
        have hspec : ∀ ku : Fin des.K, Q.prefixMass (i.1 + 1) (Function.update rd i (.sampled ku kv)) =
            2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace.re := fun ku => by
          rw [supA_dir_prefixMass_succ]
          simp only [signedLDirKraus, signedLDirStepKraus, signedLKraus, signedLStepKraus,
            SignedLDirRec.toSignedL, Matrix.one_mul]
          haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
          have hv_blk : ∀ ω, ω.2.2 i ≠ none →
              supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1 ω = 0 := fun ω hω => by
            by_contra hne
            exact hω ((supA_dir_recHist_inv P S des p h₀ θ m a M mask w_dir ψ hψ_sup rd i.1 ω hne).2 i le_rfl)
          let emb : Bool × Fin 2 × TC.Dat k × TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
            fun q => some (sideLab q.1 (.ord q.2.1 q.2.2.1 q.2.2.2))
          have hinj : Function.Injective emb := by
            rintro ⟨s₁, f₁, u₁, v₁⟩ ⟨s₂, f₂, u₂, v₂⟩ h
            cases s₁ <;> cases s₂ <;> simp [emb, sideLab] at h
            · exact Prod.ext rfl (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
            · exact Prod.ext rfl (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
          have hsum_emb : ∀ (g : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
              (∀ c, ordPart c = none → g c = 0) →
              ∑ c, g c = ∑ s : Bool, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k, g (emb (s, f, u, v')) := by
            intro g hg; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image fun _ _ _ _ h => hinj h]; simp only [Fintype.sum_prod_type]
            · intro c _ hnot; apply hg; cases hc : ordPart c with
              | none => rfl
              | some q => exfalso; apply hnot; rcases q with ⟨s, f, u, v'⟩
                          have hcq : c = emb (s, f, u, v') := by
                            cases c with
                            | none => simp [ordPart] at hc
                            | some l => cases l with
                              | inl a => cases a <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
                              | inr b => cases b <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
                          exact Finset.mem_image.2 ⟨(s, f, u, v'), Finset.mem_univ _, hcq.symm⟩
          have hreg_of_ord : ∀ c₁ c₂ (s : Bool) (f : Fin 2) (u₁ v₁ : TC.Dat k),
              ordPart c₁ = some (s, f, u₁, v₁) → s ≠ P.pattern i →
              regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v c₁ c₂ = 0 := by
            intro c₁ c₂ s f u₁ v₁ hc1 hs
            simp only [regState, Matrix.of_apply]
            refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with hκ
            · have hcq : c₁ = some (sideLab s (.ord f u₁ v₁)) := by
                cases c₁ with
                | none => simp [ordPart] at hc1
                | some l => cases l with
                  | inl a => cases a <;> simp [ordPart] at hc1; rcases hc1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
                  | inr b => cases b <;> simp [ordPart] at hc1; rcases hc1 with ⟨rfl, rfl, rfl, rfl⟩; rfl
              rw [show v (x.1, x.2.1, Function.update x.2.2 i c₁) = 0 by
                rw [hcq]; exact supA_slot_side P S p h₀ θ m i _ _ (fun l heq => by
                  cases hpi' : P.pattern i <;> cases s <;> simp [sideLab, hpi'] at hs heq), zero_mul]
            · rfl
          have hC : ((regKraus des (SignedLRec.sampled ku kv).sample)ᴴ * regKraus des (SignedLRec.sampled ku kv).sample *
                regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v).trace =
              (2 : ℂ)⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace := by
            simp only [SignedLRec.sample]
            rw [Matrix.trace]; simp_rw [Matrix.diag_apply,
              Matrix.mul_apply (M := (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv))),
              regKraus_some_conjTranspose_mul]
            rw [hsum_emb _ (fun c₁ hc₁ => Finset.sum_eq_zero fun c₂ _ => by simp [hc₁])]
            have hinner' : ∀ (s : Bool) (f : Fin 2) (u₁ v₁ : TC.Dat k),
                ∑ c₂, (match ordPart (emb (s, f, u₁, v₁)), ordPart c₂ with
                  | some (s₁, f₁, u₁', v₁'), some (s₂, f₂, u₂, v₂) =>
                      if s₁ = s₂ ∧ f₁ = f₂ then (2 : ℂ)⁻¹ * des.povm ku u₁' u₂ * des.povm kv v₁' v₂ else 0
                  | _, _ => 0) * regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v c₂ (emb (s, f, u₁, v₁)) =
                ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
                  ((2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂) *
                    regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v (emb (s, f, u₂, v₂)) (emb (s, f, u₁, v₁)) := by
              intro s f u₁ v₁; rw [hsum_emb _ (fun c₂ hc₂ => by simp [emb, ordPart_sideLab, hc₂])]
              simp only [emb, ordPart_sideLab]
              rw [Finset.sum_eq_single s]
              · rw [Finset.sum_eq_single f]; · simp
                · intro f₂ _ hf₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf₂]
                · intro hm'; exact absurd (Finset.mem_univ _) hm'
              · intro s₂ _ hs₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hs₂]
              · intro hm'; exact absurd (Finset.mem_univ _) hm'
            trans (∑ s : Bool, ∑ f : Fin 2, ∑ u₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
                  ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
                    ((2 : ℂ)⁻¹ * des.povm ku u₁ u₂ * des.povm kv v₁ v₂) *
                      regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i v (emb (s, f, u₂, v₂)) (emb (s, f, u₁, v₁)))
            · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun f _ =>
                Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => hinner' s f u₁ v₁
            rw [Finset.sum_eq_single (P.pattern i)]
            · rw [envPairState, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
                Fintype.sum_prod_type, pairState, Matrix.of_apply, emb, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ =>
                Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => by ring
            · intro s _ hs; exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u₁ _ =>
                Finset.sum_eq_zero fun v₁ _ => Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun v₂ _ => by
                  rw [hreg_of_ord _ _ s f u₂ v₂ (ordPart_sideLab s f u₂ v₂) hs, mul_zero]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          have hC' : ((regKraus des (SignedLRec.sampled ku kv).sample)ᴴ * regKraus des (SignedLRec.sampled ku kv).sample *
                regState (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i
                  (supA_slots P S p h₀ θ m i *ᵥ supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd i.1)).trace =
              (2 : ℂ)⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i v).trace := hC
          rw [hC', show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        simp_rw [hspec, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
        rw [show ∑ ku : Fin des.K, (des.povm ku ⊗ₖ des.povm kv) * envPairState P i v =
            ((1 : CMatrix (TC.Dat k)) ⊗ₖ des.povm kv) * envPairState P i v by
          rw [← Finset.sum_mul]; congr 1; ext ⟨u, v'⟩ ⟨u', v''⟩
          simp only [Matrix.sum_apply, Matrix.kronecker_apply, ← Finset.sum_mul]
          have h := congrFun (congrFun des.povm_sum u) u'; rw [Matrix.sum_apply] at h; rw [h]]
        rw [supA_trace_kron_one_left]; ring
      have had : Records.DependsUpTo (Rec := fun _ => SignedLDirRec des) i
          (fun r' => weightedEstQuad des P.pattern a .v z_bar i (fun j => (r' j).sample)) :=
        fun r₁ r₂ h => by
          have h1 : ∀ j : Fin P.L, j < i → (r₁ j).sample = (r₂ j).sample :=
            fun j hj => congrArg SignedLDirRec.sample (h j hj.le)
          simp only [weightedEstQuad, Ci_dependsBefore des P.pattern a .v i _ _ h1, h i le_rfl]
      rw [Q.condExp_eq_sum_update had rd]
      have hsum_upd : ∑ x : SignedLDirRec des,
            Q.prefixMass (i.1 + 1) (Function.update rd i x) *
              weightedEstQuad des P.pattern a .v z_bar i (fun j => (Function.update rd i x j).sample) =
          ∑ kv : Fin des.K,
            (∑ ku : Fin des.K, Q.prefixMass (i.1 + 1) (Function.update rd i (.sampled ku kv))) *
              reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar := by
        calc ∑ x : SignedLDirRec des,
              Q.prefixMass (i.1 + 1) (Function.update rd i x) *
                weightedEstQuad des P.pattern a .v z_bar i (fun j => (Function.update rd i x j).sample)
            = ∑ x : SignedLDirRec des, ∑ kv : Fin des.K,
                Q.prefixMass (i.1 + 1) (Function.update rd i x) *
                  ((if match (Function.update rd i x i).sample with | some (_, kv') => kv' = kv | none => False then (1 : ℝ) else 0) *
                    reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hquad (Function.update rd i x) fun j hj => by
                rw [Function.update_of_ne (ne_of_lt hj)], Finset.mul_sum]
          _ = ∑ kv : Fin des.K, ∑ x : SignedLDirRec des,
                Q.prefixMass (i.1 + 1) (Function.update rd i x) *
                  ((if match x.sample with | some (_, kv') => kv' = kv | none => False then (1 : ℝ) else 0) *
                    reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
          _ = ∑ kv : Fin des.K,
                (∑ ku : Fin des.K, Q.prefixMass (i.1 + 1) (Function.update rd i (.sampled ku kv))) *
                  reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar := by
              refine Finset.sum_congr rfl fun kv _ => ?_
              rw [Finset.sum_mul, ← Finset.sum_image (f := fun x : SignedLDirRec des =>
                  Q.prefixMass (i.1 + 1) (Function.update rd i x) * reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar)
                (g := fun ku : Fin des.K => SignedLDirRec.sampled ku kv)
                (fun _ _ _ _ h => by cases h; rfl)]
              symm
              refine (Finset.sum_congr rfl (g := fun x : SignedLDirRec des =>
                  Q.prefixMass (i.1 + 1) (Function.update rd i x) *
                    ((if match x.sample with | some (_, kv') => kv' = kv | none => False then (1 : ℝ) else 0) *
                      reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar)) fun x hx => ?_).trans
                (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_)
              · obtain ⟨ku, _, rfl⟩ := Finset.mem_image.mp hx
                simp [SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
              · cases x with
                | sampled ku kv' =>
                  by_cases he : kv' = kv
                  · subst he; exact absurd (Finset.mem_image.2 ⟨ku, Finset.mem_univ _, rfl⟩) hx
                  · simp [SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample, he]
                | discard => simp [SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
                | survMiss _ _ => simp [SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
                | survHit _ _ => simp [SignedLDirRec.sample, SignedLDirRec.toSignedL, SignedLRec.sample]
      rw [hsum_upd, Finset.sum_div]
      simp_rw [mul_div_right_comm, hsome_v]
      have hre_est : ∀ kv : Fin des.K,
          reQuad (Cv_i * shadow (des.g kv) * Cv_i) z_bar =
            (shadow (des.g kv) * (Cv_i * Pw * Cv_i)).trace.re := fun kv => by
        unfold reQuad
        have h1 : (star (WithLp.ofLp z_bar) ⬝ᵥ ((Cv_i * shadow (des.g kv) * Cv_i) *ᵥ WithLp.ofLp z_bar)) =
            (shadow (des.g kv) * (Cv_i * Pw * Cv_i)).trace := by
          have htr : star (WithLp.ofLp z_bar) ⬝ᵥ ((Cv_i * shadow (des.g kv) * Cv_i) *ᵥ WithLp.ofLp z_bar) =
              ((Cv_i * shadow (des.g kv) * Cv_i) * Pw).trace := by
            simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
              Pw, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, w_dir, z_bar, WithLp.ofLp_toLp, star_star]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [htr]; simp only [Matrix.mul_assoc]
          exact (Matrix.trace_mul_comm Cv_i (shadow (des.g kv) * (Cv_i * Pw))).trans
            (by simp only [Matrix.mul_assoc])
        exact congrArg Complex.re h1
      simp_rw [hre_est]
      have hdes_est : ∑ kv : Fin des.K,
          ((des.povm kv * QIT.partialTraceA (envPairState P i v)).trace.re) *
            (shadow (des.g kv) * (Cv_i * Pw * Cv_i)).trace.re =
          (Cv_i * Pw * Cv_i * QIT.partialTraceA (envPairState P i v)).trace.re := by
        have h3 := des.shadow_mean (QIT.partialTraceA (envPairState P i v))
        have h4 := congrArg (fun M : CMatrix (TC.Dat k) => (M * (Cv_i * Pw * Cv_i)).trace.re) h3
        dsimp only at h4
        rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum] at h4
        rw [Matrix.trace_mul_comm (Cv_i * Pw * Cv_i), ← h4]; refine Finset.sum_congr rfl fun kv _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have hσ_h : (QIT.partialTraceA (envPairState P i v)).IsHermitian :=
          (QIT.partialTraceA_posSemidef (Matrix.posSemidef_sum _ fun f _ => pairState_posSemidef P i f v)).isHermitian
        have hquad_im : (star (des.g kv) ⬝ᵥ (QIT.partialTraceA (envPairState P i v) *ᵥ des.g kv)).im = 0 := by
          have hconj : star (star (des.g kv) ⬝ᵥ (QIT.partialTraceA (envPairState P i v) *ᵥ des.g kv)) =
              star (des.g kv) ⬝ᵥ (QIT.partialTraceA (envPairState P i v) *ᵥ des.g kv) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hba := congrFun (congrFun hσ_h.eq a) b
            rw [Matrix.conjTranspose_apply] at hba
            rw [← hba]; ring
          exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
        have hre_l : (des.povm kv * QIT.partialTraceA (envPairState P i v)).trace.re =
            ((Fintype.card (TC.Dat k) : ℝ) * des.w kv) *
              (star (des.g kv) ⬝ᵥ (QIT.partialTraceA (envPairState P i v) *ᵥ des.g kv)).re := by
          rw [show (des.povm kv * QIT.partialTraceA (envPairState P i v)).trace =
            (((Fintype.card (TC.Dat k) : ℝ) * des.w kv : ℝ) : ℂ) *
              (star (des.g kv) ⬝ᵥ (QIT.partialTraceA (envPairState P i v) *ᵥ des.g kv)) by
            simp only [Design.povm, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
              Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
              dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
          exact Complex.re_ofReal_mul _ _
        rw [hre_l]
        simp [hquad_im, Complex.mul_re, show ((2 : ℂ) ^ k).re = (2 : ℝ) ^ k by norm_cast,
          show ((2 : ℂ) ^ k).im = 0 by norm_cast]
      calc ∑ kv : Fin des.K, 2⁻¹ * ((des.povm kv * QIT.partialTraceA (envPairState P i v)).trace.re /
              Q.prefixMass i.1 rd) * (shadow (des.g kv) * (Cv_i * Pw * Cv_i)).trace.re
          = (2⁻¹ / Q.prefixMass i.1 rd) * ∑ kv : Fin des.K,
              (des.povm kv * QIT.partialTraceA (envPairState P i v)).trace.re *
                (shadow (des.g kv) * (Cv_i * Pw * Cv_i)).trace.re := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (2⁻¹ / Q.prefixMass i.1 rd) *
              (Cv_i * Pw * Cv_i * QIT.partialTraceA (envPairState P i v)).trace.re := by rw [hdes_est]
        _ = 2⁻¹ * ((Cv_i * Pw * Cv_i * QIT.partialTraceA (envPairState P i v)).trace.re /
              Q.prefixMass i.1 rd) := by ring
    rw [hce_w]
    exact le_of_eq (by ring)
  · have h0 : ∀ bf : Fin 2 × Fin 2, Q.prefixMass (i.1 + 1) (Function.update rd i (.survHit bf.1 bf.2)) = 0 := fun bf => by
      rw [supA_dir_prefixMass_succ]
      simp [signedLDirKraus, signedLKraus, signedLStepKraus, SignedLDirRec.toSignedL, hm_i]
    simp only [h0, Finset.sum_const_zero, zero_div]
    exact mul_nonneg (by norm_num) (condExp_weightedEstQuad_nonneg des Q
      (fun _ x => x.sample) P.pattern a .v
      (supA_dir_hasDesignMarginal_v P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir ψ hψ_sup hψ)
      z_bar i rd)

def dirXPos {L : ℕ} (des : Design (TC.Dat k)) (i : Fin L)
    (r' : Fin L → SignedLDirRec des) : ℝ :=
  if r' i = .survHit 0 0 ∨ r' i = .survHit 1 1 then 1 else 0

def dirXNeg {L : ℕ} (des : Design (TC.Dat k)) (i : Fin L)
    (r' : Fin L → SignedLDirRec des) : ℝ :=
  if r' i = .survHit 0 1 ∨ r' i = .survHit 1 0 then 1 else 0

theorem dirXPos_add_dirXNeg {L : ℕ} (des : Design (TC.Dat k)) (i : Fin L)
    (r' : Fin L → SignedLDirRec des) :
    dirXPos des i r' + dirXNeg des i r' =
      if ∃ b f : Fin 2, r' i = .survHit b f then 1 else 0 := by
  unfold dirXPos dirXNeg
  cases h : r' i with
  | sampled _ _ => simp
  | discard => simp
  | survMiss _ _ => simp
  | survHit b f => fin_cases b <;> fin_cases f <;> norm_num

theorem good_subset_goodList_v {L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    {r : SampleSeq L des} (hr : r ∈ Good des pat HP.T₀ 40) :
    r ∈ GoodList des pat HP.a .v := fun t _ => by
  have h := (on_good_high des pat HP hL (by norm_num : (0 : ℝ) ≤ 40) (by linarith) hr .v t).1
  simpa only [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by norm_num] using h

theorem supA_dir_hub (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) (hmask : ∀ s, mask s = true → P.pattern s = false)
    {z : EuclideanSpace ℂ (TC.Dat k)} (hz : ‖z‖ = 1)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m) → ℂ)
    (hψ_sup : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos HP.m⟩ ∨ ψ x = 0)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) {u : ℝ} (hu : 1 ≤ u) :
    let w_dir : TC.Dat k → ℂ := star (WithLp.ofLp z)
    let hw_dir : star w_dir ⬝ᵥ w_dir = 1 := by
      simp only [w_dir, dotProduct, Pi.star_apply, star_star]
      have h1 : (∑ x, (WithLp.ofLp z x) * star (WithLp.ofLp z x)) = ((∑ x, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, ← EuclideanSpace.norm_sq_eq, hz]; norm_num
    let hL : P.L ≤ 2 * HP.m := by
      have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
    let hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
        calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
          _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
      rw [TC.HighParams.a, TC.HighParams.T₀, h4]; field_simp [HP.b_pos.ne', h2.ne']
    let Q := supA_dir_law P S des p h₀ θ HP.m hp hc.countA_le HP.a HP.a_pos.le cs.lam_pos.le
      (by linarith) hbd hM hM_norm mask hw_dir ψ hψ_sup hψ
    Q.law.toOuterMeasure
        ({rd | (4⁻¹ * (2 / cs.lam + 1)) * u * ((HP.m : ℝ) / Fintype.card (TC.Dat k)) <
            ∑ i, Q.condExp i (fun r' => dirXPos des i r' + dirXNeg des i r') rd} ∩
          {rd | (fun j => (rd j).sample) ∈ GoodList des P.pattern HP.a .v}) ≤
      ENNReal.ofReal (2 * Real.exp (-(u * ((HP.m : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2) / 102))) := by
  intro w_dir hw_dir hL hbd Q
  let z_bar : EuclideanSpace ℂ (TC.Dat k) := WithLp.toLp 2 (star (WithLp.ofLp z))
  have hz_bar : ‖z_bar‖ = 1 := by
    have : ‖z_bar‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun x _ => by simp [z_bar]
    nlinarith [norm_nonneg z_bar, norm_nonneg z, hz]
  have hcard_n : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  have hmn : (HP.m : ℝ) / Fintype.card (TC.Dat k) = HP.b * (2 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [HP.hm, hcard_n, h4]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
  have hmn2 : (HP.m : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2 = HP.b := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [HP.hm, hcard_n, h4]; field_simp [(by positivity : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2).ne']
  have hcard_v : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤ 2 * HP.m := by
    have : (Finset.univ.filter fun j : Fin P.L => inList P.pattern .v j = true).card ≤ P.L :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  rw [hmn, hmn2]
  have hsub := unsigned_budget_of_le (k := k) (L := P.L) des Q (fun _ x => x.sample) P.pattern .v
    (supA_dir_hasDesignMarginal_v P S des p h₀ θ HP.m hp hc.countA_le HP.a HP.a_pos.le cs.lam_pos.le
      (by linarith) hbd hM hM_norm mask hw_dir ψ hψ_sup hψ)
    cs.lam_pos (by linarith) HP.n_le_b HP.hm hcard_v hu (by norm_num : (0 : ℝ) ≤ 4⁻¹) hz_bar
    (X_tot := fun i r' => dirXPos des i r' + dirXNeg des i r')
    (fun i rd => by
      have heq : (fun r' => dirXPos des i r' + dirXNeg des i r') =
          (fun r' => if ∃ b f : Fin 2, r' i = .survHit b f then (1 : ℝ) else 0) :=
        funext fun r' => dirXPos_add_dirXNeg des i r'
      rw [show ((fun i r' => dirXPos des i r' + dirXNeg des i r') i) =
          (fun r' => if ∃ b f : Fin 2, r' i = .survHit b f then (1 : ℝ) else 0) from heq]
      exact supA_dir_hit_prob_eq_quarter_condExp P S des p h₀ θ HP.m hp hc.countA_le HP.a
        HP.a_pos.le cs.lam_pos.le (by linarith) hbd hM hM_norm mask hmask hz ψ hψ_sup hψ i rd)
  refine (MeasureTheory.measure_mono ?_).trans hsub
  rintro rd ⟨hlt, hgood⟩
  exact ⟨hgood, hlt⟩

/-- Split-last slice embedded into the original `SupRem k m` space at a fixed reserve tuple `last₀`,
so `supA_norm_slot_eq_of_inv` and `supA_dir_sum_norm_succ` apply verbatim. -/
def embReserveSlice (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (m : ℕ)
    (last₀ : QIT.TensorPower (TC.Dat k × TC.Dat k) m) (h_g : TC.Dat k × TC.Dat k → ℂ)
    (v : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  fun ω =>
    if hc : (ω.2.1.2.1 : ℕ) ≤ m then
      let sp := splitLastEquiv (c := TC.Dat k) (2 * m - ω.2.1.2.1) m (by omega) ω.2.1.2.2
      if sp.2 = last₀ then
        ∑ last : QIT.TensorPower (TC.Dat k × TC.Dat k) m,
          starRingEnd ℂ (gaussQTensor m h_g last) *
            v (ω.1, (ω.2.1.1, ⟨ω.2.1.2.1,
              (splitLastEquiv (c := TC.Dat k) (2 * m - ω.2.1.2.1) m (by omega)).symm (sp.1, last)⟩), ω.2.2)
      else 0
    else 0

theorem embReserveSlice_init (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (m : ℕ) (last₀ : QIT.TensorPower (TC.Dat k × TC.Dat k) m)
    (h_g : TC.Dat k × TC.Dat k → ℂ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ) :
    let w_sl : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ := fun r =>
      let sp := splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega) r
      if sp.2 = last₀ then
        ∑ last : QIT.TensorPower (TC.Dat k × TC.Dat k) m,
          starRingEnd ℂ (gaussQTensor m h_g last) *
            w ((splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega)).symm (sp.1, last))
      else 0
    embReserveSlice P m last₀ h_g (LC.initVec P (LC.Lab2 k) (LC.Lab2 k) (supInitVec m (LC.basisInput S true) w)) =
      LC.initVec P (LC.Lab2 k) (LC.Lab2 k) (supInitVec m (LC.basisInput S true) w_sl) := by
  intro w_sl; funext ω
  simp only [embReserveSlice, LC.initVec, supInitVec]
  by_cases hc : (ω.2.1.2.1 : ℕ) ≤ m
  · rw [dif_pos hc]
    by_cases hκ : ω.2.2 = TC.Env.blank
    · simp_rw [if_pos hκ]
      by_cases h0 : ω.2.1.2.1 = ⟨0, Nat.succ_pos m⟩
      · rcases ω with ⟨x, ⟨r, ⟨c, rem⟩⟩, κ⟩; dsimp only at hc hκ h0 ⊢; subst h0
        simp only [if_pos rfl, Nat.sub_zero]
        split_ifs with hlast
        · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [w_sl]
          simp only [Equiv.apply_symm_apply, if_pos hlast, Finset.mul_sum]
          exact Finset.sum_congr rfl fun last _ => by ring
        · exact (Finset.sum_eq_zero fun i _ => by simp [w_sl, Equiv.apply_symm_apply, hlast]).symm
      · simp only [dif_neg h0, mul_zero, zero_mul, Finset.sum_const_zero, ite_self]
    · simp only [if_neg hκ, mul_zero, Finset.sum_const_zero, ite_self]
  · rw [dif_neg hc]
    by_cases hκ : ω.2.2 = TC.Env.blank
    · rw [if_pos hκ]
      exact (Finset.sum_eq_zero fun i _ => by
        have hne : ω.2.1.2.1 ≠ ⟨0, Nat.succ_pos m⟩ := fun h => by
          have := congrArg Fin.val h; omega
        rw [dif_neg hne, mul_zero]).symm
    · rw [if_neg hκ]

theorem splitLastEquiv_splitFirstEquiv (m c : ℕ) (hc : c < m)
    (r : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)) :
    let sp := splitLastEquiv (c := TC.Dat k) (2 * m - c) m (by omega) r
    let sp' := splitLastEquiv (c := TC.Dat k) (2 * m - (c + 1)) m (by omega)
      ((by omega : 2 * m - c - 1 = 2 * m - (c + 1)) ▸ (splitFirstEquiv k (2 * m - c) (by omega) r).2)
    sp'.2 = sp.2 ∧
      ∀ last : QIT.TensorPower (TC.Dat k × TC.Dat k) m,
        let r_l := (splitLastEquiv (c := TC.Dat k) (2 * m - c) m (by omega)).symm (sp.1, last)
        (splitFirstEquiv k (2 * m - c) (by omega) r_l).1 = (splitFirstEquiv k (2 * m - c) (by omega) r).1 ∧
        (splitLastEquiv (c := TC.Dat k) (2 * m - (c + 1)) m (by omega)).symm (sp'.1, last) =
          (by omega : 2 * m - c - 1 = 2 * m - (c + 1)) ▸
            (splitFirstEquiv k (2 * m - c) (by omega) r_l).2 := by
  intro sp sp'
  have hlen : 2 * m - (c + 1) - m = 2 * m - c - m - 1 := by omega
  have hcast_tpe : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : QIT.TensorPower (TC.Dat k × TC.Dat k) n₁) (j : Fin n₂),
      QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n₂ (h ▸ v) j =
        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n₁ v ⟨j.1, h ▸ j.2⟩ := by
    rintro n _ rfl v j; rfl
  have hfirst_val : ∀ j : Fin (2 * m - (c + 1) - m),
      QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - (c + 1) - m) sp'.1 j =
        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c - m) sp.1 ⟨j.1 + 1, by omega⟩ := fun j => by
    simp only [sp', sp, splitLastEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    rw [hcast_tpe (by omega : 2 * m - c - 1 = 2 * m - (c + 1))]; simp [splitFirstEquiv, Equiv.apply_symm_apply]
  have hlast_eq : sp'.2 = sp.2 := by
    apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) m).injective
    funext j
    simp only [sp', sp, splitLastEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    rw [hcast_tpe (by omega : 2 * m - c - 1 = 2 * m - (c + 1))]
    simp only [splitFirstEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    exact congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c) r) (Fin.ext (by dsimp only; omega))
  refine ⟨hlast_eq, fun last => ?_⟩
  intro r_l
  constructor
  · simp only [r_l, splitFirstEquiv, splitLastEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Equiv.apply_symm_apply]
    rw [dif_pos (by omega : (0 : ℕ) < 2 * m - c - m)]
    simp only [sp, splitLastEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
      dif_pos (by omega : (0 : ℕ) < 2 * m - c - m)]
  · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - (c + 1))).injective
    funext t
    simp only [r_l, splitLastEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
    have hRHS : QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - (c + 1))
        ((by omega : 2 * m - c - 1 = 2 * m - (c + 1)) ▸ (splitFirstEquiv k (2 * m - c) (by omega) r_l).2) t =
        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c) r_l ⟨t.1 + 1, by omega⟩ := by
      rw [hcast_tpe (by omega : 2 * m - c - 1 = 2 * m - (c + 1))]
      simp [splitFirstEquiv, Equiv.apply_symm_apply]
    rw [show ((splitFirstEquiv k (2 * m - c) (by omega)
        ((QIT.tensorPowerEquiv (2 * m - c)).symm fun t =>
          if h : t.1 < 2 * m - c - m then QIT.tensorPowerEquiv (2 * m - c - m) sp.1 ⟨t.1, h⟩
          else QIT.tensorPowerEquiv m last ⟨t.1 - (2 * m - c - m), by omega⟩)).2) =
      ((by omega : 2 * m - c - 1 = 2 * m - (c + 1)) ▸ (splitFirstEquiv k (2 * m - c) (by omega) r_l).2) from by
        have := (by omega : 2 * m - c - 1 = 2 * m - (c + 1)); rfl]
    rw [hRHS]
    by_cases ht : t.1 < 2 * m - (c + 1) - m
    · dsimp only; rw [dif_pos ht]
      refine (hfirst_val ⟨t.1, ht⟩).trans ?_
      simp only [sp, r_l, splitLastEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
      rw [dif_pos (show t.1 + 1 < 2 * m - c - m by omega)]
    · dsimp only; rw [dif_neg ht]
      simp only [r_l, splitLastEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
      rw [dif_neg (show ¬ (t.1 + 1 < 2 * m - c - m) by omega)]
      exact congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) m last) (Fin.ext (by dsimp only; omega))

theorem embReserveSlice_comm_mid (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (m : ℕ) (last₀ : QIT.TensorPower (TC.Dat k × TC.Dat k) m) (h_g : TC.Dat k × TC.Dat k → ℂ)
    (i : Fin P.L) (u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    embReserveSlice P m last₀ h_g (LC.midOp P _ (LC.Lab2 k) (LC.Lab2 k) i *ᵥ u) =
      LC.midOp P _ (LC.Lab2 k) (LC.Lab2 k) i *ᵥ embReserveSlice P m last₀ h_g u := by
  funext ω; simp only [embReserveSlice, Matrix.mulVec, dotProduct, LC.midOp,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hc : (ω.2.1.2.1 : ℕ) ≤ m
  · rw [dif_pos hc]; split_ifs with hlast
    · let sp := splitLastEquiv (c := TC.Dat k) (2 * m - ω.2.1.2.1) m (by omega) ω.2.1.2.2
      let q_last (last : QIT.TensorPower (TC.Dat k × TC.Dat k) m) :
          (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
        ((ω.2.1.1, ⟨ω.2.1.2.1, (splitLastEquiv (2 * m - ω.2.1.2.1) m (by omega)).symm (sp.1, last)⟩), ω.2.2)
      have hL_simp : ∀ last,
          ∑ ω', (P.mid i ω.1 ω'.1 * if q_last last = ω'.2 then (1 : ℂ) else 0) * u ω' =
          ∑ x', P.mid i ω.1 x' * u (x', q_last last) := fun last => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single (q_last last)]
        · simp
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR_simp : ∑ ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k), (P.mid i ω.1 ω'.1 * if ω.2 = ω'.2 then (1 : ℂ) else 0) *
            (if h : (ω'.2.1.2.1 : ℕ) ≤ m then
              if (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 = last₀ then
                ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
                  u (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega)).symm
                    ((splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).1, last)⟩), ω'.2.2)
              else 0 else 0) =
          ∑ x', P.mid i ω.1 x' *
            ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) * u (x', q_last last) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single ω.2]
        · simp [hc, hlast, q_last, sp]
        · intro r' _ hr'; simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hLHS : ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
            ∑ ω', (P.mid i ω.1 ω'.1 * if q_last last = ω'.2 then (1 : ℂ) else 0) * u ω' =
          ∑ last, ∑ x', starRingEnd ℂ (gaussQTensor m h_g last) * (P.mid i ω.1 x' * u (x', q_last last)) :=
        Finset.sum_congr rfl fun last _ => by rw [hL_simp last, Finset.mul_sum]
      change (∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
          ∑ ω', (P.mid i ω.1 ω'.1 * if q_last last = ω'.2 then (1 : ℂ) else 0) * u ω') = _
      rw [hLHS, hR_simp]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun last _ => by ring
    · symm; refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases h2 : ω.2 = ω'.2
      · rw [if_pos h2]
        have hcm' : (ω'.2.1.2.1 : ℕ) ≤ m := by rw [← h2]; exact hc
        have hl' : ¬ (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 = last₀ := by
          rcases ω with ⟨_, r, _⟩; rcases ω' with ⟨_, r', _⟩; dsimp only at h2 hc hlast ⊢
          cases h2; exact hlast
        rw [dif_pos hcm', if_neg hl', mul_zero]
      · rw [if_neg h2]; simp
  · rw [dif_neg hc]; symm
    refine Finset.sum_eq_zero fun ω' _ => by
      by_cases h2 : ω.2 = ω'.2
      · rw [if_pos h2, dif_neg (by rw [← h2]; exact hc), mul_zero]
      · rw [if_neg h2]; simp

theorem embReserveSlice_comm_env (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (m : ℕ) (last₀ : QIT.TensorPower (TC.Dat k × TC.Dat k) m) (h_g : TC.Dat k × TC.Dat k → ℂ)
    (i : Fin P.L) (K : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (u : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    embReserveSlice P m last₀ h_g (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i K *ᵥ u) =
      envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) i K *ᵥ embReserveSlice P m last₀ h_g u := by
  funext ω; simp only [embReserveSlice, Matrix.mulVec, dotProduct, envRegOp_apply]
  by_cases hc : (ω.2.1.2.1 : ℕ) ≤ m
  · rw [dif_pos hc]; split_ifs with hlast
    · let sp := splitLastEquiv (c := TC.Dat k) (2 * m - ω.2.1.2.1) m (by omega) ω.2.1.2.2
      have hsimp : ∀ (q : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
          (f : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
          ∑ ω', (if q.1 = ω'.1 ∧ q.2.1 = ω'.2.1 ∧ Function.update q.2.2 i none = Function.update ω'.2.2 i none
            then K (q.2.2 i) (ω'.2.2 i) else 0) * f ω' =
          ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k), K (q.2.2 i) c' * f (q.1, q.2.1, Function.update q.2.2 i c') := fun q f => by
        let emb : Option (LC.Lab2 k ⊕ LC.Lab2 k) → _ := fun c' => (q.1, q.2.1, Function.update q.2.2 i c')
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image fun c₁ _ c₂ _ h => by
            simpa [emb] using congrFun (congrArg (fun z => z.2.2) h) i]
          exact Finset.sum_congr rfl fun c' _ => by simp [emb, Function.update_idem]
        · intro ω' _ hnot
          have h0 : ¬ (q.1 = ω'.1 ∧ q.2.1 = ω'.2.1 ∧ Function.update q.2.2 i none = Function.update ω'.2.2 i none) := by
            rintro ⟨h1, h2, h3⟩; apply hnot
            refine Finset.mem_image.2 ⟨ω'.2.2 i, Finset.mem_univ _, Prod.ext h1 (Prod.ext h2 ?_)⟩
            funext j; by_cases hj : j = i; · subst hj; simp [emb]
            · simpa [emb, hj] using (congrFun h3 j)
          simp [h0]
      rw [hsimp ω]
      refine (Finset.sum_congr rfl fun last _ =>
        congrArg (starRingEnd ℂ (gaussQTensor m h_g last) * ·)
          (hsimp (ω.1, (ω.2.1.1, ⟨ω.2.1.2.1, (splitLastEquiv (2 * m - ω.2.1.2.1) m (by omega)).symm (sp.1, last)⟩), ω.2.2) u)).trans ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Function.update_self, dif_pos hc, if_pos hlast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun last _ => by ring
    · symm; refine Finset.sum_eq_zero fun ω' _ => ?_
      by_cases hcond : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 i none = Function.update ω'.2.2 i none
      · rw [if_pos hcond]
        rcases ω with ⟨x₁, r₁, κ₁⟩; rcases ω' with ⟨x₂, r₂, κ₂⟩
        dsimp only at hcond hc hlast ⊢
        rcases hcond with ⟨_, h21, _⟩; subst h21
        simp only [dif_pos hc, if_neg hlast, mul_zero]
      · rw [if_neg hcond, zero_mul]
  · rw [dif_neg hc]; symm; refine Finset.sum_eq_zero fun ω' _ => ?_
    by_cases hcond : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 i none = Function.update ω'.2.2 i none
    · rw [if_pos hcond]; have h21 : ω'.2.1 = ω.2.1 := hcond.2.1.symm
      simp only [h21, dif_neg hc, mul_zero]
    · rw [if_neg hcond, zero_mul]

set_option maxHeartbeats 2400000 in
theorem embReserveSlice_recHist (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hm : P.countA ≤ m) (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (last₀ : QIT.TensorPower (TC.Dat k × TC.Dat k) m) (h_g : TC.Dat k × TC.Dat k → ℂ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ)
    (rd : Fin P.L → SignedLDirRec des) (t : ℕ) :
    let w_sl : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ := fun r =>
      let sp := splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega) r
      if sp.2 = last₀ then
        ∑ last : QIT.TensorPower (TC.Dat k × TC.Dat k) m,
          starRingEnd ℂ (gaussQTensor m h_g last) *
            w ((splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega)).symm (sp.1, last))
      else 0
    embReserveSlice P m last₀ h_g (supA_dir_recHist P S des p h₀ θ m a M mask w_dir
        (supInitVec m (LC.basisInput S true) w) rd t) =
      supA_dir_recHist P S des p h₀ θ m a M mask w_dir
        (supInitVec m (LC.basisInput S true) w_sl) rd t := by
  classical
  intro w_sl; induction t with
  | zero => exact embReserveSlice_init P S m last₀ h_g w
  | succ t ih =>
    by_cases ht : t < P.L
    · let i : Fin P.L := ⟨t, ht⟩
      have hcomm_mid := embReserveSlice_comm_mid P m last₀ h_g i
      have hcomm_env := embReserveSlice_comm_env P m last₀ h_g i
      have hcomm_slot : ∀ u,
          (∀ ω, u ω ≠ 0 → (ω.2.1.2.1 : ℕ) ≤ countSideBefore P false i.1) →
          embReserveSlice P m last₀ h_g (supA_slots P S p h₀ θ m i *ᵥ u) =
            supA_slots P S p h₀ θ m i *ᵥ embReserveSlice P m last₀ h_g u := fun u hu => by
        funext ω
        have hstep_cnt : ∀ ω', supA_slots P S p h₀ θ m i ω ω' ≠ 0 →
            (ω'.2.1.2.1 : ℕ) = (ω.2.1.2.1 : ℕ) ∨
              (ω'.2.1.2.1.1 + 1 = ω.2.1.2.1.1 ∧ (ω'.2.1.2.1 : ℕ) < m) := fun ω' hs => by
          simp only [supA_slots, supSlotMatrix, Matrix.of_apply] at hs
          split_ifs at hs with h1 h2 h3 h4 h5 h6
          all_goals first
            | exact absurd rfl hs
            | (have hEq := congrArg (fun z : SupRem k m => z.1.1) ‹_›; dsimp at hEq; exact Or.inl hEq.symm)
            | (have hEq := congrArg (fun z : SupRem k m => z.1.1) ‹ω.2.1.2 = ⟨⟨ω'.2.1.2.1.1 + 1, _⟩, _⟩›
               dsimp at hEq; exact Or.inr ⟨hEq.symm, by omega⟩)
        have hslot_last : ∀ (x₁ x₂ : Fin D × P.Mem) (r₁ r₂ : LC.Ref k) (c₁ c₂ : Fin (m + 1))
            (hc₁ : (c₁ : ℕ) ≤ m) (hc₂ : (c₂ : ℕ) ≤ m)
            (f₁ : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₁ - m))
            (f₂ : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₂ - m))
            (l₁ l₂ : QIT.TensorPower (TC.Dat k × TC.Dat k) m)
            (κ₁ κ₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
            supA_slots P S p h₀ θ m i
              (x₁, (r₁, ⟨c₁, (splitLastEquiv (2 * m - c₁) m (by omega)).symm (f₁, l₁)⟩), κ₁)
              (x₂, (r₂, ⟨c₂, (splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, l₂)⟩), κ₂) =
            if l₁ = l₂ then
              supA_slots P S p h₀ θ m i
                (x₁, (r₁, ⟨c₁, (splitLastEquiv (2 * m - c₁) m (by omega)).symm (f₁, last₀)⟩), κ₁)
                (x₂, (r₂, ⟨c₂, (splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, last₀)⟩), κ₂)
            else 0 := by
          intro x₁ x₂ r₁ r₂ c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₂ κ₁ κ₂
          simp only [supA_slots, supSlotMatrix, Matrix.of_apply]
          have hsame_eq : ∀ (c₁' c₂' : Fin (m + 1)) (hc₁' : (c₁' : ℕ) ≤ m) (hc₂' : (c₂' : ℕ) ≤ m)
              (f₁' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₁' - m))
              (f₂' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₂' - m))
              (la lb : QIT.TensorPower (TC.Dat k × TC.Dat k) m),
              ((⟨c₁', (splitLastEquiv (2 * m - c₁') m (by omega)).symm (f₁', la)⟩ : SupRem k m) =
                ⟨c₂', (splitLastEquiv (2 * m - c₂') m (by omega)).symm (f₂', lb)⟩) ↔
              (c₁' = c₂' ∧ HEq f₁' f₂' ∧ la = lb) := by
            intro c₁' c₂' hc₁' hc₂' f₁' f₂' la lb
            constructor
            · intro h; have hc' : c₁' = c₂' := congrArg Sigma.fst h
              subst hc'
              have hr' := eq_of_heq (Sigma.mk.inj h).2
              have hp' := congrArg (splitLastEquiv (2 * m - c₁') m (by omega)) hr'
              simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at hp'
              exact ⟨rfl, heq_of_eq hp'.1, hp'.2⟩
            · rintro ⟨rfl, hf', rfl⟩; cases eq_of_heq hf'; rfl
          have hcons_eq : ∀ (c₁' c₂' : Fin (m + 1)) (hc₁' : (c₁' : ℕ) ≤ m) (hc₂' : (c₂' : ℕ) < m)
              (f₁' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₁' - m))
              (f₂' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₂' - m))
              (la lb : QIT.TensorPower (TC.Dat k × TC.Dat k) m),
              ((⟨c₁', (splitLastEquiv (2 * m - c₁') m (by omega)).symm (f₁', la)⟩ : SupRem k m) =
                ⟨⟨c₂'.1 + 1, by omega⟩,
                  (by omega : 2 * m - (c₂' : ℕ) - 1 = 2 * m - (c₂'.1 + 1)) ▸
                    (splitFirstEquiv k (2 * m - c₂') (by omega)
                      ((splitLastEquiv (2 * m - c₂') m (by omega)).symm (f₂', lb))).2⟩) ↔
              ((c₁' = ⟨c₂'.1 + 1, by omega⟩ ∧
                  HEq f₁' (splitLastEquiv (2 * m - (c₂'.1 + 1)) m (by omega)
                    ((by omega : 2 * m - (c₂' : ℕ) - 1 = 2 * m - (c₂'.1 + 1)) ▸
                      (splitFirstEquiv k (2 * m - c₂') (by omega)
                        ((splitLastEquiv (2 * m - c₂') m (by omega)).symm (f₂', lb))).2)).1) ∧ la = lb) := by
            intro c₁' c₂' hc₁' hc₂' f₁' f₂' la lb
            have hsp := splitLastEquiv_splitFirstEquiv (k := k) m c₂' hc₂'
              ((splitLastEquiv (2 * m - c₂') m (by omega)).symm (f₂', lb))
            constructor
            · intro h; have hc' : c₁' = ⟨c₂'.1 + 1, by omega⟩ := congrArg Sigma.fst h
              revert hc₁' f₁' h; rw [hc']; intro hc₁' f₁' h
              have hr' := eq_of_heq (Sigma.mk.inj h).2
              have hp' := congrArg (splitLastEquiv (2 * m - (c₂'.1 + 1)) m (by omega)) hr'
              simp only [Equiv.apply_symm_apply] at hp'
              have hl := congrArg Prod.snd hp'
              rw [hsp.1, Equiv.apply_symm_apply] at hl
              exact ⟨⟨rfl, heq_of_eq (congrArg Prod.fst hp')⟩, hl⟩
            · rintro ⟨⟨hc', hf'⟩, rfl⟩
              revert hc₁' f₁' hf'; rw [hc']; intro hc₁' f₁' hf'
              refine Sigma.ext rfl (heq_of_eq ?_)
              apply (splitLastEquiv (2 * m - (c₂'.1 + 1)) m (by omega)).injective
              rw [Equiv.apply_symm_apply]
              exact Prod.ext (eq_of_heq hf') (by rw [hsp.1, Equiv.apply_symm_apply])
          by_cases hbase : x₁.2 = x₂.2 ∧ r₁ = r₂ ∧ κ₂ i = none ∧ Function.update κ₁ i none = Function.update κ₂ i none
          · simp only [if_pos hbase]
            by_cases hpf : P.pattern i = false
            · simp only [ne_eq, hpf, not_true_eq_false, if_false]
              by_cases hc₂' : (c₂ : ℕ) < m
              · rw [dif_pos hc₂', dif_pos hc₂']
                by_cases hsame : c₁ = c₂ ∧ HEq f₁ f₂
                · by_cases hl : l₁ = l₂
                  · rw [if_pos ((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₂).2 ⟨hsame.1, hsame.2, hl⟩), if_pos hl,
                        if_pos ((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ last₀ last₀).2 ⟨hsame.1, hsame.2, rfl⟩)]
                  · rw [if_neg (fun h => hl ((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₂).1 h).2.2), if_neg hl]
                    have hnc : ∀ (la lb : QIT.TensorPower (TC.Dat k × TC.Dat k) m),
                        ¬ ((⟨c₁, (splitLastEquiv (2 * m - c₁) m (by omega)).symm (f₁, la)⟩ : SupRem k m) =
                        ⟨⟨c₂.1 + 1, by omega⟩, (by omega : 2 * m - (c₂ : ℕ) - 1 = 2 * m - (c₂.1 + 1)) ▸
                          (splitFirstEquiv k (2 * m - c₂) (by omega)
                            ((splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, lb))).2⟩) := fun la lb h => by
                      have := congrArg (fun z : SupRem k m => z.1.1) h; dsimp at this; rw [hsame.1] at this; omega
                    rw [if_neg (hnc l₁ l₂)]
                · rw [if_neg (fun h => hsame ⟨((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₂).1 h).1, ((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₂).1 h).2.1⟩)]
                  by_cases hl : l₁ = l₂
                  · subst hl; rw [if_pos rfl,
                      if_neg (fun h => hsame ⟨((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ last₀ last₀).1 h).1, ((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ last₀ last₀).1 h).2.1⟩)]
                    have hsp_l := (splitLastEquiv_splitFirstEquiv (k := k) m c₂ hc₂'
                      ((splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, l₁))).2 last₀
                    have hfirst_eq : (splitFirstEquiv k (2 * m - c₂) (by omega)
                        ((splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, l₁))).1 =
                      (splitFirstEquiv k (2 * m - c₂) (by omega)
                        ((splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, last₀))).1 := by
                      simpa [Equiv.symm_apply_apply] using hsp_l.1.symm
                    have hsec_eq : (splitLastEquiv (2 * m - (c₂.1 + 1)) m (by omega)
                        ((by omega : 2 * m - (c₂ : ℕ) - 1 = 2 * m - (c₂.1 + 1)) ▸
                          (splitFirstEquiv k (2 * m - c₂) (by omega)
                            ((splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, l₁))).2)).1 =
                      (splitLastEquiv (2 * m - (c₂.1 + 1)) m (by omega)
                        ((by omega : 2 * m - (c₂ : ℕ) - 1 = 2 * m - (c₂.1 + 1)) ▸
                          (splitFirstEquiv k (2 * m - c₂) (by omega)
                            ((splitLastEquiv (2 * m - c₂) m (by omega)).symm (f₂, last₀))).2)).1 := by
                      have h2' := hsp_l.2
                      have h1' := congrArg (fun r => (splitLastEquiv (2 * m - (c₂.1 + 1)) m (by omega) r).1) h2'
                      simpa [Equiv.apply_symm_apply] using h1'
                    rw [if_congr (hcons_eq c₁ c₂ hc₁ hc₂' f₁ f₂ l₁ l₁) rfl rfl,
                      if_congr (hcons_eq c₁ c₂ hc₁ hc₂' f₁ f₂ last₀ last₀) rfl rfl, hsec_eq]
                    simp only [and_true, hfirst_eq]
                  · rw [if_neg hl, if_neg (fun h => hl ((hcons_eq c₁ c₂ hc₁ hc₂' f₁ f₂ l₁ l₂).1 h).2)]
              · rw [dif_neg hc₂', dif_neg hc₂']
                by_cases hl : l₁ = l₂
                · subst hl; rw [if_pos rfl, if_congr (hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₁) rfl rfl,
                    if_congr (hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ last₀ last₀) rfl rfl]
                  by_cases hcf : c₁ = c₂ ∧ HEq f₁ f₂ <;> simp [hcf]
                · rw [if_neg hl, if_neg (fun h => hl ((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₂).1 h).2.2)]
            · rw [if_pos hpf]
              by_cases hl : l₁ = l₂
              · subst hl; rw [if_pos rfl, if_congr (hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₁) rfl rfl,
                  if_congr (hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ last₀ last₀) rfl rfl]
                by_cases hcf : c₁ = c₂ ∧ HEq f₁ f₂ <;> simp [hcf, hpf]
              · rw [if_neg hl, if_neg (fun h => hl ((hsame_eq c₁ c₂ hc₁ hc₂ f₁ f₂ l₁ l₂).1 h).2.2)]
          · simp [hbase]
        simp only [embReserveSlice, Matrix.mulVec, dotProduct]
        by_cases hc : (ω.2.1.2.1 : ℕ) ≤ m
        · rw [dif_pos hc]; split_ifs with hlast
          · let sp := splitLastEquiv (c := TC.Dat k) (2 * m - ω.2.1.2.1) m (by omega) ω.2.1.2.2
            have hsum_split : ∀ (F : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
                (∀ ω', F ω' ≠ 0 → (ω'.2.1.2.1 : ℕ) ≤ m) →
                ∑ ω', F ω' = ∑ x' : Fin D × P.Mem, ∑ r' : LC.Ref k, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                  ∑ c' : Fin (m + 1), if hc' : (c' : ℕ) ≤ m then
                    ∑ f' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c' - m),
                      ∑ l' : QIT.TensorPower (TC.Dat k × TC.Dat k) m,
                        F (x', (r', ⟨c', (splitLastEquiv (2 * m - c') m (by omega)).symm (f', l')⟩), κ')
                  else 0 := fun F hF => by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x' _ => ?_
              rw [Fintype.sum_prod_type]
              calc ∑ rs', ∑ κ', F (x', rs', κ')
                  = ∑ r', ∑ s', ∑ κ', F (x', (r', s'), κ') := Fintype.sum_prod_type _
                _ = ∑ r', ∑ κ', ∑ s', F (x', (r', s'), κ') := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun κ' _ => by
                    rw [Fintype.sum_sigma]
                    refine Finset.sum_congr rfl fun c' _ => ?_
                    by_cases hc' : (c' : ℕ) ≤ m
                    · rw [dif_pos hc', ← Equiv.sum_comp (splitLastEquiv (2 * m - c') m (by omega)).symm, Fintype.sum_prod_type]
                    · rw [dif_neg hc']; exact Finset.sum_eq_zero fun rem' _ => by
                        by_contra hne; exact hc' (hF _ hne)
            have hL_eq : ∀ last,
                ∑ ω', supA_slots P S p h₀ θ m i
                  (ω.1, (ω.2.1.1, ⟨ω.2.1.2.1, (splitLastEquiv (2 * m - ω.2.1.2.1) m (by omega)).symm (sp.1, last)⟩), ω.2.2) ω' * u ω' =
                ∑ x', ∑ r', ∑ κ', ∑ c' : Fin (m + 1), if hc' : (c' : ℕ) ≤ m then
                  ∑ f', supA_slots P S p h₀ θ m i ω
                      (x', (r', ⟨c', (splitLastEquiv (2 * m - c') m (by omega)).symm (f', last₀)⟩), κ') *
                    u (x', (r', ⟨c', (splitLastEquiv (2 * m - c') m (by omega)).symm (f', last)⟩), κ')
                else 0 := fun last => by
              rw [hsum_split _ fun ω' hne => (hu ω' (right_ne_zero_of_mul hne)).trans
                ((Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans hm)]
              refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun r' _ =>
                Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun c' _ => ?_
              by_cases hc' : (c' : ℕ) ≤ m
              · rw [dif_pos hc', dif_pos hc']; refine Finset.sum_congr rfl fun f' _ => ?_
                rw [Finset.sum_eq_single last]
                · rw [hslot_last ω.1 x' ω.2.1.1 r' ω.2.1.2.1 c' hc hc' sp.1 f' last last ω.2.2 κ', if_pos rfl]
                  have hω_eq : (ω.1, (ω.2.1.1, ⟨ω.2.1.2.1, (splitLastEquiv (2 * m - ω.2.1.2.1) m (by omega)).symm (sp.1, last₀)⟩), ω.2.2) = ω := by
                    rcases ω with ⟨x, ⟨r, ⟨c, rem⟩⟩, κ⟩; dsimp only [sp] at hlast ⊢
                    rw [← hlast, Equiv.symm_apply_apply]
                  rw [hω_eq]
                · intro l' _ hl'
                  rw [hslot_last ω.1 x' ω.2.1.1 r' ω.2.1.2.1 c' hc hc' sp.1 f' last l' ω.2.2 κ', if_neg (Ne.symm hl'), zero_mul]
                · intro hm'; exact absurd (Finset.mem_univ _) hm'
              · rw [dif_neg hc', dif_neg hc']
            refine (Finset.sum_congr rfl fun last _ => congrArg (_ * ·) (hL_eq last)).trans ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have hR_eq : ∑ ω', (if hc' : (ω'.2.1.2.1 : ℕ) ≤ m then
                  if (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 = last₀ then
                    supA_slots P S p h₀ θ m i ω ω' *
                      ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
                        u (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega)).symm
                          ((splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).1, last)⟩), ω'.2.2)
                  else 0 else 0) =
                ∑ x', ∑ r', ∑ κ', ∑ c' : Fin (m + 1), if hc' : (c' : ℕ) ≤ m then
                  ∑ f', supA_slots P S p h₀ θ m i ω
                      (x', (r', ⟨c', (splitLastEquiv (2 * m - c') m (by omega)).symm (f', last₀)⟩), κ') *
                    ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
                      u (x', (r', ⟨c', (splitLastEquiv (2 * m - c') m (by omega)).symm (f', last)⟩), κ')
                else 0 := by
              rw [hsum_split _ fun ω' hne => by by_contra h; rw [dif_neg h] at hne; exact hne rfl]
              refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun r' _ =>
                Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun c' _ => ?_
              by_cases hc' : (c' : ℕ) ≤ m
              · rw [dif_pos hc', dif_pos hc']; refine Finset.sum_congr rfl fun f' _ => ?_
                rw [Finset.sum_eq_single last₀]
                · simp [Equiv.apply_symm_apply, hc']
                · intro l' _ hl'; simp [Equiv.apply_symm_apply, hc', hl']
                · intro hm'; exact absurd (Finset.mem_univ _) hm'
              · rw [dif_neg hc', dif_neg hc']
            have hR_rw : ∑ ω', supA_slots P S p h₀ θ m i ω ω' *
                  (if hc' : (ω'.2.1.2.1 : ℕ) ≤ m then
                    if (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 = last₀ then
                      ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
                        u (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega)).symm
                          ((splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).1, last)⟩), ω'.2.2)
                    else 0 else 0) =
                ∑ ω', (if hc' : (ω'.2.1.2.1 : ℕ) ≤ m then
                  if (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 = last₀ then
                    supA_slots P S p h₀ θ m i ω ω' *
                      ∑ last, starRingEnd ℂ (gaussQTensor m h_g last) *
                        u (ω'.1, (ω'.2.1.1, ⟨ω'.2.1.2.1, (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega)).symm
                          ((splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).1, last)⟩), ω'.2.2)
                  else 0 else 0) :=
              Finset.sum_congr rfl fun ω' _ => by
                by_cases h1 : (ω'.2.1.2.1 : ℕ) ≤ m
                · rw [dif_pos h1, dif_pos h1]
                  by_cases h2 : (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 = last₀
                  · rw [if_pos h2, if_pos h2]
                  · rw [if_neg h2, if_neg h2, mul_zero]
                · rw [dif_neg h1, dif_neg h1, mul_zero]
            rw [hR_rw, hR_eq]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun κ' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ => ?_
            by_cases hc' : (c' : ℕ) ≤ m
            · simp_rw [dif_pos hc', Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun last _ => by ring
            · simp [dif_neg hc']
          · symm; refine Finset.sum_eq_zero fun ω' _ => ?_
            by_cases hs : supA_slots P S p h₀ θ m i ω ω' = 0
            · simp [hs]
            · rcases hstep_cnt ω' hs with heq | ⟨hnext, hlt⟩
              · have hc' : (ω'.2.1.2.1 : ℕ) ≤ m := by omega
                have hsame : ω'.2.1.2 = ω.2.1.2 := by
                  simp only [supA_slots, supSlotMatrix, Matrix.of_apply] at hs
                  split_ifs at hs
                  all_goals first
                    | exact absurd rfl hs
                    | assumption
                    | exact (‹ω.2.1.2 = ω'.2.1.2›).symm
                    | (have hEq := congrArg (fun z : SupRem k m => z.1.1) ‹ω.2.1.2 = ⟨⟨ω'.2.1.2.1.1 + 1, _⟩, _⟩›; dsimp at hEq; omega)
                have h2eq : (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 =
                    (splitLastEquiv (2 * m - ω.2.1.2.1) m (by omega) ω.2.1.2.2).2 := by
                  rcases ω with ⟨xω, ⟨rω, sω⟩, κω⟩; rcases ω' with ⟨xω', ⟨rω', sω'⟩, κω'⟩
                  dsimp only at hsame ⊢; subst hsame; rfl
                rw [dif_pos hc', if_neg (by rwa [h2eq]), mul_zero]
              · have hc' : (ω'.2.1.2.1 : ℕ) ≤ m := hlt.le
                have hsp := splitLastEquiv_splitFirstEquiv (k := k) m ω'.2.1.2.1 hlt ω'.2.1.2.2
                have h2eq : (splitLastEquiv (2 * m - ω'.2.1.2.1) m (by omega) ω'.2.1.2.2).2 =
                    (splitLastEquiv (2 * m - ω.2.1.2.1) m (by omega) ω.2.1.2.2).2 := by
                  simp only [supA_slots, supSlotMatrix, Matrix.of_apply] at hs
                  split_ifs at hs
                  all_goals try exact absurd rfl hs
                  all_goals try (exfalso; have hEq := congrArg (fun z : SupRem k m => z.1.1) ‹ω.2.1.2 = ω'.2.1.2›; dsimp at hEq; omega)
                  have hcons_ω : ω.2.1.2 = ⟨⟨ω'.2.1.2.1.1 + 1, by omega⟩,
                      (by omega : 2 * m - (ω'.2.1.2.1 : ℕ) - 1 = 2 * m - (ω'.2.1.2.1.1 + 1)) ▸
                        (splitFirstEquiv k (2 * m - ω'.2.1.2.1) (by omega) ω'.2.1.2.2).2⟩ := by assumption
                  have hfst : (⟨ω'.2.1.2.1.1 + 1, by omega⟩ : Fin (m + 1)) = ω.2.1.2.1 := Fin.ext hnext
                  have hcast_s2 : ∀ (c₁ c₂ : Fin (m + 1)) (hcf : c₁ = c₂) (hc₁ : (c₁ : ℕ) ≤ m) (hc₂ : (c₂ : ℕ) ≤ m)
                      (r₁ : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₁))
                      (r₂ : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c₂)),
                      HEq r₁ r₂ →
                      (splitLastEquiv (2 * m - c₁) m (by omega) r₁).2 =
                        (splitLastEquiv (2 * m - c₂) m (by omega) r₂).2 := fun _ _ hcf _ _ _ _ hr => by
                    subst hcf; cases hr; rfl
                  rw [← hcast_s2 _ _ hfst (by omega) hc _ _ (Sigma.mk.inj hcons_ω).2.symm, hsp.1]
                simp [dif_pos hc', h2eq, hlast]
        · rw [dif_neg hc]; symm; refine Finset.sum_eq_zero fun ω' _ => ?_
          by_cases hs : supA_slots P S p h₀ θ m i ω ω' = 0
          · simp [hs]
          · rcases hstep_cnt ω' hs with heq | ⟨hnext, hlt⟩
            · simp [dif_neg (by omega : ¬ (ω'.2.1.2.1 : ℕ) ≤ m)]
            · omega
      dsimp only [supA_dir_recHist]
      rw [LC.historyWith_succ P _ _ ht, LC.historyWith_succ P _ _ ht]
      simp only [← Matrix.mulVec_mulVec]
      rw [hcomm_mid, hcomm_env]
      congr 1; congr 1
      refine (hcomm_slot _ (fun ω hne =>
          (supA_dir_recHist_inv P S des p h₀ θ m a M mask w_dir (supInitVec m (LC.basisInput S true) w)
            (fun x => by
              dsimp only [supInitVec]
              by_cases h0 : x.2.2.1 = ⟨0, Nat.succ_pos m⟩
              · exact Or.inl h0
              · exact Or.inr (dif_neg h0)) rd t ω hne).1)).trans ?_
      rw [ih]; rfl
    · unfold supA_dir_recHist
      rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht),
        LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
      exact ih

def extPrefixRec {L : ℕ} {des : Design (TC.Dat k)} (i : Fin L)
    (p : PrefixSeq (fun _ : Fin L => SignedLDirRec des) i) : Fin L → SignedLDirRec des :=
  fun j => if hj : j.1 < i.1 then p ⟨j.1, hj⟩ else .discard

set_option maxHeartbeats 800000 in
theorem supA_dir_init_norm_eq (S : TC.Sectors k D) (m : ℕ)
    (g h_g : TC.Dat k × TC.Dat k → ℂ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ)
    (last₀ : QIT.TensorPower (TC.Dat k × TC.Dat k) m)
    (hw_eq : w = ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * m) *ᵥ
      (supplySqrt (c := TC.Dat k) (2 * m) *ᵥ gaussQ (2 * m) g)) :
    let w_sl : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ := fun r =>
      let sp := splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega) r
      if sp.2 = last₀ then
        ∑ last : QIT.TensorPower (TC.Dat k × TC.Dat k) m,
          starRingEnd ℂ (gaussQTensor m h_g last) *
            w ((splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega)).symm (sp.1, last))
      else 0
    ∑ x, ‖supInitVec m (LC.basisInput S true) w_sl x‖ ^ 2 =
      reserveDensitySupply (c := TC.Dat k) m g h_g := by
  intro w_sl
  have hbasis : ∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2 = 1 :=
    LC.basisInput_norm S true
  have hsup_eq : ∑ x, ‖supInitVec m (LC.basisInput S true) w_sl x‖ ^ 2 =
      (∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2) * ∑ r, ‖w_sl r‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ x : Fin 2 × Fin D, ∑ rs : LC.Ref k × SupRem k m,
            ‖supInitVec m (LC.basisInput S true) w_sl (x, rs)‖ ^ 2
        = ∑ x : Fin 2 × Fin D, ∑ r : LC.Ref k, ∑ s : SupRem k m,
            ‖supInitVec m (LC.basisInput S true) w_sl (x, (r, s))‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      _ = ∑ y : (Fin 2 × Fin D) × LC.Ref k, ∑ s : SupRem k m,
            ‖supInitVec m (LC.basisInput S true) w_sl (y.1, (y.2, s))‖ ^ 2 := by
          let F (x : Fin 2 × Fin D) (r : LC.Ref k) : ℝ :=
            ∑ s : SupRem k m, ‖supInitVec m (LC.basisInput S true) w_sl (x, (r, s))‖ ^ 2
          exact (Fintype.sum_prod_type (fun y : (Fin 2 × Fin D) × LC.Ref k => F y.1 y.2)).symm
      _ = ∑ y : (Fin 2 × Fin D) × LC.Ref k, ∑ r, ‖LC.basisInput S true y‖ ^ 2 * ‖w_sl r‖ ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
          · simp [supInitVec, mul_pow]
          · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp [supInitVec]; intro h; exact absurd h hc
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
      _ = (∑ y : (Fin 2 × Fin D) × LC.Ref k, ‖LC.basisInput S true y‖ ^ 2) * ∑ r, ‖w_sl r‖ ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hsup_eq, hbasis, one_mul, ← Equiv.sum_comp (splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega)).symm,
    Fintype.sum_prod_type]
  have hRHS : reserveDensitySupply (c := TC.Dat k) m g h_g =
      ∑ f : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - m),
        ‖∑ v, starRingEnd ℂ (gaussQTensor m h_g v) *
          supplyVec2m m g ((), (splitLastEquiv (2 * m) m (by omega)).symm (f, v))‖ ^ 2 := by
    unfold reserveDensitySupply reserveDensity1 reserveSlice
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [hRHS]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single last₀]
  · simp [w_sl, Equiv.apply_symm_apply, supplyVec2m, hw_eq]
  · intro l _ hl; simp [w_sl, Equiv.apply_symm_apply, hl]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'

set_option maxHeartbeats 4000000 in
theorem supA_dir_reserveDensity_sum_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : P.countA ≤ m)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    {M : CMatrix (TC.Dat k)} (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ 1)
    (mask : Fin P.L → Bool) {w_dir : TC.Dat k → ℂ} (hw_dir : star w_dir ⬝ᵥ w_dir = 1)
    (g h_g : TC.Dat k × TC.Dat k → ℂ) (i : Fin P.L) :
    let w := ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * m) *ᵥ
      (supplySqrt (c := TC.Dat k) (2 * m) *ᵥ gaussQ (2 * m) g)
    let ψ_pre (pr : PrefixSeq (fun _ : Fin P.L => SignedLDirRec des) i) (c : Fin m) :
        ((Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
          QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c) → ℂ :=
      fun q => supA_dir_recHist P S des p h₀ θ m a M mask w_dir
        (supInitVec m (LC.basisInput S true) w) (extPrefixRec i pr) i.1
        (q.1.1, (q.1.2.1, ⟨⟨c.1, by omega⟩, q.2⟩), q.1.2.2)
    ∑ pr : PrefixSeq (fun _ : Fin P.L => SignedLDirRec des) i,
        reserveDensity (ψ_pre pr) h_g ≤
      reserveDensitySupply (c := TC.Dat k) m g h_g := by
  intro w ψ_pre
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  let last₀ : QIT.TensorPower (TC.Dat k × TC.Dat k) m :=
    (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) m).symm fun _ => (default, default)
  let w_sl : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ := fun r =>
    let sp := splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega) r
    if sp.2 = last₀ then
      ∑ last : QIT.TensorPower (TC.Dat k × TC.Dat k) m,
        starRingEnd ℂ (gaussQTensor m h_g last) *
          w ((splitLastEquiv (c := TC.Dat k) (2 * m) m (by omega)).symm (sp.1, last))
    else 0
  have hterm : ∀ pr : PrefixSeq (fun _ : Fin P.L => SignedLDirRec des) i,
      reserveDensity (ψ_pre pr) h_g ≤
        ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir
          (supInitVec m (LC.basisInput S true) w_sl) (extPrefixRec i pr) i.1 ω‖ ^ 2 := fun pr => by
    rw [← embReserveSlice_recHist P S des p h₀ θ m hm a M mask w_dir last₀ h_g w (extPrefixRec i pr) i.1]
    set v := supA_dir_recHist P S des p h₀ θ m a M mask w_dir
      (supInitVec m (LC.basisInput S true) w) (extPrefixRec i pr) i.1
    calc reserveDensity (ψ_pre pr) h_g
        = ∑ c : Fin m, ∑ x : (Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ∑ f : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - m),
              ‖embReserveSlice P m last₀ h_g v
                (x.1, (x.2.1, ⟨⟨c.1, by omega⟩,
                  (splitLastEquiv (2 * m - c) m (by omega)).symm (f, last₀)⟩), x.2.2)‖ ^ 2 := by
          unfold reserveDensity reserveDensity1 reserveSlice
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => ?_
          have hcm : (⟨c.1, by omega⟩ : Fin (m + 1)).1 ≤ m := by omega
          dsimp only [embReserveSlice, ψ_pre]
          rw [dif_pos hcm]
          simp only [Equiv.apply_symm_apply, if_true, v]
      _ ≤ ∑ ω, ‖embReserveSlice P m last₀ h_g v ω‖ ^ 2 := by
          let emb : (Σ c : Fin m, ((Fin D × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ×
              QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c - m)) →
              LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) :=
            fun q => (q.2.1.1, (q.2.1.2.1, ⟨⟨q.1.1, by omega⟩,
              (splitLastEquiv (2 * m - q.1) m (by omega)).symm (q.2.2, last₀)⟩), q.2.1.2.2)
          have hinj : Function.Injective emb := by
            rintro ⟨c₁, ⟨⟨x₁, r₁, κ₁⟩, f₁⟩⟩ ⟨c₂, ⟨⟨x₂, r₂, κ₂⟩, f₂⟩⟩ h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun z => z.2.1.1) h
            have h3 := congrArg (fun z => z.2.2) h
            have h4 := congrArg (fun z => z.2.1.2) h
            have hc' : c₁ = c₂ := Fin.ext (congrArg (fun z : SupRem k m => z.1.1) h4)
            subst hc'; subst h1; subst h2; subst h3
            have hf' : f₁ = f₂ := by
              have := eq_of_heq (Sigma.mk.inj h4).2
              exact congrArg Prod.fst ((splitLastEquiv (2 * m - c₁) m (by omega)).symm.injective this)
            subst hf'; rfl
          calc ∑ c : Fin m, ∑ x, ∑ f, ‖embReserveSlice P m last₀ h_g v (emb ⟨c, (x, f)⟩)‖ ^ 2
              = ∑ q ∈ Finset.univ.image emb, ‖embReserveSlice P m last₀ h_g v q‖ ^ 2 := by
                rw [Finset.sum_image fun _ _ _ _ h => hinj h]
                simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
            _ ≤ ∑ ω, ‖embReserveSlice P m last₀ h_g v ω‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hsum_eq : ∀ t : ℕ, t ≤ i.1 →
      ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, t ≤ j.1 → rd j = .discard),
        ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir
          (supInitVec m (LC.basisInput S true) w_sl) rd t ω‖ ^ 2 =
      ∑ x, ‖supInitVec m (LC.basisInput S true) w_sl x‖ ^ 2 := by
    intro t; induction t with
    | zero =>
      intro _; rw [Finset.sum_eq_single (fun _ => .discard)]
      · simp only [supA_dir_recHist, LC.historyWith_zero]
        have hC : ((∑ ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
              ‖LC.initVec P (LC.Lab2 k) (LC.Lab2 k) (supInitVec m (LC.basisInput S true) w_sl) ω‖ ^ 2 : ℝ) : ℂ) =
            ((∑ x, ‖supInitVec m (LC.basisInput S true) w_sl x‖ ^ 2 : ℝ) : ℂ) := by
          simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul']
          simp only [LC.initVec]
          rw [Fintype.sum_prod_type]
          have h1 : ∀ (x : Fin D × P.Mem) (r : LC.Ref k × SupRem k m),
              ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                (starRingEnd ℂ) (if κ = TC.Env.blank then ∑ j, P.pre x j * supInitVec m (LC.basisInput S true) w_sl (j, r) else 0) *
                  (if κ = TC.Env.blank then ∑ j, P.pre x j * supInitVec m (LC.basisInput S true) w_sl (j, r) else 0) =
                (starRingEnd ℂ) (∑ j, P.pre x j * supInitVec m (LC.basisInput S true) w_sl (j, r)) *
                  (∑ j, P.pre x j * supInitVec m (LC.basisInput S true) w_sl (j, r)) := fun x r => by
            rw [Finset.sum_eq_single TC.Env.blank]; · simp
            · intro κ _ hκ; simp [hκ]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          trans ∑ x : Fin D × P.Mem, ∑ r : LC.Ref k × SupRem k m,
              (starRingEnd ℂ) (∑ j, P.pre x j * supInitVec m (LC.basisInput S true) w_sl (j, r)) *
                (∑ j, P.pre x j * supInitVec m (LC.basisInput S true) w_sl (j, r))
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun r _ => h1 x r
          rw [Finset.sum_comm, Fintype.sum_prod_type_right (f := fun a : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) =>
            (starRingEnd ℂ) (supInitVec m (LC.basisInput S true) w_sl a) * supInitVec m (LC.basisInput S true) w_sl a)]
          refine Finset.sum_congr rfl fun r _ => ?_
          let vr : Fin 2 × Fin D → ℂ := fun j => supInitVec m (LC.basisInput S true) w_sl (j, r)
          have hdot := congrArg (fun M : Matrix (Fin 2 × Fin D) (Fin 2 × Fin D) ℂ => star vr ⬝ᵥ (M *ᵥ vr)) P.pre_iso
          dsimp only at hdot
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.one_mulVec] at hdot
          exact hdot
        exact_mod_cast hC
      · intro rd hrd hne; exfalso; apply hne; funext j; exact (Finset.mem_filter.mp hrd).2 j (Nat.zero_le _)
      · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
    | succ t ih =>
      intro ht; have htl : t < P.L := lt_of_lt_of_le (Nat.lt_succ_self t) (ht.trans i.2.le)
      let j₀ : Fin P.L := ⟨t, htl⟩
      let S_prev := Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, t ≤ j.1 → rd j = .discard)
      let S_curr := Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, t + 1 ≤ j.1 → rd j = .discard)
      have hbij : ∑ rd ∈ S_curr, ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir (supInitVec m (LC.basisInput S true) w_sl) rd (t + 1) ω‖ ^ 2 =
          ∑ rd ∈ S_prev, ∑ x : SignedLDirRec des,
            ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir (supInitVec m (LC.basisInput S true) w_sl) (Function.update rd j₀ x) (t + 1) ω‖ ^ 2 := by
        rw [← Finset.sum_product' (s := S_prev) (t := Finset.univ)]
        refine Finset.sum_bij (fun rd _ => (Function.update rd j₀ SignedLDirRec.discard, rd j₀)) ?_ ?_ ?_ ?_
        · intro rd hrd; exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
            by_cases hji : j = j₀
            · subst hji; dsimp only; rw [Function.update_self]
            · dsimp only; rw [Function.update_of_ne hji]
              have hjv : j.1 ≠ t := fun h => hji (Fin.ext h)
              exact (Finset.mem_filter.mp hrd).2 j (by omega)⟩, Finset.mem_univ _⟩
        · intro rd₁ _ rd₂ _ he
          have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
          funext j; by_cases hj : j = j₀
          · subst hj; exact h2
          · simpa [hj] using congrFun h1 j
        · intro ⟨rd, x⟩ h; refine ⟨Function.update rd j₀ x, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by
            have hne : j ≠ j₀ := fun he => by have := congrArg Fin.val he; dsimp [j₀] at this; omega
            rw [Function.update_of_ne hne]; exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2 j (by omega)⟩, ?_⟩
          refine Prod.ext (funext fun j => ?_) (by simp)
          by_cases hj : j = j₀
          · subst hj; dsimp only; rw [Function.update_self]; exact ((Finset.mem_filter.mp (Finset.mem_product.mp h).1).2 j₀ le_rfl).symm
          · simp [hj]
        · intro rd _; simp only [Function.update_idem, Function.update_eq_self]
      rw [hbij]
      trans ∑ rd ∈ S_prev, ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir (supInitVec m (LC.basisInput S true) w_sl) rd t ω‖ ^ 2
      · exact Finset.sum_congr rfl fun rd _ =>
          supA_dir_sum_norm_succ P S des p h₀ θ m hp hm a ha hlam0 hlam8 hbd hM hM_norm mask hw_dir
            (supInitVec m (LC.basisInput S true) w_sl)
            (fun x => by
              dsimp only [supInitVec]
              by_cases h0 : x.2.2.1 = ⟨0, Nat.succ_pos m⟩
              · exact Or.inl h0
              · exact Or.inr (dif_neg h0))
            j₀ rd
      · exact ih (by omega)
  have hinit_eq : ∑ x, ‖supInitVec m (LC.basisInput S true) w_sl x‖ ^ 2 =
      reserveDensitySupply (c := TC.Dat k) m g h_g :=
    supA_dir_init_norm_eq S m g h_g w last₀ rfl
  have hemb_img : ∑ pr : PrefixSeq (fun _ : Fin P.L => SignedLDirRec des) i,
        ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir
          (supInitVec m (LC.basisInput S true) w_sl) (extPrefixRec i pr) i.1 ω‖ ^ 2 =
      ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → SignedLDirRec des => ∀ j : Fin P.L, i.1 ≤ j.1 → rd j = .discard),
        ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir
          (supInitVec m (LC.basisInput S true) w_sl) rd i.1 ω‖ ^ 2 := by
    refine Finset.sum_bij (fun pr _ => extPrefixRec i pr) ?_ ?_ ?_ ?_
    · intro pr _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj => by simp [extPrefixRec, not_lt.mpr hj]⟩
    · intro p₁ _ p₂ _ he; funext j; simpa [extPrefixRec, j.2] using congrFun he ⟨j.1, lt_trans j.2 i.2⟩
    · intro rd hrd; refine ⟨restrictPrefix i rd, Finset.mem_univ _, funext fun j => ?_⟩
      by_cases hj : j.1 < i.1
      · simp [extPrefixRec, hj, restrictPrefix]
      · simp [extPrefixRec, hj, (Finset.mem_filter.mp hrd).2 j (not_lt.mp hj)]
    · intro _ _; rfl
  exact (Finset.sum_le_sum fun pr _ => hterm pr).trans_eq (hemb_img.trans ((hsum_eq i.1 le_rfl).trans hinit_eq))

/-! ### Piece B: Continuous `gaussNu2` reduction, `ReserveDirCoupling`, and `goodPart` bound -/

theorem continuous_supplyM_uva {c : Type} [Fintype c] [DecidableEq c] :
    Continuous (supplyM (c := c)) := by
  have hD : Continuous (gaussD (c := c)) := continuous_matrix fun i j => by
    simp only [gaussD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact continuous_finsetSum _ fun α _ => (continuous_apply (i, α)).mul (continuous_star.comp (continuous_apply (j, α)))
  have htr : Continuous fun g : c × c → ℂ => (gaussD g).trace :=
    continuous_finsetSum _ fun i _ => (continuous_apply_apply i i).comp hD
  refine continuous_matrix fun i j => ?_
  simp only [supplyM, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  exact continuous_const.mul (((continuous_apply_apply i j).comp hD).sub ((continuous_const.mul htr).mul continuous_const))

theorem continuous_normSupplyM_uva {c : Type} [Fintype c] [DecidableEq c] :
    Continuous (normSupplyM (c := c)) := by
  refine continuous_matrix fun i j => ?_
  simp only [normSupplyM, Matrix.smul_apply, smul_eq_mul]
  have hn : Continuous fun g : c × c → ℂ => max (1 : ℝ) ‖supplyM g‖ :=
    continuous_const.max continuous_supplyM_uva.norm
  have hinv : Continuous fun g : c × c → ℂ => ((max (1 : ℝ) ‖supplyM g‖)⁻¹ : ℝ) :=
    hn.inv₀ fun g => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact (Complex.continuous_ofReal.comp hinv).mul ((continuous_apply_apply i j).comp continuous_supplyM_uva)

theorem continuous_signedLStepKraus_normSupplyM_uva {L : ℕ}
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    (mask : Fin L → Bool) (s : Fin L) (r : SampleSeq L des) (x : SignedLRec des) :
    Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
      signedLStepKraus des pat a (normSupplyM g) mask s r x := by
  cases x with
  | sampled _ _ => exact continuous_const
  | discard => dsimp only [signedLStepKraus]; split_ifs <;> exact continuous_const
  | survive b f =>
    dsimp only [signedLStepKraus]
    split_ifs
    · have hα : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          signedAlpha des pat a (normSupplyM g) s r := by
        unfold signedAlpha Ui calibU
        refine continuous_const.smul (continuous_const.smul ?_)
        exact continuous_matrix fun i j => by
          simp only [Matrix.mul_apply]
          exact continuous_finsetSum _ fun l _ =>
            (continuous_finsetSum _ fun m _ =>
              continuous_const.mul ((continuous_apply_apply m l).comp continuous_normSupplyM_uva)).mul continuous_const
      have harg : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          ((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) •
            signedAlpha des pat a (normSupplyM g) s r) :=
        continuous_const.smul (continuous_const.add (continuous_const.smul hα))
      have hpsd : ∀ g : TC.Dat k × TC.Dat k → ℂ,
          (((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) •
            signedAlpha des pat a (normSupplyM g) s r)).PosSemidef := fun g =>
        have hM := normSupplyM_isHermitian g
        have hMn := norm_normSupplyM_le_one g
        have hαH := signedAlpha_isHermitian des pat a hM s r
        have hαN := norm_signedAlpha_le_one des pat a ha hlam0 hlam8 hbd hMn s r
        have hpm := neg_smul_one_le_of_norm_le hαH hαN
        have hpos1 : (1 + (LC.flowSign b : ℂ) • signedAlpha des pat a (normSupplyM g) s r).PosSemidef := by
          fin_cases b
          · simp only [Fin.zero_eta, LC.flowSign_zero, Complex.ofReal_one, one_smul]
            have h := Matrix.le_iff.mp hpm.1
            rw [show (1 : CMatrix (TC.Dat k)) + signedAlpha des pat a (normSupplyM g) s r =
                signedAlpha des pat a (normSupplyM g) s r - (-1 : ℂ) • 1 by
              simp [sub_eq_add_neg, add_comm]]
            simpa only [neg_smul, one_smul] using h
          · simp only [Fin.mk_one, LC.flowSign_one, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
            have h := Matrix.le_iff.mp hpm.2
            simpa only [one_smul, ← sub_eq_add_neg] using h
        hpos1.smul (Complex.zero_le_real.mpr (by norm_num))
      have hKU : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          signedLKrausU des pat a (normSupplyM g) s r b :=
        continuous_cfc_sqrt_comp _ harg hpsd
      have hpair : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          ordPairOp (pat s) (signedLKrausU des pat a (normSupplyM g) s r b ⊗ₖ
            ((2⁻¹ : ℂ) • Cv des pat a s r)) := by
        refine continuous_matrix fun c₁ c₂ => ?_
        unfold ordPairOp; simp only [Matrix.of_apply]
        cases ordPart c₁ with
        | none => exact continuous_const
        | some p₁ => cases ordPart c₂ with
          | none => exact continuous_const
          | some p₂ =>
            dsimp only
            split_ifs
            · simp only [Matrix.kroneckerMap_apply]
              exact ((continuous_apply_apply _ _).comp hKU).mul continuous_const
            · exact continuous_const
      exact continuous_matrix fun c₁ c₂ => by
        simp only [Matrix.mul_apply]
        exact continuous_finsetSum _ fun c _ => continuous_const.mul ((continuous_apply_apply c c₂).comp hpair)
    · exact continuous_const

theorem continuous_supA_dir_recHist_normSupplyM
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    (a : ℝ) {lam : ℝ} (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (ψ : (TC.Dat k × TC.Dat k → ℂ) → (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (hψ : Continuous ψ) (rd : Fin P.L → SignedLDirRec des) (n : ℕ) :
    Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
      supA_dir_recHist P S des p h₀ θ m a (normSupplyM g) mask w_dir (ψ g) rd n := by
  induction n with
  | zero =>
    refine continuous_pi fun ω => ?_
    simp only [supA_dir_recHist, LC.historyWith_zero, LC.initVec]
    split_ifs
    · exact continuous_finsetSum _ fun x _ => continuous_const.mul ((continuous_apply (x, ω.2.1)).comp hψ)
    · exact continuous_const
  | succ n ih =>
    by_cases hn : n < P.L
    · simp_rw [supA_dir_recHist, LC.historyWith_succ P _ _ hn]
      let j : Fin P.L := ⟨n, hn⟩
      have hstep : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          signedLDirKraus des P.pattern a (normSupplyM g) mask w_dir j rd (rd j) := by
        have hst := continuous_signedLStepKraus_normSupplyM_uva des P.pattern a ha hlam0 hlam8 hbd
          mask j (fun q => (rd q).sample) (rd j).toSignedL
        exact continuous_matrix fun c₁ c₂ => by
          simp only [signedLDirKraus, signedLKraus, Matrix.mul_apply]
          exact continuous_finsetSum _ fun c _ =>
            continuous_const.mul (continuous_finsetSum _ fun c' _ =>
              ((continuous_apply_apply c c').comp hst).mul continuous_const)
      have hop : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j
            (signedLDirKraus des P.pattern a (normSupplyM g) mask w_dir j rd (rd j)) :=
        continuous_matrix fun ω₁ ω₂ => by
          simp only [envRegOp_apply]; split_ifs
          · exact (continuous_apply_apply (ω₁.2.2 j) (ω₂.2.2 j)).comp hstep
          · exact continuous_const
      refine continuous_pi fun ω => ?_
      change Continuous fun g => (LC.midOp P _ (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
        ((envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j
          (signedLDirKraus des P.pattern a (normSupplyM g) mask w_dir j rd (rd j)) *
          supA_slots P S p h₀ θ m j) *ᵥ
        supA_dir_recHist P S des p h₀ θ m a (normSupplyM g) mask w_dir (ψ g) rd n)) ω
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      refine continuous_finsetSum _ fun ω₁ _ =>
        continuous_const.mul (continuous_finsetSum _ fun ω₂ _ => ?_)
      exact (continuous_finsetSum _ fun ω₃ _ =>
        ((continuous_apply_apply ω₁ ω₃).comp hop).mul continuous_const).mul
        ((continuous_apply ω₂).comp ih)
    · simp_rw [supA_dir_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih

theorem continuous_reserveDensity1_joint {c X : Type} [Fintype c] [DecidableEq c]
    [Fintype X] (N m : ℕ) (h : m ≤ N)
    (ψ : (c × c → ℂ) → X × QIT.TensorPower (c × c) N → ℂ) (hψ : Continuous ψ) :
    Continuous fun gh : (c × c → ℂ) × (c × c → ℂ) => reserveDensity1 N m h (ψ gh.1) gh.2 := by
  unfold reserveDensity1 reserveSlice gaussQTensor
  refine continuous_finsetSum _ fun p _ => (continuous_finsetSum _ fun v _ => ?_).norm.pow 2
  have hq : Continuous fun gh : (c × c → ℂ) × (c × c → ℂ) =>
      (∏ i : Fin m, gh.2 (QIT.tensorPowerEquiv (a := c × c) m v i)) /
        (Real.sqrt (Nat.factorial m : ℝ) : ℂ) :=
    (continuous_finsetProd _ fun i _ =>
      (continuous_apply (QIT.tensorPowerEquiv (a := c × c) m v i)).comp continuous_snd).div_const _
  exact (Complex.continuous_conj.comp hq).mul ((continuous_apply _).comp (hψ.comp continuous_fst))

theorem continuous_signedLOut_normSupplyM_uva {L : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k)
    (mask : Fin P.L → Bool) (rs : Fin P.L → SignedLRec des) :
    Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
      signedLOut P R des a (normSupplyM g) mask rs := by
  have hstep : ∀ s : Fin P.L, Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
      signedLStepKraus des P.pattern a (normSupplyM g) mask s (fun j => (rs j).sample) (rs s) := fun s => by
    cases hrs : rs s with
    | sampled _ _ => exact continuous_const
    | discard => dsimp only [signedLStepKraus]; split_ifs <;> exact continuous_const
    | survive b f =>
      dsimp only [signedLStepKraus]
      split_ifs
      · have hα : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            signedAlpha des P.pattern a (normSupplyM g) s (fun j => (rs j).sample) := by
          unfold signedAlpha Ui calibU
          refine continuous_const.smul (continuous_const.smul ?_)
          exact continuous_matrix fun i j => by
            simp only [Matrix.mul_apply]
            exact continuous_finsetSum _ fun l _ =>
              (continuous_finsetSum _ fun m _ =>
                continuous_const.mul ((continuous_apply_apply m l).comp continuous_normSupplyM_uva)).mul continuous_const
        have harg : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            ((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) •
              signedAlpha des P.pattern a (normSupplyM g) s (fun j => (rs j).sample)) :=
          continuous_const.smul (continuous_const.add (continuous_const.smul hα))
        have hpsd : ∀ g : TC.Dat k × TC.Dat k → ℂ,
            (((2⁻¹ : ℝ) : ℂ) • (1 + (LC.flowSign b : ℂ) •
              signedAlpha des P.pattern a (normSupplyM g) s (fun j => (rs j).sample))).PosSemidef := fun g =>
          have hM := normSupplyM_isHermitian g
          have hMn := norm_normSupplyM_le_one g
          have hαH := signedAlpha_isHermitian des P.pattern a hM s (fun j => (rs j).sample)
          have hαN := norm_signedAlpha_le_one des P.pattern a ha hlam0 hlam8 hbd hMn s (fun j => (rs j).sample)
          have hpm := neg_smul_one_le_of_norm_le hαH hαN
          have hpos1 : (1 + (LC.flowSign b : ℂ) • signedAlpha des P.pattern a (normSupplyM g) s (fun j => (rs j).sample)).PosSemidef := by
            fin_cases b
            · simp only [Fin.zero_eta, LC.flowSign_zero, Complex.ofReal_one, one_smul]
              have h := Matrix.le_iff.mp hpm.1
              rw [show (1 : CMatrix (TC.Dat k)) + signedAlpha des P.pattern a (normSupplyM g) s (fun j => (rs j).sample) =
                  signedAlpha des P.pattern a (normSupplyM g) s (fun j => (rs j).sample) - (-1 : ℂ) • 1 by
                simp [sub_eq_add_neg, add_comm]]
              simpa only [neg_smul, one_smul] using h
            · simp only [Fin.mk_one, LC.flowSign_one, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
              have h := Matrix.le_iff.mp hpm.2
              simpa only [one_smul, ← sub_eq_add_neg] using h
          hpos1.smul (Complex.zero_le_real.mpr (by norm_num))
        have hKU : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            signedLKrausU des P.pattern a (normSupplyM g) s (fun j => (rs j).sample) b :=
          continuous_cfc_sqrt_comp _ harg hpsd
        have hpair : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            ordPairOp (P.pattern s) (signedLKrausU des P.pattern a (normSupplyM g) s (fun j => (rs j).sample) b ⊗ₖ
              ((2⁻¹ : ℂ) • Cv des P.pattern a s (fun j => (rs j).sample))) := by
          refine continuous_matrix fun c₁ c₂ => ?_
          unfold ordPairOp; simp only [Matrix.of_apply]
          cases ordPart c₁ with
          | none => exact continuous_const
          | some p₁ => cases ordPart c₂ with
            | none => exact continuous_const
            | some p₂ =>
              dsimp only
              split_ifs
              · simp only [Matrix.kroneckerMap_apply]
                exact ((continuous_apply_apply _ _).comp hKU).mul continuous_const
              · exact continuous_const
        exact continuous_matrix fun c₁ c₂ => by
          simp only [Matrix.mul_apply]
          exact continuous_finsetSum _ fun c _ => continuous_const.mul ((continuous_apply_apply c c₂).comp hpair)
      · exact continuous_const
  refine continuous_matrix fun ω₁ ω₂ => ?_
  simp only [signedLOut, envTensorOut, Matrix.of_apply]
  split_ifs
  · exact continuous_finsetProd _ fun s _ =>
      (continuous_apply_apply (ω₁.2.2 s) (ω₂.2.2 s)).comp (hstep s)
  · exact continuous_const

theorem symExtComp2_kronecker_left_uva {I c : Type*} [Fintype I] [DecidableEq I]
    [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (A : Matrix I I ℂ)
    (O : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ)
    (i₁ i₂ : I) (d₁ d₂ : c)
    (p₁ q₁ : TensorPowerProfile (c × c) k₁) (p₂ q₂ : TensorPowerProfile (c × c) k₂) :
    let AO : Matrix ((I × c) × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                    ((I × c) × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
      Matrix.of fun p q => A p.1.1 q.1.1 * O (p.1.2, p.2) (q.1.2, q.2)
    symExtComp2 AO ((i₁, d₁), p₁, p₂) ((i₂, d₂), q₁, q₂) =
      A i₁ i₂ * symExtComp2 O (d₁, p₁, p₂) (d₂, q₁, q₂) := by
  intro AO
  have hleg_smul : ∀ {m : ℕ} (a : ℂ) (B : Matrix (QIT.TensorPower c m) (QIT.TensorPower c m) ℂ),
      symLegComp (a • B) = a • symLegComp B := fun a B => by
    unfold symLegComp
    have hl : legLift (a • B) = a • legLift B := by
      ext p q; simp [legLift, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]
    rw [hl, Matrix.mul_smul, Matrix.smul_mul]
  unfold symExtComp2
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  let e₁ : (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₁' : ((I × c) × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((I × (c × QIT.TensorPower c k₂)) × QIT.TensorPower c k₁) :=
    ((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodAssoc I c _).prodCongr (Equiv.refl _)))
  have h1 : ∀ i₁' i₂' (z₁' z₂' : c × QIT.TensorPower c k₂) (p q : TensorPowerProfile (c × c) k₁),
      symExtComp (AO.reindex
        (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
        (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
        (((i₁', z₁'.1), z₁'.2), p) (((i₂', z₂'.1), z₂'.2), q) =
      A i₁' i₂' * symExtComp (O.reindex e₁ e₁) (z₁', p) (z₂', q) := by
    intro i₁' i₂' z₁' z₂' p q
    rw [symExtComp_apply, symExtComp_apply]
    have hc : centerBlock (AO.reindex
          (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
          (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
          ((i₁', z₁'.1), z₁'.2) ((i₂', z₂'.1), z₂'.2) =
        A i₁' i₂' • centerBlock (O.reindex e₁ e₁) z₁' z₂' := by
      ext w₁' w₂'; simp [centerBlock, AO, e₁, Matrix.reindex_apply]
    rw [hc, hleg_smul, Matrix.smul_apply, smul_eq_mul]
  rw [symExtComp_apply, symExtComp_apply]
  have hc2 : centerBlock ((symExtComp (AO.reindex
        (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
        (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))).reindex
        ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
        ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl (I × c)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)))
        ((i₁, d₁), p₁) ((i₂, d₂), q₁) =
      A i₁ i₂ • centerBlock ((symExtComp (O.reindex e₁ e₁)).reindex
        ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
        ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)))
        (d₁, p₁) (d₂, q₁) := by
    ext w₁' w₂'
    simp only [centerBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Equiv.symm_trans_apply, Equiv.prodAssoc_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.refl_symm, Equiv.refl_apply]
    exact h1 i₁ i₂ (d₁, w₁') (d₂, w₂') p₁ q₁
  exact (congrArg (fun M => symLegComp M p₂ q₂) hc2).trans
    (by simp only [hleg_smul, Matrix.smul_apply, smul_eq_mul]; rfl)

/-- Subalgebra predicate: `T` vanishes across `ℓ.get.isSome` and acts identically on every
`ℓ`-fiber `v ↦ ℓ.set z v` for `z ∈ {z | ℓ.get z = some v₀}`. -/
def BlockIndep {Ω V : Type*} [DecidableEq V] (ℓ : TC.Lens Ω V) (v₀ : V)
    (T : Matrix Ω Ω ℂ) : Prop :=
  (∀ ω₁ ω₂, (ℓ.get ω₁).isSome ≠ (ℓ.get ω₂).isSome → T ω₁ ω₂ = 0) ∧
  (∀ z₁ z₂, ℓ.get z₁ = some v₀ → ℓ.get z₂ = some v₀ → ∀ v₁ v₂ : V,
    T (ℓ.set z₁ v₁) (ℓ.set z₂ v₂) = if v₁ = v₂ then T (ℓ.set z₁ v₀) (ℓ.set z₂ v₀) else 0)

theorem blockIndep_one {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (v₀ : V) :
    BlockIndep ℓ v₀ (1 : Matrix Ω Ω ℂ) := by
  refine ⟨fun ω₁ ω₂ h => Matrix.one_apply_ne fun he => h (by rw [he]),
    fun z₁ z₂ hz₁ hz₂ v₁ v₂ => ?_⟩
  simp only [Matrix.one_apply]
  by_cases hv : v₁ = v₂
  · subst hv; rw [if_pos rfl]
    have hiff : ℓ.set z₁ v₁ = ℓ.set z₂ v₁ ↔ ℓ.set z₁ v₀ = ℓ.set z₂ v₀ := by
      rw [hℓ.set_get z₁ v₀ hz₁, hℓ.set_get z₂ v₀ hz₂]
      exact ⟨fun h => by calc z₁ = ℓ.set (ℓ.set z₁ v₁) v₀ := by rw [hℓ.set_set, hℓ.set_get z₁ v₀ hz₁]
          _ = ℓ.set (ℓ.set z₂ v₁) v₀ := by rw [h]
          _ = z₂ := by rw [hℓ.set_set, hℓ.set_get z₂ v₀ hz₂],
        fun h => by rw [h]⟩
    by_cases h1 : ℓ.set z₁ v₀ = ℓ.set z₂ v₀ <;> simp [hiff, h1]
  · rw [if_neg hv, if_neg fun h => hv (by
      have := congrArg ℓ.get h; simpa [hℓ.get_set, hz₁, hz₂] using this)]

theorem blockIndep_add {Ω V : Type*} [DecidableEq V] {ℓ : TC.Lens Ω V} {v₀ : V}
    {A B : Matrix Ω Ω ℂ} (hA : BlockIndep ℓ v₀ A) (hB : BlockIndep ℓ v₀ B) :
    BlockIndep ℓ v₀ (A + B) :=
  ⟨fun ω₁ ω₂ h => by simp [hA.1 ω₁ ω₂ h, hB.1 ω₁ ω₂ h],
   fun z₁ z₂ hz₁ hz₂ v₁ v₂ => by
     simp only [Matrix.add_apply, hA.2 z₁ z₂ hz₁ hz₂ v₁ v₂, hB.2 z₁ z₂ hz₁ hz₂ v₁ v₂]
     split_ifs <;> simp⟩

theorem blockIndep_sub {Ω V : Type*} [DecidableEq V] {ℓ : TC.Lens Ω V} {v₀ : V}
    {A B : Matrix Ω Ω ℂ} (hA : BlockIndep ℓ v₀ A) (hB : BlockIndep ℓ v₀ B) :
    BlockIndep ℓ v₀ (A - B) :=
  ⟨fun ω₁ ω₂ h => by simp [hA.1 ω₁ ω₂ h, hB.1 ω₁ ω₂ h],
   fun z₁ z₂ hz₁ hz₂ v₁ v₂ => by
     simp only [Matrix.sub_apply, hA.2 z₁ z₂ hz₁ hz₂ v₁ v₂, hB.2 z₁ z₂ hz₁ hz₂ v₁ v₂]
     split_ifs <;> simp⟩

theorem blockIndep_smul {Ω V : Type*} [DecidableEq V] {ℓ : TC.Lens Ω V} {v₀ : V}
    (c : ℂ) {A : Matrix Ω Ω ℂ} (hA : BlockIndep ℓ v₀ A) : BlockIndep ℓ v₀ (c • A) :=
  ⟨fun ω₁ ω₂ h => by simp [hA.1 ω₁ ω₂ h],
   fun z₁ z₂ hz₁ hz₂ v₁ v₂ => by
     simp only [Matrix.smul_apply, smul_eq_mul, hA.2 z₁ z₂ hz₁ hz₂ v₁ v₂]
     split_ifs <;> simp⟩

theorem blockIndep_sum {Ω V ι : Type*} [DecidableEq V] {ℓ : TC.Lens Ω V} {v₀ : V}
    (s : Finset ι) {f : ι → Matrix Ω Ω ℂ} (hf : ∀ i ∈ s, BlockIndep ℓ v₀ (f i)) :
    BlockIndep ℓ v₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact blockIndep_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem blockIndep_mul {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) {v₀ : V}
    {A B : Matrix Ω Ω ℂ} (hA : BlockIndep ℓ v₀ A) (hB : BlockIndep ℓ v₀ B) :
    BlockIndep ℓ v₀ (A * B) := by
  refine ⟨fun ω₁ ω₂ h => Finset.sum_eq_zero fun ω _ => by
      by_cases h1 : (ℓ.get ω₁).isSome = (ℓ.get ω).isSome
      · exact mul_eq_zero_of_right _ (hB.1 ω ω₂ (h1 ▸ h))
      · exact mul_eq_zero_of_left (hA.1 ω₁ ω h1) _,
    fun z₁ z₂ hz₁ hz₂ v₁ v₂ => ?_⟩
  let fib := Finset.univ.filter (fun z : Ω => ℓ.get z = some v₀)
  have hsum_eq : ∀ (x₁ x₂ : V),
      (A * B) (ℓ.set z₁ x₁) (ℓ.set z₂ x₂) =
        ∑ z ∈ fib, ∑ v : V, A (ℓ.set z₁ x₁) (ℓ.set z v) * B (ℓ.set z v) (ℓ.set z₂ x₂) := fun x₁ x₂ => by
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω => (ℓ.get ω).isSome = true)]
    have hz : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ¬ (ℓ.get ω).isSome = true),
        A (ℓ.set z₁ x₁) ω * B ω (ℓ.set z₂ x₂) = 0 :=
      Finset.sum_eq_zero fun ω hω => by
        have hne : (ℓ.get (ℓ.set z₁ x₁)).isSome ≠ (ℓ.get ω).isSome := by
          simp [hℓ.get_set, hz₁, (Finset.mem_filter.mp hω).2]
        rw [hA.1 _ _ hne, zero_mul]
    rw [hz, add_zero, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun ω => (ℓ.set ω v₀, (ℓ.get ω).getD v₀)) (fun p => ℓ.set p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro ω hω; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hℓ.get_set, hx]⟩, Finset.mem_univ _⟩
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hℓ.get_set, (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2]⟩
    · intro ω hω; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      simp only [hx, Option.getD_some, hℓ.set_set, hℓ.set_get ω x hx]
    · intro p hp; have hzp := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      exact Prod.ext (by simp [hℓ.set_set, hℓ.set_get p.1 v₀ hzp]) (by simp [hℓ.get_set, hzp])
    · intro ω hω; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      simp only [hx, Option.getD_some, hℓ.set_set, hℓ.set_get ω x hx]
  rw [hsum_eq v₁ v₂]
  by_cases hv : v₁ = v₂
  · subst hv; rw [if_pos rfl, hsum_eq v₀ v₀]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hgz := (Finset.mem_filter.mp hz).2
    rw [Finset.sum_eq_single v₁, Finset.sum_eq_single v₀]
    · rw [hA.2 z₁ z hz₁ hgz v₁ v₁, hB.2 z z₂ hgz hz₂ v₁ v₁, if_pos rfl, if_pos rfl,
          hA.2 z₁ z hz₁ hgz v₀ v₀, hB.2 z z₂ hgz hz₂ v₀ v₀, if_pos rfl, if_pos rfl]
    · intro v _ hv'; rw [hA.2 z₁ z hz₁ hgz v₀ v, if_neg hv'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv'; rw [hA.2 z₁ z hz₁ hgz v₁ v, if_neg hv'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun v _ => ?_
    have hgz := (Finset.mem_filter.mp hz).2
    rw [hA.2 z₁ z hz₁ hgz v₁ v, hB.2 z z₂ hgz hz₂ v v₂]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hv
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

theorem blockIndep_inv {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) {v₀ : V}
    {A : Matrix Ω Ω ℂ} (hA : BlockIndep ℓ v₀ A) : BlockIndep ℓ v₀ A⁻¹ := by
  by_cases hU : IsUnit A.det
  · let fib := {z : Ω // ℓ.get z = some v₀}
    let A0 : Matrix fib fib ℂ := Matrix.of fun z₁ z₂ => A (ℓ.set z₁.1 v₀) (ℓ.set z₂.1 v₀)
    let noneS := {ω : Ω // (ℓ.get ω).isSome = false}
    let An : Matrix noneS noneS ℂ := Matrix.of fun ω₁ ω₂ => A ω₁.1 ω₂.1
    let eΩ : (fib × V) ⊕ noneS ≃ Ω :=
      { toFun := fun s => match s with | .inl (z, v) => ℓ.set z.1 v | .inr ω => ω.1
        invFun := fun ω => if h : (ℓ.get ω).isSome then
            .inl (⟨ℓ.set ω v₀, by obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h; simp [hℓ.get_set, hx]⟩,
              (ℓ.get ω).get h)
          else .inr ⟨ω, Bool.eq_false_iff.mpr h⟩
        left_inv := fun s => by
          cases s with
          | inl p =>
            rcases p with ⟨⟨z, hz⟩, v⟩; dsimp only
            rw [dif_pos (by simp [hℓ.get_set, hz])]
            apply congrArg Sum.inl
            exact Prod.ext (Subtype.ext (by simp [hℓ.set_set, hℓ.set_get z v₀ hz]))
              (by simp [hℓ.get_set, hz])
          | inr ω =>
            rcases ω with ⟨ω, hω⟩; dsimp only
            rw [dif_neg (by simp [hω])]
        right_inv := fun ω => by
          dsimp only; split_ifs with h
          · simp only [hℓ.set_set, Option.some_get]
            exact hℓ.set_get ω _ (Option.some_get h).symm
          · rfl }
    have hblk : A.reindex eΩ.symm eΩ.symm = Matrix.fromBlocks (A0 ⊗ₖ (1 : Matrix V V ℂ)) 0 0 An := by
      ext s₁ s₂
      cases s₁ with
      | inl p₁ => cases s₂ with
        | inl p₂ =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
            Matrix.kroneckerMap_apply, Matrix.one_apply, A0, Matrix.of_apply, eΩ, Equiv.coe_fn_mk]
          rw [hA.2 p₁.1.1 p₂.1.1 p₁.1.2 p₂.1.2 p₁.2 p₂.2]; split_ifs <;> simp
        | inr ω₂ =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, eΩ, Equiv.coe_fn_mk]
          exact hA.1 _ _ (by simp [hℓ.get_set, p₁.1.2, ω₂.2])
      | inr ω₁ => cases s₂ with
        | inl p₂ =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, eΩ, Equiv.coe_fn_mk]
          exact hA.1 _ _ (by simp [hℓ.get_set, p₂.1.2, ω₁.2])
        | inr ω₂ => rfl
    have hU' : IsUnit (Matrix.fromBlocks (A0 ⊗ₖ (1 : Matrix V V ℂ)) 0 0 An).det := by
      rw [← hblk]; simpa [Matrix.reindex_apply] using hU
    rw [Matrix.det_fromBlocks_zero₁₂, IsUnit.mul_iff] at hU'
    have hU0 : IsUnit A0.det := by
      by_contra hnu
      have : ¬ IsUnit (A0 ⊗ₖ (1 : Matrix V V ℂ)) := fun hu => by
        obtain ⟨B, hB⟩ := Matrix.isUnit_iff_isUnit_det _ |>.1 hu
        have hBA : (Matrix.of fun z₁ z₂ => (A0 ⊗ₖ (1 : Matrix V V ℂ))⁻¹ (z₁, v₀) (z₂, v₀)) * A0 = 1 := by
          ext z₁ z₂
          have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hu)) (z₁, v₀)) (z₂, v₀)
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Prod.mk.injEq, and_true] at h1 ⊢
          rw [← h1]
          exact Finset.sum_congr rfl fun z _ => by
            rw [Finset.sum_eq_single v₀] <;> simp +contextual [mul_comm]
        exact hnu (by
          have hdet := congrArg Matrix.det hBA
          rw [Matrix.det_mul, Matrix.det_one] at hdet
          exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hdet⟩)
      exact this (Matrix.isUnit_iff_isUnit_det _ |>.2 hU'.1)
    have hAnU : IsUnit An.det := hU'.2
    let B : Matrix Ω Ω ℂ := (Matrix.fromBlocks (A0⁻¹ ⊗ₖ (1 : Matrix V V ℂ)) 0 0 An⁻¹).reindex eΩ eΩ
    have hAB : A * B = 1 := by
      have hre : (A * B).reindex eΩ.symm eΩ.symm = 1 := by
        simp only [Matrix.reindex_apply, Equiv.symm_symm]
        rw [← Matrix.submatrix_mul_equiv A B eΩ eΩ eΩ,
          show A.submatrix eΩ eΩ = A.reindex eΩ.symm eΩ.symm from rfl, hblk]
        simp only [B, Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
          Matrix.submatrix_id_id, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add]
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A0 hU0, Matrix.mul_one,
          Matrix.mul_nonsing_inv An hAnU]
        ext s₁ s₂; cases s₁ <;> cases s₂ <;> simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.kroneckerMap_apply]
      ext ω₁ ω₂
      simpa [Matrix.reindex_apply, Matrix.one_apply, eΩ.symm.injective.eq_iff] using
        congrFun (congrFun hre (eΩ.symm ω₁)) (eΩ.symm ω₂)
    have hinv_eq : A⁻¹ = B := by
      have h := congrArg (A⁻¹ * ·) hAB
      dsimp only at h
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hU, Matrix.one_mul, Matrix.mul_one] at h
      exact h.symm
    rw [hinv_eq]
    refine ⟨fun ω₁ ω₂ h => ?_, fun z₁ z₂ hz₁ hz₂ v₁ v₂ => ?_⟩
    · simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases hs1 : eΩ.symm ω₁ with
      | inl p₁ => cases hs2 : eΩ.symm ω₂ with
        | inl p₂ =>
          exfalso; apply h
          rw [← Equiv.apply_symm_apply eΩ ω₁, ← Equiv.apply_symm_apply eΩ ω₂, hs1, hs2]
          simp only [eΩ, Equiv.coe_fn_mk, hℓ.get_set, p₁.1.2, p₂.1.2, Option.map_some, Option.isSome_some]
        | inr q₂ => simp [Matrix.fromBlocks_apply₁₂]
      | inr q₁ => cases hs2 : eΩ.symm ω₂ with
        | inl p₂ => simp [Matrix.fromBlocks_apply₂₁]
        | inr q₂ =>
          exfalso; apply h
          rw [← Equiv.apply_symm_apply eΩ ω₁, ← Equiv.apply_symm_apply eΩ ω₂, hs1, hs2]
          simp only [eΩ, Equiv.coe_fn_mk, q₁.2, q₂.2]
    · have hsym : ∀ z (hz : ℓ.get z = some v₀) v, eΩ.symm (ℓ.set z v) = .inl (⟨z, hz⟩, v) := fun z hz v => by
        apply eΩ.injective; rw [Equiv.apply_symm_apply]; rfl
      simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply,
        hsym z₁ hz₁ v₁, hsym z₂ hz₂ v₂, hsym z₁ hz₁ v₀, hsym z₂ hz₂ v₀,
        Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : v₁ = v₂ <;> by_cases h2 : z₁ = z₂ <;> simp [h1, h2]
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hU]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩

theorem blockIndep_op_of_indep {Ω V W : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {ℓ : TC.Lens Ω V} {m : TC.Lens Ω W} (hℓ : ℓ.Lawful) (hm : m.Lawful)
    (hind : m.Indep ℓ) (v₀ : V) (M : Matrix W W ℂ) :
    BlockIndep ℓ v₀ (m.op M) := by
  refine ⟨fun ω₁ ω₂ h => by
      simp only [TC.Lens.op_apply]
      cases hg1 : m.get ω₁ with
      | none => simp [TC.Lens.link, hg1]
      | some w₁ => cases hg2 : m.get ω₂ with
        | none => simp [TC.Lens.link, hg1, hg2]
        | some w₂ =>
          simp only [TC.Lens.link, hg1, hg2]
          split_ifs with hs
          · exfalso; rw [← hs, hind.get_right_set_left] at h; exact h rfl
          · rfl,
    fun z₁ z₂ hz₁ hz₂ v₁ v₂ => ?_⟩
  simp only [TC.Lens.op_apply, TC.Lens.link, hind.get_left_set_right,
    ← hind.set_comm z₁ _ v₁, ← hind.set_comm z₁ _ v₀]
  cases hg1 : m.get z₁ <;> cases hg2 : m.get z₂ <;> simp [hg1, hg2]
  rename_i w₁ w₂
  have hiff : ℓ.set (m.set z₁ w₂) v₁ = ℓ.set z₂ v₂ ↔ v₁ = v₂ ∧ ℓ.set (m.set z₁ w₂) v₀ = ℓ.set z₂ v₀ := by
    constructor
    · intro h
      have hv : v₁ = v₂ := by
        have := congrArg ℓ.get h
        have hg1' : ℓ.get (m.set z₁ w₂) = some v₀ := by rw [hind.get_right_set_left, hz₁]
        simpa [hℓ.get_set, hg1', hz₂] using this
      subst hv
      refine ⟨rfl, ?_⟩
      calc ℓ.set (m.set z₁ w₂) v₀ = ℓ.set (ℓ.set (m.set z₁ w₂) v₁) v₀ := by rw [hℓ.set_set]
        _ = ℓ.set (ℓ.set z₂ v₁) v₀ := by rw [h]
        _ = ℓ.set z₂ v₀ := by rw [hℓ.set_set]
    · rintro ⟨rfl, h⟩
      calc ℓ.set (m.set z₁ w₂) v₁ = ℓ.set (ℓ.set (m.set z₁ w₂) v₀) v₁ := by rw [hℓ.set_set]
        _ = ℓ.set (ℓ.set z₂ v₀) v₁ := by rw [h]
        _ = ℓ.set z₂ v₁ := by rw [hℓ.set_set]
  by_cases hv : v₁ = v₂
  · subst hv
    rw [if_pos rfl, hind.set_comm z₁ w₂ v₁, hind.set_comm z₁ w₂ v₀]
    by_cases he : ℓ.set (m.set z₁ w₂) v₀ = ℓ.set z₂ v₀
    · rw [if_pos (hiff.mpr ⟨rfl, he⟩), if_pos he]
    · rw [if_neg (fun h => he (hiff.mp h).2), if_neg (fun h => he h)]
  · rw [if_neg hv, hind.set_comm z₁ w₂ v₁, if_neg (fun h => hv (hiff.mp h).1)]; rfl

theorem blockIndep_transJ_uva {Ω V : Type} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {L : ℕ} (ℛ : TC.Regs Ω L k) {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (v₀ : V)
    (D_a Y_a : TC.Addr L) (Pset : Finset (TC.Addr L)) (θ_val : ℝ)
    (hDY : D_a ≠ Y_a) (hYP : Y_a ∉ Pset)
    (hind_op : ∀ a : TC.Addr L, a = D_a ∨ a = Y_a ∨ a ∈ Pset → (ℛ.lens a).Indep ℓ) :
    BlockIndep ℓ v₀ (transJ ℛ D_a Y_a Pset θ_val) := by
  have hop1_bi : ∀ a (ha : a = D_a ∨ a = Y_a ∨ a ∈ Pset) (M : CMatrix (TC.Dat k)),
      BlockIndep ℓ v₀ (ℛ.op1 a M) := fun a ha M =>
    blockIndep_op_of_indep hℓ (ℛ.lawful a) (hind_op a ha) v₀ M
  have h1 := blockIndep_one hℓ v₀
  have hpt_bi : ∀ {X : CMatrix Ω}, BlockIndep ℓ v₀ X → BlockIndep ℓ v₀ (ℛ.ptAt Y_a X) := fun hX => by
    rw [TC.Regs.ptAt_apply]
    exact blockIndep_add (blockIndep_sum _ fun _ _ => blockIndep_sum _ fun _ _ =>
      blockIndep_mul hℓ (blockIndep_mul hℓ (hop1_bi Y_a (Or.inr (Or.inl rfl)) _) hX) (hop1_bi Y_a (Or.inr (Or.inl rfl)) _))
      (blockIndep_mul hℓ (blockIndep_mul hℓ (blockIndep_sub h1 (hop1_bi Y_a (Or.inr (Or.inl rfl)) _)) hX)
        (blockIndep_sub h1 (hop1_bi Y_a (Or.inr (Or.inl rfl)) _)))
  have hav_bi : ∀ {X : CMatrix Ω}, BlockIndep ℓ v₀ X → BlockIndep ℓ v₀ (ℛ.avAt Y_a X) := fun hX => by
    rw [TC.Regs.avAt_apply]
    exact blockIndep_add (blockIndep_smul _ (blockIndep_sum _ fun _ _ => blockIndep_sum _ fun _ _ =>
      blockIndep_mul hℓ (blockIndep_mul hℓ (hop1_bi Y_a (Or.inr (Or.inl rfl)) _) hX) (hop1_bi Y_a (Or.inr (Or.inl rfl)) _)))
      (blockIndep_mul hℓ (blockIndep_mul hℓ (blockIndep_sub h1 (hop1_bi Y_a (Or.inr (Or.inl rfl)) _)) hX)
        (blockIndep_sub h1 (hop1_bi Y_a (Or.inr (Or.inl rfl)) _)))
  have hS_bi : BlockIndep ℓ v₀ (Ssum ℛ Y_a Pset) :=
    blockIndep_sum _ fun a ha => by
      rw [ℛ.bellAt_eq_sum_pauli (fun he : Y_a = a => hYP (by rw [he]; exact ha))]
      exact blockIndep_smul _ (blockIndep_sum _ fun _ _ =>
        blockIndep_mul hℓ (hop1_bi Y_a (Or.inr (Or.inl rfl)) _) (hop1_bi a (Or.inr (Or.inr ha)) _))
  have hC_bi : BlockIndep ℓ v₀ (ℛ.ptAt Y_a (1 + (θ_val : ℂ) • Ssum ℛ Y_a Pset)⁻¹) :=
    hpt_bi (blockIndep_inv hℓ (blockIndep_add h1 (blockIndep_smul (θ_val : ℂ) hS_bi)))
  have hmid_bi : BlockIndep ℓ v₀ (ℛ.bellAt D_a Y_a - (4 ^ k : ℂ)⁻¹ • 1) :=
    blockIndep_sub (by
      rw [ℛ.bellAt_eq_sum_pauli hDY]
      exact blockIndep_smul _ (blockIndep_sum _ fun _ _ =>
        blockIndep_mul hℓ (hop1_bi D_a (Or.inl rfl) _) (hop1_bi Y_a (Or.inr (Or.inl rfl)) _)))
      (blockIndep_smul _ h1)
  have hW_bi : BlockIndep ℓ v₀ (transferWeight ℛ Y_a Pset θ_val) := by
    simpa only [transferWeight, pow_one] using hC_bi
  have hop2_bi : BlockIndep ℓ v₀ (ℛ.op2 D_a Y_a 1) := by
    rw [ℛ.op2_one hDY]
    exact blockIndep_mul hℓ (hop1_bi D_a (Or.inl rfl) 1) (hop1_bi Y_a (Or.inr (Or.inl rfl)) 1)
  unfold transJ
  have hN_bi : BlockIndep ℓ v₀ (transNormalizer ℛ Y_a Pset θ_val) := by
    unfold transNormalizer
    exact blockIndep_smul _ (blockIndep_inv hℓ (blockIndep_sub
      (by simpa only [pow_two] using blockIndep_mul hℓ (hav_bi hW_bi) (hav_bi hW_bi))
      (blockIndep_smul _ (hav_bi (by simpa only [pow_two] using blockIndep_mul hℓ hW_bi hW_bi)))))
  exact blockIndep_mul hℓ hN_bi (blockIndep_mul hℓ (blockIndep_mul hℓ hW_bi hmid_bi) hW_bi)

theorem blockIndep_transJ_mul_op2_uva {Ω V : Type} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {L : ℕ} (ℛ : TC.Regs Ω L k) {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (v₀ : V)
    (D_a Y_a : TC.Addr L) (Pset : Finset (TC.Addr L)) (θ_val : ℝ)
    (hDY : D_a ≠ Y_a) (hYP : Y_a ∉ Pset)
    (hind_op : ∀ a : TC.Addr L, a = D_a ∨ a = Y_a ∨ a ∈ Pset → (ℛ.lens a).Indep ℓ) :
    BlockIndep ℓ v₀ (transJ ℛ D_a Y_a Pset θ_val * ℛ.op2 D_a Y_a 1) := by
  refine blockIndep_mul hℓ (blockIndep_transJ_uva ℛ hℓ v₀ D_a Y_a Pset θ_val hDY hYP hind_op) ?_
  rw [ℛ.op2_one hDY]
  exact blockIndep_mul hℓ
    (blockIndep_op_of_indep hℓ (ℛ.lawful D_a) (hind_op D_a (Or.inl rfl)) v₀ 1)
    (blockIndep_op_of_indep hℓ (ℛ.lawful Y_a) (hind_op Y_a (Or.inr (Or.inl rfl))) v₀ 1)

open Classical in
theorem blockIndep_liftSupRE_transJRef_aux {m : ℕ} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    {V : Type} [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens (X × (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) V}
    (hℓ : ℓ.Lawful) (v₀ : V)
    (hind_op : ∀ a : TC.Addr P.L, a = .ref ∨ a = .slotIn t ∨ a ∈ priorRegsB P des r t →
      let rL := uvRefDataLens k
      let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
      let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
        TC.Lens.Lawful.empty hrL.fst
      (ℛ_s.lens a).Indep ℓ) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    BlockIndep ℓ v₀ (supA_liftSupRE (m := m) (X := X) P (transJRef P rL hrL des θ_val t r)) := by
  intro rL hrL
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
    TC.Lens.Lawful.empty hrL.fst
  rw [supA_liftSupRE_transJRef]
  exact blockIndep_transJ_mul_op2_uva ℛ_s hℓ v₀ .ref (.slotIn t) (priorRegsB P des r t) θ_val
    (by simp) (slotIn_notMem_priorRegsB P des r t) hind_op

open Classical in
set_option maxHeartbeats 4000000 in
theorem supA_transJRef_blockIndep {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    {V : Type} [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens (LC.OmegaOut P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) V}
    (hℓ : ℓ.Lawful) (v₀ : V)
    (hind_op : ∀ a : TC.Addr P.L, a = .ref ∨ a = .slotIn t ∨ a ∈ priorRegsB P des r t →
      let rL := uvRefDataLens k
      let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
      let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
        TC.Lens.Lawful.empty hrL.fst
      (ℛ_s.lens a).Indep ℓ) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    BlockIndep ℓ v₀ (supA_liftSupRE (m := m) P (transJRef P rL hrL des θ_val t r)) := by
  haveI : Nonempty ((Fin 2 × Fin D) × P.Junk) := by
    let x₀ : Fin 2 × Fin D := (0, S.e.symm (Sum.inl (TC.Path.zero, 0, fun _ => 0)))
    have hi1 : (P.preᴴ * P.pre) x₀ x₀ = 1 := by
      simpa [Matrix.one_apply] using congrFun (congrFun P.pre_iso x₀) x₀
    have ⟨m₀, hm₀⟩ : ∃ m₀, P.pre m₀ x₀ ≠ 0 := by
      by_contra h; push Not at h; rw [Matrix.mul_apply] at hi1; simp [h] at hi1
    have hp1 : (P.postᴴ * P.post) m₀ m₀ = 1 := by
      simpa [Matrix.one_apply] using congrFun (congrFun P.post_iso m₀) m₀
    have ⟨j₀, hj₀⟩ : ∃ j₀, P.post j₀ m₀ ≠ 0 := by
      by_contra h; push Not at h; rw [Matrix.mul_apply] at hp1; simp [h] at hp1
    exact ⟨j₀⟩
  exact blockIndep_liftSupRE_transJRef_aux P des θ_val t r hℓ v₀ hind_op

set_option maxHeartbeats 1200000 in
/-- Sum of `‖transJRef * ordSideOp *ᵥ rf‖²` over `t ∈ Bset, r t = none` (reusable for the
bounded part of `goodPart`). -/
theorem sum_transJRef_ordSideOp_sq_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (r : SampleSeq P.L des)
    (v : LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
      ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *ᵥ
        (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ v)) ω‖ ^ 2 ≤
      33 * HP.β / cs.lam * ∑ ω, ‖v ω‖ ^ 2 := by
  intro rL hrL
  exact derivU_h_bounded_per_r P S des HP hk hc hlam r v

set_option maxHeartbeats 800000 in
theorem blockIndep_ordSideOp {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (t : Fin P.L) (ht : P.pattern t = true)
    {V : Type} [Fintype V] [DecidableEq V]
    (ℓ : TC.Lens (LC.OmegaOut P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) V)
    (hℓ : ℓ.Lawful) (v₀ : V)
    (hpres : ∀ z v, (ordPart ((ℓ.set z v).2.2 t)).map Prod.fst = (ordPart (z.2.2 t)).map Prod.fst) :
    BlockIndep ℓ v₀ (ordSideOp P (LC.Ref k × SupRem k m) k t) := by
  have hdiag := ordPairOp_true_one_eq_diagonal_uva (k := k)
  have hord_eq : ∀ z v,
      (match ordPart ((ℓ.set z v).2.2 t) with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) =
      (match ordPart (z.2.2 t) with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0) := fun z v => by
    have h := hpres z v
    cases h1 : ordPart ((ℓ.set z v).2.2 t) <;> cases h2 : ordPart (z.2.2 t) <;> simp [h1, h2] at h ⊢
    rw [h]
  refine ⟨fun ω₁ ω₂ h => ?_, fun z₁ z₂ hz₁ hz₂ v₁ v₂ => ?_⟩
  · simp only [ordSideOp, ht, envRegOp_apply]
    by_cases he : ω₁ = ω₂
    · subst he; exact absurd rfl h
    · by_cases hbase : ω₁.1 = ω₂.1 ∧ ω₁.2.1 = ω₂.2.1 ∧ Function.update ω₁.2.2 t none = Function.update ω₂.2.2 t none
      · rw [if_pos hbase, hdiag, Matrix.diagonal_apply, if_neg]
        intro hjt; exact he (Prod.ext hbase.1 (Prod.ext hbase.2.1 (funext fun q => by
          by_cases hq : q = t
          · subst hq; exact hjt
          · simpa [hq] using congrFun hbase.2.2 q)))
      · simp [hbase]
  · simp only [ordSideOp, ht, envRegOp_apply, hdiag, Matrix.diagonal_apply]
    by_cases hv : v₁ = v₂
    · subst hv; rw [if_pos rfl]
      have hset_eq : ℓ.set z₁ v₁ = ℓ.set z₂ v₁ ↔ ℓ.set z₁ v₀ = ℓ.set z₂ v₀ :=
        ⟨fun h => by calc ℓ.set z₁ v₀ = ℓ.set (ℓ.set z₁ v₁) v₀ := by rw [hℓ.set_set]
            _ = ℓ.set (ℓ.set z₂ v₁) v₀ := by rw [h]
            _ = ℓ.set z₂ v₀ := by rw [hℓ.set_set],
         fun h => by calc ℓ.set z₁ v₁ = ℓ.set (ℓ.set z₁ v₀) v₁ := by rw [hℓ.set_set]
            _ = ℓ.set (ℓ.set z₂ v₀) v₁ := by rw [h]
            _ = ℓ.set z₂ v₁ := by rw [hℓ.set_set]⟩
      by_cases he : ℓ.set z₁ v₀ = ℓ.set z₂ v₀
      · have he' := hset_eq.mpr he
        simp only [he, he', and_self, if_true]
        exact (hord_eq z₂ v₁).trans (hord_eq z₂ v₀).symm
      · have hno : ¬ ((ℓ.set z₁ v₁).1 = (ℓ.set z₂ v₁).1 ∧ (ℓ.set z₁ v₁).2.1 = (ℓ.set z₂ v₁).2.1 ∧
            Function.update (ℓ.set z₁ v₁).2.2 t none = Function.update (ℓ.set z₂ v₁).2.2 t none ∧
            (ℓ.set z₁ v₁).2.2 t = (ℓ.set z₂ v₁).2.2 t) := by
          rintro ⟨h1, h2, h3, h4⟩; apply he; refine hset_eq.mp (Prod.ext h1 (Prod.ext h2 (funext fun q => ?_)))
          by_cases hq : q = t
          · subst hq; exact h4
          · simpa [hq] using congrFun h3 q
        have hno0 : ¬ ((ℓ.set z₁ v₀).1 = (ℓ.set z₂ v₀).1 ∧ (ℓ.set z₁ v₀).2.1 = (ℓ.set z₂ v₀).2.1 ∧
            Function.update (ℓ.set z₁ v₀).2.2 t none = Function.update (ℓ.set z₂ v₀).2.2 t none ∧
            (ℓ.set z₁ v₀).2.2 t = (ℓ.set z₂ v₀).2.2 t) := by
          rintro ⟨h1, h2, h3, h4⟩; apply he; refine Prod.ext h1 (Prod.ext h2 (funext fun q => ?_))
          by_cases hq : q = t
          · subst hq; exact h4
          · simpa [hq] using congrFun h3 q
        have hzero1 : (if (ℓ.set z₁ v₁).1 = (ℓ.set z₂ v₁).1 ∧ (ℓ.set z₁ v₁).2.1 = (ℓ.set z₂ v₁).2.1 ∧
              Function.update (ℓ.set z₁ v₁).2.2 t none = Function.update (ℓ.set z₂ v₁).2.2 t none then
            (if (ℓ.set z₁ v₁).2.2 t = (ℓ.set z₂ v₁).2.2 t then
              match ordPart ((ℓ.set z₁ v₁).2.2 t) with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0
            else 0) else 0) = 0 := by
          split_ifs with ha hb
          · exact absurd ⟨ha.1, ha.2.1, ha.2.2, hb⟩ hno
          · rfl
          · rfl
        have hzero0 : (if (ℓ.set z₁ v₀).1 = (ℓ.set z₂ v₀).1 ∧ (ℓ.set z₁ v₀).2.1 = (ℓ.set z₂ v₀).2.1 ∧
              Function.update (ℓ.set z₁ v₀).2.2 t none = Function.update (ℓ.set z₂ v₀).2.2 t none then
            (if (ℓ.set z₁ v₀).2.2 t = (ℓ.set z₂ v₀).2.2 t then
              match ordPart ((ℓ.set z₁ v₀).2.2 t) with | some (b', _, _, _) => if b' = true then (1 : ℂ) else 0 | none => 0
            else 0) else 0) = 0 := by
          split_ifs with hc hd
          · exact absurd ⟨hc.1, hc.2.1, hc.2.2, hd⟩ hno0
          · rfl
          · rfl
        exact hzero1.trans hzero0.symm
    · rw [if_neg hv]
      have hne : ℓ.set z₁ v₁ ≠ ℓ.set z₂ v₂ := fun h => hv (by
        have := congrArg ℓ.get h; simpa [hℓ.get_set, hz₁, hz₂] using this)
      split_ifs with h1 h2
      · exfalso; apply hne; refine Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => ?_))
        by_cases hq : q = t
        · subst hq; exact h2
        · simpa [hq] using congrFun h1.2.2 q
      · rfl
      · rfl

def envTensorPrefix {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (K : Fin L → CMatrix (Option Lab)) (n : ℕ) : CMatrix (TC.Cfg X R L Lab) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then
      ∏ s : Fin L, if s.1 < n then K s (ω'.2.2 s) (ω.2.2 s) else if ω'.2.2 s = ω.2.2 s then 1 else 0
    else 0

theorem envTensorPrefix_commute_midOp {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] {P : TC.Protocol D In Out} {R LA LB : Type}
    [Fintype R] [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (K : Fin P.L → CMatrix (Option (LA ⊕ LB))) (n : ℕ) (j : Fin P.L) :
    Commute (envTensorPrefix (X := Fin D × P.Mem) (R := R) K n) (LC.midOp P R LA LB j) := by
  show _ * _ = _ * _
  ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
  simp only [envTensorPrefix, LC.midOp, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x₁, r₂, e₂), Finset.sum_eq_single (x₂, r₁, e₁)]
  · by_cases hr : r₁ = r₂
    · subst hr; simp [mul_comm]
    · simp [hr, Ne.symm hr]
  · intro ⟨x', r', e'⟩ _ hne
    by_cases h1 : x' = x₂ ∧ r₁ = r' ∧ e₁ = e'
    · rcases h1 with ⟨rfl, rfl, rfl⟩; exact absurd rfl hne
    · by_cases hx : x' = x₂
      · have hne' : (r₁, e₁) ≠ (r', e') := fun h => h1 ⟨hx, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        simp [hx, hne']
      · simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro ⟨x', r', e'⟩ _ hne
    by_cases h1 : x₁ = x' ∧ r' = r₂ ∧ e' = e₂
    · rcases h1 with ⟨rfl, rfl, rfl⟩; exact absurd rfl hne
    · by_cases hx : x₁ = x'
      · have hne' : (r', e') ≠ (r₂, e₂) := fun h => h1 ⟨hx, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
        simp [hx, hne']
      · simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem envTensorPrefix_commute_envRegOp_ge {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (K : Fin L → CMatrix (Option Lab)) (n : ℕ) (j : Fin L) (hnj : n ≤ j.1) (M : CMatrix (Option Lab)) :
    Commute (envTensorPrefix (X := X) (R := R) K n) (envRegOp (X := X) (R := R) j M) := by
  show _ * _ = _ * _
  ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
  simp only [envTensorPrefix, envRegOp_apply, Matrix.mul_apply, Matrix.of_apply]
  by_cases hxr : x₁ = x₂ ∧ r₁ = r₂
  · rcases hxr with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single (x₁, r₁, Function.update e₂ j (e₁ j)),
      Finset.sum_eq_single (x₁, r₁, Function.update e₁ j (e₂ j))]
    · simp only [and_self, if_true, Function.update_self, Function.update_idem]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Nat.not_lt_of_ge hnj, if_false, Function.update_self, if_true, one_mul]
      have hpeq : (∏ s ∈ Finset.univ.erase j, if s.1 < n then K s (e₁ s) (Function.update e₂ j (e₁ j) s)
            else if e₁ s = Function.update e₂ j (e₁ j) s then 1 else 0) =
          (∏ s ∈ Finset.univ.erase j, if s.1 < n then K s (Function.update e₁ j (e₂ j) s) (e₂ s)
            else if Function.update e₁ j (e₂ j) s = e₂ s then 1 else 0) :=
        Finset.prod_congr rfl fun s hs => by
          have hsj : s ≠ j := Finset.ne_of_mem_erase hs
          have hq1 : Function.update e₂ j (e₁ j) s = e₂ s := Function.update_of_ne hsj _ _
          have hq2 : Function.update e₁ j (e₂ j) s = e₁ s := Function.update_of_ne hsj _ _
          rw [hq1, hq2]
      rw [hpeq, mul_comm]
    · intro ⟨x', r', e'⟩ _ hne
      by_cases h1 : x₁ = x' ∧ r₁ = r' ∧ Function.update e₁ j none = Function.update e' j none
      · rcases h1 with ⟨rfl, rfl, hu⟩
        have hne' : e' j ≠ e₂ j := fun he => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
          by_cases hq : q = j
          · subst hq; simpa using he
          · simpa [hq] using (congrFun hu q).symm)))
        simp only [and_self, if_true]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.not_lt_of_ge hnj, hne']), mul_zero]
      · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ⟨x', r', e'⟩ _ hne
      by_cases h1 : x' = x₁ ∧ r' = r₁ ∧ Function.update e' j none = Function.update e₂ j none
      · rcases h1 with ⟨rfl, rfl, hu⟩
        have hne' : e₁ j ≠ e' j := fun he => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
          by_cases hq : q = j
          · subst hq; simpa using he.symm
          · simpa [hq] using congrFun hu q)))
        simp only [and_self, if_true]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.not_lt_of_ge hnj, hne']), zero_mul]
      · by_cases hx : x' = x₁ ∧ r' = r₁
        · rcases hx with ⟨rfl, rfl⟩
          have hu' : ¬ Function.update e' j none = Function.update e₂ j none := fun h => h1 ⟨rfl, rfl, h⟩
          simp [envTensorPrefix, hu']
        · simp only [envTensorPrefix, Matrix.of_apply]; split_ifs with h; exact absurd ⟨h.1.symm, h.2.symm⟩ hx; simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro ⟨x', r', e'⟩ _
      simp only [envTensorPrefix, envRegOp_apply, Matrix.of_apply]
      split_ifs with ha hb <;> try simp
      exact absurd ⟨ha.1.trans hb.1, ha.2.1.trans hb.2⟩ hxr
    · intro ⟨x', r', e'⟩ _
      simp only [envTensorPrefix, envRegOp_apply, Matrix.of_apply]
      split_ifs with ha hb <;> try simp
      exact absurd ⟨ha.1.trans hb.1, ha.2.trans hb.2.1⟩ hxr

theorem envTensorPrefix_commute_supA_slots
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    (K : Fin P.L → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (n : ℕ) (j : Fin P.L) (hnj : n ≤ j.1) :
    Commute (envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K n)
      (supA_slots P S p h₀ θ m j) := by
  have hS_loc : ∀ (x₁ x₂ : Fin D × P.Mem) (r₁ r₂ : LC.Ref k × SupRem k m)
      (e₁ e₂ e₁' e₂' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      e₁ j = e₁' j → e₂ j = e₂' j →
      Function.update e₁ j none = Function.update e₂ j none →
      Function.update e₁' j none = Function.update e₂' j none →
      supA_slots P S p h₀ θ m j (x₁, r₁, e₁) (x₂, r₂, e₂) =
        supA_slots P S p h₀ θ m j (x₁, r₁, e₁') (x₂, r₂, e₂') := by
    intro x₁ x₂ r₁ r₂ e₁ e₂ e₁' e₂' h1 h2 hu1 hu2
    have hupd_self : ∀ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), Function.update e j none = e ↔ e j = none :=
      fun e => ⟨fun h => by simpa using (congrFun h j).symm,
        fun h => funext fun q => by
          by_cases hq : q = j
          · subst hq; simp [h]
          · simp [hq]⟩
    have hnone_eq : (e₂ j = none) ↔ (e₂' j = none) := by rw [h2]
    have hslot_eq : ∀ θ' : LC.Theta2 k,
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ') (LC.boxB2 S θ') j (x₁, r₁.1, e₁) (x₂, r₂.1, e₂) =
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ') (LC.boxB2 S θ') j (x₁, r₁.1, e₁') (x₂, r₂.1, e₂') := fun θ' => by
      simp only [LC.slotOp, Matrix.of_apply, h1, h2, hu1, hu2, hupd_self, hnone_eq]
    have hslot_eq' : LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ 1)) (LC.boxB2 S (setThetaV θ h₀ 1)) j (x₁, r₁.1, e₁) (x₂, r₂.1, e₂) =
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ 1)) (LC.boxB2 S (setThetaV θ h₀ 1)) j (x₁, r₁.1, e₁') (x₂, r₂.1, e₂') := by
      simp only [LC.slotOp, Matrix.of_apply, h1, h2, hu1, hu2, hupd_self, hnone_eq]
    by_cases hpat : P.pattern j = false
    · simp only [supA_slots, supSlotMatrix, Matrix.of_apply, h1, h2, hu1, hu2, hupd_self, hnone_eq, hslot_eq θ, hslot_eq', hpat, ne_eq, not_true_eq_false, if_false, true_and, and_true]
    · simp only [supA_slots, supSlotMatrix, Matrix.of_apply, h1, h2, hu1, hu2, hupd_self, hnone_eq, hslot_eq θ, hslot_eq', hpat, ne_eq, Bool.true_eq_false, not_false_eq_true, if_true, true_and, and_true]
  have hS_zero : ∀ (x₁ x₂ : Fin D × P.Mem) (r₁ r₂ : LC.Ref k × SupRem k m)
      (e₁ e₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      Function.update e₁ j none ≠ Function.update e₂ j none →
      supA_slots P S p h₀ θ m j (x₁, r₁, e₁) (x₂, r₂, e₂) = 0 := by
    intro x₁ x₂ r₁ r₂ e₁ e₂ hne
    simp only [supA_slots, supSlotMatrix, Matrix.of_apply, hne, and_false, if_false]
  show _ * _ = _ * _
  ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
  simp only [envTensorPrefix, Matrix.mul_apply, Matrix.of_apply]
  have hL : ∑ ω', (if x₁ = ω'.1 ∧ r₁ = ω'.2.1 then
        ∏ s : Fin P.L, if s.1 < n then K s (e₁ s) (ω'.2.2 s) else if e₁ s = ω'.2.2 s then 1 else 0 else 0) *
        supA_slots P S p h₀ θ m j ω' (x₂, r₂, e₂) =
      (∏ s ∈ Finset.univ.erase j, if s.1 < n then K s (e₁ s) (e₂ s) else if e₁ s = e₂ s then 1 else 0) *
        supA_slots P S p h₀ θ m j (x₁, r₁, Function.update e₂ j (e₁ j)) (x₂, r₂, e₂) := by
    rw [Finset.sum_eq_single (x₁, r₁, Function.update e₂ j (e₁ j))]
    · simp only [and_self, if_true]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Nat.not_lt_of_ge hnj, if_false, Function.update_self, if_true, one_mul]
      congr 1; exact Finset.prod_congr rfl fun s hs => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    · intro ⟨x', r', e'⟩ _ hne
      by_cases hx : x₁ = x' ∧ r₁ = r'
      · rcases hx with ⟨rfl, rfl⟩
        by_cases hu : Function.update e' j none = Function.update e₂ j none
        · have hne' : e₁ j ≠ e' j := fun he => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
            by_cases hq : q = j
            · subst hq; simpa using he.symm
            · simpa [hq] using congrFun hu q)))
          simp only [and_self, if_true]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.not_lt_of_ge hnj, hne']), zero_mul]
        · rw [hS_zero _ _ _ _ _ _ hu, mul_zero]
      · simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR : ∑ ω', supA_slots P S p h₀ θ m j (x₁, r₁, e₁) ω' *
        (if ω'.1 = x₂ ∧ ω'.2.1 = r₂ then
          ∏ s : Fin P.L, if s.1 < n then K s (ω'.2.2 s) (e₂ s) else if ω'.2.2 s = e₂ s then 1 else 0 else 0) =
      supA_slots P S p h₀ θ m j (x₁, r₁, e₁) (x₂, r₂, Function.update e₁ j (e₂ j)) *
        (∏ s ∈ Finset.univ.erase j, if s.1 < n then K s (e₁ s) (e₂ s) else if e₁ s = e₂ s then 1 else 0) := by
    rw [Finset.sum_eq_single (x₂, r₂, Function.update e₁ j (e₂ j))]
    · simp only [and_self, if_true]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Nat.not_lt_of_ge hnj, if_false, Function.update_self, if_true, one_mul]
      congr 1; exact Finset.prod_congr rfl fun s hs => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    · intro ⟨x', r', e'⟩ _ hne
      by_cases hx : x' = x₂ ∧ r' = r₂
      · rcases hx with ⟨rfl, rfl⟩
        by_cases hu : Function.update e₁ j none = Function.update e' j none
        · have hne' : e' j ≠ e₂ j := fun he => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
            by_cases hq : q = j
            · subst hq; simpa using he
            · simpa [hq] using (congrFun hu q).symm)))
          simp only [and_self, if_true]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.not_lt_of_ge hnj, hne']), mul_zero]
        · rw [hS_zero _ _ _ _ _ _ hu, zero_mul]
      · simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, hR]
  rw [hS_loc x₁ x₂ r₁ r₂ (Function.update e₂ j (e₁ j)) e₂ e₁ (Function.update e₁ j (e₂ j))
    (by simp) (by simp) (by simp) (by simp), mul_comm]

theorem envTensorPrefix_succ {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (K : Fin L → CMatrix (Option Lab)) (n : ℕ) (hn' : n < L) :
    let j : Fin L := ⟨n, hn'⟩
    envTensorPrefix (X := X) (R := R) K (n + 1) =
      envRegOp (X := X) (R := R) j (K j) * envTensorPrefix (X := X) (R := R) K n := by
  intro j
  ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
  rw [Matrix.mul_apply]
  by_cases hxr : x₁ = x₂ ∧ r₁ = r₂
  · rcases hxr with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single (x₁, r₁, Function.update e₁ j (e₂ j))]
    · simp only [envTensorPrefix, envRegOp_apply, Matrix.of_apply, and_self, if_true, Function.update_idem, Function.update_self]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [j, Nat.lt_succ_self, if_true, Nat.lt_irrefl, if_false, Function.update_self, one_mul]
      congr 1; refine Finset.prod_congr rfl fun q hq => ?_
      have hqj : q ≠ j := Finset.ne_of_mem_erase hq
      have hq_eq : Function.update e₁ j (e₂ j) q = e₁ q := Function.update_of_ne hqj _ _
      change (if q.1 < n + 1 then K q (e₁ q) (e₂ q) else if e₁ q = e₂ q then 1 else 0) =
        (if q.1 < n then K q (Function.update e₁ j (e₂ j) q) (e₂ q)
          else if Function.update e₁ j (e₂ j) q = e₂ q then 1 else 0)
      by_cases hqn : q.1 < n
      · simp [hq_eq, hqn, Nat.lt_succ_of_lt hqn]
      · have hqn' : ¬ q.1 < n + 1 := by have : q.1 ≠ n := fun h => hqj (Fin.ext h); omega
        simp [hq_eq, hqn, hqn']
    · intro ⟨x', r', e'⟩ _ hne
      by_cases h1 : x₁ = x' ∧ r₁ = r' ∧ Function.update e₁ j none = Function.update e' j none
      · rcases h1 with ⟨rfl, rfl, hupd⟩
        have hne' : e' j ≠ e₂ j := fun hj' => hne (Prod.ext rfl (Prod.ext rfl (funext fun q => by
          by_cases hq : q = j
          · subst hq; simpa using hj'
          · simpa [hq] using (congrFun hupd q).symm)))
        simp only [envTensorPrefix, envRegOp_apply, Matrix.of_apply, and_self, if_true]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [j, hne']), mul_zero]
      · simp [envRegOp_apply, h1]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  · refine (show envTensorPrefix (X := X) (R := R) K (n + 1) (x₁, r₁, e₁) (x₂, r₂, e₂) = 0 by
        simp only [envTensorPrefix, Matrix.of_apply, hxr, if_false]).trans
      (Finset.sum_eq_zero fun ⟨x', r', e'⟩ _ => by
        by_cases h1 : x₁ = x' ∧ r₁ = r'
        · have h2 : ¬ (x' = x₂ ∧ r' = r₂) := fun h => hxr ⟨h1.1.trans h.1, h1.2.trans h.2⟩
          simp [envTensorPrefix, Matrix.of_apply, h2]
        · simp only [envRegOp_apply]; rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), zero_mul]).symm

theorem comm_step_mulVec_uva {Ω : Type} [Fintype Ω]
    (A B M K₁ K₂ S : Matrix Ω Ω ℂ) (v : Ω → ℂ)
    (hBM : Commute B M) (hAM : Commute A M) (hBK₁ : Commute B K₁) (hBS : Commute B S)
    (hK : A * K₁ = K₂) :
    (A * B) *ᵥ (M *ᵥ (K₁ *ᵥ (S *ᵥ v))) = M *ᵥ ((K₂ * S) *ᵥ (B *ᵥ v)) := by
  calc (A * B) *ᵥ (M *ᵥ (K₁ *ᵥ (S *ᵥ v)))
      = (A * (B * M) * (K₁ * S)) *ᵥ v := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (A * (M * B) * (K₁ * S)) *ᵥ v := by rw [hBM.eq]
    _ = ((A * M) * (B * K₁) * S) *ᵥ v := by simp only [Matrix.mul_assoc]
    _ = ((M * A) * (K₁ * B) * S) *ᵥ v := by rw [hAM.eq, hBK₁.eq]
    _ = (M * (A * K₁) * (B * S)) *ᵥ v := by simp only [Matrix.mul_assoc]
    _ = (M * K₂ * (S * B)) *ᵥ v := by rw [hK, hBS.eq]
    _ = M *ᵥ ((K₂ * S) *ᵥ (B *ᵥ v)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

set_option maxHeartbeats 4000000 in
theorem supA_dir_recHist_normSq_eq_signedLDirOut
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    (a : ℝ) (M : CMatrix (TC.Dat k)) (mask : Fin P.L → Bool) (w_dir : TC.Dat k → ℂ)
    (ψ : (Fin 2 × Fin D) × (LC.Ref k × SupRem k m) → ℂ)
    (rd : Fin P.L → SignedLDirRec des) :
    let rf := LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
      supA_recHist P S des p h₀ θ m ψ (fun j => (rd j).sample) P.L
    ∑ ω, ‖(signedLDirOut P (LC.Ref k × SupRem k m) des w_dir rd *ᵥ
        (signedLOut P (LC.Ref k × SupRem k m) des a M mask (fun j => (rd j).toSignedL) *ᵥ rf)) ω‖ ^ 2 =
      ∑ ω, ‖supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd P.L ω‖ ^ 2 := by
  classical
  intro rf
  let K (s : Fin P.L) := signedLDirStepKraus des P.pattern w_dir s (rd s) *
    signedLStepKraus des P.pattern a M mask s (fun j => (rd j).sample) (rd s).toSignedL
  have hpref : ∀ n ≤ P.L,
      envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K n *ᵥ
        supA_recHist P S des p h₀ θ m ψ (fun j => (rd j).sample) n =
      supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd n := by
    intro n; induction n with
    | zero =>
      intro _; rw [show envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K 0 = 1 by
        ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
        simp only [envTensorPrefix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, funext_iff,
          Nat.not_lt_zero, if_false]
        by_cases hxr : x₁ = x₂ ∧ r₁ = r₂
        · rcases hxr with ⟨rfl, rfl⟩; simp only [and_self, true_and, if_true]
          by_cases he : ∀ x, e₁ x = e₂ x
          · simp [he]
          · rw [if_neg he]; push Not at he; rcases he with ⟨x, hx⟩
            exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
        · by_cases h1 : x₁ = x₂ <;> by_cases h2 : r₁ = r₂ <;> simp_all]
      exact Matrix.one_mulVec _
    | succ n ih =>
      intro hn; have hn' : n < P.L := Nat.lt_of_succ_le hn
      let j : Fin P.L := ⟨n, hn'⟩
      have hsplit : envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K (n + 1) =
          envRegOp j (K j) * envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K n :=
        envTensorPrefix_succ K n hn'
      have hcomm_M : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (K j))
          (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j) :=
        envRegOp_commute_midOp P (LC.Ref k × SupRem k m) j j (K j)
      have hcomm_P_M : Commute (envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K n)
          (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j) :=
        envTensorPrefix_commute_midOp K n j
      have hcomm_P_S : Commute (envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K n)
          (supA_slots P S p h₀ θ m j) :=
        envTensorPrefix_commute_supA_slots P S p h₀ θ m K n j le_rfl
      have hmul_K : envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (K j) *
            envRegOp j (regKraus des (rd j).sample) =
          envRegOp j (signedLDirKraus des P.pattern a M mask w_dir j rd (rd j)) := by
        rw [← envRegOp_mul]; congr 1
        have hsam : (fun q => (rd q).toSignedL.sample) = (fun q => (rd q).sample) :=
          funext fun q => by cases rd q <;> rfl
        have hsamj : (rd j).toSignedL.sample = (rd j).sample := congrFun hsam j
        change (signedLDirStepKraus des P.pattern w_dir j (rd j) *
              signedLStepKraus des P.pattern a M mask j (fun q => (rd q).sample) (rd j).toSignedL) *
            regKraus des (rd j).sample =
          signedLDirStepKraus des P.pattern w_dir j (rd j) *
            (signedLStepKraus des P.pattern a M mask j (fun q => (rd q).toSignedL.sample) (rd j).toSignedL *
              regKraus des (rd j).toSignedL.sample)
        rw [Matrix.mul_assoc, hsam, hsamj]
      dsimp only [supA_recHist, supA_dir_recHist] at ih ⊢
      rw [LC.historyWith_succ P _ _ hn', LC.historyWith_succ P _ _ hn',
        hsplit, ← ih (by omega)]
      have hcomm_PK : Commute (envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K n)
          (envRegOp j (regKraus des (rd j).sample)) :=
        envTensorPrefix_commute_envRegOp_ge K n j le_rfl _
      simp only [Matrix.mulVec_mulVec]
      refine congrArg (· *ᵥ _) ?_
      calc (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (K j) * envTensorPrefix K n) *
              (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j *
                (envRegOp j (regKraus des (rd j).sample) * supA_slots P S p h₀ θ m j))
          = envRegOp j (K j) * (envTensorPrefix K n * LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j) *
              (envRegOp j (regKraus des (rd j).sample) * supA_slots P S p h₀ θ m j) := by simp only [Matrix.mul_assoc]
        _ = envRegOp j (K j) * (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j * envTensorPrefix K n) *
              (envRegOp j (regKraus des (rd j).sample) * supA_slots P S p h₀ θ m j) := by rw [hcomm_P_M.eq]
        _ = (envRegOp j (K j) * LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j) *
              (envTensorPrefix K n * envRegOp j (regKraus des (rd j).sample)) * supA_slots P S p h₀ θ m j := by
              simp only [Matrix.mul_assoc]
        _ = (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j * envRegOp j (K j)) *
              (envRegOp j (regKraus des (rd j).sample) * envTensorPrefix K n) * supA_slots P S p h₀ θ m j := by
              rw [hcomm_M.eq, hcomm_PK.eq]
        _ = LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j *
              (envRegOp j (K j) * envRegOp j (regKraus des (rd j).sample)) *
              (envTensorPrefix K n * supA_slots P S p h₀ θ m j) := by simp only [Matrix.mul_assoc]
        _ = LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j *
              envRegOp j (signedLDirKraus des P.pattern a M mask w_dir j rd (rd j)) *
              (supA_slots P S p h₀ θ m j * envTensorPrefix K n) := by rw [hmul_K, hcomm_P_S.eq]
        _ = LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j *
              ((envRegOp j (signedLDirKraus des P.pattern a M mask w_dir j rd (rd j)) * supA_slots P S p h₀ θ m j) *
                envTensorPrefix K n) := by simp only [Matrix.mul_assoc]
  have hmul_out : signedLDirOut P (LC.Ref k × SupRem k m) des w_dir rd *
        signedLOut P (LC.Ref k × SupRem k m) des a M mask (fun j => (rd j).toSignedL) =
      envTensorOut P (LC.Ref k × SupRem k m) K := by
    ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
    simp only [signedLDirOut, signedLOut, envTensorOut, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply]
    by_cases hxr : x₁ = x₂ ∧ r₁ = r₂
    · rcases hxr with ⟨rfl, rfl⟩; simp only [and_self, if_true, one_mul]
      have hsam : (fun j => (rd j).toSignedL.sample) = (fun j => (rd j).sample) :=
        funext fun j => by cases rd j <;> rfl
      simp only [hsam]
      have : ∑ ω' : LC.OmegaOut P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
            (if x₁ = ω'.1 ∧ r₁ = ω'.2.1 then ∏ s, signedLDirStepKraus des P.pattern w_dir s (rd s) (e₁ s) (ω'.2.2 s) else 0) *
            (if ω'.1 = x₁ ∧ ω'.2.1 = r₁ then ∏ s, signedLStepKraus des P.pattern a M mask s (fun j => (rd j).sample) (rd s).toSignedL (ω'.2.2 s) (e₂ s) else 0) =
          ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            (∏ s, signedLDirStepKraus des P.pattern w_dir s (rd s) (e₁ s) (e' s)) *
            (∏ s, signedLStepKraus des P.pattern a M mask s (fun j => (rd j).sample) (rd s).toSignedL (e' s) (e₂ s)) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun e' => (x₁, r₁, e')))]
        · rw [Finset.sum_image fun _ _ _ _ h => congrArg (fun z => z.2.2) h]
          exact Finset.sum_congr rfl fun _ _ => by simp
        · intro ⟨x', r', e'⟩ _ hnot
          have hne : ¬ (x₁ = x' ∧ r₁ = r') := fun ⟨a, b⟩ => hnot (Finset.mem_image.2 ⟨e', Finset.mem_univ _, by subst a b; rfl⟩)
          simp [hne]
      rw [this]
      calc ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            (∏ s : Fin P.L, signedLDirStepKraus des P.pattern w_dir s (rd s) (e₁ s) (e' s)) *
            (∏ s : Fin P.L, signedLStepKraus des P.pattern a M mask s (fun j => (rd j).sample) (rd s).toSignedL (e' s) (e₂ s))
          = ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∏ s : Fin P.L, signedLDirStepKraus des P.pattern w_dir s (rd s) (e₁ s) (e' s) *
                signedLStepKraus des P.pattern a M mask s (fun j => (rd j).sample) (rd s).toSignedL (e' s) (e₂ s) :=
            Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
        _ = ∏ s : Fin P.L, ∑ c, signedLDirStepKraus des P.pattern w_dir s (rd s) (e₁ s) c *
              signedLStepKraus des P.pattern a M mask s (fun j => (rd j).sample) (rd s).toSignedL c (e₂ s) :=
            (Fintype.prod_sum (fun (s : Fin P.L) (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) =>
              signedLDirStepKraus des P.pattern w_dir s (rd s) (e₁ s) c *
                signedLStepKraus des P.pattern a M mask s (fun j => (rd j).sample) (rd s).toSignedL c (e₂ s))).symm
        _ = ∏ s : Fin P.L, K s (e₁ s) (e₂ s) := Finset.prod_congr rfl fun s _ => by
            dsimp only [K]; rw [Matrix.mul_apply]
    · rw [if_neg hxr]; refine (Finset.sum_eq_zero fun ⟨x', r', e'⟩ _ => by
        by_cases h1 : x₁ = x' ∧ r₁ = r'
        · have h2 : ¬ (x' = x₂ ∧ r' = r₂) := fun h => hxr ⟨h1.1.trans h.1, h1.2.trans h.2⟩
          simp [h2]
        · simp [h1])
  have hcomm_post : envTensorOut P (LC.Ref k × SupRem k m) K *
        LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =
      LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) *
        envTensorPrefix (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) K P.L := by
    ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (x₁, r₁, e₂), Finset.sum_eq_single (x₂, r₁, e₁)]
    · simp only [envTensorOut, envTensorPrefix, LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.of_apply, and_self, if_true, one_mul, mul_one]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [true_and, if_true, one_mul]
        rw [show (∏ j : Fin P.L, K j (e₁ j) (e₂ j)) =
            ∏ s : Fin P.L, if (s : ℕ) < P.L then K s (e₁ s) (e₂ s) else if e₁ s = e₂ s then 1 else 0 from
          Finset.prod_congr rfl fun s _ => by rw [if_pos s.isLt]]
        ring
      · simp [hr]
    · intro ⟨x', r', e'⟩ _ hne
      simp only [envTensorPrefix, LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases h1 : r₁ = r' ∧ e₁ = e'
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : x' = x₂
        · subst h2; exact absurd rfl hne
        · simp [h2]
      · by_cases h1r : r₁ = r'
        · subst h1r; have h1e : e₁ ≠ e' := fun h => h1 ⟨rfl, h⟩
          simp [h1e]
        · simp [h1r]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · intro ⟨x', r', e'⟩ _ hne
      simp only [envTensorOut, LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases h1 : x₁ = x' ∧ r₁ = r'
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : r₁ = r₂ ∧ e' = e₂
        · exact absurd (by rw [h2.2]) hne
        · by_cases hr : r₁ = r₂
          · subst hr; have : e' ≠ e₂ := fun h => h2 ⟨rfl, h⟩
            simp [this]
          · simp [hr]
      · simp [h1]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  rw [Matrix.mulVec_mulVec, hmul_out, Matrix.mulVec_mulVec, hcomm_post, ← Matrix.mulVec_mulVec, hpref P.L le_rfl]
  have hpost_iso := TC.sum_norm_sq_mulVec_eq (LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (supA_dir_recHist P S des p h₀ θ m a M mask w_dir ψ rd P.L)
  rw [hpost_iso]
  have hp1 : (LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))ᴴ *
      LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) = 1 := by
    simp only [LC.postOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← Matrix.mul_kronecker_mul, P.post_iso]
    ext ⟨x₁, r₁, e₁⟩ ⟨x₂, r₂, e₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_mul, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = x₂ <;> by_cases h2 : r₁ = r₂ <;> by_cases h3 : e₁ = e₂ <;> simp [h1, h2, h3]
  rw [hp1, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun ω _ => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 1200000 in
theorem transJRef_commute_op1_uva
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (a : TC.Addr P.L) (A : CMatrix (TC.Dat k))
    (hne_t : a ≠ .slotIn t) (hne_ref : a ≠ .ref)
    (hne_pri : ∀ q ∈ priorRegsB P des r t, a ≠ q) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    Commute (transJRef P rL hrL des θ_val t r) ((uvRefEnvRegs P.L k).op1 a A) := by
  intro rL hrL
  let ℛ := uvRefEnvRegs P.L k
  unfold transJRef; dsimp only
  refine Commute.mul_left ?_ ?_
  · exact ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
      (fun B => ℛ.op1_commute hne_t A B) (fun q hq B => ℛ.op1_commute (hne_pri q hq) A B)
      θ_val).2.2.2 (fun B => ℛ.op1_commute hne_ref A B)).symm
  · change Commute (ℛ.op2 .ref (.slotIn t) 1) (ℛ.op1 a A)
    rw [ℛ.op2_one (by simp)]
    exact (ℛ.op1_commute hne_ref A 1).symm.mul_left (ℛ.op1_commute hne_t A 1).symm

open Classical in
theorem commute_envRegOpRE_slot_uva {R : Type} [Fintype R] [DecidableEq R]
    {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (s s' : Fin L) (hss : s ≠ s') (M : CMatrix (Option Lab))
    (L_s : TC.Lens (Option Lab) (TC.Dat k)) (B : CMatrix (TC.Dat k)) :
    Commute (envRegOpRE (R := R) s M)
      (Matrix.of fun (p q : R × TC.Env L Lab) =>
        if p.1 = q.1 ∧ Function.update p.2 s' none = Function.update q.2 s' none then
          match L_s.get (p.2 s'), L_s.get (q.2 s') with
          | some u, some v => if L_s.set (p.2 s') v = q.2 s' then B u v else 0
          | _, _ => 0
        else 0) := by
  ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (r₁, Function.update e₁ s (e₂ s)),
    Finset.sum_eq_single (r₁, Function.update e₁ s' (e₂ s'))]
  · simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Function.update_idem, Function.update_self, Function.update_of_ne hss.symm, Function.update_of_ne hss]
    by_cases hr : r₁ = r₂
    · subst hr; simp only [true_and, if_true, one_mul]
      have hu : (Function.update (Function.update e₁ s (e₂ s)) s' none = Function.update e₂ s' none) ↔
          (Function.update (Function.update e₁ s' (e₂ s')) s none = Function.update e₂ s none) := by
        constructor <;> intro h <;> funext q <;> have hq := congrFun h q
        · by_cases hqs : q = s
          · subst hqs; simp [hss]
          · by_cases hqs' : q = s'
            · subst hqs'; simp [hss.symm]
            · simpa [hqs, hqs'] using hq
        · by_cases hqs : q = s
          · subst hqs; simp [hss]
          · by_cases hqs' : q = s'
            · subst hqs'; simp [hss.symm]
            · simpa [hqs, hqs'] using hq
      by_cases h1 : Function.update (Function.update e₁ s (e₂ s)) s' none = Function.update e₂ s' none
      · have h2 := hu.mp h1
        simp only [h1, h2, true_and, if_true]
        exact mul_comm _ _
      · have h2 : ¬ (Function.update (Function.update e₁ s' (e₂ s')) s none = Function.update e₂ s none) := mt hu.mpr h1
        simp [h1, h2]
    · simp [hr]
  · intro ⟨rp, ep⟩ _ hne
    simp only [Matrix.of_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : r₁ = rp ∧ Function.update e₁ s' none = Function.update ep s' none ∧
        rp = r₂ ∧ Function.update ep s none = Function.update e₂ s none
    · rcases h1 with ⟨rfl, hupd', rfl, hupd⟩
      exfalso; apply hne; refine Prod.ext rfl (funext fun q => ?_)
      by_cases hqs' : q = s'
      · subst hqs'; simpa [hss.symm] using congrFun hupd q
      · simpa [hqs'] using (congrFun hupd' q).symm
    · by_cases hr1 : r₁ = rp
      · subst hr1
        by_cases hu' : Function.update e₁ s' none = Function.update ep s' none
        · by_cases hr2 : r₁ = r₂
          · subst hr2
            have hne_u : Function.update ep s none ≠ Function.update e₂ s none := fun h => h1 ⟨rfl, hu', rfl, h⟩
            simp [hne_u]
          · simp [hr2]
        · simp [hu']
      · simp [hr1]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'
  · intro ⟨rp, ep⟩ _ hne
    simp only [Matrix.of_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : r₁ = rp ∧ Function.update e₁ s none = Function.update ep s none ∧
        rp = r₂ ∧ Function.update ep s' none = Function.update e₂ s' none
    · rcases h1 with ⟨rfl, hupd, rfl, hupd'⟩
      exfalso; apply hne; refine Prod.ext rfl (funext fun q => ?_)
      by_cases hqs : q = s
      · subst hqs; simpa [hss] using congrFun hupd' q
      · simpa [hqs] using (congrFun hupd q).symm
    · by_cases hr1 : r₁ = rp
      · subst hr1
        by_cases hu : Function.update e₁ s none = Function.update ep s none
        · by_cases hr2 : r₁ = r₂
          · subst hr2
            have hne_u : Function.update ep s' none ≠ Function.update e₂ s' none := fun h => h1 ⟨rfl, hu, rfl, h⟩
            simp [hne_u]
          · simp [hr2]
        · simp [hu]
      · simp [hr1]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'

theorem op1_slot_eq_uva {L : ℕ} (s' : Fin L)
    (L_s : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k))
    (a : TC.Addr L) (B : CMatrix (TC.Dat k))
    (hlens : (uvRefEnvRegs L k).lens a = (TC.Lens.pi s' L_s).snd) :
    (uvRefEnvRegs L k).op1 a B =
      Matrix.of fun (p q : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) =>
        if p.1 = q.1 ∧ Function.update p.2 s' none = Function.update q.2 s' none then
          match L_s.get (p.2 s'), L_s.get (q.2 s') with
          | some u, some v => if L_s.set (p.2 s') v = q.2 s' then B u v else 0
          | _, _ => 0
        else 0 := by
  ext ⟨ra, ea⟩ ⟨rb, eb⟩
  simp only [TC.Regs.op1_apply, hlens, TC.Lens.snd, TC.Lens.pi, TC.Lens.link, Matrix.of_apply]
  cases h1 : L_s.get (ea s') <;> cases h2 : L_s.get (eb s') <;> simp [h1, h2, Option.elim]
  rename_i u v
  have hiff : (ra = rb ∧ Function.update ea s' (L_s.set (ea s') v) = eb) ↔
      (ra = rb ∧ Function.update ea s' none = Function.update eb s' none ∧ L_s.set (ea s') v = eb s') := by
    constructor
    · rintro ⟨rfl, hupd⟩; refine ⟨rfl, funext fun q => ?_, by simpa using congrFun hupd s'⟩
      by_cases hq : q = s'
      · subst hq; simp
      · simpa [hq] using congrFun hupd q
    · rintro ⟨rfl, hupd, hs'⟩; refine ⟨rfl, funext fun q => ?_⟩
      by_cases hq : q = s'
      · subst hq; simpa using hs'
      · simpa [hq] using congrFun hupd q
  by_cases hcond : ra = rb ∧ Function.update ea s' none = Function.update eb s' none ∧ L_s.set (ea s') v = eb s'
  · rw [if_pos (hiff.mpr hcond), if_pos ⟨hcond.1, hcond.2.1⟩, if_pos hcond.2.2]
  · rw [if_neg (mt hiff.mp hcond)]
    by_cases h12 : ra = rb ∧ Function.update ea s' none = Function.update eb s' none
    · rw [if_pos h12, if_neg fun h3 => hcond ⟨h12.1, h12.2, h3⟩]
    · rw [if_neg h12]

set_option maxHeartbeats 800000 in
theorem commute_bellAt_pair_uva {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} {E : Matrix Ω Ω ℂ} (hab : a ≠ b)
    (ha : ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 a A))
    (hb : ∀ A : CMatrix (TC.Dat k), Commute E (ℛ.op1 b A)) :
    Commute E (ℛ.bellAt a b) := by
  rw [ℛ.bellAt_eq_sum_pauli hab]
  refine Commute.smul_right ?_ _
  rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun Q _ => ((ha (LC.pauli Q)).mul_right (hb (LC.pauli Q)ᵀ)).eq


end DerivUHSqLe
end LAppDerivUVAAux
end DerivU
end
end Indefinite.LApp
