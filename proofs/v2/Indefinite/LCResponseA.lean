import Indefinite.LCHaar
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The abstract response setting and the pointwise identities C8–C9 (`LCResponseA`)

First, self-contained part of `LCResponse` (consumers import `Indefinite.LCResponse` only).  It
holds the abstract setting `ResponseSetting` of claims C8–C11, its derived objects, and the
identities that hold at each value `θ` of the hidden parameters:
* the derivative of the corrected output `w = C† v` along a flow (C8.1, step 1);
* the response identity C8: `C† 𝒟v = 𝒟w + i Z_h M w`, hence
  `⟨v|Z_{h'}𝒟v⟩ − i⟨w|ΣM|w⟩ = ⟨w|Z_{h'}𝒟w⟩`;
* C9: only the cross terms between `w_+` and `w_-` survive;
* the pointwise bound `‖𝒟w‖ ≤ ‖𝒟v‖ + ‖M w‖`.

`LCResponse` adds the root mean square norm `L2`, the integration by parts C10 and eq.
`(response)` (C11).

**Paper.** Section 3, `sec:causal`: "Differentiating `v = C_second w` gives
`C†𝒟v = 𝒟w + i Z_h M w`", and the difference between the circuit term and the output term is
`⟨w|Z_{h'}𝒟w⟩`, in which "only cross terms survive ... since `Z_{h'}` exchanges the two
eigenspaces" of `X_h X_{h'}`.  Appendix B, `app:variation`: the proof "works in either order for
any Haar derivatives with Hermitian coefficients" independent of the differentiated gates
(claim C22).

**Plan.** Tier C outline 5.2 (row `LCResponse`) and R12; lower-bound outline 1.A D7
(correction, `w`, `Σ`, `P_±`) and D9 (variations, `𝒟`, `M`), 1.C C8, C9 and C22, 2.B (paragraph
"C8–C11 (response; `LCResponse`)", steps 1–3) and 5.3 (`LCResponse`).

## Conventions

* Vectors are functions `Ω → ℂ` on a finite type.  The inner product `⟨x|y⟩` is `star x ⬝ᵥ y`
  (antilinear in `x`), and the squared Euclidean norm is `∑ i, ‖x i‖ ^ 2` (`‖x‖` would be the
  sup norm; see `TCOpNormA`).
* Derivatives along a flow are entrywise `HasDerivAt` at `t = 0`, as in `LCHaar`.

## The setting

A `ResponseSetting Ω Θ 𝒜` holds:
* the law `μ` of the hidden parameters `θ ∈ Θ`, the output `v θ` and the unitary correction
  `C θ`, all continuous;
* for each variation `α ∈ 𝒜`: a measure-preserving flow `flow α` on `Θ` (a jointly continuous
  one-parameter group), the derivative `dv α θ` of `v` along it at `t = 0` (continuous in `θ`),
  and the generator `K α` of the correction, `∂_α C(θ) = C(θ) (i Z_h K_α)`;
* the coefficients `B α θ`: Hermitian, continuous, and invariant under their own flow;
* the qubit operators `Zh = Z_h`, `Zh' = Z_{h'}` and `XX = X_h X_{h'}`, with the algebraic
  relations the proofs use.

Derived objects: `w = C† v`; `dw α = C† dv α − i Z_h K_α w` (the derivative of `w`,
`hasDerivAt_w`); `Pplus = (1 + XX)/2`, `Pminus = (1 − XX)/2`; `Sig = Zh Zh'` (the paper's `Σ`);
and, for a finite `𝒜`, `Dv = ∑_α B_α dv_α`, `Dw = ∑_α B_α dw_α` and `Mtest = ∑_α K_α B_α`.

**Deviations from the plan's pseudocode** (lower-core 5.3), all towards generality:
1. The projector `Π_*` of the plan is folded into the generators, `K α = Π_* (K_α)_F`, so
   `Mtest θ = ∑ α, K α * B α θ`; `Mtest_eq_proj_mul` recovers `Π_* ∑_α (K_α)_F B_α`.  This also
   covers variations with different projectors (in regime 2, order `first`, `V` acts on path 0
   and `W` on path `⊥`) and `K α = 0` (the `G`-variations, absent from the correction).
2. The plan's `C_flow : C(φ_z θ) = C(θ) (Π_* e^{iz Z_h K} + 1 − Π_*)` is replaced by its
   derivative at `t = 0` (`hasDerivAt_C`).  With `pexp`, the flow formula is wrong for `K = 0`
   (`pexp 0 z = cos z • 1`), and the proofs only use the derivative.
   `hasDerivAt_corr_rot_apply` derives `hasDerivAt_C` from the flow formula.
3. The plan's `v_diff` (`C¹` along flows, derivative jointly continuous on `[-1,1] × Θ`) is
   replaced by: the derivative at `t = 0` at every point (`hasDerivAt_v`), continuity of `dv`,
   the group law `flow_add`, `flow_zero` and the joint continuity `continuous_flow` of the flow.
   `LCHaar` provides all of them for `rightFlow` and `leftFlow` (and `mp_prod_left`,
   `mp_prod_right` for independent factors).  The derivative at every time follows
   (`hasDerivAt_w_at`).
4. Commutation hypotheses: only those the proofs use.  `B α θ` commutes with `C θ`, `Zh`, `Zh'`,
   `XX` and with its own generator `K α`, and is invariant under its own flow.

## Main statements

* `ResponseSetting`, with `w`, `dw`, `Pplus`, `Pminus`, `Sig`, `Dv`, `Dw`, `Mtest`;
* `hasDerivAt_w`, `hasDerivAt_w_at`: `dw` is the derivative of `w` along the flow;
* `response_identity` (C8.1), `Dw_eq`, `response_split` (C8.2);
* `cross_split`, `cross_only` (C9);
* `norm_Dw_le`: `‖𝒟w‖ ≤ ‖𝒟v‖ + ‖M w‖` pointwise;
* helpers shared with `LCResponse`: `C_mul_conjTranspose`, `conjTranspose_mul_C`,
  `v_eq_C_mulVec_w`; `Pplus_add_Pminus`, `Pplus_isHermitian`, `Pminus_isHermitian`,
  `Pplus_mul_self`, `Pminus_mul_self`, `B_comm_Pplus`, `B_comm_Pminus`; the norm identities
  `sum_normSq_conjTranspose_C_mulVec`, `sum_normSq_Zh_mulVec`, `sum_normSq_Zh'_mulVec` and the
  bounds `sum_normSq_Pplus_mulVec_le`, `sum_normSq_Pminus_mulVec_le`; continuity of `w`, `dw`,
  `Dv`, `Dw`, `Mtest`; `hasDerivAt_corr_rot_apply`, `Mtest_eq_proj_mul`.

## Proof routes

* `hasDerivAt_w`.  `S.w θ' i = ∑ j, star (S.C θ' j i) * S.v θ' j` (`Matrix.mulVec`,
  `dotProduct`, `conjTranspose_apply`).  Use `HasDerivAt.fun_sum` over `j` of
  `((S.hasDerivAt_C α θ j i).star).mul (S.hasDerivAt_v α θ j)` (`HasDerivAt.star`), and rewrite
  the values at `t = 0` with `S.flow_zero`.  The derivative is `((C X)ᴴ *ᵥ v + Cᴴ *ᵥ dv) i` with
  `X = I • (Zh * K α)`.  Here `Xᴴ = -X` (`conjTranspose_smul`, `Complex.star_def`,
  `Complex.conj_I`, `conjTranspose_mul`, `K_isHermitian`, `Zh_isHermitian`, `K_comm_Zh`), so
  `(C X)ᴴ *ᵥ v = -(I • (Zh * K α)) *ᵥ w`.
* The projector facts follow from `XX_isHermitian` and `XX_mul_self` by expanding
  `(2⁻¹ • (1 ± XX))` (`Matrix.smul_mul`, `Matrix.mul_smul`, `Matrix.add_mul`, `smul_smul`).
  `LCResponseAAux.sum_normSq_mulVec_of_isometry`: `∑ ‖(U x) i‖² = re ⟨x|Uᴴ U x⟩`
  (`Matrix.star_mulVec`, `Matrix.dotProduct_mulVec`, `Complex.mul_conj'`);
  `LCResponseAAux.sum_normSq_mulVec_le_of_proj`: `‖x‖² = ‖P x‖² + ‖(1 − P) x‖²` by the same
  identity, since `Pᴴ (1 − P) = 0`.
* `cross_split`.  `Pplus * Zh' = Zh' * Pminus` and `Pminus * Zh' = Zh' * Pplus`
  (`Zh'_anticomm_XX`), and `Pminus * Pplus = 0 = Pplus * Pminus` (`XX_mul_self`).  Write
  `x = P₊x + P₋x` and `y = P₊y + P₋y` (`Pplus_add_Pminus`), expand bilinearly (`star_add`,
  `add_dotProduct`, `dotProduct_add`, `mulVec_add`), and move each `P` across the inner
  product (`Matrix.star_mulVec`, `Matrix.dotProduct_mulVec`, `Pplus_isHermitian`); the two
  same-sign terms vanish.
* `response_identity`.  Unfold `Dw`, `dw`, `Dv`, `Mtest`; use `mulVec_sub`, `mulVec_smul`,
  `mulVec_mulVec`, `Finset.sum_sub_distrib`, `Finset.smul_sum`, `Matrix.sum_mulVec`-type
  rewrites (`Finset.sum_mulVec`) and `Finset.mul_sum`.  `B α θ * (C θ)ᴴ = (C θ)ᴴ * B α θ` is the
  `conjTranspose` of `B_comm_C` (with `B_isHermitian`); `B α θ * (Zh * K α) = Zh * (K α * B α θ)`
  follows from `B_comm_Zh` and `B_comm_K`.
* `response_split`.  Use `v_eq_C_mulVec_w`, `Matrix.star_mulVec` and `Matrix.dotProduct_mulVec`
  (`⟨C w|x⟩ = ⟨w|C† x⟩`).  `(C θ)ᴴ * Zh' = Zh' * (C θ)ᴴ` is the `conjTranspose` of `Zh'_comm_C`
  (with `Zh'_isHermitian`).  Then apply `response_identity`, `dotProduct_add`,
  `dotProduct_smul`, and `Zh' * Zh = Sig` (`Zh_comm_Zh'`).
* `norm_Dw_le`.  By `Dw_eq`, `Dw = C† Dv − i Zh (M w)`.  Use the Euclidean triangle inequality
  (`WithLp.toLp 2`, `norm_sub_le`, `EuclideanSpace.norm_eq`), then
  `sum_normSq_conjTranspose_C_mulVec`, `sum_normSq_Zh_mulVec`, `norm_smul` and
  `Complex.norm_I`.

Private helpers, if any, go in the namespace `Indefinite.LC.LCResponseAAux`.
-/

set_option autoImplicit false

open Matrix

namespace Indefinite.LC

noncomputable section

/-! ### Norms under isometries and projectors -/

namespace LCResponseAAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The squared Euclidean norm is the inner product `⟨y|y⟩` (as a complex number). -/
theorem ofReal_sum_normSq (y : ι → ℂ) :
    ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, Complex.conj_mul']

omit [DecidableEq ι] in
/-- Moving a matrix across the inner product: `⟨A u|z⟩ = ⟨u|A† z⟩`. -/
theorem star_mulVec_dotProduct (A : Matrix ι ι ℂ) (u z : ι → ℂ) :
    star (A *ᵥ u) ⬝ᵥ z = star u ⬝ᵥ (Aᴴ *ᵥ z) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

/-- An isometry preserves the squared Euclidean norm. -/
theorem sum_normSq_mulVec_of_isometry {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (x : ι → ℂ) :
    ∑ i, ‖(U *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have h : ((∑ i, ‖(U *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_sum_normSq, ofReal_sum_normSq, star_mulVec_dotProduct, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  exact Complex.ofReal_injective h

/-- An orthogonal projector does not increase the squared Euclidean norm. -/
theorem sum_normSq_mulVec_le_of_proj {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hP2 : P * P = P) (x : ι → ℂ) :
    ∑ i, ‖(P *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [conjTranspose_sub, conjTranspose_one, hP.eq, sub_mul, mul_sub, one_mul, mul_one,
      hP2]
    abel
  have hPP : Pᴴ * P = P := by rw [hP.eq, hP2]
  have h : ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i, ‖(P *ᵥ x) i‖ ^ 2 + ∑ i, ‖((1 - P) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, ofReal_sum_normSq, ofReal_sum_normSq, ofReal_sum_normSq,
      star_mulVec_dotProduct, star_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hPP, hQ, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  have h' : ∑ i, ‖x i‖ ^ 2 = ∑ i, ‖(P *ᵥ x) i‖ ^ 2 + ∑ i, ‖((1 - P) *ᵥ x) i‖ ^ 2 :=
    Complex.ofReal_injective h
  rw [h']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
/-- The Euclidean triangle inequality, with the norm written as a root of a sum of squares:
`‖x + y‖ ≤ ‖x‖ + ‖y‖`. -/
theorem sqrt_sum_normSq_add_le (x y : ι → ℂ) :
    Real.sqrt (∑ i, ‖(x + y) i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖x i‖ ^ 2) + Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  have hx : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ i, ‖x i‖ * ‖y i‖ ≤
      Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc ∑ i, ‖(x + y) i‖ ^ 2 ≤ ∑ i, (‖x i‖ + ‖y i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) 2
    _ = ∑ i, ‖x i‖ ^ 2 + 2 * ∑ i, ‖x i‖ * ‖y i‖ + ∑ i, ‖y i‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (Real.sqrt (∑ i, ‖x i‖ ^ 2) + Real.sqrt (∑ i, ‖y i‖ ^ 2)) ^ 2 := by
        nlinarith [hcs, hsx, hsy]

end LCResponseAAux

/-! ### The derivative of a rotated correction -/

section Rotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative at `t = 0` of a correction rotated on the range of `P`:
`d/dt (C₀ (P e^{itG} + 1 − P)) |_{t=0} = C₀ (i P G)`, entrywise, for any `G`
(`pexp G t = cos t • 1 + i sin t • G`).  With `C₀ = C(θ)`, `P = Π_*` and `G = Z_h (K_α)_F`,
this gives the field `hasDerivAt_C` of a `ResponseSetting` from the plan's flow formula
`C(φ_t θ) = C(θ) (Π_* e^{it Z_h K} + 1 − Π_*)` (then `P * G = Zh * (Π_* * K)` when `Π_*`
commutes with `Z_h`). -/
theorem hasDerivAt_corr_rot_apply (C₀ P G : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun t : ℝ => (C₀ * (P * pexp G t + (1 - P))) i j)
      ((C₀ * (Complex.I • (P * G))) i j) 0 := by
  have hPG : ∀ l, HasDerivAt (fun t : ℝ => (P * pexp G t) l j)
      ((P * (Complex.I • G)) l j) 0 := by
    intro l
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_pexp_apply_zero G m j).const_mul (P l m)
  have hl : ∀ l, HasDerivAt (fun t : ℝ => (P * pexp G t + (1 - P)) l j)
      ((Complex.I • (P * G)) l j) 0 := by
    intro l
    rw [← Matrix.mul_smul]
    exact (hPG l).add_const ((1 - P) l j)
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (hl l).const_mul (C₀ i l)

end Rotation

/-! ### The abstract setting of C8–C11 -/

/-- The abstract setting of claims C8–C11 (lower-core 2.B and D9; claim C22).

`Ω` is the (finite) output space of the purified circuit, `Θ` the hidden parameters with law
`μ`, and `𝒜` indexes the variations.  For each `α`, `flow α` is the variation (D9: right
multiplication `U_h ↦ U_h e^{iz(-1)^h H}` or left multiplication `G_h ↦ e^{iz(-1)^h Lᵀ} G_h`,
possibly on one factor of a product), `dv α θ` is the derivative of the output along it, and
`K α` is the generator of the correction, `∂_α C(θ) = C(θ) (i Z_h K_α)`.  The generator
includes the projector on which the correction acts (`K α = Π^C_π Π H_F`), and it is `0` for
gates absent from the correction.  The coefficients `B α θ` act on the references and the
environment registers. -/
structure ResponseSetting (Ω Θ 𝒜 : Type*) [Fintype Ω] [DecidableEq Ω] [TopologicalSpace Θ]
    [MeasurableSpace Θ] where
  /-- The law of the hidden parameters. -/
  μ : MeasureTheory.Measure Θ
  /-- It is a probability measure. -/
  prob : MeasureTheory.IsProbabilityMeasure μ
  /-- The purified circuit output `v(θ)`. -/
  v : Θ → Ω → ℂ
  /-- The correction `C(θ)` (D7), a unitary. -/
  C : Θ → Matrix Ω Ω ℂ
  C_unitary : ∀ θ, C θ ∈ Matrix.unitaryGroup Ω ℂ
  /-- The variations: a flow on the hidden parameters for each `α`. -/
  flow : 𝒜 → ℝ → Θ → Θ
  flow_mp : ∀ α z, MeasureTheory.MeasurePreserving (flow α z) μ μ
  flow_zero : ∀ α, flow α 0 = id
  flow_add : ∀ α z t, flow α (z + t) = flow α z ∘ flow α t
  continuous_flow : ∀ α, Continuous fun p : ℝ × Θ => flow α p.1 p.2
  /-- The derivative `∂_α v(θ)` of the output along the flow `α`, at `t = 0`. -/
  dv : 𝒜 → Θ → Ω → ℂ
  hasDerivAt_v : ∀ α θ i, HasDerivAt (fun t : ℝ => v (flow α t θ) i) (dv α θ i) 0
  /-- The generators of the correction. -/
  K : 𝒜 → Matrix Ω Ω ℂ
  /-- `Z_h` on the output qubit `h`. -/
  Zh : Matrix Ω Ω ℂ
  /-- `Z_{h'}` on the reference qubit `h'`. -/
  Zh' : Matrix Ω Ω ℂ
  /-- `X_h X_{h'}`; its `±1` eigenspaces split `w = w_+ + w_-`. -/
  XX : Matrix Ω Ω ℂ
  /-- The derivative of the correction along the flow `α`: `∂_α C(θ) = C(θ) (i Z_h K_α)`. -/
  hasDerivAt_C : ∀ α θ i j, HasDerivAt (fun t : ℝ => C (flow α t θ) i j)
    ((C θ * (Complex.I • (Zh * K α))) i j) 0
  /-- The coefficients `B_α(θ)` of the derivative `𝒟 = ∑_α B_α ∂_α`. -/
  B : 𝒜 → Θ → Matrix Ω Ω ℂ
  B_isHermitian : ∀ α θ, (B α θ).IsHermitian
  /-- `B_α` is independent of the gates varied by `α`. -/
  B_flow : ∀ α z θ, B α (flow α z θ) = B α θ
  continuous_v : Continuous v
  continuous_C : Continuous C
  continuous_dv : ∀ α, Continuous (dv α)
  continuous_B : ∀ α, Continuous (B α)
  Zh_isHermitian : Zh.IsHermitian
  Zh_mul_self : Zh * Zh = 1
  Zh'_isHermitian : Zh'.IsHermitian
  Zh'_mul_self : Zh' * Zh' = 1
  XX_isHermitian : XX.IsHermitian
  XX_mul_self : XX * XX = 1
  K_isHermitian : ∀ α, (K α).IsHermitian
  K_comm_Zh : ∀ α, K α * Zh = Zh * K α
  Zh_comm_Zh' : Zh * Zh' = Zh' * Zh
  Zh'_anticomm_XX : Zh' * XX = -(XX * Zh')
  Zh'_comm_C : ∀ θ, Zh' * C θ = C θ * Zh'
  B_comm_C : ∀ α θ, B α θ * C θ = C θ * B α θ
  B_comm_Zh : ∀ α θ, B α θ * Zh = Zh * B α θ
  B_comm_Zh' : ∀ α θ, B α θ * Zh' = Zh' * B α θ
  B_comm_XX : ∀ α θ, B α θ * XX = XX * B α θ
  B_comm_K : ∀ α θ, B α θ * K α = K α * B α θ

attribute [instance] ResponseSetting.prob

namespace ResponseSetting

variable {Ω Θ 𝒜 : Type*} [Fintype Ω] [DecidableEq Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
  (S : ResponseSetting Ω Θ 𝒜)

/-! #### Derived objects -/

/-- The corrected output `w(θ) = C(θ)† v(θ)` (D7). -/
def w (θ : Θ) : Ω → ℂ :=
  (S.C θ)ᴴ *ᵥ S.v θ

/-- The derivative of `w` along the flow `α`: `∂_α w = C† ∂_α v − i Z_h K_α w`
(`hasDerivAt_w`). -/
def dw (α : 𝒜) (θ : Θ) : Ω → ℂ :=
  (S.C θ)ᴴ *ᵥ S.dv α θ - Complex.I • ((S.Zh * S.K α) *ᵥ S.w θ)

/-- `P_+ = (1 + X_h X_{h'})/2`. -/
def Pplus : Matrix Ω Ω ℂ :=
  (2⁻¹ : ℂ) • (1 + S.XX)

/-- `P_- = (1 − X_h X_{h'})/2`; `w_- = P_- w` is the part with `‖w_-‖² ≤ ε` (C7). -/
def Pminus : Matrix Ω Ω ℂ :=
  (2⁻¹ : ℂ) • (1 - S.XX)

/-- `Σ = Z_h Z_{h'}`. -/
def Sig : Matrix Ω Ω ℂ :=
  S.Zh * S.Zh'

/-! #### Unitarity, projectors and norms -/

theorem C_mul_conjTranspose (θ : Θ) : S.C θ * (S.C θ)ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (S.C_unitary θ)
  rwa [Matrix.star_eq_conjTranspose] at h

theorem conjTranspose_mul_C (θ : Θ) : (S.C θ)ᴴ * S.C θ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (S.C_unitary θ)
  rwa [Matrix.star_eq_conjTranspose] at h

/-- `v = C w`. -/
theorem v_eq_C_mulVec_w (θ : Θ) : S.v θ = S.C θ *ᵥ S.w θ := by
  rw [ResponseSetting.w, Matrix.mulVec_mulVec, S.C_mul_conjTranspose θ, Matrix.one_mulVec]

theorem Pplus_add_Pminus : S.Pplus + S.Pminus = 1 := by
  rw [ResponseSetting.Pplus, ResponseSetting.Pminus, ← smul_add]
  have h : (1 + S.XX) + (1 - S.XX) = (2 : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem Pplus_isHermitian : S.Pplus.IsHermitian := by
  show (S.Pplus)ᴴ = S.Pplus
  rw [ResponseSetting.Pplus, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    S.XX_isHermitian.eq]
  congr 1
  simp

theorem Pminus_isHermitian : S.Pminus.IsHermitian := by
  show (S.Pminus)ᴴ = S.Pminus
  rw [ResponseSetting.Pminus, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    S.XX_isHermitian.eq]
  congr 1
  simp

theorem Pplus_mul_self : S.Pplus * S.Pplus = S.Pplus := by
  have h : (1 + S.XX) * (1 + S.XX) = (2 : ℂ) • (1 + S.XX) := by
    simp only [add_mul, mul_add, one_mul, mul_one, S.XX_mul_self, two_smul]
    abel
  rw [ResponseSetting.Pplus, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  congr 1
  norm_num

theorem Pminus_mul_self : S.Pminus * S.Pminus = S.Pminus := by
  have h : (1 - S.XX) * (1 - S.XX) = (2 : ℂ) • (1 - S.XX) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, S.XX_mul_self, two_smul]
    abel
  rw [ResponseSetting.Pminus, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  congr 1
  norm_num

theorem B_comm_Pplus (α : 𝒜) (θ : Θ) : S.B α θ * S.Pplus = S.Pplus * S.B α θ := by
  simp only [Pplus, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, S.B_comm_XX α θ]

theorem B_comm_Pminus (α : 𝒜) (θ : Θ) : S.B α θ * S.Pminus = S.Pminus * S.B α θ := by
  simp only [Pminus, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, S.B_comm_XX α θ]

/-- `C(θ)†` is unitary, so it preserves the Euclidean norm. -/
theorem sum_normSq_conjTranspose_C_mulVec (θ : Θ) (x : Ω → ℂ) :
    ∑ i, ‖((S.C θ)ᴴ *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  LCResponseAAux.sum_normSq_mulVec_of_isometry
    (by rw [Matrix.conjTranspose_conjTranspose]; exact S.C_mul_conjTranspose θ) x

/-- `Z_h` is unitary, so it preserves the Euclidean norm. -/
theorem sum_normSq_Zh_mulVec (x : Ω → ℂ) : ∑ i, ‖(S.Zh *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  LCResponseAAux.sum_normSq_mulVec_of_isometry
    (by rw [S.Zh_isHermitian.eq]; exact S.Zh_mul_self) x

/-- `Z_{h'}` is unitary, so it preserves the Euclidean norm. -/
theorem sum_normSq_Zh'_mulVec (x : Ω → ℂ) : ∑ i, ‖(S.Zh' *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  LCResponseAAux.sum_normSq_mulVec_of_isometry
    (by rw [S.Zh'_isHermitian.eq]; exact S.Zh'_mul_self) x

theorem sum_normSq_Pplus_mulVec_le (x : Ω → ℂ) :
    ∑ i, ‖(S.Pplus *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
  LCResponseAAux.sum_normSq_mulVec_le_of_proj S.Pplus_isHermitian S.Pplus_mul_self x

theorem sum_normSq_Pminus_mulVec_le (x : Ω → ℂ) :
    ∑ i, ‖(S.Pminus *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
  LCResponseAAux.sum_normSq_mulVec_le_of_proj S.Pminus_isHermitian S.Pminus_mul_self x

/-! #### Continuity -/

theorem continuous_w : Continuous S.w :=
  S.continuous_C.matrix_conjTranspose.matrix_mulVec S.continuous_v

theorem continuous_dw (α : 𝒜) : Continuous (S.dw α) := by
  have h1 : Continuous fun θ => (S.C θ)ᴴ *ᵥ S.dv α θ :=
    S.continuous_C.matrix_conjTranspose.matrix_mulVec (S.continuous_dv α)
  have h2 : Continuous fun θ => Complex.I • ((S.Zh * S.K α) *ᵥ S.w θ) :=
    (continuous_const.matrix_mulVec S.continuous_w).const_smul Complex.I
  exact h1.sub h2

/-! #### The derivative of `w` (C8.1, step 1) -/

/-- `dw α θ` is the derivative of `w` along the flow `α` at `θ` (product rule for `C† v`, with
`∂_α C = C (i Z_h K_α)`). -/
theorem hasDerivAt_w (α : 𝒜) (θ : Θ) (i : Ω) :
    HasDerivAt (fun t : ℝ => S.w (S.flow α t θ) i) (S.dw α θ i) 0 := by
  have hθ : S.flow α 0 θ = θ := congrFun (S.flow_zero α) θ
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ j, star (S.C (S.flow α t θ) j i) * S.v (S.flow α t θ) j)
      (∑ j, (star ((S.C θ * (Complex.I • (S.Zh * S.K α))) j i) * S.v (S.flow α 0 θ) j +
        star (S.C (S.flow α 0 θ) j i) * S.dv α θ j)) 0 :=
    HasDerivAt.fun_sum fun j _ => ((S.hasDerivAt_C α θ j i).star).fun_mul (S.hasDerivAt_v α θ j)
  rw [hθ] at hsum
  have hX : (Complex.I • (S.Zh * S.K α))ᴴ = -(Complex.I • (S.Zh * S.K α)) := by
    rw [conjTranspose_smul, conjTranspose_mul, (S.K_isHermitian α).eq, S.Zh_isHermitian.eq,
      S.K_comm_Zh α]
    simp only [Complex.star_def, Complex.conj_I, neg_smul]
  have hvec : S.dw α θ = (S.C θ * (Complex.I • (S.Zh * S.K α)))ᴴ *ᵥ S.v θ +
      (S.C θ)ᴴ *ᵥ S.dv α θ := by
    rw [conjTranspose_mul, ← Matrix.mulVec_mulVec, hX, Matrix.neg_mulVec, Matrix.smul_mulVec]
    simp only [ResponseSetting.dw, ResponseSetting.w]
    abel
  have hfun : (fun t : ℝ => S.w (S.flow α t θ) i) =
      fun t => ∑ j, star (S.C (S.flow α t θ) j i) * S.v (S.flow α t θ) j := by
    funext t
    simp only [ResponseSetting.w, Matrix.mulVec, dotProduct, conjTranspose_apply]
  have hval : S.dw α θ i = ∑ j, (star ((S.C θ * (Complex.I • (S.Zh * S.K α))) j i) * S.v θ j +
      star (S.C θ j i) * S.dv α θ j) := by
    rw [hvec]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, conjTranspose_apply,
      Finset.sum_add_distrib]
  rw [hfun, hval]
  exact hsum

/-- The derivative of `w` along the flow at every time `z`: `hasDerivAt_w` at the point
`flow α z θ`, by the group law `flow_add`. -/
theorem hasDerivAt_w_at (α : 𝒜) (θ : Θ) (z : ℝ) (i : Ω) :
    HasDerivAt (fun t : ℝ => S.w (S.flow α t θ) i) (S.dw α (S.flow α z θ) i) z := by
  have h0 : HasDerivAt (fun s : ℝ => S.w (S.flow α s (S.flow α z θ)) i)
      (S.dw α (S.flow α z θ) i) (z - z) := by
    rw [sub_self]
    exact S.hasDerivAt_w α (S.flow α z θ) i
  refine (h0.comp_sub_const z z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have hf := congrFun (S.flow_add α (t - z) z) θ
  rw [sub_add_cancel, Function.comp_apply] at hf
  show S.w (S.flow α t θ) i = S.w (S.flow α (t - z) (S.flow α z θ)) i
  rw [hf]

/-! #### Only cross terms survive (C9) -/

/-- C9 in general form: since `Z_{h'}` exchanges the two eigenspaces of `X_h X_{h'}`, only the
cross terms survive: `⟨y|Z_{h'} x⟩ = ⟨P₊y|Z_{h'} P₋x⟩ + ⟨P₋y|Z_{h'} P₊x⟩`. -/
theorem cross_split (y x : Ω → ℂ) :
    star y ⬝ᵥ (S.Zh' *ᵥ x) =
      star (S.Pplus *ᵥ y) ⬝ᵥ (S.Zh' *ᵥ (S.Pminus *ᵥ x)) +
        star (S.Pminus *ᵥ y) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ x)) := by
  have hpZ : S.Pplus * S.Zh' = S.Zh' * S.Pminus := by
    rw [ResponseSetting.Pplus, ResponseSetting.Pminus, Matrix.smul_mul, Matrix.mul_smul, add_mul,
      mul_sub, one_mul, mul_one, S.Zh'_anticomm_XX, sub_neg_eq_add]
  have hmZ : S.Pminus * S.Zh' = S.Zh' * S.Pplus := by
    rw [ResponseSetting.Pplus, ResponseSetting.Pminus, Matrix.smul_mul, Matrix.mul_smul, sub_mul,
      mul_add, one_mul, mul_one, S.Zh'_anticomm_XX, sub_eq_add_neg]
  have hM : S.Pplusᴴ * (S.Zh' * S.Pminus) + S.Pminusᴴ * (S.Zh' * S.Pplus) = S.Zh' := by
    rw [S.Pplus_isHermitian.eq, S.Pminus_isHermitian.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hpZ, hmZ, Matrix.mul_assoc, Matrix.mul_assoc, S.Pminus_mul_self, S.Pplus_mul_self,
      ← Matrix.mul_add, add_comm, S.Pplus_add_Pminus, Matrix.mul_one]
  rw [LCResponseAAux.star_mulVec_dotProduct, LCResponseAAux.star_mulVec_dotProduct,
    ← dotProduct_add]
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.add_mulVec, hM]

/-! #### The derivative `𝒟` and the output test `M` -/

section Sums

variable [Fintype 𝒜]

/-- `𝒟v = ∑_α B_α ∂_α v`. -/
def Dv (θ : Θ) : Ω → ℂ :=
  ∑ α, S.B α θ *ᵥ S.dv α θ

/-- `𝒟w = ∑_α B_α ∂_α w`. -/
def Dw (θ : Θ) : Ω → ℂ :=
  ∑ α, S.B α θ *ᵥ S.dw α θ

/-- The output test `M = ∑_α K_α B_α` (`= Π ∑_H H_F B_H` when `K_H = Π H_F`;
`Mtest_eq_proj_mul`). -/
def Mtest (θ : Θ) : Matrix Ω Ω ℂ :=
  ∑ α, S.K α * S.B α θ

/-- If every generator is `K α = P * K' α` (one projector `P = Π_*`), then
`M = P ∑_α K'_α B_α`, the paper's `Π ∑_H H_F B_H`. -/
theorem Mtest_eq_proj_mul (P : Matrix Ω Ω ℂ) (K' : 𝒜 → Matrix Ω Ω ℂ)
    (hK : ∀ α, S.K α = P * K' α) (θ : Θ) :
    S.Mtest θ = P * ∑ α, K' α * S.B α θ := by
  simp only [Mtest, hK, Matrix.mul_assoc, Finset.mul_sum]

theorem continuous_Dv : Continuous S.Dv :=
  continuous_finsetSum _ fun α _ => (S.continuous_B α).matrix_mulVec (S.continuous_dv α)

theorem continuous_Dw : Continuous S.Dw :=
  continuous_finsetSum _ fun α _ => (S.continuous_B α).matrix_mulVec (S.continuous_dw α)

theorem continuous_Mtest : Continuous S.Mtest :=
  continuous_finsetSum _ fun α _ => continuous_const.matrix_mul (S.continuous_B α)

theorem continuous_Mtest_mulVec_w : Continuous fun θ => S.Mtest θ *ᵥ S.w θ :=
  S.continuous_Mtest.matrix_mulVec S.continuous_w

/-! #### The response identity (C8) -/

/-- C8.1, the response identity: `C† 𝒟v = 𝒟w + i Z_h M w`. -/
theorem response_identity (θ : Θ) :
    (S.C θ)ᴴ *ᵥ S.Dv θ = S.Dw θ + Complex.I • ((S.Zh * S.Mtest θ) *ᵥ S.w θ) := by
  have hα : ∀ α, (S.C θ)ᴴ *ᵥ (S.B α θ *ᵥ S.dv α θ) =
      S.B α θ *ᵥ S.dw α θ + Complex.I • ((S.Zh * (S.K α * S.B α θ)) *ᵥ S.w θ) := by
    intro α
    have h1 : (S.C θ)ᴴ * S.B α θ = S.B α θ * (S.C θ)ᴴ := by
      have h := congrArg Matrix.conjTranspose (S.B_comm_C α θ)
      rw [conjTranspose_mul, conjTranspose_mul, (S.B_isHermitian α θ).eq] at h
      exact h
    have h2 : S.B α θ * (S.Zh * S.K α) = S.Zh * (S.K α * S.B α θ) := by
      rw [← Matrix.mul_assoc, S.B_comm_Zh α θ, Matrix.mul_assoc, S.B_comm_K α θ]
    simp only [ResponseSetting.dw, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1,
      h2]
    abel
  simp only [ResponseSetting.Dv, ResponseSetting.Dw, ResponseSetting.Mtest, Matrix.mulVec_sum, hα,
    Finset.sum_add_distrib, Finset.mul_sum, Matrix.sum_mulVec, Finset.smul_sum]

/-- C8.1 solved for `𝒟w`: `𝒟w = C† 𝒟v − i Z_h M w`. -/
theorem Dw_eq (θ : Θ) :
    S.Dw θ = (S.C θ)ᴴ *ᵥ S.Dv θ - Complex.I • ((S.Zh * S.Mtest θ) *ᵥ S.w θ) :=
  eq_sub_of_add_eq (S.response_identity θ).symm

/-- C8.2: the circuit term minus the output term is `⟨w|Z_{h'} 𝒟w⟩`:
`⟨v|Z_{h'}𝒟v⟩ − i⟨w|ΣM|w⟩ = ⟨w|Z_{h'}𝒟w⟩`. -/
theorem response_split (θ : Θ) :
    star (S.v θ) ⬝ᵥ (S.Zh' *ᵥ S.Dv θ) -
        Complex.I * (star (S.w θ) ⬝ᵥ ((S.Sig * S.Mtest θ) *ᵥ S.w θ)) =
      star (S.w θ) ⬝ᵥ (S.Zh' *ᵥ S.Dw θ) := by
  have hCZ : (S.C θ)ᴴ * S.Zh' = S.Zh' * (S.C θ)ᴴ := by
    have h := congrArg Matrix.conjTranspose (S.Zh'_comm_C θ)
    rw [conjTranspose_mul, conjTranspose_mul, S.Zh'_isHermitian.eq] at h
    exact h
  have hCZv : ∀ x : Ω → ℂ, (S.C θ)ᴴ *ᵥ (S.Zh' *ᵥ x) = S.Zh' *ᵥ ((S.C θ)ᴴ *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCZ]
  have hS : S.Zh' * (S.Zh * S.Mtest θ) = S.Sig * S.Mtest θ := by
    rw [ResponseSetting.Sig, ← Matrix.mul_assoc, S.Zh_comm_Zh']
  have h1 : star (S.v θ) ⬝ᵥ (S.Zh' *ᵥ S.Dv θ) =
      star (S.w θ) ⬝ᵥ (S.Zh' *ᵥ ((S.C θ)ᴴ *ᵥ S.Dv θ)) := by
    rw [← hCZv, S.v_eq_C_mulVec_w θ, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rw [h1, S.response_identity θ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hS,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- C9: `⟨w|Z_{h'}𝒟w⟩ = ⟨w_+|Z_{h'} P₋𝒟w⟩ + ⟨w_-|Z_{h'} P₊𝒟w⟩` (and `P_∓ 𝒟w = 𝒟 w_∓`, since
the coefficients commute with `X_h X_{h'}`). -/
theorem cross_only (θ : Θ) :
    star (S.w θ) ⬝ᵥ (S.Zh' *ᵥ S.Dw θ) =
      star (S.Pplus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pminus *ᵥ S.Dw θ)) +
        star (S.Pminus *ᵥ S.w θ) ⬝ᵥ (S.Zh' *ᵥ (S.Pplus *ᵥ S.Dw θ)) :=
  S.cross_split (S.w θ) (S.Dw θ)

/-- Pointwise `‖𝒟w‖ ≤ ‖𝒟v‖ + ‖M w‖` (from C8.1: `C` and `Z_h` are unitary). -/
theorem norm_Dw_le (θ : Θ) :
    Real.sqrt (∑ i, ‖S.Dw θ i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖S.Dv θ i‖ ^ 2) + Real.sqrt (∑ i, ‖(S.Mtest θ *ᵥ S.w θ) i‖ ^ 2) := by
  have h := LCResponseAAux.sqrt_sum_normSq_add_le ((S.C θ)ᴴ *ᵥ S.Dv θ)
    ((-Complex.I) • (S.Zh *ᵥ (S.Mtest θ *ᵥ S.w θ)))
  have hDw : S.Dw θ = (S.C θ)ᴴ *ᵥ S.Dv θ + (-Complex.I) • (S.Zh *ᵥ (S.Mtest θ *ᵥ S.w θ)) := by
    rw [S.Dw_eq θ, sub_eq_add_neg, neg_smul, Matrix.mulVec_mulVec]
  have h2 : ∑ i, ‖((-Complex.I) • (S.Zh *ᵥ (S.Mtest θ *ᵥ S.w θ))) i‖ ^ 2 =
      ∑ i, ‖(S.Mtest θ *ᵥ S.w θ) i‖ ^ 2 := by
    rw [← S.sum_normSq_Zh_mulVec (S.Mtest θ *ᵥ S.w θ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [S.sum_normSq_conjTranspose_C_mulVec θ, h2] at h
  rw [hDw]
  exact h

end Sums

end ResponseSetting

end

end Indefinite.LC
