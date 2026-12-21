import Indefinite.LAppComplexGauss
import ICO.MHSymmetric

/-!
# Gaussian resolution of the symmetric subspace, part A: `q(g)` and the scalar compression

First part of the Tier C module `LAppGaussRes` (sub-project X7). Consumers import
`Indefinite.LAppGaussRes`, which imports this file; the matrix-valued compression `gaussT` (the
plan's `T`), its positivity, the Kadison–Schwarz inequality and the pointwise-integral lemma are
there.

**Paper.** Appendix D (`weights.tex`), subsection `app:gaussian-moments` ("Replacing earlier
inputs by a classical parameter"). For a standard complex Gaussian `g` (`E |g_x|² = 1`) put
`q(g) = g^{⊗k}/√(k!)`; the map `𝒯(f) = ∫ f(g) ⊗ |q(g)⟩⟨q(g)| dμ(g)` is unital on the symmetric
space (the resolution of the identity on `Sym^k`, `[harrow2013]`), and "in the bosonic occupation
basis, Gaussian integration sends monomials to annihilations followed by creations". Reused in
Appendix E (`sampling.tex`: `eq:moments` on the survivors of one list, `D = gg†`, the Gaussian
measurement of `eq:gen`).

**Plan.** lower-bound appendix outline:
* §5.1, module `LAppGaussRes`;
* Def B.6 and steps (1), (2), (7) of the proof of `[L16]` (Part 2.B);
* Part 3, external results E2 (symmetric-subspace resolution), E3 (Gaussian moments), E10;
* flag FL10 (pointwise integrals instead of the `L²` isometry `W`).

Tier C outline: Part 5.6 (row `LAppGaussRes`) and Part 6, row X7
(`Π_sym = ∫ g^{⊗k} (g^{⊗k})† / k! dμ`; `𝒯` positive, unital, Kadison–Schwarz, equivariant).

## Conventions

* `ι` indexes the Gaussian coordinates: `g : ι → ℂ` has law `cgaussPi ι` (`LAppComplexGauss`).
  For the paper's `h × h` matrix `g` take `ι = c × c`.
* `Sym^k(ℂ^ι)` is used in the normalized occupation basis `|n⟩`, indexed by QIT's
  `TensorPowerProfile ι k` (profiles `n : ι → ℕ` with `∑ₓ nₓ = k`). This is the basis of ICO's
  bosonic operators (`ICO.C6BosonicCCR.creator`), used by `LAppGaussMoments`.
* The isometry onto the symmetric subspace of the tensor power `QIT.TensorPower ι k` is
  `E = ICO.MHSymmetric.occupationEmbedding k` (`E†E = 1`, `EE† = Π_sym`). A unitary `W` acts on
  `Sym^k` by `W_sym = ICO.MHSymmetric.occupationRotation W k = E† W^{⊗k} E`.
* Integrals of matrices are entrywise Bochner integrals (master plan Part 9, item 4).
* `conj` is `starRingEnd ℂ`; the Euclidean squared norm of `g` is written `∑ x, ‖g x‖ ^ 2`
  (`ι → ℂ` carries the sup norm).

## Main declarations

* `gaussQ k g` : `q(g)` in occupation coordinates, `⟨n|q(g)⟩ = ∏ₓ g_x^{n_x} / √(∏ₓ n_x!)` (plan:
  `q`); `gaussQTensor k g` : `g^{⊗k}/√(k!)` in tensor-power coordinates;
  `gaussAmp k ψ g = ⟨q(g)|ψ⟩`.
* `integral_gaussQ_mul_conj` : orthonormality `E ⟨n|q⟩ conj ⟨m|q⟩ = δ_{nm}`, i.e.
  `∫ |q⟩⟨q| dμ = I` on `Sym^k` (`[L16](2)`).
* `occupationEmbedding_mulVec_gaussQ` : `E q(g) = g^{⊗k}/√(k!)`;
  `gaussQ_mulVec_unitary` : `q(Wg) = W_sym q(g)`;
  `symmetricProjectionMatrix_eq_integral_gaussQTensor` : `Π_sym = ∫ g^{⊗k}(g^{⊗k})†/k! dμ` (X7).
* `gaussTs k F` : the scalar compression `𝒯(F) = ∫ F(g) |q(g)⟩⟨q(g)| dμ(g)` on `Sym^k`, with
  * the integrability predicate `GaussTsIntegrable` (closure lemmas and the bound criterion
    `gaussTsIntegrable_of_norm_le`);
  * unitality `gaussTs_one`, `gaussTs_const`; linearity; `gaussTs_conjTranspose`;
  * the sesquilinear form `gaussTs_inner`: `⟨ψ, 𝒯(F) ψ'⟩ = ∫ F(g) conj ⟨q(g)|ψ⟩ ⟨q(g)|ψ'⟩ dμ`,
    and `integral_normSq_gaussAmp` (`|⟨q(g)|ψ⟩|² dμ(g)` has mass `‖ψ‖²`: the measure `ν_ψ` of
    `[H12]`);
  * equivariance `gaussTs_comp_unitary` (`𝒯(F ∘ W) = W_sym† 𝒯(F) W_sym`) and the tensor-power
    form `gaussTs_tensorForm` (`E 𝒯(F) E† = ∫ F(g) g^{⊗k}(g^{⊗k})†/k! dμ`).
-/

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The vectors `q(g)` -/

/-- The coordinates of `q(g) = g^{⊗k}/√(k!)` in the normalized occupation basis `|n⟩` of
`Sym^k(ℂ^ι)` (Def B.6; plan: `q k g`):  `⟨n|q(g)⟩ = ∏ₓ g_x^{n_x} / √(∏ₓ n_x!)`. -/
def gaussQ (k : ℕ) (g : ι → ℂ) (p : TensorPowerProfile ι k) : ℂ :=
  (∏ x, g x ^ p.1 x) / (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)

/-- The vector `g^{⊗k}/√(k!)` in QIT's recursive tensor-power coordinates: the word `w` has
coordinate `∏ᵢ g_{wᵢ} / √(k!)`. -/
def gaussQTensor (k : ℕ) (g : ι → ℂ) (w : QIT.TensorPower ι k) : ℂ :=
  (∏ i, g (QIT.tensorPowerEquiv k w i)) / (Real.sqrt (k ! : ℝ) : ℂ)

/-- The amplitude `⟨q(g)|ψ⟩ = ∑ₙ conj ⟨n|q(g)⟩ ψₙ` of a vector `ψ` of `Sym^k` (the paper's
analysis map evaluated at `g`). -/
def gaussAmp (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) (g : ι → ℂ) : ℂ :=
  star (gaussQ k g) ⬝ᵥ ψ

namespace LAppGaussResAux

theorem star_eq_conj (z : ℂ) : star z = conj z := rfl

theorem gaussAmp_eq_sum (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    gaussAmp k ψ g = ∑ p, conj (gaussQ k g p) * ψ p := by
  first
  | rfl
  | (simp only [gaussAmp, dotProduct, Pi.star_apply]; rfl)

theorem integrable_conj_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => conj (f x)) μ :=
  hf.congr' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun a => (Complex.norm_conj (f a)).symm)

theorem integrable_of_eq_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : Integrable f μ) (h : ∀ x, f x = g x) : Integrable g μ := by
  have e : f = g := funext h
  subst e
  exact hf

theorem gaussQ_mul_conj_eq (k : ℕ) (g : ι → ℂ) (p p' : TensorPowerProfile ι k) :
    gaussQ k g p * conj (gaussQ k g p') =
      (∏ x, g x ^ p.1 x) * conj (∏ x, g x ^ p'.1 x) *
        ((Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ)⁻¹ *
          (Real.sqrt (∏ x, ((p'.1 x)! : ℝ)) : ℂ)⁻¹) := by
  simp only [gaussQ, map_div₀, Complex.conj_ofReal]
  ring

end LAppGaussResAux

theorem continuous_gaussQ (k : ℕ) (p : TensorPowerProfile ι k) :
    Continuous fun g : ι → ℂ => gaussQ k g p := by
  unfold gaussQ
  fun_prop

theorem continuous_gaussAmp (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) :
    Continuous (gaussAmp k ψ) := by
  have h : gaussAmp k ψ = fun g => ∑ p, conj (gaussQ k g p) * ψ p :=
    funext fun g => LAppGaussResAux.gaussAmp_eq_sum k ψ g
  rw [h]
  exact continuous_finset_sum _ fun p _ =>
    (Complex.continuous_conj.comp (continuous_gaussQ k p)).mul continuous_const

/-- A crude polynomial bound: `|⟨n|q(g)⟩| ≤ (1 + ∑ₓ |g_x|²)^k`. -/
theorem norm_gaussQ_le (k : ℕ) (g : ι → ℂ) (p : TensorPowerProfile ι k) :
    ‖gaussQ k g p‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ k := by
  have hsum : ∑ x, p.1 x = k := tensorPowerTypeProfile_sum_of_mem_profiles k p.2
  have hnum : ‖∏ x, g x ^ p.1 x‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ k := by
    have h := cgauss_norm_monomial_le p.1 g
    rwa [hsum] at h
  have hP : (1 : ℝ) ≤ ∏ x, ((p.1 x)! : ℝ) := by
    have h0 : 0 < ∏ x, (p.1 x)! := Finset.prod_pos fun x _ => Nat.factorial_pos _
    have h1 : 1 ≤ ∏ x, (p.1 x)! := by
      first
      | exact h0
      | exact Nat.one_le_iff_ne_zero.mpr h0.ne'
      | omega
    exact_mod_cast h1
  have hs : 1 ≤ Real.sqrt (∏ x, ((p.1 x)! : ℝ)) := Real.one_le_sqrt.mpr hP
  unfold gaussQ
  rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (norm_nonneg _) hs).trans hnum

namespace LAppGaussResAux

theorem norm_gaussAmp_le (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    ‖gaussAmp k ψ g‖ ≤ (∑ p, ‖ψ p‖) * (1 + ∑ x, ‖g x‖ ^ 2) ^ k := by
  rw [gaussAmp_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul, Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_gaussQ_le k g p) (norm_nonneg _)

theorem integrable_norm_gaussQ_sq (k : ℕ) (p : TensorPowerProfile ι k) :
    Integrable (fun g => ‖gaussQ k g p‖ ^ 2) (cgaussPi ι) := by
  refine integrable_cgaussPi_of_norm_le_poly (C := 1) (m := 2 * k)
    ((continuous_gaussQ k p).norm.pow 2).aestronglyMeasurable fun g => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), one_mul, mul_comm 2 k, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gaussQ_le k g p) 2

end LAppGaussResAux

/-- The entries of `|q(g)⟩⟨q(g)|` are integrable. -/
theorem integrable_gaussQ_mul_conj (k : ℕ) (p p' : TensorPowerProfile ι k) :
    Integrable (fun g => gaussQ k g p * conj (gaussQ k g p')) (cgaussPi ι) := by
  simp only [LAppGaussResAux.gaussQ_mul_conj_eq]
  exact (integrable_cgaussPi_monomial' p.1 p'.1).mul_const _

/-- **Orthonormality** of the occupation coordinates (`[L16](2)`, from
`cgaussPi_monomial'`): `∫ ⟨n|q(g)⟩ conj ⟨m|q(g)⟩ dμ(g) = δ_{nm}`, i.e. `∫ |q⟩⟨q| dμ = I` on
`Sym^k`. -/
theorem integral_gaussQ_mul_conj (k : ℕ) (p p' : TensorPowerProfile ι k) :
    ∫ g, gaussQ k g p * conj (gaussQ k g p') ∂cgaussPi ι = if p = p' then 1 else 0 := by
  simp only [LAppGaussResAux.gaussQ_mul_conj_eq]
  rw [integral_mul_const, cgaussPi_monomial']
  by_cases h : p = p'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hP : (0 : ℝ) < ∏ x, ((p.1 x)! : ℝ) :=
      Finset.prod_pos fun x _ => by exact_mod_cast Nat.factorial_pos _
    have hs : (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ) * (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ) =
        ∏ x, ((p.1 x)! : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hP.le]
      simp only [Complex.ofReal_prod, Complex.ofReal_natCast]
    have hne : (Real.sqrt (∏ x, ((p.1 x)! : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
    rw [← hs, mul_mul_mul_comm, mul_inv_cancel₀ hne, mul_one]
  · rw [if_neg h, if_neg, zero_mul]
    exact fun h' => h (Subtype.ext h')

/-! ### The link with tensor powers and unitary covariance -/

/-- `q(g)` embedded into the tensor power is `g^{⊗k}/√(k!)`: `E q(g) = g^{⊗k}/√(k!)` with
`E = ICO.MHSymmetric.occupationEmbedding k` (normalized type-class vectors of QIT). The class of
the profile `n` has `k!/∏ₓ nₓ!` words (`tensorPowerProfileClass_card_eq_multinomial`). -/
theorem occupationEmbedding_mulVec_gaussQ (k : ℕ) (g : ι → ℂ) :
    ICO.MHSymmetric.occupationEmbedding (a := ι) k *ᵥ gaussQ k g = gaussQTensor k g := by
  funext w
  obtain ⟨pw, hpw⟩ : ∃ pw : TensorPowerProfile ι k, pw.1 = tensorPowerTypeProfile k w :=
    ⟨⟨tensorPowerTypeProfile k w, tensorPowerTypeProfile_mem_profiles k w⟩, rfl⟩
  have hmem : ∀ p : TensorPowerProfile ι k, w ∈ tensorPowerProfileClass p ↔ p = pw := by
    intro p
    rw [mem_tensorPowerProfileClass]
    constructor
    · intro h
      exact Subtype.ext (h.symm.trans hpw.symm)
    · intro h
      rw [h, hpw]
  have hsum : ∑ x, pw.1 x = k := tensorPowerTypeProfile_sum_of_mem_profiles k pw.2
  have hnat : (tensorPowerProfileClass pw).card * ∏ x, (pw.1 x)! = k ! := by
    rw [tensorPowerProfileClass_card_eq_multinomial, mul_comm, Nat.multinomial_spec, hsum]
  have hprod : ∏ x, g x ^ pw.1 x = ∏ i, g (tensorPowerEquiv k w i) := by
    rw [hpw, ← Fintype.prod_fiberwise' (tensorPowerEquiv k w) g]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finset.prod_const, Finset.card_univ]
    rfl
  have hkey : ((k ! : ℕ) : ℝ) =
      ((tensorPowerProfileClass pw).card : ℝ) * ∏ x, ((pw.1 x)! : ℝ) := by
    exact_mod_cast hnat.symm
  simp only [Matrix.mulVec, dotProduct, ICO.MHSymmetric.occupationEmbedding,
    tensorPowerProfileUnitVector_apply]
  rw [Finset.sum_eq_single pw]
  · rw [if_pos ((hmem pw).mpr rfl)]
    unfold gaussQ gaussQTensor
    rw [hprod, hkey, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
    ring
  · intro b _ hb
    rw [if_neg (fun h => hb ((hmem b).mp h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ pw) h

/-- Conversely `q(g) = E† (g^{⊗k}/√(k!))`. -/
theorem gaussQ_eq_conjTranspose_mulVec (k : ℕ) (g : ι → ℂ) :
    gaussQ k g = (ICO.MHSymmetric.occupationEmbedding (a := ι) k)ᴴ *ᵥ gaussQTensor k g := by
  rw [← occupationEmbedding_mulVec_gaussQ, Matrix.mulVec_mulVec,
    ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec]

/-- `(Wg)^{⊗k} = W^{⊗k} g^{⊗k}` (QIT's `unitaryTensorPowerMatrix`). -/
theorem gaussQTensor_mulVec_unitary (k : ℕ) (W : Matrix.unitaryGroup ι ℂ) (g : ι → ℂ) :
    gaussQTensor k ((W : Matrix ι ι ℂ) *ᵥ g) =
      (unitaryTensorPowerMatrix W k : Matrix (QIT.TensorPower ι k) (QIT.TensorPower ι k) ℂ) *ᵥ
        gaussQTensor k g := by
  funext x
  simp only [gaussQTensor, Matrix.mulVec, dotProduct, unitaryTensorPowerMatrix_apply_eq_fin_prod]
  rw [Fintype.prod_sum, Finset.sum_div, ← Equiv.sum_comp (tensorPowerEquiv (a := ι) k)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- **Covariance** of `q`: `q(Wg) = W_sym q(g)`, with
`W_sym = E† W^{⊗k} E = ICO.MHSymmetric.occupationRotation W k`. -/
theorem gaussQ_mulVec_unitary (k : ℕ) (W : Matrix.unitaryGroup ι ℂ) (g : ι → ℂ) :
    gaussQ k ((W : Matrix ι ι ℂ) *ᵥ g) =
      ICO.MHSymmetric.occupationRotation W k *ᵥ gaussQ k g := by
  rw [gaussQ_eq_conjTranspose_mulVec, gaussQTensor_mulVec_unitary,
    ← occupationEmbedding_mulVec_gaussQ k g, ICO.MHSymmetric.occupationRotation,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-! ### The scalar compression `𝒯(F)` -/

/-- The scalar Gaussian compression `𝒯(F) = ∫ F(g) |q(g)⟩⟨q(g)| dμ(g)` on `Sym^k(ℂ^ι)`, in the
occupation basis, as an entrywise integral (Def B.6 with a trivial center; the matrix-valued
version is `gaussT` in `LAppGaussRes`). -/
def gaussTs (k : ℕ) (F : (ι → ℂ) → ℂ) :
    Matrix (TensorPowerProfile ι k) (TensorPowerProfile ι k) ℂ :=
  Matrix.of fun p p' => ∫ g, F g * (gaussQ k g p * conj (gaussQ k g p')) ∂cgaussPi ι

theorem gaussTs_apply (k : ℕ) (F : (ι → ℂ) → ℂ) (p p' : TensorPowerProfile ι k) :
    gaussTs k F p p' = ∫ g, F g * (gaussQ k g p * conj (gaussQ k g p')) ∂cgaussPi ι :=
  rfl

/-- `F` is integrable against every entry of `|q(g)⟩⟨q(g)|`, so that the entries of `𝒯(F)` are
genuine integrals. Every measurable `F` with `|F(g)| ≤ C e^{s‖g‖²} (1 + ‖g‖²)^m`, `s < 1`, has
this property (`gaussTsIntegrable_of_norm_le`). -/
def GaussTsIntegrable (k : ℕ) (F : (ι → ℂ) → ℂ) : Prop :=
  ∀ p p' : TensorPowerProfile ι k,
    Integrable (fun g => F g * (gaussQ k g p * conj (gaussQ k g p'))) (cgaussPi ι)

namespace LAppGaussResAux

theorem gaussTsIntegrable_mk {k : ℕ} {F : (ι → ℂ) → ℂ}
    (h : ∀ p p' : TensorPowerProfile ι k,
      Integrable (fun g => F g * (gaussQ k g p * conj (gaussQ k g p'))) (cgaussPi ι)) :
    GaussTsIntegrable k F :=
  h

theorem gaussTsIntegrable_congr {k : ℕ} {F F' : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (h : ∀ g, F g = F' g) : GaussTsIntegrable k F' := by
  have e : F = F' := funext h
  subst e
  exact hF

end LAppGaussResAux

theorem gaussTsIntegrable_const (k : ℕ) (c : ℂ) : GaussTsIntegrable (ι := ι) k fun _ => c :=
  fun p p' => (integrable_gaussQ_mul_conj k p p').const_mul c

/-- **Integrability criterion**: measurable functions with a Gaussian-integrable bound
`C e^{s‖g‖²} (1 + ‖g‖²)^m`, `s < 1` (`integrable_cgaussPi_of_norm_le`, with `norm_gaussQ_le`). -/
theorem gaussTsIntegrable_of_norm_le {k : ℕ} {F : (ι → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F (cgaussPi ι)) {C s : ℝ} (hs : s < 1) {m : ℕ}
    (hb : ∀ g, ‖F g‖ ≤ C * Real.exp (s * ∑ x, ‖g x‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ m) :
    GaussTsIntegrable k F := by
  intro p p'
  have hcont : Continuous fun g : ι → ℂ => gaussQ k g p * conj (gaussQ k g p') :=
    (continuous_gaussQ k p).mul (Complex.continuous_conj.comp (continuous_gaussQ k p'))
  refine integrable_cgaussPi_of_norm_le (C := C) (m := m + 2 * k)
    (hF.mul hcont.aestronglyMeasurable) hs fun g => ?_
  show ‖F g * (gaussQ k g p * conj (gaussQ k g p'))‖ ≤
    C * Real.exp (s * ∑ x, ‖g x‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (m + 2 * k)
  have h1 : (0 : ℝ) ≤ 1 + ∑ x, ‖g x‖ ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hq : ‖gaussQ k g p * conj (gaussQ k g p')‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * k) := by
    rw [norm_mul, Complex.norm_conj, two_mul, pow_add]
    exact mul_le_mul (norm_gaussQ_le k g p) (norm_gaussQ_le k g p') (norm_nonneg _)
      (pow_nonneg h1 _)
  rw [norm_mul, pow_add, ← mul_assoc]
  exact mul_le_mul (hb g) hq (norm_nonneg _) ((norm_nonneg _).trans (hb g))

/-- The polynomial case `s = 0` of `gaussTsIntegrable_of_norm_le`. -/
theorem gaussTsIntegrable_of_norm_le_poly {k : ℕ} {F : (ι → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F (cgaussPi ι)) {C : ℝ} {m : ℕ}
    (hb : ∀ g, ‖F g‖ ≤ C * (1 + ∑ x, ‖g x‖ ^ 2) ^ m) :
    GaussTsIntegrable k F := by
  refine gaussTsIntegrable_of_norm_le (C := C) (s := 0) (m := m) hF zero_lt_one fun g => ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  exact hb g

theorem GaussTsIntegrable.add {k : ℕ} {F F' : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (hF' : GaussTsIntegrable k F') : GaussTsIntegrable k fun g => F g + F' g := by
  refine LAppGaussResAux.gaussTsIntegrable_mk fun p p' => ?_
  refine LAppGaussResAux.integrable_of_eq_fun ((hF p p').fun_add (hF' p p')) fun g => ?_
  ring

theorem GaussTsIntegrable.neg {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F) :
    GaussTsIntegrable k fun g => -F g := by
  refine LAppGaussResAux.gaussTsIntegrable_mk fun p p' => ?_
  refine LAppGaussResAux.integrable_of_eq_fun (hF p p').fun_neg fun g => ?_
  ring

theorem GaussTsIntegrable.sub {k : ℕ} {F F' : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (hF' : GaussTsIntegrable k F') : GaussTsIntegrable k fun g => F g - F' g := by
  refine LAppGaussResAux.gaussTsIntegrable_mk fun p p' => ?_
  refine LAppGaussResAux.integrable_of_eq_fun ((hF p p').sub' (hF' p p')) fun g => ?_
  ring

theorem GaussTsIntegrable.const_mul {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (c : ℂ) : GaussTsIntegrable k fun g => c * F g := by
  refine LAppGaussResAux.gaussTsIntegrable_mk fun p p' => ?_
  refine LAppGaussResAux.integrable_of_eq_fun ((hF p p').const_mul c) fun g => ?_
  ring

/-- Conjugation preserves the class (`|q⟩⟨q|` is Hermitian). -/
theorem GaussTsIntegrable.map_conj {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F) :
    GaussTsIntegrable k fun g => conj (F g) := by
  refine LAppGaussResAux.gaussTsIntegrable_mk fun p p' => ?_
  refine LAppGaussResAux.integrable_of_eq_fun
    (LAppGaussResAux.integrable_conj_fun (hF p' p)) fun g => ?_
  simp only [map_mul, Complex.conj_conj]
  ring

theorem gaussTsIntegrable_sum {α : Type*} {k : ℕ} (s : Finset α) {F : α → (ι → ℂ) → ℂ}
    (hF : ∀ a ∈ s, GaussTsIntegrable k (F a)) :
    GaussTsIntegrable k fun g => ∑ a ∈ s, F a g := by
  refine LAppGaussResAux.gaussTsIntegrable_mk fun p p' => ?_
  refine LAppGaussResAux.integrable_of_eq_fun
    (integrable_finsetSum s fun a ha => hF a ha p p') fun g => ?_
  rw [Finset.sum_mul]

namespace LAppGaussResAux

theorem gaussTsIntegrable_mul_const {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (c : ℂ) : GaussTsIntegrable k fun g => F g * c :=
  gaussTsIntegrable_congr (hF.const_mul c) fun g => mul_comm c (F g)

end LAppGaussResAux

/-! ### Unitality and linearity -/

/-- `𝒯(c) = c I`: from the orthonormality `integral_gaussQ_mul_conj`. -/
theorem gaussTs_const (k : ℕ) (c : ℂ) : gaussTs (ι := ι) k (fun _ => c) = c • 1 := by
  ext p p'
  rw [gaussTs_apply, integral_const_mul, integral_gaussQ_mul_conj, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]

/-- **Unitality** (`[L16]`, "`𝒯` is unital on the symmetric space"): `𝒯(1) = I`. -/
theorem gaussTs_one (k : ℕ) : gaussTs (ι := ι) k (fun _ => 1) = 1 := by
  rw [gaussTs_const, one_smul]

theorem gaussTs_const_mul (k : ℕ) (c : ℂ) (F : (ι → ℂ) → ℂ) :
    gaussTs k (fun g => c * F g) = c • gaussTs k F := by
  ext p p'
  rw [Matrix.smul_apply, gaussTs_apply, gaussTs_apply, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext g
  ring

theorem gaussTs_neg (k : ℕ) (F : (ι → ℂ) → ℂ) :
    gaussTs k (fun g => -F g) = -gaussTs k F := by
  ext p p'
  rw [Matrix.neg_apply, gaussTs_apply, gaussTs_apply, ← integral_neg]
  congr 1
  funext g
  ring

theorem gaussTs_add {k : ℕ} {F F' : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (hF' : GaussTsIntegrable k F') :
    gaussTs k (fun g => F g + F' g) = gaussTs k F + gaussTs k F' := by
  ext p p'
  rw [Matrix.add_apply, gaussTs_apply, gaussTs_apply, gaussTs_apply,
    ← integral_add (hF p p') (hF' p p')]
  congr 1
  funext g
  ring

theorem gaussTs_sub {k : ℕ} {F F' : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (hF' : GaussTsIntegrable k F') :
    gaussTs k (fun g => F g - F' g) = gaussTs k F - gaussTs k F' := by
  ext p p'
  rw [Matrix.sub_apply, gaussTs_apply, gaussTs_apply, gaussTs_apply,
    ← integral_sub (hF p p') (hF' p p')]
  congr 1
  funext g
  ring

theorem gaussTs_sum {α : Type*} {k : ℕ} (s : Finset α) {F : α → (ι → ℂ) → ℂ}
    (hF : ∀ a ∈ s, GaussTsIntegrable k (F a)) :
    gaussTs k (fun g => ∑ a ∈ s, F a g) = ∑ a ∈ s, gaussTs k (F a) := by
  ext p p'
  rw [Matrix.sum_apply]
  simp only [gaussTs_apply]
  rw [← integral_finsetSum s fun a ha => hF a ha p p']
  congr 1
  funext g
  rw [Finset.sum_mul]

namespace LAppGaussResAux

theorem gaussTs_mul_const (k : ℕ) (c : ℂ) (F : (ι → ℂ) → ℂ) :
    gaussTs k (fun g => F g * c) = c • gaussTs k F := by
  rw [← gaussTs_const_mul]
  congr 1
  funext g
  exact mul_comm _ _

end LAppGaussResAux

/-- The adjoint: `𝒯(F)† = 𝒯(conj F)` (no integrability needed: `integral_conj`). -/
theorem gaussTs_conjTranspose (k : ℕ) (F : (ι → ℂ) → ℂ) :
    (gaussTs k F)ᴴ = gaussTs k fun g => conj (F g) := by
  ext p p'
  rw [Matrix.conjTranspose_apply, gaussTs_apply, gaussTs_apply, LAppGaussResAux.star_eq_conj,
    ← integral_conj]
  congr 1
  funext g
  simp only [map_mul, Complex.conj_conj]
  ring

/-- `𝒯(F)` is Hermitian for real `F`. -/
theorem gaussTs_isHermitian {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : ∀ g, conj (F g) = F g) :
    (gaussTs k F).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [gaussTs_conjTranspose]
  congr 1
  funext g
  exact hF g

/-! ### The sesquilinear form and the measures `ν_ψ` -/

/-- **Pointwise form** of `𝒯(F)` (the paper's `𝒯(f) = W† f W` with the analysis map
`W ψ = (g ↦ ⟨q(g)|ψ⟩)`, FL10): `⟨ψ, 𝒯(F) ψ'⟩ = ∫ F(g) conj ⟨q(g)|ψ⟩ ⟨q(g)|ψ'⟩ dμ(g)`. -/
theorem gaussTs_inner {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (ψ ψ' : TensorPowerProfile ι k → ℂ) :
    star ψ ⬝ᵥ (gaussTs k F *ᵥ ψ') =
      ∫ g, F g * (conj (gaussAmp k ψ g) * gaussAmp k ψ' g) ∂cgaussPi ι := by
  have hpt : ∀ g, F g * (conj (gaussAmp k ψ g) * gaussAmp k ψ' g) =
      ∑ p, ∑ p', conj (ψ p) * ψ' p' * (F g * (gaussQ k g p * conj (gaussQ k g p'))) := by
    intro g
    rw [LAppGaussResAux.gaussAmp_eq_sum, LAppGaussResAux.gaussAmp_eq_sum, map_sum,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp only [map_mul, Complex.conj_conj]
    ring
  have hint : ∀ p p' : TensorPowerProfile ι k, Integrable (fun g =>
      conj (ψ p) * ψ' p' * (F g * (gaussQ k g p * conj (gaussQ k g p')))) (cgaussPi ι) :=
    fun p p' => (hF p p').const_mul (conj (ψ p) * ψ' p')
  simp only [hpt]
  rw [integral_finsetSum Finset.univ fun p _ =>
    integrable_finsetSum Finset.univ fun p' _ => hint p p']
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum Finset.univ fun p' _ => hint p p']
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [integral_const_mul, gaussTs_apply, LAppGaussResAux.star_eq_conj]
  ring

/-- The analysis map is an isometry: `∫ conj ⟨q(g)|ψ⟩ ⟨q(g)|ψ'⟩ dμ(g) = ⟨ψ, ψ'⟩`. -/
theorem integral_gaussAmp_inner (k : ℕ) (ψ ψ' : TensorPowerProfile ι k → ℂ) :
    ∫ g, conj (gaussAmp k ψ g) * gaussAmp k ψ' g ∂cgaussPi ι = star ψ ⬝ᵥ ψ' := by
  have h := gaussTs_inner (gaussTsIntegrable_const k 1) ψ ψ'
  rw [gaussTs_one, Matrix.one_mulVec] at h
  rw [h]
  simp only [one_mul]

theorem integrable_normSq_gaussAmp (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) :
    Integrable (fun g => ‖gaussAmp k ψ g‖ ^ 2) (cgaussPi ι) := by
  refine integrable_cgaussPi_of_norm_le_poly (C := (∑ p, ‖ψ p‖) ^ 2) (m := 2 * k)
    ((continuous_gaussAmp k ψ).norm.pow 2).aestronglyMeasurable fun g => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm 2 k, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (LAppGaussResAux.norm_gaussAmp_le k ψ g) 2

/-- `ν_ψ(dg) = |⟨q(g)|ψ⟩|² dμ(g)` has total mass `‖ψ‖²` (a probability measure for a unit
vector `ψ`; `[H12](1)`). -/
theorem integral_normSq_gaussAmp (k : ℕ) (ψ : TensorPowerProfile ι k → ℂ) :
    ∫ g, ‖gaussAmp k ψ g‖ ^ 2 ∂cgaussPi ι = ∑ p, ‖ψ p‖ ^ 2 := by
  have h := integral_gaussAmp_inner k ψ ψ
  have h1 : ∀ g, conj (gaussAmp k ψ g) * gaussAmp k ψ g =
      ((‖gaussAmp k ψ g‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have h2 : star ψ ⬝ᵥ ψ = ((∑ p, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [LAppGaussResAux.star_eq_conj, Complex.conj_mul']
  simp only [h1, h2, integral_complex_ofReal] at h
  first
  | exact Complex.ofReal_injective h
  | exact_mod_cast h

namespace LAppGaussResAux

/-- Entries of `A 𝒯(F) B†` as integrals of `(A q(g))ᵢ conj (B q(g))ⱼ`. -/
theorem integral_mulVec_gaussQ {κ κ' : Type*} {k : ℕ} {F : (ι → ℂ) → ℂ}
    (hF : GaussTsIntegrable k F) (A : Matrix κ (TensorPowerProfile ι k) ℂ)
    (B : Matrix κ' (TensorPowerProfile ι k) ℂ) (i : κ) (j : κ') :
    ∫ g, F g * ((A *ᵥ gaussQ k g) i * conj ((B *ᵥ gaussQ k g) j)) ∂cgaussPi ι =
      (A * gaussTs k F * Bᴴ) i j := by
  have hpt : ∀ g, F g * ((A *ᵥ gaussQ k g) i * conj ((B *ᵥ gaussQ k g) j)) =
      ∑ p, ∑ p', A i p * conj (B j p') * (F g * (gaussQ k g p * conj (gaussQ k g p'))) := by
    intro g
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    ring
  have hint : ∀ p p' : TensorPowerProfile ι k, Integrable (fun g =>
      A i p * conj (B j p') * (F g * (gaussQ k g p * conj (gaussQ k g p')))) (cgaussPi ι) :=
    fun p p' => (hF p p').const_mul (A i p * conj (B j p'))
  simp only [hpt]
  rw [integral_finsetSum Finset.univ fun p _ =>
    integrable_finsetSum Finset.univ fun p' _ => hint p p']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum Finset.univ fun p' _ => hint p p']
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [integral_const_mul, gaussTs_apply, star_eq_conj]
  ring

end LAppGaussResAux

/-! ### Equivariance and the tensor-power form -/

/-- **Equivariance** of the scalar compression (plan: `T_equivariant`; used in `[H12](2)` to
rotate a direction `z` to `e₁`): `𝒯(F ∘ W) = W_sym† 𝒯(F) W_sym`. Proof: invariance of `μ`
(`integral_cgaussPi_comp_mulVec`) and `q(W⁻¹g) = W_sym† q(g)` (`gaussQ_mulVec_unitary`). -/
theorem gaussTs_comp_unitary {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F)
    (W : Matrix.unitaryGroup ι ℂ) :
    gaussTs k (fun g => F ((W : Matrix ι ι ℂ) *ᵥ g)) =
      (ICO.MHSymmetric.occupationRotation W k)ᴴ * gaussTs k F *
        ICO.MHSymmetric.occupationRotation W k := by
  have hq : ∀ g : ι → ℂ, gaussQ k g = (ICO.MHSymmetric.occupationRotation W k)ᴴ *ᵥ
      gaussQ k ((W : Matrix ι ι ℂ) *ᵥ g) := by
    intro g
    rw [gaussQ_mulVec_unitary, Matrix.mulVec_mulVec, ICO.MHSymmetric.occupationRotation_gram,
      Matrix.one_mulVec]
  ext p p'
  have key := LAppGaussResAux.integral_mulVec_gaussQ hF
    (ICO.MHSymmetric.occupationRotation W k)ᴴ (ICO.MHSymmetric.occupationRotation W k)ᴴ p p'
  rw [Matrix.conjTranspose_conjTranspose] at key
  rw [← key, gaussTs_apply]
  conv_rhs => rw [← integral_cgaussPi_comp_mulVec W]
  congr 1
  funext g
  rw [← hq g]

/-- **Tensor-power form** of the compression: `E 𝒯(F) E† = ∫ F(g) g^{⊗k}(g^{⊗k})†/k! dμ(g)`
(entrywise; `occupationEmbedding_mulVec_gaussQ`). -/
theorem gaussTs_tensorForm {k : ℕ} {F : (ι → ℂ) → ℂ} (hF : GaussTsIntegrable k F) :
    ICO.MHSymmetric.occupationEmbedding (a := ι) k * gaussTs k F *
        (ICO.MHSymmetric.occupationEmbedding (a := ι) k)ᴴ =
      Matrix.of fun w w' =>
        ∫ g, F g * (gaussQTensor k g w * conj (gaussQTensor k g w')) ∂cgaussPi ι := by
  ext w w'
  rw [Matrix.of_apply, ← LAppGaussResAux.integral_mulVec_gaussQ hF]
  simp only [occupationEmbedding_mulVec_gaussQ]

/-- **Gaussian resolution of the symmetric projector** (Harrow; master plan X7):
`Π_sym = ∫ g^{⊗k} (g^{⊗k})† / k! dμ(g)`, entrywise. From `gaussTs_tensorForm`, `gaussTs_one` and
`ICO.MHSymmetric.occupationEmbedding_projection`. -/
theorem symmetricProjectionMatrix_eq_integral_gaussQTensor (k : ℕ) :
    symmetricProjectionMatrix (a := ι) k =
      Matrix.of fun w w' =>
        ∫ g, gaussQTensor k g w * conj (gaussQTensor k g w') ∂cgaussPi ι := by
  have h := gaussTs_tensorForm (gaussTsIntegrable_const (ι := ι) k 1)
  rw [gaussTs_one, Matrix.mul_one, ICO.MHSymmetric.occupationEmbedding_projection] at h
  rw [h]
  ext w w'
  simp only [Matrix.of_apply, one_mul]

end

end Indefinite.LApp
