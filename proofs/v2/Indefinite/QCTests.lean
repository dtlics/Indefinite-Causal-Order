import Indefinite.QCBell

/-!
# Proposition 8: what a small error says about the purified circuit

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

Write `v_a = (T_π |a⟩)_π` (`a = 0, 1`) for the path vectors of the circuit with oracle `Kb d`
(values in control ⊗ target).  Each lemma below compares the circuit with the switch on one
observable (via `bell_test`; the switch side is an explicit computation with `K₀, K₁`).

* `test_leak` ("`‖b‖ ≤ √(2ε)`"): the part `b` of `v₀` with target `≠ |0⟩` is small, because on
  input `|0⟩` the switch returns target `|0⟩`;
* `test_swap` ("`‖c - X_C a‖ ≤ 2√ε`"): `X_C (tgt0 v₀)` is close to `(1 ⊗ |0⟩⟨1|) v₁`
  ("Projecting reference and target onto `(|00⟩-|11⟩)/√2` ... has ideal probability zero");
* `test_coherence` ("The overlap of the two strings gives `⟨X_C⟩ = r²`"): for the overlap family,
  `⟨v₀^z, X_C v₀^z⟩ ≈ |z|²`;
* `test_tilt` ("Testing against the perpendicular state"): for the tilted family the
  component of `v₁^z` along `⟨0| - z⟨1|` is small.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

open ICO.BudgetQueryTree

variable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}

namespace QCTestsAux

/-! ### Generic facts about vectors and test matrices -/

theorem star_dot_self {X : Type*} [Fintype X] (v : X → ℂ) :
    star v ⬝ᵥ v = ((vsq v : ℝ) : ℂ) := by
  simp only [dotProduct, vsq, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Complex.conj_mul' (v x)

theorem qt_vsq_zero {X : Type*} [Fintype X] : vsq (0 : X → ℂ) = 0 := by
  simp [vsq]

theorem proj_le_one {Z : Type*} [Fintype Z] [DecidableEq Z] (D : Matrix Z Z ℂ)
    (h1 : Dᴴ = D) (h2 : D * D = D) : D ≤ 1 := by
  rw [Matrix.le_iff]
  have h : (1 - D)ᴴ * (1 - D) = 1 - D := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, h2, sub_self, sub_zero]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem gram_le_one {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (G : Matrix Y Z ℂ) (hG : G * Gᴴ = 1) : (Gᴴ * G)ᴴ * (Gᴴ * G) ≤ 1 := by
  have h1 : (Gᴴ * G)ᴴ = Gᴴ * G := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : Gᴴ * G * (Gᴴ * G) = Gᴴ * G := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, hG, Matrix.one_mul]
  rw [h1, h2]
  exact proj_le_one _ h1 h2

theorem gram_form {Y Z : Type*} [Fintype Y] [Fintype Z] (G : Matrix Y Z ℂ) (w : Z → ℂ) :
    star w ⬝ᵥ ((Gᴴ * G) *ᵥ w) = ((vsq (G *ᵥ w) : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    star_dot_self]

theorem contr_of_vsq {Z : Type*} [Fintype Z] [DecidableEq Z] (E : Matrix Z Z ℂ)
    (hE : ∀ v : Z → ℂ, vsq (E *ᵥ v) ≤ vsq v) : Eᴴ * E ≤ 1 := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, star_dot_self,
      star_dot_self, sub_nonneg]
    exact_mod_cast hE v

/-- A sum of real numbers whose complexification has small norm is small. -/
theorem real_of_norm_sum {P : Type*} [Fintype P] {g : P → ℝ} {B : ℝ}
    (h : ‖∑ π, ((g π : ℝ) : ℂ)‖ ≤ B) (hg : ∀ π, 0 ≤ g π) : ∑ π, g π ≤ B := by
  rwa [← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun π _ => hg π)] at h

/-! ### Scalars -/

theorem qt_star_ofReal (x : ℝ) : star ((x : ℝ) : ℂ) = (x : ℂ) := by
  rw [Complex.star_def]
  exact Complex.conj_ofReal x

theorem qt_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem qt_c0_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem qt_norm_c0_sq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem norm_tiltc_sq (z : ℂ) :
    ‖(((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]

theorem swap_hn : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (1 + 1 * star (1 : ℂ)) = 1 := by
  rw [star_one, qt_star_ofReal, qt_c0_sq]
  norm_num

theorem tilt_hn (z : ℂ) :
    (((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) *
      (1 + z * star z) = 1 := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hr : (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ * (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ * (1 + ‖z‖ ^ 2) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, qt_star_mul_self]
  rw [qt_star_ofReal, hz]
  exact_mod_cast hr

/-! ### Two-point rows -/

/-- The vector `α (e_a - β e_b)`. -/
def twoPt {Z : Type*} [DecidableEq Z] (α β : ℂ) (a b : Z) : Z → ℂ :=
  α • (Pi.single a 1 - β • Pi.single b 1)

theorem twoPt_apply {Z : Type*} [DecidableEq Z] (α β : ℂ) (a b x : Z) :
    twoPt α β a b x = α * ((if x = a then 1 else 0) - β * (if x = b then 1 else 0)) := by
  simp only [twoPt, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]

theorem twoPt_dot {Z : Type*} [Fintype Z] [DecidableEq Z] (α β : ℂ) (a b : Z) (w : Z → ℂ) :
    twoPt α β a b ⬝ᵥ w = α * (w a - β * w b) := by
  simp only [twoPt, smul_dotProduct, sub_dotProduct, single_dotProduct, one_mul, smul_eq_mul]

theorem rows_mulVec {C Z : Type*} [Fintype Z] (g : C → Z → ℂ) (w : Z → ℂ) (c : C) :
    (Matrix.of g *ᵥ w) c = g c ⬝ᵥ w := rfl

theorem rows_orth {C Z : Type*} [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z]
    (α β : ℂ) (a b : C → Z) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ c c', a c ≠ b c') (hn : α * star α * (1 + β * star β) = 1) :
    Matrix.of (fun c => twoPt α β (a c) (b c)) *
      (Matrix.of (fun c => twoPt α β (a c) (b c)))ᴴ = 1 := by
  ext c c'
  have e : (Matrix.of (fun c => twoPt α β (a c) (b c)) *
      (Matrix.of (fun c => twoPt α β (a c) (b c)))ᴴ) c c' =
      twoPt α β (a c) (b c) ⬝ᵥ star (twoPt α β (a c') (b c')) := rfl
  rw [e, twoPt_dot, Pi.star_apply, Pi.star_apply, twoPt_apply, twoPt_apply, Matrix.one_apply]
  by_cases h : c = c'
  · have h1 : a c = a c' := congrArg a h
    have h2 : b c = b c' := congrArg b h
    have h3 : ¬ a c = b c' := hab c c'
    have h4 : ¬ b c = a c' := fun h' => hab c' c h'.symm
    rw [if_pos h1, if_neg h3, if_neg h4, if_pos h2, if_pos h]
    simp only [star_mul', mul_zero, sub_zero, zero_sub, mul_one, star_neg]
    linear_combination hn
  · have h1 : ¬ a c = a c' := fun h' => h (ha h')
    have h2 : ¬ b c = b c' := fun h' => h (hb h')
    have h3 : ¬ a c = b c' := hab c c'
    have h4 : ¬ b c = a c' := fun h' => hab c' c h'.symm
    rw [if_neg h1, if_neg h3, if_neg h4, if_neg h2, if_neg h]
    simp

/-! ### The two reference slices -/

/-- The vector on `O × Fin 2` with reference slices `u0` (reference `0`) and `u1`. -/
def join {O : Type*} (u0 u1 : O → ℂ) : O × Fin 2 → ℂ :=
  fun x => if x.2 = 0 then u0 x.1 else u1 x.1

theorem join_zero {O : Type*} (u0 u1 : O → ℂ) (o : O) : join u0 u1 (o, 0) = u0 o := by
  simp [join]

theorem join_one {O : Type*} (u0 u1 : O → ℂ) (o : O) : join u0 u1 (o, 1) = u1 o := by
  simp [join]

theorem join_eta {O : Type*} (w : O × Fin 2 → ℂ) :
    join (fun o => w (o, 0)) (fun o => w (o, 1)) = w := by
  funext ⟨o, r⟩
  fin_cases r <;> simp [join]

theorem vsq_join {O : Type*} [Fintype O] (u0 u1 : O → ℂ) :
    vsq (join u0 u1) = vsq u0 + vsq u1 := by
  simp [vsq, join, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

theorem dot_join {O : Type*} [Fintype O] (a b c e : O → ℂ) :
    star (join a b) ⬝ᵥ join c e = star a ⬝ᵥ c + star b ⬝ᵥ e := by
  simp [dotProduct, join, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

theorem mulVec_eb {X : Type*} (hd : 2 ≤ d) (A : Matrix X (Fin d) ℂ) (a : Fin 2) (x : X) :
    (A *ᵥ eb hd a) x = A x (lvl hd a) := by
  simp only [eb, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem bellVec_eq_join {O κ : Type} (hd : 2 ≤ d) (A : κ → Matrix O (Fin d) ℂ) (k : κ) :
    bellVec hd A k = join (A k *ᵥ eb hd 0) (A k *ᵥ eb hd 1) := by
  funext ⟨o, r⟩
  fin_cases r <;> simp [bellVec, join, mulVec_eb]

/-! ### Slice-zero tests -/

/-- `A` acting on the reference-`0` slice, zero elsewhere. -/
def sliceOp {O : Type*} (A : Matrix O O ℂ) : Matrix (O × Fin 2) (O × Fin 2) ℂ :=
  Matrix.of fun x y => if x.2 = 0 ∧ y.2 = 0 then A x.1 y.1 else 0

theorem sliceOp_mulVec {O : Type*} [Fintype O] (A : Matrix O O ℂ) (u0 u1 : O → ℂ) :
    sliceOp A *ᵥ join u0 u1 = join (A *ᵥ u0) 0 := by
  funext ⟨o, r⟩
  fin_cases r <;>
    simp [sliceOp, join, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem sliceOp_form {O : Type*} [Fintype O] (A : Matrix O O ℂ) (u0 u1 : O → ℂ) :
    star (join u0 u1) ⬝ᵥ (sliceOp A *ᵥ join u0 u1) = star u0 ⬝ᵥ (A *ᵥ u0) := by
  rw [sliceOp_mulVec, dot_join, dotProduct_zero, add_zero]

theorem sliceOp_contr {O : Type*} [Fintype O] [DecidableEq O] (A : Matrix O O ℂ)
    (hA : ∀ u : O → ℂ, vsq (A *ᵥ u) ≤ vsq u) : (sliceOp A)ᴴ * sliceOp A ≤ 1 := by
  refine contr_of_vsq _ fun w => ?_
  rw [← join_eta w, sliceOp_mulVec, vsq_join, vsq_join, qt_vsq_zero, add_zero]
  exact (hA _).trans (le_add_of_nonneg_right (vsq_nonneg _))

/-! ### Kraus operators on the qubit levels -/

theorem lvl_inj (hd : 2 ≤ d) (a b : Fin 2) : lvl hd a = lvl hd b ↔ a = b := by
  simp [lvl]

theorem val_eq_zero_iff (hd : 2 ≤ d) (t : Fin d) : (t : ℕ) = 0 ↔ t = lvl hd 0 := by
  rw [Fin.ext_iff, lvl_val]
  rfl

theorem val_eq_one_iff (hd : 2 ≤ d) (t : Fin d) : (t : ℕ) = 1 ↔ t = lvl hd 1 := by
  rw [Fin.ext_iff, lvl_val]
  rfl

theorem eb_apply (hd : 2 ≤ d) (a : Fin 2) (t : Fin d) :
    eb hd a t = if t = lvl hd a then 1 else 0 := by
  simp [eb, Pi.single_apply]

theorem eb_lvl (hd : 2 ≤ d) (a b : Fin 2) : eb hd a (lvl hd b) = if b = a then 1 else 0 := by
  simp [eb, Pi.single_apply, lvl_inj]

theorem K0_e0 (hd : 2 ≤ d) : K0 d *ᵥ eb hd 0 = eb hd 1 := by
  funext t
  rw [mulVec_eb, eb_apply]
  by_cases h : t = lvl hd 1
  · rw [if_pos h, h]
    simp [K0, lvl_val]
  · rw [if_neg h]
    have h' : (t : ℕ) ≠ 1 := fun h'' => h ((val_eq_one_iff hd t).mp h'')
    simp [K0, h']

theorem K0_e1 (hd : 2 ≤ d) : K0 d *ᵥ eb hd 1 = 0 := by
  funext t
  rw [mulVec_eb, Pi.zero_apply]
  simp only [K0, Matrix.of_apply, lvl_val]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem K1_e0 (hd : 2 ≤ d) : K1 d *ᵥ eb hd 0 = 0 := by
  funext t
  rw [mulVec_eb, Pi.zero_apply]
  simp only [K1, Matrix.of_apply, lvl_val, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem K1_e1 (hd : 2 ≤ d) : K1 d *ᵥ eb hd 1 = eb hd 0 := by
  funext t
  rw [mulVec_eb, eb_apply]
  by_cases h : t = lvl hd 0
  · rw [if_pos h, h]
    simp [K1, lvl_val]
  · rw [if_neg h]
    simp only [K1, Matrix.of_apply]
    rw [if_neg]
    rintro (⟨h1, -⟩ | ⟨h2, h3⟩)
    · exact h ((val_eq_zero_iff hd t).mp h1)
    · rw [h3, lvl_val] at h2
      exact absurd h2 (by decide)

theorem L0_e0 (hd : 2 ≤ d) : L0 d *ᵥ eb hd 0 = eb hd 0 := by
  funext t
  rw [mulVec_eb, eb_apply]
  by_cases h : t = lvl hd 0
  · rw [if_pos h, h]
    simp [L0, lvl_val]
  · rw [if_neg h]
    have h' : (t : ℕ) ≠ 0 := fun h'' => h ((val_eq_zero_iff hd t).mp h'')
    simp [L0, h']

theorem L0_e1 (hd : 2 ≤ d) : L0 d *ᵥ eb hd 1 = 0 := by
  funext t
  rw [mulVec_eb, Pi.zero_apply]
  simp only [L0, Matrix.of_apply, lvl_val]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem Kb_zero : Kb d 0 = K0 d := rfl
theorem Kb_one : Kb d 1 = K1 d := rfl

theorem ov0_e0 (hd : 2 ≤ d) (z : ℂ) : ovKraus d z 0 *ᵥ eb hd 0 = eb hd 1 := by
  simp [ovKraus, Matrix.add_mulVec, Matrix.smul_mulVec, K0_e0 hd, K1_e0 hd]

theorem ov1_e0 (hd : 2 ≤ d) (z : ℂ) : ovKraus d z 1 *ᵥ eb hd 0 = 0 := by
  simp [ovKraus, Matrix.smul_mulVec, K1_e0 hd]

theorem ov0_e1 (hd : 2 ≤ d) (z : ℂ) : ovKraus d z 0 *ᵥ eb hd 1 = z • eb hd 0 := by
  simp [ovKraus, Matrix.add_mulVec, Matrix.smul_mulVec, K0_e1 hd, K1_e1 hd]

theorem ov1_e1 (hd : 2 ≤ d) (z : ℂ) :
    ovKraus d z 1 *ᵥ eb hd 1 = (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) • eb hd 0 := by
  simp [ovKraus, Matrix.smul_mulVec, K1_e1 hd]

theorem tilt0_e0 (hd : 2 ≤ d) (z : ℂ) :
    tiltKraus d z 0 *ᵥ eb hd 0 =
      (((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) • (eb hd 1 + z • eb hd 0) := by
  simp [tiltKraus, Matrix.add_mulVec, Matrix.smul_mulVec, K0_e0 hd, L0_e0 hd]

theorem tilt0_e1 (hd : 2 ≤ d) (z : ℂ) : tiltKraus d z 0 *ᵥ eb hd 1 = 0 := by
  simp [tiltKraus, Matrix.add_mulVec, Matrix.smul_mulVec, K0_e1 hd, L0_e1 hd]

theorem tilt1_e0 (hd : 2 ≤ d) (z : ℂ) : tiltKraus d z 1 *ᵥ eb hd 0 = 0 := by
  simp [tiltKraus, K1_e0 hd]

theorem tilt1_e1 (hd : 2 ≤ d) (z : ℂ) : tiltKraus d z 1 *ᵥ eb hd 1 = eb hd 0 := by
  simp [tiltKraus, K1_e1 hd]

/-- On input `|0⟩`, two `Kb` calls return target `|0⟩` (or zero). -/
theorem leakK (hd : 2 ≤ d) (a b : Fin 2) (t : Fin d) (ht : (t : ℕ) ≠ 0) :
    (Kb d a *ᵥ (Kb d b *ᵥ eb hd 0)) t = 0 := by
  have hne : t ≠ lvl hd 0 := fun h => ht ((val_eq_zero_iff hd t).mpr h)
  have he : eb hd 0 t = 0 := by
    rw [eb_apply, if_neg hne]
  fin_cases a <;> fin_cases b <;>
    simp [Kb, K0_e0 hd, K0_e1 hd, K1_e0 hd, K1_e1 hd, he]

/-- `⟨0|K_a K_b|0⟩ = ⟨1|K_b K_a|1⟩`. -/
theorem swapK (hd : 2 ≤ d) (a b : Fin 2) :
    (Kb d a *ᵥ (Kb d b *ᵥ eb hd 0)) (lvl hd 0) = (Kb d b *ᵥ (Kb d a *ᵥ eb hd 1)) (lvl hd 1) := by
  fin_cases a <;> fin_cases b <;>
    simp [Kb, K0_e0 hd, K0_e1 hd, K1_e0 hd, K1_e1 hd, eb_lvl hd]

/-- `⟨0|T_a T_b|1⟩ = z ⟨1|T_a T_b|1⟩` for the tilted family. -/
theorem tiltK (hd : 2 ≤ d) (z : ℂ) (a b : Fin 2) :
    (tiltKraus d z a *ᵥ (tiltKraus d z b *ᵥ eb hd 1)) (lvl hd 0) =
      z * (tiltKraus d z a *ᵥ (tiltKraus d z b *ᵥ eb hd 1)) (lvl hd 1) := by
  fin_cases a <;> fin_cases b <;>
    simp [tilt0_e0 hd, tilt0_e1 hd, tilt1_e0 hd, tilt1_e1 hd, eb_lvl hd]
  ring

/-! ### The switch output vectors -/

/-- `(1/√2) (|0⟩_C ⊗ A + |1⟩_C ⊗ B)`. -/
def pairVec (A B : Fin d → ℂ) : Fin 2 × Fin d → ℂ :=
  fun x => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if x.1 = 0 then A x.2 else B x.2)

theorem pairVec_apply (A B : Fin d → ℂ) (c : Fin 2) (t : Fin d) :
    pairVec A B (c, t) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if c = 0 then A t else B t) := rfl

theorem pairVec_zero (A B : Fin d → ℂ) (t : Fin d) :
    pairVec A B (0, t) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A t := by
  rw [pairVec_apply, if_pos rfl]

theorem pairVec_one (A B : Fin d → ℂ) (t : Fin d) :
    pairVec A B (1, t) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * B t := by
  rw [pairVec_apply, if_neg (show ¬ ((1 : Fin 2) = 0) by decide)]

theorem switchKraus_mulVec (U V : CMatrix (Fin d)) (v : Fin d → ℂ) :
    ICO.EmbeddedSwitch.switchKraus U V *ᵥ v = pairVec (V *ᵥ (U *ᵥ v)) (U *ᵥ (V *ᵥ v)) := by
  funext x
  rw [ICO.EmbeddedSwitch.switchKraus, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [pairVec]
  congr 1
  by_cases h : x.1 = 0 <;> simp [Matrix.mulVec, dotProduct, ICO.EmbeddedSwitch.orderedPair, h]

/-! ### Fibre observables as maps on vectors -/

theorem tgt0_mulVec (u : Fin 2 × Fin d → ℂ) (x : Fin 2 × Fin d) :
    (tgt0 d *ᵥ u) x = if (x.2 : ℕ) = 0 then u x else 0 := by
  by_cases h : (x.2 : ℕ) = 0
  · simp [tgt0, Matrix.mulVec, dotProduct, h]
  · simp [tgt0, Matrix.mulVec, dotProduct, h]

theorem ctrlX_mulVec (u : Fin 2 × Fin d → ℂ) (x : Fin 2 × Fin d) :
    (ctrlX d *ᵥ u) x = u (1 - x.1, x.2) := by
  obtain ⟨c, t⟩ := x
  fin_cases c <;>
    simp [ctrlX, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem shift10_mulVec (hd : 2 ≤ d) (u : Fin 2 × Fin d → ℂ) (x : Fin 2 × Fin d) :
    (shift10 d *ᵥ u) x = if (x.2 : ℕ) = 0 then u (x.1, lvl hd 1) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases h : (x.2 : ℕ) = 0
  · rw [if_pos h, Finset.sum_eq_single (x.1, lvl hd 1)]
    · simp [shift10, h, lvl_val]
    · intro y _ hy
      simp only [shift10, Matrix.of_apply]
      rw [if_neg, zero_mul]
      rintro ⟨h1, -, h3⟩
      apply hy
      exact Prod.ext h1.symm ((val_eq_one_iff hd y.2).mp h3)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [shift10, Matrix.of_apply]
    rw [if_neg, zero_mul]
    rintro ⟨-, h2, -⟩
    exact h h2

theorem ctrlX_mulVec' (u : Fin 2 × Fin d → ℂ) (c : Fin 2) (t : Fin d) :
    (ctrlX d *ᵥ u) (c, t) = u (1 - c, t) := ctrlX_mulVec u (c, t)

theorem ctrlX_mulVec_zero (u : Fin 2 × Fin d → ℂ) (t : Fin d) :
    (ctrlX d *ᵥ u) (0, t) = u (1, t) := by
  rw [ctrlX_mulVec', sub_zero]

theorem ctrlX_mulVec_one (u : Fin 2 × Fin d → ℂ) (t : Fin d) :
    (ctrlX d *ᵥ u) (1, t) = u (0, t) := by
  rw [ctrlX_mulVec', sub_self]

theorem vsq_ctrlX (u : Fin 2 × Fin d → ℂ) : vsq (ctrlX d *ᵥ u) = vsq u := by
  simp only [vsq, Fintype.sum_prod_type, Fin.sum_univ_two, ctrlX_mulVec_zero, ctrlX_mulVec_one]
  ring

theorem tgt0_mulVec_lvl0 (hd : 2 ≤ d) (u : Fin 2 × Fin d → ℂ) (c : Fin 2) :
    (tgt0 d *ᵥ u) (c, lvl hd 0) = u (c, lvl hd 0) := by
  rw [tgt0_mulVec]
  exact if_pos (show ((lvl hd 0 : Fin d) : ℕ) = 0 from rfl)

theorem tgt0_mulVec_ne (u : Fin 2 × Fin d → ℂ) (c : Fin 2) (t : Fin d) (ht : (t : ℕ) ≠ 0) :
    (tgt0 d *ᵥ u) (c, t) = 0 := by
  rw [tgt0_mulVec]
  exact if_neg ht

theorem shift10_mulVec_lvl0 (hd : 2 ≤ d) (u : Fin 2 × Fin d → ℂ) (c : Fin 2) :
    (shift10 d *ᵥ u) (c, lvl hd 0) = u (c, lvl hd 1) := by
  rw [shift10_mulVec hd]
  exact if_pos (show ((lvl hd 0 : Fin d) : ℕ) = 0 from rfl)

theorem shift10_mulVec_ne (hd : 2 ≤ d) (u : Fin 2 × Fin d → ℂ) (c : Fin 2) (t : Fin d)
    (ht : (t : ℕ) ≠ 0) : (shift10 d *ᵥ u) (c, t) = 0 := by
  rw [shift10_mulVec hd]
  exact if_neg ht

theorem one_sub_tgt0_apply (u : Fin 2 × Fin d → ℂ) (x : Fin 2 × Fin d) :
    ((1 - tgt0 d) *ᵥ u) x = if (x.2 : ℕ) = 0 then 0 else u x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, tgt0_mulVec]
  split_ifs <;> ring

theorem vsq_one_sub_tgt0_le (u : Fin 2 × Fin d → ℂ) : vsq ((1 - tgt0 d) *ᵥ u) ≤ vsq u := by
  unfold vsq
  refine Finset.sum_le_sum fun x _ => ?_
  rw [one_sub_tgt0_apply]
  split_ifs
  · rw [norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  · exact le_rfl

/-- The circuit side of the leakage test. -/
theorem leak_form (u : Fin 2 × Fin d → ℂ) :
    star u ⬝ᵥ ((1 - tgt0 d) *ᵥ u) = ((vsq ((1 - tgt0 d) *ᵥ u) : ℝ) : ℂ) := by
  rw [← star_dot_self]
  unfold dotProduct
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Pi.star_apply, one_sub_tgt0_apply]
  split_ifs <;> simp

/-- A vector supported on target `|0⟩` has `vsq` equal to the sum over the control. -/
theorem vsq_supp0 (hd : 2 ≤ d) (f : Fin 2 × Fin d → ℂ)
    (hf : ∀ (c : Fin 2) (t : Fin d), (t : ℕ) ≠ 0 → f (c, t) = 0) :
    vsq f = ∑ c : Fin 2, ‖f (c, lvl hd 0)‖ ^ 2 := by
  rw [vsq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (lvl hd 0)]
  · intro t _ ht
    rw [hf c t (fun h => ht ((val_eq_zero_iff hd t).mp h))]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The swap test -/

/-- Rows `f_c = (|(1-c,0),0⟩ - |(c,1),1⟩)/√2` (in `((control, target), reference)` order). -/
def swapRow (hd : 2 ≤ d) (c : Fin 2) : (Fin 2 × Fin d) × Fin 2 → ℂ :=
  twoPt (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) 1 ((1 - c, lvl hd 0), 0) ((c, lvl hd 1), 1)

theorem swap_orth (hd : 2 ≤ d) : Matrix.of (swapRow hd) * (Matrix.of (swapRow hd))ᴴ = 1 := by
  refine rows_orth (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) 1
    (fun c : Fin 2 => ((1 - c, lvl hd 0), (0 : Fin 2)))
    (fun c : Fin 2 => ((c, lvl hd 1), (1 : Fin 2))) ?_ ?_ ?_ swap_hn
  · intro c c' h
    simpa using h
  · intro c c' h
    simpa using h
  · intro c c' h
    simp [lvl_inj hd] at h

theorem swap_circ (hd : 2 ≤ d) (u0 u1 : Fin 2 × Fin d → ℂ) :
    vsq (Matrix.of (swapRow hd) *ᵥ join u0 u1) =
      1 / 2 * vsq (ctrlX d *ᵥ (tgt0 d *ᵥ u0) - shift10 d *ᵥ u1) := by
  rw [vsq_supp0 hd]
  · rw [vsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rows_mulVec, swapRow, twoPt_dot, join_zero, join_one, one_mul, Pi.sub_apply,
      ctrlX_mulVec', tgt0_mulVec_lvl0 hd, shift10_mulVec_lvl0 hd, norm_mul, mul_pow,
      qt_norm_c0_sq]
  · intro c t ht
    rw [Pi.sub_apply, ctrlX_mulVec', tgt0_mulVec_ne _ _ _ ht, shift10_mulVec_ne hd _ _ _ ht,
      sub_zero]

theorem swap_pair (hd : 2 ≤ d) (i j : Fin 2) : ∀ c : Fin 2,
    pairVec (Kb d j *ᵥ (Kb d i *ᵥ eb hd 0)) (Kb d i *ᵥ (Kb d j *ᵥ eb hd 0)) (1 - c, lvl hd 0) =
      pairVec (Kb d j *ᵥ (Kb d i *ᵥ eb hd 1)) (Kb d i *ᵥ (Kb d j *ᵥ eb hd 1)) (c, lvl hd 1) := by
  rw [Fin.forall_fin_two]
  constructor
  · rw [sub_zero, pairVec_one, pairVec_zero, swapK hd i j]
  · rw [sub_self, pairVec_zero, pairVec_one, swapK hd j i]

theorem swap_switch (hd : 2 ≤ d) (i j : Fin 2) :
    Matrix.of (swapRow hd) *ᵥ
      join (ICO.EmbeddedSwitch.switchKraus (Kb d i) (Kb d j) *ᵥ eb hd 0)
        (ICO.EmbeddedSwitch.switchKraus (Kb d i) (Kb d j) *ᵥ eb hd 1) = 0 := by
  funext c
  rw [rows_mulVec, swapRow, twoPt_dot, join_zero, join_one, switchKraus_mulVec,
    switchKraus_mulVec, swap_pair hd i j c, one_mul, sub_self, mul_zero, Pi.zero_apply]

/-! ### The tilt test -/

/-- Rows `n⁻¹ (|(c,0),1⟩ - z |(c,1),1⟩)` with `n = √(1+|z|²)`. -/
def tiltRow (hd : 2 ≤ d) (z : ℂ) (c : Fin 2) : (Fin 2 × Fin d) × Fin 2 → ℂ :=
  twoPt (((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) z ((c, lvl hd 0), 1) ((c, lvl hd 1), 1)

theorem tilt_orth (hd : 2 ≤ d) (z : ℂ) :
    Matrix.of (tiltRow hd z) * (Matrix.of (tiltRow hd z))ᴴ = 1 := by
  refine rows_orth (((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) z
    (fun c : Fin 2 => ((c, lvl hd 0), (1 : Fin 2)))
    (fun c : Fin 2 => ((c, lvl hd 1), (1 : Fin 2))) ?_ ?_ ?_ (tilt_hn z)
  · intro c c' h
    simpa using h
  · intro c c' h
    simpa using h
  · intro c c' h
    simp [lvl_inj hd] at h

theorem tilt_circ (hd : 2 ≤ d) (z : ℂ) (u0 u1 : Fin 2 × Fin d → ℂ) :
    vsq (Matrix.of (tiltRow hd z) *ᵥ join u0 u1) =
      (1 + ‖z‖ ^ 2)⁻¹ * vsq (tgt0 d *ᵥ u1 - z • (shift10 d *ᵥ u1)) := by
  rw [vsq_supp0 hd]
  · rw [vsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rows_mulVec, tiltRow, twoPt_dot, join_one, join_one, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, tgt0_mulVec_lvl0 hd, shift10_mulVec_lvl0 hd, norm_mul, mul_pow,
      norm_tiltc_sq]
  · intro c t ht
    rw [Pi.sub_apply, Pi.smul_apply, tgt0_mulVec_ne _ _ _ ht, shift10_mulVec_ne hd _ _ _ ht,
      smul_zero, sub_zero]

theorem tilt_pair (hd : 2 ≤ d) (z : ℂ) (i j c : Fin 2) :
    pairVec (tiltKraus d z j *ᵥ (tiltKraus d z i *ᵥ eb hd 1))
        (tiltKraus d z i *ᵥ (tiltKraus d z j *ᵥ eb hd 1)) (c, lvl hd 0) =
      z * pairVec (tiltKraus d z j *ᵥ (tiltKraus d z i *ᵥ eb hd 1))
        (tiltKraus d z i *ᵥ (tiltKraus d z j *ᵥ eb hd 1)) (c, lvl hd 1) := by
  rw [pairVec_apply, pairVec_apply]
  by_cases hc : c = 0
  · rw [if_pos hc, if_pos hc, tiltK hd z j i]
    ring
  · rw [if_neg hc, if_neg hc, tiltK hd z i j]
    ring

theorem tilt_switch (hd : 2 ≤ d) (z : ℂ) (i j : Fin 2) :
    Matrix.of (tiltRow hd z) *ᵥ
      join (ICO.EmbeddedSwitch.switchKraus (tiltKraus d z i) (tiltKraus d z j) *ᵥ eb hd 0)
        (ICO.EmbeddedSwitch.switchKraus (tiltKraus d z i) (tiltKraus d z j) *ᵥ eb hd 1) = 0 := by
  funext c
  rw [rows_mulVec, tiltRow, twoPt_dot, join_one, join_one, switchKraus_mulVec,
    tilt_pair hd z i j c, sub_self, mul_zero, Pi.zero_apply]

/-! ### The leakage and coherence tests -/

theorem leak_switch (hd : 2 ≤ d) (i j : Fin 2) :
    (1 - tgt0 d) *ᵥ (ICO.EmbeddedSwitch.switchKraus (Kb d i) (Kb d j) *ᵥ eb hd 0) = 0 := by
  rw [switchKraus_mulVec]
  funext x
  rw [one_sub_tgt0_apply, Pi.zero_apply]
  by_cases h : (x.2 : ℕ) = 0
  · rw [if_pos h]
  · rw [if_neg h]
    obtain ⟨c, t⟩ := x
    rw [pairVec_apply, leakK hd j i t h, leakK hd i j t h]
    simp

theorem coh_pair (A B : Fin d → ℂ) :
    star (pairVec A B) ⬝ᵥ (ctrlX d *ᵥ pairVec A B) =
      (1 / 2 : ℂ) * (star A ⬝ᵥ B + star B ⬝ᵥ A) := by
  have hc : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [qt_star_ofReal, qt_c0_sq]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    ctrlX_mulVec_zero, ctrlX_mulVec_one, pairVec_zero, pairVec_one, star_mul', mul_add,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    linear_combination (star (A t) * B t) * hc
  · refine Finset.sum_congr rfl fun t _ => ?_
    linear_combination (star (B t) * A t) * hc

theorem coh_switch (hd : 2 ≤ d) (z : ℂ) :
    ∑ ij : Fin 2 × Fin 2,
        star (ICO.EmbeddedSwitch.switchKraus (ovKraus d z ij.1) (ovKraus d z ij.2) *ᵥ eb hd 0) ⬝ᵥ
          (ctrlX d *ᵥ (ICO.EmbeddedSwitch.switchKraus (ovKraus d z ij.1) (ovKraus d z ij.2) *ᵥ
            eb hd 0)) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have he : star (eb hd 0) ⬝ᵥ eb hd 0 = 1 := by
    rw [star_dot_self, vsq_eb, Complex.ofReal_one]
  simp only [switchKraus_mulVec, coh_pair, Fintype.sum_prod_type, Fin.sum_univ_two,
    ov0_e0 hd, ov1_e0 hd, ov0_e1 hd, ov1_e1 hd, Matrix.mulVec_zero, star_zero, zero_dotProduct,
    dotProduct_zero, star_smul, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, mul_one,
    add_zero, mul_zero]
  linear_combination qt_star_mul_self z

/-! ### From `simErr_test` to a test on the two reference slices -/

theorem test_core (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1)
    (E : CMatrix ((Fin 2 × Fin d) × Fin 2)) (hE : Eᴴ * E ≤ 1)
    (F : (Fin 2 × Fin d → ℂ) → (Fin 2 × Fin d → ℂ) → ℂ)
    (hF : ∀ u0 u1, star (join u0 u1) ⬝ᵥ (E *ᵥ join u0 u1) = F u0 u1) :
    ‖(∑ π, F (tree.pv (liftK M K) (eb hd 0) π) (tree.pv (liftK M K) (eb hd 1) π)) -
        ∑ ij : Fin 2 × Fin 2, F (ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2) *ᵥ eb hd 0)
          (ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2) *ᵥ eb hd 1)‖ ≤
      4 * simErr hd tree K hK := by
  have key := simErr_test hd tree K hK E hE
  have h1 : ∀ π, star (bellVec hd (tree.pathOp (liftK M K)) π) ⬝ᵥ
      (E *ᵥ bellVec hd (tree.pathOp (liftK M K)) π) =
      F (tree.pv (liftK M K) (eb hd 0) π) (tree.pv (liftK M K) (eb hd 1) π) := by
    intro π
    rw [bellVec_eq_join]
    exact hF _ _
  have h2 : ∀ ij : Fin 2 × Fin 2, star (bellVec hd (fun ij : Fin 2 × Fin 2 =>
      ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2)) ij) ⬝ᵥ
      (E *ᵥ bellVec hd (fun ij : Fin 2 × Fin 2 =>
        ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2)) ij) =
      F (ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2) *ᵥ eb hd 0)
        (ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2) *ᵥ eb hd 1) := by
    intro ij
    rw [bellVec_eq_join]
    exact hF _ _
  simp only [h1, h2] at key
  exact key

end QCTestsAux

/-- "`‖b‖ ≤ √(2ε)`": the leakage of `v₀` out of target `|0⟩`.
(Suggested test in `simErr_test`: `E` diagonal, the indicator of reference `0` and target `≠ 0`;
the switch side vanishes since `switchKraus (K i) (K j) |0⟩` has target `|0⟩`.) -/
theorem test_leak (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : simErr hd tree (Kb d) (Kb_complete hd) ≤ ε) :
    psq (fib (1 - tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0))) ≤ 4 * ε := by
  have h := QCTestsAux.test_core hd tree (Kb d) (Kb_complete hd)
    (QCTestsAux.sliceOp (1 - tgt0 d))
    (QCTestsAux.sliceOp_contr _ QCTestsAux.vsq_one_sub_tgt0_le)
    (fun u0 _ => star u0 ⬝ᵥ ((1 - tgt0 d) *ᵥ u0)) (fun u0 u1 => QCTestsAux.sliceOp_form _ u0 u1)
  simp only [QCTestsAux.leak_switch hd, dotProduct_zero, Finset.sum_const_zero, sub_zero,
    QCTestsAux.leak_form] at h
  have h' := QCTestsAux.real_of_norm_sum h (fun π => vsq_nonneg _)
  have hp : (∑ π, vsq ((1 - tgt0 d) *ᵥ tree.pv (liftK M (Kb d)) (eb hd 0) π)) =
      psq (fib (1 - tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0))) := rfl
  rw [hp] at h'
  linarith

/-- "`‖c - X_C a‖ ≤ 2√ε`", with `a = tgt0 v₀` and `c` the target-`|1⟩` part of `v₁` moved to
target `|0⟩`.  (Suggested test: the projector `E = ∑_c |f_c⟩⟨f_c|`,
`f_c = (|(c,0),0⟩ - |(1-c,1),1⟩)/√2` in `((control, target), reference)` order; its switch value is
`0` and its circuit value is `½ ∑_π ∑_c |v₀(c,0) - v₁(1-c,1)|²`.) -/
theorem test_swap (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : simErr hd tree (Kb d) (Kb_complete hd) ≤ ε) :
    psq (fib (ctrlX d) (fib (tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0))) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) ≤ 8 * ε := by
  have h := QCTestsAux.test_core hd tree (Kb d) (Kb_complete hd)
    ((Matrix.of (QCTestsAux.swapRow hd))ᴴ * Matrix.of (QCTestsAux.swapRow hd))
    (QCTestsAux.gram_le_one _ (QCTestsAux.swap_orth hd))
    (fun u0 u1 => ((vsq (Matrix.of (QCTestsAux.swapRow hd) *ᵥ QCTestsAux.join u0 u1) : ℝ) : ℂ))
    (fun _ _ => QCTestsAux.gram_form _ _)
  simp only [QCTestsAux.swap_switch hd, QCTestsAux.qt_vsq_zero, Complex.ofReal_zero,
    Finset.sum_const_zero, sub_zero, QCTestsAux.swap_circ hd] at h
  have h' := QCTestsAux.real_of_norm_sum h (fun π => mul_nonneg (by norm_num) (vsq_nonneg _))
  have hp : (∑ π, 1 / 2 * vsq (ctrlX d *ᵥ (tgt0 d *ᵥ tree.pv (liftK M (Kb d)) (eb hd 0) π) -
        shift10 d *ᵥ tree.pv (liftK M (Kb d)) (eb hd 1) π)) =
      1 / 2 * psq (fib (ctrlX d) (fib (tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0))) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) := by
    rw [← Finset.mul_sum]
    rfl
  rw [hp] at h'
  linarith

/-- "The overlap of the two strings gives `⟨X_C⟩ = r²`": the circuit with the overlap family
reproduces `⟨X_C⟩ = |z|²` on input `|0⟩` up to `4ε`.  (Suggested test: `E = X_C ⊗ |0⟩⟨0|_R`.) -/
theorem test_coherence (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {ε : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hε : simErr hd tree (ovKraus d z) (ovKraus_complete hd hz) ≤ ε) :
    ‖pinner (tree.pv (liftK M (ovKraus d z)) (eb hd 0))
        (fib (ctrlX d) (tree.pv (liftK M (ovKraus d z)) (eb hd 0))) - ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤
      4 * ε := by
  have h := QCTestsAux.test_core hd tree (ovKraus d z) (ovKraus_complete hd hz)
    (QCTestsAux.sliceOp (ctrlX d))
    (QCTestsAux.sliceOp_contr _ fun u => (QCTestsAux.vsq_ctrlX u).le)
    (fun u0 _ => star u0 ⬝ᵥ (ctrlX d *ᵥ u0)) (fun u0 u1 => QCTestsAux.sliceOp_form _ u0 u1)
  simp only [QCTestsAux.coh_switch hd z] at h
  exact h.trans (by linarith)

/-- "Testing against the perpendicular state": on input `|1⟩` the switch with the tilted family
returns target `∝ |1⟩ + z|0⟩`, so the circuit's component along `⟨0| - z⟨1|` is small.
(Suggested test: `E = 1_C ⊗ |p⟩⟨p| ⊗ |1⟩⟨1|_R` with `p = (|0⟩ - z̄|1⟩)/√(1+|z|²)`.) -/
theorem test_tilt (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (z : ℂ) (hε : simErr hd tree (tiltKraus d z) (tiltKraus_complete hd z) ≤ ε) :
    psq (fib (tgt0 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1))) ≤
      4 * (1 + ‖z‖ ^ 2) * ε := by
  have h := QCTestsAux.test_core hd tree (tiltKraus d z) (tiltKraus_complete hd z)
    ((Matrix.of (QCTestsAux.tiltRow hd z))ᴴ * Matrix.of (QCTestsAux.tiltRow hd z))
    (QCTestsAux.gram_le_one _ (QCTestsAux.tilt_orth hd z))
    (fun u0 u1 => ((vsq (Matrix.of (QCTestsAux.tiltRow hd z) *ᵥ QCTestsAux.join u0 u1) : ℝ) : ℂ))
    (fun _ _ => QCTestsAux.gram_form _ _)
  simp only [QCTestsAux.tilt_switch hd z, QCTestsAux.qt_vsq_zero, Complex.ofReal_zero,
    Finset.sum_const_zero, sub_zero, QCTestsAux.tilt_circ hd z] at h
  have h' := QCTestsAux.real_of_norm_sum h
    (fun π => mul_nonneg (by positivity) (vsq_nonneg _))
  have hp : (∑ π, (1 + ‖z‖ ^ 2)⁻¹ * vsq (tgt0 d *ᵥ tree.pv (liftK M (tiltKraus d z)) (eb hd 1) π -
        z • (shift10 d *ᵥ tree.pv (liftK M (tiltKraus d z)) (eb hd 1) π))) =
      (1 + ‖z‖ ^ 2)⁻¹ * psq (fib (tgt0 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1))) := by
    rw [← Finset.mul_sum]
    rfl
  rw [hp] at h'
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hpos] at h'
  calc psq _ ≤ (1 + ‖z‖ ^ 2) * (4 * simErr hd tree (tiltKraus d z) (tiltKraus_complete hd z)) :=
        h'
    _ ≤ (1 + ‖z‖ ^ 2) * (4 * ε) := mul_le_mul_of_nonneg_left (by linarith) hpos.le
    _ = 4 * (1 + ‖z‖ ^ 2) * ε := by ring

end
end Indefinite
