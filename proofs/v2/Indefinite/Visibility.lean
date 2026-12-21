import ICO.SwitchExperiment
import ICO.LudersPromise

/-!
# The switch, its visibility and the mutual eigenspace disturbance (Section 5.1)

The switch of two channels with Kraus operators `A i`, `B j` has the Kraus operators
`S_ij = |0⟩⟨0| ⊗ B_j A_i + |1⟩⟨1| ⊗ A_i B_j` (eq. (switch)); here the control is the summand of
`n ⊕ n` (`inl` is `|0⟩`), as in the October module `ICO.SwitchObservable`
(`switchKraus A B = fromBlocks (B * A) 0 0 (A * B)`).

* `fullSwitch A B X` : the switch applied to a control–target operator `X`;
  `fullSwitchOf Φ Ψ X` : the same written through the two channels (`fullSwitch_eq_fullSwitchOf`),
  so `fullSwitch_congr` : it depends only on the two channels, not on the Kraus operators
  (the remark after eq. (switch)).
* `minusProbability A B` : `Pr[X_C = -1]` for control `|+⟩`, target `I/d` and an `X` measurement of
  the control (the October `controlMeasurement`, outcome `false`).
* `visibility Φ Ψ` : the paper's `S(A,B) = 2 Pr[X_C = -1]` written as a function of the two
  channels; `two_minusProbability_eq_visibility`.
* `visibility_eq_commutator` : eq. (visibility), `S(A,B) = (1/2d) Σ_ij ‖[K_i, L_j]‖²_HS`.
* `hsNormSq_commutator_projections` : `‖[P,Q]‖²_HS = 2 Tr(PQ) - 2 Tr(PQPQ)` for projections.
* `med2` : eq. (med); `med2_eq_change_probability` (the measurement experiment of Gao et al.) and
  `visibility_dephasing` : `S(Δ_U, Δ_V) = MED²(U,V)`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable ICO.SwitchExperiment

namespace Indefinite
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared Hilbert–Schmidt norm `‖M‖²_HS = Σ_ab |M_ab|²`. -/
def hsNormSq (M : Matrix n n ℂ) : ℝ := ∑ a, ∑ b, Complex.normSq (M a b)

/-- The switch (eq. (switch)) of the Kraus families `A`, `B`, applied to an operator `X` on
control ⊗ target. -/
def fullSwitch {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  ∑ i, ∑ j, switchKraus (A i) (B j) * X * (switchKraus (A i) (B j))ᴴ

/-- With control `|+⟩` the switch output of the October module is `fullSwitch` on `|+⟩⟨+| ⊗ ρ`. -/
theorem switchOutput_eq_fullSwitch {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    switchOutput A B ρ = fullSwitch A B (plusTarget ρ) := by
  rfl

/-- The off-diagonal block `Σ_ij B_j A_i X B_j† A_i† ` of the switch written through the two channels
`Φ = A`, `Ψ = B`: `crossBlock Φ Ψ X = Σ_i Ψ(A_i X) A_i†` (entrywise formula, bilinear in `Φ, Ψ`). -/
def crossBlock (Φ Ψ : MatrixMap n n) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun a b => ∑ c, ∑ e, ∑ f, ∑ g,
    X e f * Ψ (Matrix.single c f 1) a g * Φ (Matrix.single e g 1) c b

/-- The switch as a function of the two channels (linear maps) `Φ = A` and `Ψ = B`: the diagonal
blocks are `Ψ ∘ Φ` (`A` first) and `Φ ∘ Ψ` (`B` first), the off-diagonal blocks are `crossBlock`. -/
def fullSwitchOf (Φ Ψ : MatrixMap n n) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (Ψ (Φ X.toBlocks₁₁)) (crossBlock Φ Ψ X.toBlocks₁₂)
    (crossBlock Ψ Φ X.toBlocks₂₁) (Φ (Ψ X.toBlocks₂₂))

/-- Kraus maps applied to a matrix (definitional unfolding). -/
private lemma ofKraus_apply' {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    MatrixMap.ofKraus K X = ∑ k, K k * X * (K k)ᴴ := rfl

/-- Entries of a Kraus map applied to a matrix unit. -/
private lemma ofKraus_single_apply {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ)
    (c e a b : n) :
    MatrixMap.ofKraus K (Matrix.single c e 1) a b = ∑ k, K k a c * star (K k b e) := by
  rw [ofKraus_apply', Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and]

omit [DecidableEq n] in
/-- Moving a sum out of four nested sums. -/
private lemma sum4_comm {α M : Type*} [Fintype α] [AddCommMonoid M]
    (F : n → n → n → n → α → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, F a b c e k = ∑ k, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e k := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, F a b c e k
      = ∑ a, ∑ b, ∑ c, ∑ k, ∑ e, F a b c e k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ k, ∑ c, ∑ e, F a b c e k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ b, ∑ c, ∑ e, F a b c e k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e k := Finset.sum_comm

/-- The cross block of two Kraus maps. -/
private lemma crossBlock_ofKraus {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) (X : Matrix n n ℂ) :
    crossBlock (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) X =
      ∑ i, ∑ j, B j * A i * X * (B j)ᴴ * (A i)ᴴ := by
  rw [show (∑ i, ∑ j, B j * A i * X * (B j)ᴴ * (A i)ᴴ) =
      ∑ j, ∑ i, B j * (A i * (X * ((B j)ᴴ * (A i)ᴴ))) by
    rw [Finset.sum_comm]; simp only [Matrix.mul_assoc]]
  ext a b
  simp only [crossBlock, Matrix.of_apply, ofKraus_single_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [mul_assoc, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  conv_lhs => rw [sum4_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  ring

/-- The Kraus-operator switch is `fullSwitchOf` of the two channels. -/
theorem fullSwitch_eq_fullSwitchOf {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    fullSwitch A B X = fullSwitchOf (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) X := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  simp only [fullSwitch, fullSwitchOf, switchKraus, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, fromBlocks_sum]
  rw [crossBlock_ofKraus, crossBlock_ofKraus, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ofKraus_apply', Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp only [ofKraus_apply', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The switch depends only on the two channels: Kraus families with the same channels give the
same switch (on every input, for any control state). -/
theorem fullSwitch_congr {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (A : ι → Matrix n n ℂ) (A' : ι' → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (B' : κ' → Matrix n n ℂ) (hA : MatrixMap.ofKraus A = MatrixMap.ofKraus A')
    (hB : MatrixMap.ofKraus B = MatrixMap.ofKraus B') (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    fullSwitch A B X = fullSwitch A' B' X := by
  rw [fullSwitch_eq_fullSwitchOf, fullSwitch_eq_fullSwitchOf, hA, hB]

/-- `Pr[X_C = -1]` when the channels with Kraus families `A`, `B` are switched with control `|+⟩`
and target `I/d`, and the control is measured in the `X` basis. -/
def minusProbability [Nonempty n] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) : ℝ :=
  ((controlMeasurement (n := n)).prob (switchedState A B hA hB mixedState) false : ℝ)

/-- The paper's `S(A,B)` as a function of the two channels `Φ = A`, `Ψ = B` (as linear maps):
`S = 1 - (1/d) Re Σ_ij Tr(B_j A_i B_j† A_i†)`, with the sum written through the channels. -/
def visibility (Φ Ψ : MatrixMap n n) : ℝ :=
  1 - (∑ a, ∑ b, ∑ c, ∑ e,
      Φ (Matrix.single c e 1) b a * Ψ (Matrix.single b c 1) a e).re / (Fintype.card n : ℝ)

/-- The complex sum inside `visibility`. -/
private def visSum (Φ Ψ : MatrixMap n n) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ e, Φ (Matrix.single c e 1) b a * Ψ (Matrix.single b c 1) a e

private lemma visibility_eq_visSum (Φ Ψ : MatrixMap n n) :
    visibility Φ Ψ = 1 - (visSum Φ Ψ).re / (Fintype.card n : ℝ) := rfl

/-- For Kraus maps the sum inside `visibility` is the October raw interference. -/
private lemma visSum_ofKraus {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) :
    visSum (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) = rawInterference A B := by
  unfold visSum
  simp only [ofKraus_single_apply, Finset.sum_mul_sum]
  rw [sum4_comm]
  unfold rawInterference
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show B j * A i * (B j)ᴴ * (A i)ᴴ = B j * (A i * ((B j)ᴴ * (A i)ᴴ)) by
    simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

private lemma visibility_ofKraus_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) :
    visibility (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) = 1 - interference A B := by
  rw [visibility_eq_visSum, visSum_ofKraus]
  rfl

/-- `2 Pr[X_C = -1] = 1 - interference`. -/
private lemma two_minusProbability [Nonempty n] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    2 * minusProbability A B hA hB = 1 - interference A B := by
  have hsum := QIT.POVM.sum_prob (controlMeasurement (n := n))
    (switchedState A B hA hB mixedState)
  rw [Fintype.sum_bool] at hsum
  have hsum' := congrArg (fun x : NNReal => (x : ℝ)) hsum
  simp only [NNReal.coe_add, NNReal.coe_one] at hsum'
  have hplus := switch_plus_probability A B hA hB
  unfold minusProbability
  linarith

/-- `S(A,B) = 2 Pr[X_C = -1]` depends only on the two channels. -/
theorem two_minusProbability_eq_visibility [Nonempty n] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    2 * minusProbability A B hA hB = visibility (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) := by
  rw [two_minusProbability, visibility_ofKraus_aux]

omit [DecidableEq n] in
/-- `‖M‖²_HS = Tr(M M†)`. -/
private lemma hsNormSq_eq_trace (M : Matrix n n ℂ) :
    ((hsNormSq M : ℝ) : ℂ) = (M * Mᴴ).trace := by
  unfold hsNormSq
  push_cast
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

omit [DecidableEq n] in
/-- `‖M‖²_HS = Tr(M† M)`. -/
private lemma hsNormSq_eq_trace' (M : Matrix n n ℂ) :
    ((hsNormSq M : ℝ) : ℂ) = (Mᴴ * M).trace := by
  rw [hsNormSq_eq_trace, Matrix.trace_mul_comm]

omit [DecidableEq n] in
/-- Expansion of `Tr([K,L]† [K,L])`. -/
private lemma trace_commutator_sq (K L : Matrix n n ℂ) :
    ((K * L - L * K)ᴴ * (K * L - L * K)).trace =
      (Lᴴ * (Kᴴ * K) * L).trace + (Kᴴ * (Lᴴ * L) * K).trace
        - (L * K * Lᴴ * Kᴴ).trace - (K * L * Kᴴ * Lᴴ).trace := by
  have u1 : (Lᴴ * Kᴴ * (K * L)).trace = (Lᴴ * (Kᴴ * K) * L).trace := by
    simp only [Matrix.mul_assoc]
  have u2 : (Kᴴ * Lᴴ * (L * K)).trace = (Kᴴ * (Lᴴ * L) * K).trace := by
    simp only [Matrix.mul_assoc]
  have u3 : (Lᴴ * Kᴴ * (L * K)).trace = (L * K * Lᴴ * Kᴴ).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have u4 : (Kᴴ * Lᴴ * (K * L)).trace = (K * L * Kᴴ * Lᴴ).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, u1, u2, u3, u4]
  ring

/-- `Σ_ij ‖[A_i, B_j]‖²_HS = 2d - 2 Re rawInterference`. -/
private lemma sum_hsNormSq_commutator {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ i, ∑ j, hsNormSq (A i * B j - B j * A i) =
      2 * (Fintype.card n : ℝ) - 2 * (rawInterference A B).re := by
  have s1 : ∑ i, ∑ j, ((B j)ᴴ * ((A i)ᴴ * A i) * B j).trace = (Fintype.card n : ℂ) := by
    rw [Finset.sum_comm]
    have h : ∀ j, ∑ i, ((B j)ᴴ * ((A i)ᴴ * A i) * B j).trace = ((B j)ᴴ * B j).trace := by
      intro j
      rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hA, Matrix.mul_one]
    simp only [h]
    rw [← Matrix.trace_sum, hB, Matrix.trace_one]
  have s2 : ∑ i, ∑ j, ((A i)ᴴ * ((B j)ᴴ * B j) * A i).trace = (Fintype.card n : ℂ) := by
    have h : ∀ i, ∑ j, ((A i)ᴴ * ((B j)ᴴ * B j) * A i).trace = ((A i)ᴴ * A i).trace := by
      intro i
      rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hB, Matrix.mul_one]
    simp only [h]
    rw [← Matrix.trace_sum, hA, Matrix.trace_one]
  have s3 : ∑ i, ∑ j, (B j * A i * (B j)ᴴ * (A i)ᴴ).trace = rawInterference A B := rfl
  have s4 : ∑ i, ∑ j, (A i * B j * (A i)ᴴ * (B j)ᴴ).trace = rawInterference B A := by
    unfold rawInterference
    exact Finset.sum_comm
  have hc : ((∑ i, ∑ j, hsNormSq (A i * B j - B j * A i) : ℝ) : ℂ) =
      2 * (Fintype.card n : ℂ) - rawInterference A B - star (rawInterference A B) := by
    push_cast
    simp only [hsNormSq_eq_trace', trace_commutator_sq, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, s1, s2, s3, s4]
    rw [rawInterference_swap A B]
    ring
  have hre := congrArg Complex.re hc
  rw [Complex.ofReal_re] at hre
  rw [hre]
  simp
  ring

/-- Eq. (visibility): `S(A,B) = 2 Pr[X_C = -1] = (1/2d) Σ_ij ‖[K_i, L_j]‖²_HS`. -/
theorem visibility_eq_commutator [Nonempty n] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    2 * minusProbability A B hA hB =
      (1 / (2 * (Fintype.card n : ℝ))) * ∑ i, ∑ j, hsNormSq (A i * B j - B j * A i) := by
  rw [two_minusProbability, sum_hsNormSq_commutator A B hA hB]
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold interference
  field_simp

/-- `S` is symmetric in the two channels. -/
theorem visibility_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) :
    visibility (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) =
      visibility (MatrixMap.ofKraus B) (MatrixMap.ofKraus A) := by
  rw [visibility_ofKraus_aux, visibility_ofKraus_aux]
  unfold interference
  rw [rawInterference_swap A B]
  simp

/-- `S` through the October interference: `S(A,B) = 1 - interference A B`. -/
theorem visibility_ofKraus {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) :
    visibility (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) = 1 - interference A B :=
  visibility_ofKraus_aux A B

/-- The sum inside `visibility` is affine in the first channel. -/
private lemma visSum_affine_left (Φ₁ Φ₂ Ψ : MatrixMap n n) (s t : ℝ) :
    visSum (s • Φ₁ + t • Φ₂) Ψ = (s : ℂ) * visSum Φ₁ Ψ + (t : ℂ) * visSum Φ₂ Ψ := by
  unfold visSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]
  ring

/-- The sum inside `visibility` is affine in the second channel. -/
private lemma visSum_affine_right (Φ Ψ₁ Ψ₂ : MatrixMap n n) (s t : ℝ) :
    visSum Φ (s • Ψ₁ + t • Ψ₂) = (s : ℂ) * visSum Φ Ψ₁ + (t : ℂ) * visSum Φ Ψ₂ := by
  unfold visSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]
  ring

/-- `S` is affine in the first channel. -/
theorem visibility_convex_left (Φ₁ Φ₂ Ψ : MatrixMap n n) (t : ℝ) :
    visibility ((1 - t) • Φ₁ + t • Φ₂) Ψ = (1 - t) * visibility Φ₁ Ψ + t * visibility Φ₂ Ψ := by
  simp only [visibility_eq_visSum, visSum_affine_left, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- `S` is affine in the second channel. -/
theorem visibility_convex_right (Φ Ψ₁ Ψ₂ : MatrixMap n n) (t : ℝ) :
    visibility Φ ((1 - t) • Ψ₁ + t • Ψ₂) = (1 - t) * visibility Φ Ψ₁ + t * visibility Φ Ψ₂ := by
  simp only [visibility_eq_visSum, visSum_affine_right, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- The sum inside `visibility` for `Φ = id`. -/
private lemma visSum_id_left (Ψ : MatrixMap n n) (hΨ : MatrixMap.IsTracePreserving Ψ) :
    visSum LinearMap.id Ψ = (Fintype.card n : ℂ) := by
  unfold visSum
  simp only [LinearMap.id_apply]
  have key : ∀ a b, ∑ c, ∑ e, (Matrix.single c e (1 : ℂ) : Matrix n n ℂ) b a *
      Ψ (Matrix.single b c 1) a e = Ψ (Matrix.single b b 1) a a := by
    intro a b
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro e _ he
        simp [he]
      · simp
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro e _
      simp [hc]
    · simp
  simp only [key]
  rw [Finset.sum_comm]
  have htr : ∀ b, ∑ a, Ψ (Matrix.single b b 1) a a = 1 := by
    intro b
    have h := hΨ (Matrix.single b b 1)
    rw [Matrix.trace_single_eq_same] at h
    exact h
  simp only [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The sum inside `visibility` for `Ψ = id`. -/
private lemma visSum_id_right (Φ : MatrixMap n n) (hΦ : MatrixMap.IsTracePreserving Φ) :
    visSum Φ LinearMap.id = (Fintype.card n : ℂ) := by
  unfold visSum
  simp only [LinearMap.id_apply]
  have key : ∀ a, ∑ b, ∑ c, ∑ e, Φ (Matrix.single c e 1) b a *
      (Matrix.single b c (1 : ℂ) : Matrix n n ℂ) a e = ∑ c, Φ (Matrix.single c c 1) a a := by
    intro a
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro e _ he
        simp [Ne.symm he]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      apply Finset.sum_eq_zero
      intro e _
      simp [hb]
    · simp
  simp only [key]
  rw [Finset.sum_comm]
  have htr : ∀ c, ∑ a, Φ (Matrix.single c c 1) a a = 1 := by
    intro c
    have h := hΦ (Matrix.single c c 1)
    rw [Matrix.trace_single_eq_same] at h
    exact h
  simp only [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The identity commutes with everything: `S(id, Ψ) = 0` for trace-preserving `Ψ`. -/
theorem visibility_id_left [Nonempty n] (Ψ : MatrixMap n n)
    (hΨ : MatrixMap.IsTracePreserving Ψ) : visibility LinearMap.id Ψ = 0 := by
  rw [visibility_eq_visSum, visSum_id_left Ψ hΨ, Complex.natCast_re]
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_self hd, sub_self]

/-- `S(Φ, id) = 0` for trace-preserving `Φ`. -/
theorem visibility_id_right [Nonempty n] (Φ : MatrixMap n n)
    (hΦ : MatrixMap.IsTracePreserving Φ) : visibility Φ LinearMap.id = 0 := by
  rw [visibility_eq_visSum, visSum_id_right Φ hΦ, Complex.natCast_re]
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_self hd, sub_self]

/-- `‖[P,Q]‖²_HS = 2 Tr(PQ) - 2 Tr(PQPQ)` for orthogonal projections `P`, `Q`. -/
theorem hsNormSq_commutator_projections (P Q : Matrix n n ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    ((hsNormSq (P * Q - Q * P) : ℝ) : ℂ) = 2 * (P * Q).trace - 2 * (P * Q * P * Q).trace := by
  rw [hsNormSq_eq_trace]
  have hPQ : (P * Q - Q * P)ᴴ = Q * P - P * Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, hQ]
  rw [hPQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub]
  have t1 : (P * Q * (Q * P)).trace = (P * Q).trace := by
    calc (P * Q * (Q * P)).trace = (P * (Q * Q) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * Q * P).trace := by rw [hQQ]
      _ = (P * P * Q).trace := by rw [Matrix.trace_mul_cycle]
      _ = (P * Q).trace := by rw [hPP]
  have t2 : (Q * P * (P * Q)).trace = (P * Q).trace := by
    calc (Q * P * (P * Q)).trace = (Q * (P * P) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * P * Q).trace := by rw [hPP]
      _ = (Q * Q * P).trace := by rw [Matrix.trace_mul_cycle]
      _ = (Q * P).trace := by rw [hQQ]
      _ = (P * Q).trace := Matrix.trace_mul_comm Q P
  have t3 : (Q * P * (Q * P)).trace = (P * Q * P * Q).trace := by
    calc (Q * P * (Q * P)).trace = (Q * (P * Q * P)).trace := by simp only [Matrix.mul_assoc]
      _ = (P * Q * P * Q).trace := Matrix.trace_mul_comm _ _
  have t4 : (P * Q * (P * Q)).trace = (P * Q * P * Q).trace := by
    simp only [Matrix.mul_assoc]
  rw [t1, t2, t3, t4]
  ring

/-- Eq. (med): the squared mutual eigenspace disturbance of the bases formed by the columns of
`U` and `V`, `MED²(U,V) = 1 - (1/d) Σ_ij |⟨u_i|v_j⟩|⁴`. -/
def med2 (U V : Matrix n n ℂ) : ℝ :=
  1 - (∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) ^ 2) / (Fintype.card n : ℝ)

/-- The experiment behind eq. (med): measure `I/d` in the basis `U`, then `V`, then `U` again.
The probability that the last outcome differs from the first is `MED²(U,V)`. -/
theorem med2_eq_change_probability [Nonempty n] (U V : Matrix.unitaryGroup n ℂ) :
    med2 (U : Matrix n n ℂ) V =
      ∑ i, ∑ j, ∑ k, if k = i then 0 else
        (Fintype.card n : ℝ)⁻¹ * Complex.normSq (((U : Matrix n n ℂ)ᴴ * V) i j) *
          Complex.normSq (((V : Matrix n n ℂ)ᴴ * U) j k) := by
  have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := U.2.2
  have hVV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := V.2.1
  unfold med2
  have hVU : (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) =
      ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hVU]
  set W : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) with hW
  have hWW : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))
        = (V : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) *
            (V : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hVV]
  have hcol : ∀ j, ∑ k, Complex.normSq (W k j) = 1 := by
    intro j
    have h1 := congrFun (congrFun hWW j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ((∑ k, Complex.normSq (W k j) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    exact_mod_cast h2
  have hall : ∑ i, ∑ j, Complex.normSq (W i j) = (Fintype.card n : ℝ) := by
    rw [Finset.sum_comm]
    simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hstar : ∀ j k, Complex.normSq (Wᴴ j k) = Complex.normSq (W k j) := by
    intro j k
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  have hinner : ∀ i j, (∑ k, if k = i then (0 : ℝ) else
      (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) * Complex.normSq (Wᴴ j k)) =
      (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) -
        (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) ^ 2 := by
    intro i j
    have e : ∀ k, (if k = i then (0 : ℝ) else
        (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) * Complex.normSq (Wᴴ j k)) =
        (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) * Complex.normSq (W k j) -
          if k = i then (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) *
            Complex.normSq (W k j) else 0 := by
      intro k
      rw [hstar]
      split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.mul_sum, hcol]
    ring
  have hrhs : (∑ i, ∑ j, ∑ k, if k = i then (0 : ℝ) else
      (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) * Complex.normSq (Wᴴ j k)) =
      ∑ i, ∑ j, ((Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) -
        (Fintype.card n : ℝ)⁻¹ * Complex.normSq (W i j) ^ 2) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hinner i j
  rw [hrhs]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hall]
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- `S(Δ_U, Δ_V) = MED²(U, V)`: switching two unread measurements in the bases `U`, `V`. -/
theorem visibility_dephasing [Nonempty n] (U V : Matrix.unitaryGroup n ℂ) :
    2 * minusProbability (basisProjection (U : Matrix n n ℂ)) (basisProjection (V : Matrix n n ℂ))
        (hidden_basis_kraus_complete _ U.2.1 U.2.2) (hidden_basis_kraus_complete _ V.2.1 V.2.2) =
      med2 (U : Matrix n n ℂ) V := by
  rw [two_minusProbability, ICO.LudersPromise.basis_interference]
  rfl

end
end Indefinite
