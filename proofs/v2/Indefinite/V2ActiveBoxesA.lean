import Indefinite.LCFamily1
import Indefinite.LCFamily2
import Indefinite.TDMixedUnitary

/-!
# Active mixed-unitary boxes, part A: building blocks and exact sector laws (`V2ActiveBoxesA`)

Core mixed-unitary constructions and algebraic sector identities for v2 Lemma 15:
* Convex closure of `TD.IsMixedUnitary` (`isMixedUnitary_convex`, `isMixedUnitary_id`,
  `uniformMix`, `isMixedUnitary_uniformMix`).
* Uniform-average Gram infrastructure (`av`, `av_sandwich_eq_gram`, `mixed_of_gram`,
  `pad_moment`, `cross_rotate`, `rotate_rotate`).
* Elementary mixed-unitary operations on `S : TC.Sectors k D`:
  - three-sector dephasing `sectorDephase S`,
  - complete flag depolarization `flagPad S`,
  - data-only flag erasure `flagDataErase S`,
  - two-level diversion `tapChannel S b α hα`.
* Low-regime live unitary mixture `lowGo S L R U` and exact identification with the live and
  erased-flag action of `LC.box1 S p η 1 X Z U` (for rectangular hidden unitaries `X Z`).
* High-regime live unitary mixture `highGoA S θ`, biased mark circuit `markMap S τ hτ H Y θ`,
  exact identification with `LC.boxA2 S p τ H Y θ`, and mixed-unitary certificate
  `boxB2_isMixedUnitary` for `LC.boxB2 S θ`.

`V2ActiveBoxes` imports this file together with `V2Interface`, constructs the bundled `V2.Box`
channels (`lowActiveBox`, `highActiveBoxA`, `highBoxB`, `mixActiveBox`), and proves
`ConvexClosureTarget`, `LowActiveTarget`, and `HighActiveTarget`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT Indefinite Indefinite.LC

namespace Indefinite.V2

noncomputable section

/-! ### Section 1: Convex closure, uniform mixtures and Gram moments -/

section ConvexAndGram

variable {a ι β E : Type} [Fintype a] [DecidableEq a] [Fintype ι] [Fintype β] [Fintype E]

/-- Finite convex combinations of mixed-unitary maps are mixed-unitary. -/
theorem isMixedUnitary_convex (w : ι → ℝ) (Φ : ι → MatrixMap a a)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hΦ : ∀ i, TD.IsMixedUnitary (Φ i)) :
    TD.IsMixedUnitary (∑ i, (w i : ℂ) • Φ i) := by
  let κ : ι → Type := fun i => (hΦ i).choose
  letI : ∀ i, Fintype (κ i) := fun i => (hΦ i).choose_spec.choose
  let v : ∀ i, κ i → ℝ := fun i => (hΦ i).choose_spec.choose_spec.choose
  let U : ∀ i, κ i → Matrix.unitaryGroup a ℂ :=
    fun i => (hΦ i).choose_spec.choose_spec.choose_spec.choose
  have hm : ∀ i, TD.IsUnitaryMixture (v i) (U i) (Φ i) :=
    fun i => (hΦ i).choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨Σ i : ι, κ i, inferInstance, fun p => w p.1 * v p.1 p.2, fun p => U p.1 p.2,
    fun p => mul_nonneg (hw0 p.1) ((hm p.1).1 p.2), ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    calc ∑ i, ∑ j : κ i, w i * v i j
        = ∑ i, w i * ∑ j : κ i, v i j := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i, w i * 1 := Finset.sum_congr rfl fun i _ => by rw [(hm i).2.1]
      _ = 1 := by simp [hw1]
  · refine LinearMap.ext fun X => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hm i).2.2]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul,
      Complex.ofReal_mul]

/-- The identity map on matrices is mixed-unitary. -/
theorem isMixedUnitary_id : TD.IsMixedUnitary (LinearMap.id : MatrixMap a a) := by
  have hid : (LinearMap.id : MatrixMap a a) =
      TD.unitaryConj ((1 : Matrix.unitaryGroup a ℂ) : CMatrix a) := by
    refine LinearMap.ext fun X => ?_
    simp [TD.unitaryConj_apply]
  rw [hid]
  exact TD.isMixedUnitary_unitaryConj (1 : Matrix.unitaryGroup a ℂ)

/-- Uniform mixture of a finite family of unitaries. -/
def uniformMix (U : ι → Matrix.unitaryGroup a ℂ) : MatrixMap a a :=
  ∑ i : ι, (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • TD.unitaryConj (U i : CMatrix a)

theorem isMixedUnitary_uniformMix [Nonempty ι] (U : ι → Matrix.unitaryGroup a ℂ) :
    TD.IsMixedUnitary (uniformMix U) := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨ι, inferInstance, fun _ => (Fintype.card ι : ℝ)⁻¹, U,
    fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_, rfl⟩
  simp [hne]

theorem uniformMix_apply (U : ι → Matrix.unitaryGroup a ℂ) (X : CMatrix a) :
    uniformMix U X = (Fintype.card ι : ℂ)⁻¹ • ∑ i, (U i : CMatrix a) * X * (U i : CMatrix a)ᴴ := by
  simp only [uniformMix, LinearMap.sum_apply, LinearMap.smul_apply, TD.unitaryConj_apply,
    Complex.ofReal_inv, Complex.ofReal_natCast, Finset.smul_sum]

/-- Uniform average of a complex function over a finite index type. -/
def av (f : ι → ℂ) : ℂ := (Fintype.card ι : ℂ)⁻¹ * ∑ i, f i

theorem av_const [Nonempty ι] (c : ℂ) : av (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [av, hn]

theorem av_prod (f : ι × β → ℂ) : av f = av (fun i => av (fun j => f (i, j))) := by
  simp only [av, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, _root_.mul_inv_rev]
  ring

theorem av_smul (c : ℂ) (f : ι → ℂ) : av (fun i => c * f i) = c * av f := by
  rw [av, av, ← Finset.mul_sum]; ring

theorem av_mul (f : ι → ℂ) (c : ℂ) : av (fun i => f i * c) = av f * c := by
  rw [av, av, ← Finset.sum_mul]; ring

theorem av_sum (f : ι → β → ℂ) : av (fun i => ∑ j, f i j) = ∑ j, av (fun i => f i j) := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem av_star (f : ι → ℂ) : av (fun i => star (f i)) = star (av f) := by
  simp [av, star_sum, mul_comm]

theorem av_conj_sym (f g : ι → ℂ) :
    av (fun p => star (f p) * g p) = star (av (fun p => star (g p) * f p)) := by
  rw [← av_star]
  simp only [star_mul, star_star]

theorem av_bool (f : Bool → ℂ) : av f = (1 / 2 : ℂ) * (f true + f false) := by
  simp [av, add_comm]

omit [DecidableEq a] in
/-- Uniform average of conjugations by linear combinations `K i = ∑ b, F b i • B b`. -/
theorem av_sandwich_eq_gram (K : ι → CMatrix a) (B : β → CMatrix a) (F : β → ι → ℂ)
    (hK : ∀ i, K i = ∑ b, F b i • B b) (X : CMatrix a) :
    (Fintype.card ι : ℂ)⁻¹ • ∑ i, K i * X * (K i)ᴴ =
      ∑ b, ∑ c, av (fun i => star (F c i) * F b i) • (B b * X * (B c)ᴴ) := by
  have hterm : ∀ i, K i * X * (K i)ᴴ =
      ∑ b, ∑ c, (star (F c i) * F b i) • (B b * X * (B c)ᴴ) := by
    intro i
    rw [hK i, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, av]

/-- Certify mixed-unitarity of an `EnvBox` from a uniform ensemble of linear combinations of its
branch operators whose second moments match the Gram matrix on the nonzero branches. -/
theorem mixed_of_gram [Nonempty ι] (X : TC.EnvBox a β E) (F : β → ι → ℂ)
    (hu : ∀ i, (∑ b, F b i • X.B b) ∈ Matrix.unitaryGroup a ℂ)
    (hG : ∀ b c, X.B b ≠ 0 → X.B c ≠ 0 →
      X.gram b c = av (fun i => star (F b i) * F c i)) :
    TD.IsMixedUnitary (MatrixMap.ofKraus X.kraus) := by
  let U : ι → Matrix.unitaryGroup a ℂ := fun i => ⟨_, hu i⟩
  have hEq : MatrixMap.ofKraus X.kraus = uniformMix U := by
    refine LinearMap.ext fun ρ => ?_
    rw [TC.EnvBox.channel_eq_gram, TC.gramMap_apply, uniformMix_apply,
      av_sandwich_eq_gram (fun i => (U i : CMatrix a)) X.B F (fun _ => rfl) ρ]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases hb : X.B b = 0
    · simp [hb]
    by_cases hc : X.B c = 0
    · simp [hc]
    rw [hG c b hc hb]
  rw [hEq]
  exact isMixedUnitary_uniformMix U

end ConvexAndGram

section PauliMoments

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem av_conj_mul (F : ι → CMatrix n) (z : ι → ℂ) (L R : CMatrix n) (a u : n) :
    av (fun p => star (z p) * (L * F p * R) a u) =
      (L * (Matrix.of fun x y => av (fun p => star (z p) * F p x y)) * R) a u := by
  simp only [av, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  ring

private theorem sandwich_single (L R : CMatrix n) (a u x y : n) :
    (L * Matrix.single x y (1 : ℂ) * R) a u = L a x * R y u := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

private theorem cross_rotate (F : ι → CMatrix n)
    (h : ∀ x y z t, av (fun p => star (F p x y) * F p z t) =
      if x = z ∧ y = t then 1 else 0)
    (L R : CMatrix n) (x y a u : n) :
    av (fun p => star (F p x y) * (L * F p * R) a u) = L a x * R y u := by
  rw [av_conj_mul F (fun p => F p x y)]
  have e : (Matrix.of fun i j => av (fun p => star (F p x y) * F p i j)) =
      Matrix.single x y (1 : ℂ) := by
    ext i j
    simp only [Matrix.of_apply, h, Matrix.single_apply]
  rw [e, sandwich_single]

private theorem rotate_rotate (F : ι → CMatrix n)
    (h : ∀ x y z t, av (fun p => star (F p x y) * F p z t) =
      if x = z ∧ y = t then 1 else 0)
    (L R : LC.U n) (a u b v : n) :
    av (fun p => star (((L : CMatrix n) * F p * (R : CMatrix n)) a u) *
      ((L : CMatrix n) * F p * (R : CMatrix n)) b v) =
      if a = b ∧ u = v then 1 else 0 := by
  let A := (L : CMatrix n)
  let B := (R : CMatrix n)
  have hA : A * Aᴴ = 1 := by
    have he := Matrix.mem_unitaryGroup_iff.mp L.2
    rwa [Matrix.star_eq_conjTranspose] at he
  have hB : Bᴴ * B = 1 := by
    have he := Matrix.mem_unitaryGroup_iff'.mp R.2
    rwa [Matrix.star_eq_conjTranspose] at he
  rw [av_conj_mul F (fun p => (A * F p * B) a u) A B]
  have e : (Matrix.of fun i j => av (fun p => star ((A * F p * B) a u) * F p i j)) =
      Aᴴ * Matrix.single a u (1 : ℂ) * Bᴴ := by
    ext i j
    rw [Matrix.of_apply, av_conj_sym (fun p => (A * F p * B) a u) (fun p => F p i j),
      cross_rotate F h, sandwich_single]
    simp
  rw [e, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hA, Matrix.one_mul,
    Matrix.mul_assoc, hB, Matrix.mul_one]
  simp only [Matrix.single_apply]

/-- Scaled transposed Pauli pad `√(2^k) Pᵀ`. -/
def pauliPad {k : ℕ} (P : LC.PIdx k) : CMatrix (TC.Dat k) :=
  (Real.sqrt (2 ^ k) : ℂ) • (LC.pauli P)ᵀ

theorem pauliPad_moment {k : ℕ} (x y z t : TC.Dat k) :
    av (fun P : LC.PIdx k => star (pauliPad P x y) * pauliPad P z t) =
      if x = z ∧ y = t then 1 else 0 := by
  have hs (P : LC.PIdx k) : star (LC.pauli P y x) = LC.pauli P x y :=
    congrArg (fun M : CMatrix (TC.Dat k) => M x y) (LC.pauli_isHermitian P).eq
  have he (P : LC.PIdx k) : star (pauliPad P x y) * pauliPad P z t =
      (2 ^ k : ℂ) * (LC.pauli P x y * LC.pauli P t z) := by
    have hr : (Real.sqrt (2 ^ k) : ℂ) * (Real.sqrt (2 ^ k) : ℂ) = (2 ^ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      simp
    simp only [pauliPad, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, star_mul,
      hs, Complex.star_def, Complex.conj_ofReal]
    rw [← hr]; ring
  simp only [av, he, ← Finset.mul_sum, LC.pauli_complete, LC.card_pidx, Nat.cast_pow,
    Nat.cast_ofNat]
  split
  · rw [← mul_assoc, LC.LCPauliAux.inv_pow4_mul_pow2,
      inv_mul_cancel₀ (LC.LCPauliAux.pow2_ne_zero k)]
  · simp

end PauliMoments

/-! ### Section 2: Elementary mixed-unitary channels on sectors -/

section SectorOps

variable {k D : ℕ} (S : TC.Sectors k D)

/-- Joint live projector `L = Π_0 + Π_1`. -/
def liveProj : CMatrix (Fin D) := S.pathProj .zero + S.pathProj .one

/-- Sign `±1` for a Boolean coin. -/
def signPhase (s : Bool) : ℂ := if s then -1 else 1

theorem signPhase_mul_self (s : Bool) : signPhase s * signPhase s = 1 := by
  cases s <;> simp [signPhase]

theorem star_signPhase (s : Bool) : star (signPhase s) = signPhase s := by
  cases s <;> simp [signPhase]

theorem liveProj_mul_self : liveProj S * liveProj S = liveProj S := by
  simp only [liveProj, add_mul, mul_add, TC.Sectors.pathProj_mul_pathProj_self,
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.zero : TC.Path) ≠ .one by decide),
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.one : TC.Path) ≠ .zero by decide),
    add_zero, zero_add]

theorem conjTranspose_liveProj : (liveProj S)ᴴ = liveProj S := by
  simp [liveProj]

theorem liveProj_mul_bot : liveProj S * S.pathProj .bot = 0 := by
  simp only [liveProj, add_mul,
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.one : TC.Path) ≠ .bot by decide), add_zero]

theorem bot_mul_liveProj : S.pathProj .bot * liveProj S = 0 := by
  simp only [liveProj, mul_add,
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.bot : TC.Path) ≠ .one by decide), add_zero]

theorem liveProj_mul_unused : liveProj S * S.unusedProj = 0 := by
  simp [liveProj, add_mul]

theorem unused_mul_liveProj : S.unusedProj * liveProj S = 0 := by
  simp [liveProj, mul_add]

theorem liveProj_add_bot_add_unused :
    liveProj S + S.pathProj .bot + S.unusedProj = 1 := by
  simpa only [liveProj] using S.pathProj_three_add_unusedProj

theorem liveProj_mul_pathProj_zero : liveProj S * S.pathProj .zero = S.pathProj .zero := by
  simp only [liveProj, add_mul, TC.Sectors.pathProj_mul_pathProj_self,
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.one : TC.Path) ≠ .zero by decide), add_zero]

theorem pathProj_zero_mul_liveProj : S.pathProj .zero * liveProj S = S.pathProj .zero := by
  simp only [liveProj, mul_add, TC.Sectors.pathProj_mul_pathProj_self,
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.zero : TC.Path) ≠ .one by decide), add_zero]

theorem liveProj_mul_pathProj_one : liveProj S * S.pathProj .one = S.pathProj .one := by
  simp only [liveProj, add_mul, TC.Sectors.pathProj_mul_pathProj_self,
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.zero : TC.Path) ≠ .one by decide), zero_add]

theorem pathProj_one_mul_liveProj : S.pathProj .one * liveProj S = S.pathProj .one := by
  simp only [liveProj, mul_add, TC.Sectors.pathProj_mul_pathProj_self,
    S.pathProj_mul_pathProj_of_ne (show (TC.Path.one : TC.Path) ≠ .zero by decide), zero_add]

/-- Operator acting only on the path factor. -/
def pathOp (P : Matrix TC.Path TC.Path ℂ) : CMatrix (Fin D) :=
  S.coreOp P 1 1

@[simp] theorem pathOp_mul (P Q : Matrix TC.Path TC.Path ℂ) :
    pathOp S P * pathOp S Q = pathOp S (P * Q) := by
  simp [pathOp]

@[simp] theorem conjTranspose_pathOp (P : Matrix TC.Path TC.Path ℂ) :
    (pathOp S P)ᴴ = pathOp S Pᴴ := by
  simp [pathOp]

theorem pathOp_one_add_unused : pathOp S 1 + S.unusedProj = 1 := by
  rw [pathOp, ← S.qubitOp_eq 1, S.qubitOp_one]

private theorem sum_sum_sum_pull {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc (∑ a, ∑ b, ∑ c, f a b c)
      = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem sum4_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ p : α × β, ∑ q : γ × δ, f p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ q : γ × δ, ∑ p : α × β, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by simp [Fintype.sum_prod_type]

theorem pathProj_mul_apply (x : TC.Path) (M : CMatrix (Fin D)) (i j : Fin D) :
    (S.pathProj x * M) i j = if S.path i = some x then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [TC.Sectors.pathProj_apply]
  · intro l _ hl; simp [TC.Sectors.pathProj_apply, Ne.symm hl]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem mul_pathProj_apply (x : TC.Path) (M : CMatrix (Fin D)) (i j : Fin D) :
    (M * S.pathProj x) i j = if S.path j = some x then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [TC.Sectors.pathProj_apply]
  · intro l _ hl; simp [TC.Sectors.pathProj_apply, hl]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem coreOp_bot_mul_apply_eq_zero_of_ne (Q : CMatrix (Fin 2)) (A : CMatrix (TC.Dat k))
    (M : CMatrix (Fin D)) {i : Fin D} (hi : S.path i ≠ some .bot) (j : Fin D) :
    (S.coreOp (Matrix.single .bot .bot 1) Q A * M) i j = 0 := by
  have h : S.pathProj .bot * S.coreOp (Matrix.single .bot .bot 1) Q A =
      S.coreOp (Matrix.single .bot .bot 1) Q A := by
    simp [TC.Sectors.pathProj]
  rw [← h, Matrix.mul_assoc, pathProj_mul_apply, if_neg hi]

private theorem mul_coreOp_bot_apply_eq_zero_of_ne (Q : CMatrix (Fin 2)) (A : CMatrix (TC.Dat k))
    (M : CMatrix (Fin D)) (i : Fin D) {j : Fin D} (hj : S.path j ≠ some .bot) :
    (M * S.coreOp (Matrix.single .bot .bot 1) Q A) i j = 0 := by
  have h : S.coreOp (Matrix.single .bot .bot 1) Q A * S.pathProj .bot =
      S.coreOp (Matrix.single .bot .bot 1) Q A := by
    simp [TC.Sectors.pathProj]
  rw [← h, ← Matrix.mul_assoc, mul_pathProj_apply, if_neg hj]

/-- Helper: a block-diagonal matrix `L + coreOp |⊥⟩⟨⊥| A + unusedProj` is unitary whenever the
`⊥` block is unitary (here given as a sum of `coreOp`s or arbitrary matrix on `⊥`). -/
private theorem sectorPhase_mem (st : Bool × Bool) :
    liveProj S + signPhase st.1 • S.pathProj .bot + signPhase st.2 • S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, conjTranspose_liveProj,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj, star_signPhase,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, signPhase_mul_self, one_smul,
    liveProj_mul_self, liveProj_mul_bot, bot_mul_liveProj, liveProj_mul_unused, unused_mul_liveProj,
    TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.pathProj_mul_unusedProj,
    TC.Sectors.unusedProj_mul_pathProj, TC.Sectors.unusedProj_mul_unusedProj,
    smul_zero, add_zero, zero_add]
  exact liveProj_add_bot_add_unused S

/-- Sector-phase unitary `L + (±1) Π_⊥ + (±1) P_unused`. -/
def sectorPhaseU (st : Bool × Bool) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨liveProj S + signPhase st.1 • S.pathProj .bot + signPhase st.2 • S.unusedProj,
    sectorPhase_mem S st⟩

/-- Three-sector dephasing between live (`L`), flag (`⊥`), and unused levels. -/
def sectorDephase : MatrixMap (Fin D) (Fin D) :=
  uniformMix (sectorPhaseU S)

theorem sectorDephase_isMixedUnitary : TD.IsMixedUnitary (sectorDephase S) :=
  isMixedUnitary_uniformMix (sectorPhaseU S)

theorem sectorDephase_apply (X : CMatrix (Fin D)) :
    sectorDephase S X =
      liveProj S * X * liveProj S + S.pathProj .bot * X * S.pathProj .bot +
        S.unusedProj * X * S.unusedProj := by
  rw [sectorDephase, uniformMix_apply]
  have hcard : (Fintype.card (Bool × Bool) : ℂ) = 4 := by norm_num
  rw [hcard, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sectorPhaseU, signPhase, ↓reduceIte, Bool.false_eq_true,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, conjTranspose_liveProj,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
    star_neg, star_one, neg_smul, one_smul, add_mul, mul_add, neg_mul, mul_neg]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-! #### Complete flag pad (`flagPad`) and data-only erasure (`flagDataErase`) -/

private theorem flagPad_mem (q : (Fin 2 × Fin 2) × LC.PIdx k) :
    liveProj S +
        S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) +
        S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h1 : (LC.pauli1 q.1.1 q.1.2)ᴴ = LC.pauli1 q.1.1 q.1.2 :=
    LC.LCPauliAux.pauli1_conjTranspose _ _
  have h2 : LC.pauli1 q.1.1 q.1.2 * LC.pauli1 q.1.1 q.1.2 = 1 :=
    LC.LCPauliAux.pauli1_mul_self _ _
  have h3 : (LC.pauli q.2)ᴴ = LC.pauli q.2 := (LC.pauli_isHermitian _).eq
  have h4 : LC.pauli q.2 * LC.pauli q.2 = 1 := LC.pauli_mul_self _
  have hlb : liveProj S *
      S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) = 0 := by
    simp only [liveProj, TC.Sectors.pathProj, add_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  have hbl : S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) *
      liveProj S = 0 := by
    simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  simp only [Matrix.conjTranspose_add, conjTranspose_liveProj, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one, h1, h3, TC.Sectors.conjTranspose_unusedProj,
    add_mul, mul_add, liveProj_mul_self, liveProj_mul_unused, unused_mul_liveProj, hlb, hbl,
    TC.Sectors.coreOp_mul_unusedProj, TC.Sectors.unusedProj_mul_coreOp,
    TC.Sectors.unusedProj_mul_unusedProj, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_same, mul_one, h2, h4, add_zero, zero_add]
  exact liveProj_add_bot_add_unused S

/-- Complete Pauli unitary on `⊥` (`h` and data), identity on live and unused sectors. -/
def flagPadU (q : (Fin 2 × Fin 2) × LC.PIdx k) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨liveProj S + S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) +
    S.unusedProj, flagPad_mem S q⟩

/-- Complete depolarization of the flag sector `⊥`, identity on `L` and `P_unused`. -/
def flagPad : MatrixMap (Fin D) (Fin D) :=
  uniformMix (flagPadU S)

theorem flagPad_isMixedUnitary : TD.IsMixedUnitary (flagPad S) :=
  isMixedUnitary_uniformMix (flagPadU S)

private theorem flagPadU_mul_live (q : (Fin 2 × Fin 2) × LC.PIdx k) :
    (flagPadU S q : CMatrix (Fin D)) * liveProj S = liveProj S := by
  have hbl : S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) *
      liveProj S = 0 := by
    simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  simp only [flagPadU, add_mul, liveProj_mul_self, hbl, unused_mul_liveProj, add_zero]

private theorem flagPadU_mul_unused (q : (Fin 2 × Fin 2) × LC.PIdx k) :
    (flagPadU S q : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
  simp only [flagPadU, add_mul, liveProj_mul_unused, TC.Sectors.coreOp_mul_unusedProj,
    TC.Sectors.unusedProj_mul_unusedProj, zero_add]

private theorem flagPadU_mul_bot (q : (Fin 2 × Fin 2) × LC.PIdx k) :
    (flagPadU S q : CMatrix (Fin D)) * S.pathProj .bot =
      S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) := by
  simp only [flagPadU, add_mul, liveProj_mul_bot, TC.Sectors.unusedProj_mul_pathProj,
    zero_add, add_zero]
  simp [TC.Sectors.pathProj]

theorem flagPad_live (X : CMatrix (Fin D)) :
    flagPad S (liveProj S * X * liveProj S) = liveProj S * X * liveProj S := by
  rw [flagPad, uniformMix_apply]
  have hterm : ∀ q : (Fin 2 × Fin 2) × LC.PIdx k,
      (flagPadU S q : CMatrix (Fin D)) * (liveProj S * X * liveProj S) *
        (flagPadU S q : CMatrix (Fin D))ᴴ = liveProj S * X * liveProj S := by
    intro q
    have hL : liveProj S * (flagPadU S q : CMatrix (Fin D))ᴴ = liveProj S := by
      have h := congrArg Matrix.conjTranspose (flagPadU_mul_live S q)
      simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj] using h
    calc (flagPadU S q : CMatrix (Fin D)) * (liveProj S * X * liveProj S) *
          (flagPadU S q : CMatrix (Fin D))ᴴ
        = ((flagPadU S q : CMatrix (Fin D)) * liveProj S) * X *
          (liveProj S * (flagPadU S q : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = liveProj S * X * liveProj S := by rw [flagPadU_mul_live, hL]
  simp_rw [hterm]
  have hne : (Fintype.card ((Fin 2 × Fin 2) × LC.PIdx k) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem flagPad_unused (X : CMatrix (Fin D)) :
    flagPad S (S.unusedProj * X * S.unusedProj) = S.unusedProj * X * S.unusedProj := by
  rw [flagPad, uniformMix_apply]
  have hterm : ∀ q : (Fin 2 × Fin 2) × LC.PIdx k,
      (flagPadU S q : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
        (flagPadU S q : CMatrix (Fin D))ᴴ = S.unusedProj * X * S.unusedProj := by
    intro q
    have hU : S.unusedProj * (flagPadU S q : CMatrix (Fin D))ᴴ = S.unusedProj := by
      have h := congrArg Matrix.conjTranspose (flagPadU_mul_unused S q)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_unusedProj] using h
    calc (flagPadU S q : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
          (flagPadU S q : CMatrix (Fin D))ᴴ
        = ((flagPadU S q : CMatrix (Fin D)) * S.unusedProj) * X *
          (S.unusedProj * (flagPadU S q : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = S.unusedProj * X * S.unusedProj := by rw [flagPadU_mul_unused, hU]
  simp_rw [hterm]
  have hne : (Fintype.card ((Fin 2 × Fin 2) × LC.PIdx k) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem trace_pathProj_bot_mul (X : CMatrix (Fin D)) :
    (S.pathProj .bot * X * S.pathProj .bot).trace =
      ∑ h : Fin 2, ∑ u : TC.Dat k, X (S.lvl .bot h u) (S.lvl .bot h u) := by
  simp only [Matrix.trace, Matrix.diag_apply, mul_pathProj_apply, pathProj_mul_apply]
  rw [S.sum_eq]
  simp

theorem flagPad_bot (X : CMatrix (Fin D)) :
    flagPad S (S.pathProj .bot * X * S.pathProj .bot) =
      ((S.pathProj .bot * X * S.pathProj .bot).trace / (2 * (2 : ℂ) ^ k)) • S.pathProj .bot := by
  rw [flagPad, uniformMix_apply]
  have hterm : ∀ q : (Fin 2 × Fin 2) × LC.PIdx k,
      (flagPadU S q : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
        (flagPadU S q : CMatrix (Fin D))ᴴ =
      S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) * X *
        S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) := by
    intro q
    have hR : S.pathProj .bot * (flagPadU S q : CMatrix (Fin D))ᴴ =
        S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) := by
      have h := congrArg Matrix.conjTranspose (flagPadU_mul_bot S q)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj,
        TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
        LC.LCPauliAux.pauli1_conjTranspose, (LC.pauli_isHermitian _).eq] using h
    calc (flagPadU S q : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
          (flagPadU S q : CMatrix (Fin D))ᴴ
        = ((flagPadU S q : CMatrix (Fin D)) * S.pathProj .bot) * X *
          (S.pathProj .bot * (flagPadU S q : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [flagPadU_mul_bot, hR]
  simp_rw [hterm]
  have hcard : (Fintype.card ((Fin 2 × Fin 2) × LC.PIdx k) : ℂ) = 4 * (4 : ℂ) ^ k := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, LC.card_pidx]
    push_cast; ring
  rw [hcard]
  ext i j
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨y, h', u', rfl⟩ | ⟨b, rfl⟩
  · by_cases hx : x = .bot
    · subst hx
      by_cases hy : y = .bot
      · subst hy
        have hentry : ∀ q : (Fin 2 × Fin 2) × LC.PIdx k,
            (S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2) * X *
              S.coreOp (Matrix.single .bot .bot 1) (LC.pauli1 q.1.1 q.1.2) (LC.pauli q.2))
                (S.lvl .bot h u) (S.lvl .bot h' u') =
            ∑ g : Fin 2, ∑ v : TC.Dat k, ∑ g' : Fin 2, ∑ v' : TC.Dat k,
              X (S.lvl .bot g v) (S.lvl .bot g' v') *
                (LC.pauli1 q.1.1 q.1.2 h g * LC.pauli1 q.1.1 q.1.2 g' h') *
                (LC.pauli q.2 u v * LC.pauli q.2 v' u') := by
          intro q
          rw [Matrix.mul_apply, S.sum_eq]
          simp only [TC.Sectors.coreOp_apply_unusedLvl_left, mul_zero, Finset.sum_const_zero,
            add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
            reduceCtorEq, false_and, ↓reduceIte, zero_mul, zero_add, one_mul, and_self]
          trans ∑ g' : Fin 2, ∑ v' : TC.Dat k,
              (∑ g : Fin 2, ∑ v : TC.Dat k,
                LC.pauli1 q.1.1 q.1.2 h g * LC.pauli q.2 u v *
                  X (S.lvl .bot g v) (S.lvl .bot g' v')) *
              (LC.pauli1 q.1.1 q.1.2 g' h' * LC.pauli q.2 v' u')
          · refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun v' _ => ?_
            congr 1
            rw [Matrix.mul_apply, S.sum_eq]
            simp only [TC.Sectors.coreOp_apply_unusedLvl_right, zero_mul, Finset.sum_const_zero,
              add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
              reduceCtorEq, and_false, ↓reduceIte, zero_add, one_mul, and_self]
          · simp_rw [Finset.sum_mul]
            rw [sum4_swap]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun v' _ => by ring
        rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        simp_rw [hentry]
        have hsum :
            ∑ q : (Fin 2 × Fin 2) × LC.PIdx k,
              ∑ g : Fin 2, ∑ v : TC.Dat k, ∑ g' : Fin 2, ∑ v' : TC.Dat k,
                X (S.lvl .bot g v) (S.lvl .bot g' v') *
                  (LC.pauli1 q.1.1 q.1.2 h g * LC.pauli1 q.1.1 q.1.2 g' h') *
                  (LC.pauli q.2 u v * LC.pauli q.2 v' u') =
            ∑ g : Fin 2, ∑ v : TC.Dat k, ∑ g' : Fin 2, ∑ v' : TC.Dat k,
              X (S.lvl .bot g v) (S.lvl .bot g' v') *
                (∑ a : Fin 2, ∑ z : Fin 2, LC.pauli1 a z h g * LC.pauli1 a z g' h') *
                (∑ P : LC.PIdx k, LC.pauli P u v * LC.pauli P v' u') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v' _ => ?_
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hsum]
        simp_rw [LC.LCPauliAux.pauli1_complete, LC.pauli_complete]
        have hcol :
            ∑ g : Fin 2, ∑ v : TC.Dat k, ∑ g' : Fin 2, ∑ v' : TC.Dat k,
              X (S.lvl .bot g v) (S.lvl .bot g' v') *
                (if h = h' ∧ g = g' then (2 : ℂ) else 0) *
                (if u = u' ∧ v = v' then (2 ^ k : ℂ) else 0) =
            if h = h' ∧ u = u' then
              (2 * (2 : ℂ) ^ k) * (S.pathProj .bot * X * S.pathProj .bot).trace
            else 0 := by
          by_cases hhu : h = h' ∧ u = u'
          · rw [if_pos hhu, trace_pathProj_bot_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single g]
            · rw [Finset.sum_eq_single v]
              · simp only [hhu.1, hhu.2, and_self, ↓reduceIte]
                ring
              · intro v' _ hv'; simp [Ne.symm hv']
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro g' _ hg'
              exact Finset.sum_eq_zero fun v' _ => by simp [Ne.symm hg']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · rw [if_neg hhu]
            refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun v _ =>
              Finset.sum_eq_zero fun g' _ => Finset.sum_eq_zero fun v' _ => ?_
            by_cases hh : h = h'
            · have hu : u ≠ u' := fun hu => hhu ⟨hh, hu⟩
              simp [hu]
            · simp [hh]
        rw [hcol]
        simp only [Matrix.smul_apply, smul_eq_mul, TC.Sectors.pathProj_apply,
          TC.Sectors.lvl_inj, TC.Sectors.path_lvl, true_and, and_true]
        by_cases hhu : h = h' ∧ u = u'
        · rw [if_pos hhu, if_pos hhu, mul_one]
          have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
          have hk : (2 : ℂ) ^ k ≠ 0 := LC.LCPauliAux.pow2_ne_zero k
          have h4 : (4 : ℂ) ^ k = (2 : ℂ) ^ k * (2 : ℂ) ^ k := LC.LCPauliAux.pow4_eq k
          rw [h4, div_eq_mul_inv]
          field_simp [h2, hk]
          ring
        · rw [if_neg hhu, if_neg hhu, mul_zero, mul_zero]
      · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          TC.Sectors.pathProj_apply, TC.Sectors.lvl_inj, Ne.symm hy, false_and, ↓reduceIte, mul_zero]
        rw [Finset.sum_eq_zero fun q _ => mul_coreOp_bot_apply_eq_zero_of_ne S _ _ _ _ (by simp [hy]),
          mul_zero]
    · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        TC.Sectors.pathProj_apply, TC.Sectors.path_lvl, Option.some.injEq, hx, and_false,
        ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero fun q _ => by
        rw [Matrix.mul_assoc]; exact coreOp_bot_mul_apply_eq_zero_of_ne S _ _ _ (by simp [hx]) _,
        mul_zero]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      TC.Sectors.pathProj_apply, TC.Sectors.lvl_ne_unusedLvl, false_and, ↓reduceIte, mul_zero]
    rw [Finset.sum_eq_zero fun q _ => mul_coreOp_bot_apply_eq_zero_of_ne S _ _ _ _ (by simp),
      mul_zero]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      TC.Sectors.pathProj_apply, TC.Sectors.unusedLvl_ne_lvl, false_and, ↓reduceIte, mul_zero]
    rw [Finset.sum_eq_zero fun q _ => by
      rw [Matrix.mul_assoc]; exact coreOp_bot_mul_apply_eq_zero_of_ne S _ _ _ (by simp) _,
      mul_zero]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      TC.Sectors.pathProj_apply, TC.Sectors.path_unusedLvl, reduceCtorEq, and_false, ↓reduceIte,
      mul_zero]
    rw [Finset.sum_eq_zero fun q _ => by
      rw [Matrix.mul_assoc]; exact coreOp_bot_mul_apply_eq_zero_of_ne S _ _ _ (by simp) _,
      mul_zero]

/-! #### Data-only flag erasure (`flagDataErase`) -/

private theorem flagDataErase_mem (P : LC.PIdx k) :
    liveProj S + S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P) + S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  have h := flagPad_mem S ((0, 0), P)
  simpa [LC.LCPauliAux.pauli1_zero] using h

/-- Unitary applying `LC.pauli P` to the data register on `⊥`, identity elsewhere. -/
def flagDataEraseU (P : LC.PIdx k) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨liveProj S + S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P) + S.unusedProj,
    flagDataErase_mem S P⟩

/-- Depolarize ONLY the data register on path `⊥`, preserving `h`, live, and unused sectors. -/
def flagDataErase : MatrixMap (Fin D) (Fin D) :=
  uniformMix (flagDataEraseU S)

theorem flagDataErase_isMixedUnitary : TD.IsMixedUnitary (flagDataErase S) :=
  isMixedUnitary_uniformMix (flagDataEraseU S)

private theorem flagDataEraseU_mul_live (P : LC.PIdx k) :
    (flagDataEraseU S P : CMatrix (Fin D)) * liveProj S = liveProj S := by
  have h := flagPadU_mul_live S ((0, 0), P)
  simpa [flagDataEraseU, flagPadU, LC.LCPauliAux.pauli1_zero] using h

private theorem flagDataEraseU_mul_unused (P : LC.PIdx k) :
    (flagDataEraseU S P : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
  have h := flagPadU_mul_unused S ((0, 0), P)
  simpa [flagDataEraseU, flagPadU, LC.LCPauliAux.pauli1_zero] using h

private theorem flagDataEraseU_mul_bot (P : LC.PIdx k) :
    (flagDataEraseU S P : CMatrix (Fin D)) * S.pathProj .bot =
      S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P) := by
  have h := flagPadU_mul_bot S ((0, 0), P)
  simpa [flagDataEraseU, flagPadU, LC.LCPauliAux.pauli1_zero] using h

theorem flagDataErase_live (X : CMatrix (Fin D)) :
    flagDataErase S (liveProj S * X * liveProj S) = liveProj S * X * liveProj S := by
  rw [flagDataErase, uniformMix_apply]
  have hterm : ∀ P : LC.PIdx k,
      (flagDataEraseU S P : CMatrix (Fin D)) * (liveProj S * X * liveProj S) *
        (flagDataEraseU S P : CMatrix (Fin D))ᴴ = liveProj S * X * liveProj S := by
    intro P
    have hL : liveProj S * (flagDataEraseU S P : CMatrix (Fin D))ᴴ = liveProj S := by
      have h := congrArg Matrix.conjTranspose (flagDataEraseU_mul_live S P)
      simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj] using h
    calc (flagDataEraseU S P : CMatrix (Fin D)) * (liveProj S * X * liveProj S) *
          (flagDataEraseU S P : CMatrix (Fin D))ᴴ
        = ((flagDataEraseU S P : CMatrix (Fin D)) * liveProj S) * X *
          (liveProj S * (flagDataEraseU S P : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = liveProj S * X * liveProj S := by rw [flagDataEraseU_mul_live, hL]
  simp_rw [hterm]
  have hne : (Fintype.card (LC.PIdx k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem flagDataErase_unused (X : CMatrix (Fin D)) :
    flagDataErase S (S.unusedProj * X * S.unusedProj) = S.unusedProj * X * S.unusedProj := by
  rw [flagDataErase, uniformMix_apply]
  have hterm : ∀ P : LC.PIdx k,
      (flagDataEraseU S P : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
        (flagDataEraseU S P : CMatrix (Fin D))ᴴ = S.unusedProj * X * S.unusedProj := by
    intro P
    have hU : S.unusedProj * (flagDataEraseU S P : CMatrix (Fin D))ᴴ = S.unusedProj := by
      have h := congrArg Matrix.conjTranspose (flagDataEraseU_mul_unused S P)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_unusedProj] using h
    calc (flagDataEraseU S P : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
          (flagDataEraseU S P : CMatrix (Fin D))ᴴ
        = ((flagDataEraseU S P : CMatrix (Fin D)) * S.unusedProj) * X *
          (S.unusedProj * (flagDataEraseU S P : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = S.unusedProj * X * S.unusedProj := by rw [flagDataEraseU_mul_unused, hU]
  simp_rw [hterm]
  have hne : (Fintype.card (LC.PIdx k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem flagDataErase_bot (X : CMatrix (Fin D)) :
    flagDataErase S (S.pathProj .bot * X * S.pathProj .bot) =
      ((2 : ℂ) ^ k)⁻¹ • S.coreOp (Matrix.single .bot .bot 1)
        (Matrix.of fun h g => ∑ u : TC.Dat k, X (S.lvl .bot h u) (S.lvl .bot g u)) 1 := by
  rw [flagDataErase, uniformMix_apply]
  have hterm : ∀ P : LC.PIdx k,
      (flagDataEraseU S P : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
        (flagDataEraseU S P : CMatrix (Fin D))ᴴ =
      S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P) * X *
        S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P) := by
    intro P
    have hR : S.pathProj .bot * (flagDataEraseU S P : CMatrix (Fin D))ᴴ =
        S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P) := by
      have h := congrArg Matrix.conjTranspose (flagDataEraseU_mul_bot S P)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj,
        TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_one,
        (LC.pauli_isHermitian _).eq] using h
    calc (flagDataEraseU S P : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
          (flagDataEraseU S P : CMatrix (Fin D))ᴴ
        = ((flagDataEraseU S P : CMatrix (Fin D)) * S.pathProj .bot) * X *
          (S.pathProj .bot * (flagDataEraseU S P : CMatrix (Fin D))ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [flagDataEraseU_mul_bot, hR]
  simp_rw [hterm]
  rw [LC.card_pidx]
  ext i j
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨y, h', u', rfl⟩ | ⟨b, rfl⟩
  · by_cases hx : x = .bot
    · subst hx
      by_cases hy : y = .bot
      · subst hy
        have hentry : ∀ P : LC.PIdx k,
            (S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P) * X *
              S.coreOp (Matrix.single .bot .bot 1) 1 (LC.pauli P))
                (S.lvl .bot h u) (S.lvl .bot h' u') =
            ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
              X (S.lvl .bot h v) (S.lvl .bot h' v') *
                (LC.pauli P u v * LC.pauli P v' u') := by
          intro P
          rw [Matrix.mul_apply, S.sum_eq]
          simp only [TC.Sectors.coreOp_apply_unusedLvl_left, mul_zero, Finset.sum_const_zero,
            add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
            reduceCtorEq, false_and, ↓reduceIte, zero_mul, zero_add, one_mul, and_self,
            Matrix.one_apply]
          rw [Finset.sum_eq_single h']
          · simp only [↓reduceIte, one_mul]
            trans ∑ v' : TC.Dat k,
                (∑ v : TC.Dat k, LC.pauli P u v * X (S.lvl .bot h v) (S.lvl .bot h' v')) *
                LC.pauli P v' u'
            · refine Finset.sum_congr rfl fun v' _ => ?_
              congr 1
              rw [Matrix.mul_apply, S.sum_eq]
              simp only [TC.Sectors.coreOp_apply_unusedLvl_right, zero_mul, Finset.sum_const_zero,
                add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
                reduceCtorEq, and_false, ↓reduceIte, zero_add, one_mul, and_self,
                Matrix.one_apply]
              rw [Finset.sum_eq_single h]
              · simp
              · intro g _ hg
                exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hg]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by ring
          · intro g' _ hg'
            exact Finset.sum_eq_zero fun v' _ => by simp [hg']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        simp_rw [hentry]
        have hsum :
            ∑ P : LC.PIdx k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
              X (S.lvl .bot h v) (S.lvl .bot h' v') * (LC.pauli P u v * LC.pauli P v' u') =
            ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
              X (S.lvl .bot h v) (S.lvl .bot h' v') *
                (∑ P : LC.PIdx k, LC.pauli P u v * LC.pauli P v' u') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v' _ => ?_
          rw [Finset.mul_sum]
        rw [hsum]
        simp_rw [LC.pauli_complete]
        simp only [Nat.cast_pow, Nat.cast_ofNat, Matrix.smul_apply, smul_eq_mul,
          TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, and_self, ↓reduceIte, one_mul,
          Matrix.of_apply, Matrix.one_apply]
        by_cases hu : u = u'
        · rw [if_pos hu, mul_one]
          have hcol : ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
              X (S.lvl .bot h v) (S.lvl .bot h' v') *
                (if u = u' ∧ v = v' then (2 ^ k : ℂ) else 0) =
              (2 ^ k : ℂ) * ∑ v : TC.Dat k, X (S.lvl .bot h v) (S.lvl .bot h' v) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single v]
            · simp [hu, mul_comm]
            · intro v' _ hv'; simp [Ne.symm hv']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [hcol, ← mul_assoc, LC.LCPauliAux.inv_pow4_mul_pow2]
        · rw [if_neg hu, mul_zero, mul_zero]
          have h0 : ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
              X (S.lvl .bot h v) (S.lvl .bot h' v') *
                (if u = u' ∧ v = v' then (2 ^ k : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun v' _ => by simp [hu]
          rw [h0, mul_zero]
      · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Ne.symm hy, and_false, ↓reduceIte,
          zero_mul, mul_zero]
        rw [Finset.sum_eq_zero fun P _ => mul_coreOp_bot_apply_eq_zero_of_ne S _ _ _ _ (by simp [hy]),
          mul_zero]
    · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Ne.symm hx, false_and, ↓reduceIte,
        zero_mul, mul_zero]
      rw [Finset.sum_eq_zero fun P _ => by
        rw [Matrix.mul_assoc]; exact coreOp_bot_mul_apply_eq_zero_of_ne S _ _ _ (by simp [hx]) _,
        mul_zero]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      TC.Sectors.coreOp_apply_unusedLvl_right, mul_zero]
    rw [Finset.sum_eq_zero fun P _ => mul_coreOp_bot_apply_eq_zero_of_ne S _ _ _ _ (by simp),
      mul_zero]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      TC.Sectors.coreOp_apply_unusedLvl_left, mul_zero]
    rw [Finset.sum_eq_zero fun P _ => by
      rw [Matrix.mul_assoc]; exact coreOp_bot_mul_apply_eq_zero_of_ne S _ _ _ (by simp) _,
      mul_zero]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      TC.Sectors.coreOp_apply_unusedLvl_left, mul_zero]
    rw [Finset.sum_eq_zero fun P _ => by
      rw [Matrix.mul_assoc]; exact coreOp_bot_mul_apply_eq_zero_of_ne S _ _ _ (by simp) _,
      mul_zero]

theorem flagDataErase_coreOp_bot (C : CMatrix (Fin 2)) (R : CMatrix (TC.Dat k)) :
    flagDataErase S (S.coreOp (Matrix.single .bot .bot 1) C R) =
      (R.trace / (2 : ℂ) ^ k) • S.coreOp (Matrix.single .bot .bot 1) C 1 := by
  have hproj : S.pathProj .bot * S.coreOp (Matrix.single .bot .bot 1) C R * S.pathProj .bot =
      S.coreOp (Matrix.single .bot .bot 1) C R := by
    simp [TC.Sectors.pathProj]
  rw [← hproj, flagDataErase_bot]
  have hof : (Matrix.of fun h g => ∑ u : TC.Dat k,
      S.coreOp (Matrix.single .bot .bot 1) C R (S.lvl .bot h u) (S.lvl .bot g u)) =
      R.trace • C := by
    ext h g
    simp only [Matrix.of_apply, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, and_self,
      ↓reduceIte, one_mul, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
    rw [mul_comm, Finset.mul_sum]
  rw [hof, TC.Sectors.coreOp_smul_mid, smul_smul, div_eq_inv_mul]

theorem flagDataErase_pathProj_bot :
    flagDataErase S (S.pathProj .bot) = S.pathProj .bot := by
  have h := flagDataErase_coreOp_bot S (1 : CMatrix (Fin 2)) (1 : CMatrix (TC.Dat k))
  have htr : (1 : CMatrix (TC.Dat k)).trace = (2 : ℂ) ^ k := by
    simp
  rw [htr, div_self (LC.LCPauliAux.pow2_ne_zero k), one_smul] at h
  exact h

/-! #### Two-level diversion channel (`tapChannel`) -/

/-- The live path indexed by `Bool`: `false ↦ .zero`, `true ↦ .one`. -/
def livePath (b : Bool) : TC.Path := if b then .one else .zero

theorem livePath_ne_not (b : Bool) : livePath b ≠ livePath (!b) := by
  cases b <;> decide

theorem livePath_ne_bot (b : Bool) : livePath b ≠ .bot := by
  cases b <;> decide

theorem liveProj_eq_livePath (b : Bool) :
    liveProj S = S.pathProj (livePath (!b)) + S.pathProj (livePath b) := by
  cases b
  · simp [liveProj, livePath, add_comm]
  · simp [liveProj, livePath]

/-- `3 × 3` rotation matrix on `TC.Path` mixing `livePath b` and `.bot` with probability `α`. -/
def rotPath (b : Bool) (α : ℝ) : Matrix TC.Path TC.Path ℂ :=
  Matrix.single (livePath (!b)) (livePath (!b)) 1 +
    (Real.sqrt (1 - α) : ℂ) •
      (Matrix.single (livePath b) (livePath b) 1 + Matrix.single .bot .bot 1) +
    (Real.sqrt α : ℂ) •
      (Matrix.single .bot (livePath b) 1 - Matrix.single (livePath b) .bot 1)

private theorem rotPath_mul_conjTranspose (b : Bool) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    rotPath b α * (rotPath b α)ᴴ = 1 := by
  have hc : (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (1 - α) : ℂ) = 1 - (α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hα.2)]
    push_cast; ring
  have hs : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα.1]
  cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [rotPath, livePath, Matrix.mul_apply, TC.Path.sum_univ, Matrix.single_apply, hc, hs] <;>
    ring

private theorem rotPath_mul_live (b : Bool) (α : ℝ) :
    rotPath b α * (Matrix.single (livePath (!b)) (livePath (!b)) 1 +
      Matrix.single (livePath b) (livePath b) 1) =
    Matrix.single (livePath (!b)) (livePath (!b)) 1 +
      (Real.sqrt (1 - α) : ℂ) • Matrix.single (livePath b) (livePath b) 1 +
      (Real.sqrt α : ℂ) • Matrix.single .bot (livePath b) 1 := by
  cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [rotPath, livePath, Matrix.mul_apply, Matrix.single_apply]

private theorem rotPath_mul_bot (b : Bool) (α : ℝ) :
    rotPath b α * Matrix.single .bot .bot 1 =
    (Real.sqrt (1 - α) : ℂ) • Matrix.single .bot .bot 1 -
      (Real.sqrt α : ℂ) • Matrix.single (livePath b) .bot 1 := by
  cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [rotPath, livePath, Matrix.mul_apply, Matrix.single_apply]

private theorem tapRot_mem (b : Bool) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    pathOp S (rotPath b α) + S.unusedProj ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h1 : pathOp S (rotPath b α) * S.unusedProj = 0 := S.coreOp_mul_unusedProj _ _ _
  have h2 : S.unusedProj * pathOp S (rotPath b α)ᴴ = 0 := S.unusedProj_mul_coreOp _ _ _
  simp only [Matrix.conjTranspose_add, TC.Sectors.conjTranspose_unusedProj, conjTranspose_pathOp,
    add_mul, mul_add, h1, h2, TC.Sectors.unusedProj_mul_unusedProj, add_zero, zero_add,
    pathOp_mul, rotPath_mul_conjTranspose b hα]
  exact pathOp_one_add_unused S

/-- Unitary rotating path `livePath b` into `.bot` with probability `α`, identity elsewhere. -/
def tapRotU (b : Bool) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨pathOp S (rotPath b α) + S.unusedProj, tapRot_mem S b hα⟩

/-- Diversion channel: dephase, pad incoming flag, apply `tapRotU`, dephase again. -/
def tapChannel (b : Bool) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : MatrixMap (Fin D) (Fin D) :=
  sectorDephase S ∘ₗ TD.unitaryConj (tapRotU S b α hα : CMatrix (Fin D)) ∘ₗ
    flagPad S ∘ₗ sectorDephase S

theorem tapChannel_isMixedUnitary (b : Bool) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TD.IsMixedUnitary (tapChannel S b α hα) :=
  (sectorDephase_isMixedUnitary S).comp
    ((TD.isMixedUnitary_unitaryConj (tapRotU S b α hα)).comp
      ((flagPad_isMixedUnitary S).comp (sectorDephase_isMixedUnitary S)))

theorem tapChannel_apply (b : Bool) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (X : CMatrix (Fin D)) :
    let r := livePath b
    let r' := livePath (!b)
    let M := S.pathProj r' + (Real.sqrt (1 - α) : ℂ) • S.pathProj r
    let Ebr := pathOp S (Matrix.single .bot r 1)
    let Erb := pathOp S (Matrix.single r .bot 1)
    let z := (S.pathProj .bot * X * S.pathProj .bot).trace / (2 * (2 : ℂ) ^ k)
    tapChannel S b α hα X =
      M * (liveProj S * X * liveProj S) * M +
        (α : ℂ) • (Ebr * X * Erb) +
        z • ((α : ℂ) • S.pathProj r + ((1 - α : ℝ) : ℂ) • S.pathProj .bot) +
        S.unusedProj * X * S.unusedProj := by
  intro r r' M Ebr Erb z
  have hne : r ≠ r' := livePath_ne_not b
  have hne' : r' ≠ r := hne.symm
  have hrb : r ≠ .bot := livePath_ne_bot b
  have hbr : .bot ≠ r := hrb.symm
  have hr'b : r' ≠ .bot := livePath_ne_bot (!b)
  have hbr' : .bot ≠ r' := hr'b.symm
  have hc : (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (1 - α) : ℂ) = ((1 - α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hα.2)]
  have hs : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα.1]
  -- Step 1 & 2: sectorDephase then flagPad
  have hstep12 : (flagPad S ∘ₗ sectorDephase S) X =
      liveProj S * X * liveProj S + z • S.pathProj .bot + S.unusedProj * X * S.unusedProj := by
    rw [LinearMap.comp_apply, sectorDephase_apply, map_add, map_add,
      flagPad_live, flagPad_bot, flagPad_unused]
  -- Compute tapRotU * L, tapRotU * F, tapRotU * U
  have hRL : (tapRotU S b α hα : CMatrix (Fin D)) * liveProj S =
      M + (Real.sqrt α : ℂ) • Ebr := by
    have hL : liveProj S = pathOp S (Matrix.single r' r' 1 + Matrix.single r r 1) := by
      rw [liveProj_eq_livePath S b, pathOp, TC.Sectors.coreOp_add_left]
      rfl
    rw [tapRotU, add_mul, unused_mul_liveProj, add_zero, hL, pathOp_mul, rotPath_mul_live]
    simp only [M, Ebr, pathOp, TC.Sectors.coreOp_add_left, TC.Sectors.coreOp_smul_left,
      TC.Sectors.pathProj]
    rfl
  have hRF : (tapRotU S b α hα : CMatrix (Fin D)) * S.pathProj .bot =
      (Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb := by
    have hF : S.pathProj .bot = pathOp S (Matrix.single .bot .bot 1) := rfl
    rw [tapRotU, add_mul, TC.Sectors.unusedProj_mul_pathProj, add_zero, hF, pathOp_mul,
      rotPath_mul_bot]
    have hneg : S.coreOp (-((Real.sqrt α : ℂ) • Matrix.single (livePath b) .bot 1)) 1 1 =
        -((Real.sqrt α : ℂ) • S.coreOp (Matrix.single (livePath b) .bot 1) 1 1) := by
      rw [← neg_smul, TC.Sectors.coreOp_smul_left, neg_smul]
    simp only [Erb, pathOp, sub_eq_add_neg, TC.Sectors.coreOp_add_left,
      TC.Sectors.coreOp_smul_left, hneg]
    rfl
  have hRU : (tapRotU S b α hα : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
    simp only [tapRotU, add_mul, pathOp, TC.Sectors.coreOp_mul_unusedProj,
      TC.Sectors.unusedProj_mul_unusedProj, zero_add]
  -- Adjoints
  have hM_adj : Mᴴ = M := by
    simp [M]
  have hEbr_adj : Ebrᴴ = Erb := by
    simp [Ebr, Erb, pathOp]
  have hErb_adj : Erbᴴ = Ebr := by
    simp [Ebr, Erb, pathOp]
  have hLR : liveProj S * (tapRotU S b α hα : CMatrix (Fin D))ᴴ =
      M + (Real.sqrt α : ℂ) • Erb := by
    have h := congrArg Matrix.conjTranspose hRL
    simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj, hM_adj, hEbr_adj,
      Complex.star_def, Complex.conj_ofReal] using h
  have hFR : S.pathProj .bot * (tapRotU S b α hα : CMatrix (Fin D))ᴴ =
      (Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr := by
    have h := congrArg Matrix.conjTranspose hRF
    simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj, hErb_adj,
      Complex.star_def, Complex.conj_ofReal] using h
  have hUR : S.unusedProj * (tapRotU S b α hα : CMatrix (Fin D))ᴴ = S.unusedProj := by
    have h := congrArg Matrix.conjTranspose hRU
    simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_unusedProj] using h
  -- Orthogonality of M, Ebr, Erb with L, F, U
  have hLM : liveProj S * M = M := by
    rw [liveProj_eq_livePath S b]
    change (S.pathProj r' + S.pathProj r) * (S.pathProj r' + (Real.sqrt (1 - α) : ℂ) • S.pathProj r) = _
    simp only [mul_add, add_mul, Matrix.mul_smul, TC.Sectors.pathProj_mul_pathProj_self,
      S.pathProj_mul_pathProj_of_ne hne, S.pathProj_mul_pathProj_of_ne hne',
      smul_zero, add_zero, zero_add]
    rfl
  have hML : M * liveProj S = M := by
    have h := congrArg Matrix.conjTranspose hLM
    simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj, hM_adj] using h
  have hFM : S.pathProj .bot * M = 0 := by
    simp only [M, mul_add, Matrix.mul_smul, S.pathProj_mul_pathProj_of_ne hbr',
      S.pathProj_mul_pathProj_of_ne hbr, smul_zero, add_zero]
  have hMF : M * S.pathProj .bot = 0 := by
    have h := congrArg Matrix.conjTranspose hFM
    simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj, hM_adj] using h
  have hUM : S.unusedProj * M = 0 := by
    simp [M, mul_add]
  have hMU : M * S.unusedProj = 0 := by
    simp [M, add_mul]
  have hLEbr : liveProj S * Ebr = 0 := by
    simp only [Ebr, pathOp, liveProj, TC.Sectors.pathProj, add_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  have hErbL : Erb * liveProj S = 0 := by
    have h := congrArg Matrix.conjTranspose hLEbr
    simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj, hEbr_adj] using h
  have hEbrL : Ebr * liveProj S = Ebr := by
    rw [liveProj_eq_livePath S b]
    change pathOp S (Matrix.single .bot r 1) * (S.pathProj r' + S.pathProj r) = _
    simp only [pathOp, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne,
      TC.Sectors.coreOp_zero_left, zero_add, mul_one]
    rfl
  have hLErb : liveProj S * Erb = Erb := by
    have h := congrArg Matrix.conjTranspose hEbrL
    simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj, hEbr_adj] using h
  have hFEbr : S.pathProj .bot * Ebr = Ebr := by
    simp [Ebr, pathOp, TC.Sectors.pathProj]
  have hErbF : Erb * S.pathProj .bot = Erb := by
    simp [Erb, pathOp, TC.Sectors.pathProj]
  have hFErb : S.pathProj .bot * Erb = 0 := by
    simp only [Erb, pathOp, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ hbr, TC.Sectors.coreOp_zero_left]
  have hEbrF : Ebr * S.pathProj .bot = 0 := by
    simp only [Ebr, pathOp, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ hrb, TC.Sectors.coreOp_zero_left]
  have hErbEbr : Erb * Ebr = S.pathProj r := by
    simp [Erb, Ebr, pathOp, TC.Sectors.pathProj]
  -- Evaluate tapChannel = sectorDephase ∘ unitaryConj(tapRotU) on the 3 terms of hstep12
  change sectorDephase S (TD.unitaryConj (tapRotU S b α hα : CMatrix (Fin D))
    ((flagPad S ∘ₗ sectorDephase S) X)) = _
  rw [hstep12]
  simp only [map_add, map_smul]
  -- Term 1: live
  have hT1 : sectorDephase S (TD.unitaryConj (tapRotU S b α hα : CMatrix (Fin D))
      (liveProj S * X * liveProj S)) =
      M * (liveProj S * X * liveProj S) * M + (α : ℂ) • (Ebr * X * Erb) := by
    rw [TD.unitaryConj_apply]
    have hrot : (tapRotU S b α hα : CMatrix (Fin D)) * (liveProj S * X * liveProj S) *
        (tapRotU S b α hα : CMatrix (Fin D))ᴴ =
        (M + (Real.sqrt α : ℂ) • Ebr) * (liveProj S * X * liveProj S) *
          (M + (Real.sqrt α : ℂ) • Erb) := by
      have h1 : liveProj S * X * liveProj S =
          liveProj S * (liveProj S * X * liveProj S) * liveProj S := by
        calc liveProj S * X * liveProj S
            = (liveProj S * liveProj S) * X * (liveProj S * liveProj S) := by rw [liveProj_mul_self]
          _ = liveProj S * (liveProj S * X * liveProj S) * liveProj S := by
                simp only [Matrix.mul_assoc]
      calc (tapRotU S b α hα : CMatrix (Fin D)) * (liveProj S * X * liveProj S) *
            (tapRotU S b α hα : CMatrix (Fin D))ᴴ
          = ((tapRotU S b α hα : CMatrix (Fin D)) * liveProj S) *
            (liveProj S * X * liveProj S) *
            (liveProj S * (tapRotU S b α hα : CMatrix (Fin D))ᴴ) := by
              conv_lhs => rw [h1]
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hRL, hLR]
    rw [hrot, sectorDephase_apply]
    have hLpart : liveProj S * ((M + (Real.sqrt α : ℂ) • Ebr) * (liveProj S * X * liveProj S) *
        (M + (Real.sqrt α : ℂ) • Erb)) * liveProj S = M * (liveProj S * X * liveProj S) * M := by
      have h1 : liveProj S * (M + (Real.sqrt α : ℂ) • Ebr) = M := by
        rw [mul_add, Matrix.mul_smul, hLM, hLEbr, smul_zero, add_zero]
      have h2 : (M + (Real.sqrt α : ℂ) • Erb) * liveProj S = M := by
        rw [add_mul, Matrix.smul_mul, hML, hErbL, smul_zero, add_zero]
      calc liveProj S * ((M + (Real.sqrt α : ℂ) • Ebr) * (liveProj S * X * liveProj S) *
              (M + (Real.sqrt α : ℂ) • Erb)) * liveProj S
          = (liveProj S * (M + (Real.sqrt α : ℂ) • Ebr)) * (liveProj S * X * liveProj S) *
            ((M + (Real.sqrt α : ℂ) • Erb) * liveProj S) := by simp only [Matrix.mul_assoc]
        _ = M * (liveProj S * X * liveProj S) * M := by rw [h1, h2]
    have hFpart : S.pathProj .bot * ((M + (Real.sqrt α : ℂ) • Ebr) *
        (liveProj S * X * liveProj S) * (M + (Real.sqrt α : ℂ) • Erb)) * S.pathProj .bot =
        (α : ℂ) • (Ebr * X * Erb) := by
      have h1 : S.pathProj .bot * (M + (Real.sqrt α : ℂ) • Ebr) = (Real.sqrt α : ℂ) • Ebr := by
        rw [mul_add, Matrix.mul_smul, hFM, hFEbr, zero_add]
      have h2 : (M + (Real.sqrt α : ℂ) • Erb) * S.pathProj .bot = (Real.sqrt α : ℂ) • Erb := by
        rw [add_mul, Matrix.smul_mul, hMF, hErbF, zero_add]
      calc S.pathProj .bot * ((M + (Real.sqrt α : ℂ) • Ebr) *
              (liveProj S * X * liveProj S) * (M + (Real.sqrt α : ℂ) • Erb)) * S.pathProj .bot
          = (S.pathProj .bot * (M + (Real.sqrt α : ℂ) • Ebr)) * (liveProj S * X * liveProj S) *
            ((M + (Real.sqrt α : ℂ) • Erb) * S.pathProj .bot) := by simp only [Matrix.mul_assoc]
        _ = ((Real.sqrt α : ℂ) • Ebr) * (liveProj S * X * liveProj S) * ((Real.sqrt α : ℂ) • Erb) := by
              rw [h1, h2]
        _ = (α : ℂ) • ((Ebr * liveProj S) * X * (liveProj S * Erb)) := by
              rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
              simp only [Matrix.mul_assoc]
        _ = (α : ℂ) • (Ebr * X * Erb) := by rw [hEbrL, hLErb]
    have hUpart : S.unusedProj * ((M + (Real.sqrt α : ℂ) • Ebr) *
        (liveProj S * X * liveProj S) * (M + (Real.sqrt α : ℂ) • Erb)) * S.unusedProj = 0 := by
      have h1 : S.unusedProj * (M + (Real.sqrt α : ℂ) • Ebr) = 0 := by
        rw [mul_add, Matrix.mul_smul, hUM]
        dsimp only [Ebr, pathOp]
        rw [TC.Sectors.unusedProj_mul_coreOp, smul_zero, add_zero]
      calc S.unusedProj * ((M + (Real.sqrt α : ℂ) • Ebr) *
              (liveProj S * X * liveProj S) * (M + (Real.sqrt α : ℂ) • Erb)) * S.unusedProj
          = (S.unusedProj * (M + (Real.sqrt α : ℂ) • Ebr)) * (liveProj S * X * liveProj S) *
            (M + (Real.sqrt α : ℂ) • Erb) * S.unusedProj := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [hLpart, hFpart, hUpart, add_zero]
  -- Term 2: flag
  have hT2 : sectorDephase S (TD.unitaryConj (tapRotU S b α hα : CMatrix (Fin D))
      (S.pathProj .bot)) =
      (α : ℂ) • S.pathProj r + ((1 - α : ℝ) : ℂ) • S.pathProj .bot := by
    rw [TD.unitaryConj_apply]
    have hrot : (tapRotU S b α hα : CMatrix (Fin D)) * S.pathProj .bot *
        (tapRotU S b α hα : CMatrix (Fin D))ᴴ =
        ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) *
          ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr) := by
      calc (tapRotU S b α hα : CMatrix (Fin D)) * S.pathProj .bot *
            (tapRotU S b α hα : CMatrix (Fin D))ᴴ
          = ((tapRotU S b α hα : CMatrix (Fin D)) * S.pathProj .bot) *
            (S.pathProj .bot * (tapRotU S b α hα : CMatrix (Fin D))ᴴ) := by
              conv_lhs => rw [← TC.Sectors.pathProj_mul_pathProj_self S .bot]
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hRF, hFR]
    rw [hrot, sectorDephase_apply]
    have hLpart : liveProj S *
        (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) *
          ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr)) * liveProj S =
        (α : ℂ) • S.pathProj r := by
      have h1 : liveProj S * ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) =
          -((Real.sqrt α : ℂ) • Erb) := by
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, liveProj_mul_bot, hLErb, smul_zero, zero_sub]
      have h2 : ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr) * liveProj S =
          -((Real.sqrt α : ℂ) • Ebr) := by
        rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, bot_mul_liveProj, hEbrL, smul_zero, zero_sub]
      calc liveProj S *
            (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) *
              ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr)) * liveProj S
          = (liveProj S * ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb)) *
            (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr) * liveProj S) := by
              simp only [Matrix.mul_assoc]
        _ = (-((Real.sqrt α : ℂ) • Erb)) * (-((Real.sqrt α : ℂ) • Ebr)) := by rw [h1, h2]
        _ = (α : ℂ) • S.pathProj r := by
              rw [neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hErbEbr]
    have hFpart : S.pathProj .bot *
        (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) *
          ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr)) *
        S.pathProj .bot = ((1 - α : ℝ) : ℂ) • S.pathProj .bot := by
      have h1 : S.pathProj .bot * ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) =
          (Real.sqrt (1 - α) : ℂ) • S.pathProj .bot := by
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, TC.Sectors.pathProj_mul_pathProj_self,
          hFErb, smul_zero, sub_zero]
      have h2 : ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr) * S.pathProj .bot =
          (Real.sqrt (1 - α) : ℂ) • S.pathProj .bot := by
        rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, TC.Sectors.pathProj_mul_pathProj_self,
          hEbrF, smul_zero, sub_zero]
      calc S.pathProj .bot *
            (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) *
              ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr)) * S.pathProj .bot
          = (S.pathProj .bot * ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb)) *
            (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr) * S.pathProj .bot) := by
              simp only [Matrix.mul_assoc]
        _ = ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot) * ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot) := by
              rw [h1, h2]
        _ = ((1 - α : ℝ) : ℂ) • S.pathProj .bot := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, TC.Sectors.pathProj_mul_pathProj_self]
    have hUpart : S.unusedProj *
        (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) *
          ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr)) *
        S.unusedProj = 0 := by
      have h1 : S.unusedProj * ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) = 0 := by
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, TC.Sectors.unusedProj_mul_pathProj]
        dsimp only [Erb, pathOp]
        rw [TC.Sectors.unusedProj_mul_coreOp, smul_zero, smul_zero, sub_self]
      calc S.unusedProj *
            (((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb) *
              ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr)) * S.unusedProj
          = (S.unusedProj * ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Erb)) *
            ((Real.sqrt (1 - α) : ℂ) • S.pathProj .bot - (Real.sqrt α : ℂ) • Ebr) * S.unusedProj := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.zero_mul, Matrix.zero_mul]
    rw [hLpart, hFpart, hUpart, add_zero]
  -- Term 3: unused
  have hT3 : sectorDephase S (TD.unitaryConj (tapRotU S b α hα : CMatrix (Fin D))
      (S.unusedProj * X * S.unusedProj)) = S.unusedProj * X * S.unusedProj := by
    rw [TD.unitaryConj_apply]
    have hrot : (tapRotU S b α hα : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
        (tapRotU S b α hα : CMatrix (Fin D))ᴴ = S.unusedProj * X * S.unusedProj := by
      calc (tapRotU S b α hα : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
            (tapRotU S b α hα : CMatrix (Fin D))ᴴ
          = ((tapRotU S b α hα : CMatrix (Fin D)) * S.unusedProj) * X *
            (S.unusedProj * (tapRotU S b α hα : CMatrix (Fin D))ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = S.unusedProj * X * S.unusedProj := by rw [hRU, hUR]
    rw [hrot, sectorDephase_apply]
    simp only [← Matrix.mul_assoc, liveProj_mul_unused, TC.Sectors.pathProj_mul_unusedProj,
      TC.Sectors.unusedProj_mul_unusedProj, zero_mul, zero_add]
    rw [Matrix.mul_assoc, TC.Sectors.unusedProj_mul_unusedProj]
  rw [hT1, hT2, hT3]

end SectorOps

/-! ### Section 3: Low-regime active channel (`lowGo` and exact live/flag agreement) -/

section LowActive

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D)

/-- Sample space for the low-regime live unitary mixture: two contraction coins and a Pauli pad. -/
abbrev LowSample (k : ℕ) := (Bool × Bool) × LC.PIdx k

private theorem lowGoU_mem (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (s : LowSample k) :
    S.coreOp (Matrix.single .one .zero 1) 1 (LC.pauli s.2) +
        (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
          ((U.get h : CMatrix (TC.Dat k)) *
            ((L s.1.1 : CMatrix (TC.Dat k)) * (LC.pauli s.2)ᵀ * (R s.1.2 : CMatrix (TC.Dat k))))) +
        S.pathProj .bot + S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  let P := LC.pauli s.2
  let Q := (L s.1.1 : CMatrix (TC.Dat k)) * Pᵀ * (R s.1.2 : CMatrix (TC.Dat k))
  have hP : P * Pᴴ = 1 := by
    rw [(LC.pauli_isHermitian _).eq, LC.pauli_mul_self]
  have hQ : Q * Qᴴ = 1 := by
    have hL : (L s.1.1 : CMatrix (TC.Dat k)) * (L s.1.1 : CMatrix (TC.Dat k))ᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp (L s.1.1).2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hR : (R s.1.2 : CMatrix (TC.Dat k)) * (R s.1.2 : CMatrix (TC.Dat k))ᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp (R s.1.2).2
      rwa [Matrix.star_eq_conjTranspose] at h
    have hPt : Pᵀ * (Pᵀ)ᴴ = 1 := by
      rw [(LC.pauli_transpose_isHermitian _).eq, LC.pauli_transpose_mul_self]
    calc Q * Qᴴ
        = (L s.1.1 : CMatrix (TC.Dat k)) * Pᵀ *
            ((R s.1.2 : CMatrix (TC.Dat k)) * (R s.1.2 : CMatrix (TC.Dat k))ᴴ) *
            (Pᵀ)ᴴ * (L s.1.1 : CMatrix (TC.Dat k))ᴴ := by
            simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (L s.1.1 : CMatrix (TC.Dat k)) * (Pᵀ * (Pᵀ)ᴴ) * (L s.1.1 : CMatrix (TC.Dat k))ᴴ := by
            rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPt, Matrix.mul_one, hL]
  have hUQ : ∀ h : Fin 2, ((U.get h : CMatrix (TC.Dat k)) * Q) *
      ((U.get h : CMatrix (TC.Dat k)) * Q)ᴴ = 1 := by
    intro h
    have hU : (U.get h : CMatrix (TC.Dat k)) * (U.get h : CMatrix (TC.Dat k))ᴴ = 1 := by
      have hm := Matrix.mem_unitaryGroup_iff.mp (U.get h).2
      rwa [Matrix.star_eq_conjTranspose] at hm
    calc ((U.get h : CMatrix (TC.Dat k)) * Q) * ((U.get h : CMatrix (TC.Dat k)) * Q)ᴴ
        = (U.get h : CMatrix (TC.Dat k)) * (Q * Qᴴ) * (U.get h : CMatrix (TC.Dat k))ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, hU]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  change (S.coreOp (Matrix.single .one .zero 1) 1 P +
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
        ((U.get h : CMatrix (TC.Dat k)) * Q)) +
      S.pathProj .bot + S.unusedProj) * _ = 1
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_one,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj,
    add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, TC.Sectors.coreOp_mul_coreOp,
    TC.Sectors.coreOp_mul_unusedProj, TC.Sectors.unusedProj_mul_coreOp,
    TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_pathProj,
    TC.Sectors.unusedProj_mul_unusedProj, TC.Sectors.pathProj_mul_pathProj_self,
    Matrix.single_mul_single_same, mul_one, Matrix.one_mul]
  have hkill : ∀ (x y z w : TC.Path) (hyz : y ≠ z) (Q₁ Q₂ : CMatrix (Fin 2))
      (A₁ A₂ : CMatrix (TC.Dat k)),
      S.coreOp (Matrix.single x y 1 * Matrix.single z w 1) Q₁ A₁ = 0 := by
    intro x y z w hyz Q₁ Q₂ A₁ A₂
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hyz, TC.Sectors.coreOp_zero_left]
  simp only [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
    TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, add_zero, zero_add]
  have hret :
      ∑ h' : Fin 2, ∑ h : Fin 2,
        S.coreOp (Matrix.single .zero .zero 1)
          (Matrix.single h h 1 * Matrix.single h' h' 1)
          ((U.get h : CMatrix (TC.Dat k)) * Q * ((U.get h' : CMatrix (TC.Dat k)) * Q)ᴴ) =
      S.pathProj .zero := by
    rw [Finset.sum_comm]
    have hdiag : ∀ h : Fin 2,
        ∑ h' : Fin 2,
          S.coreOp (Matrix.single .zero .zero 1)
            (Matrix.single h h 1 * Matrix.single h' h' 1)
            ((U.get h : CMatrix (TC.Dat k)) * Q * ((U.get h' : CMatrix (TC.Dat k)) * Q)ᴴ) =
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := by
      intro h
      rw [Finset.sum_eq_single h]
      · rw [Matrix.single_mul_single_same, mul_one, hUQ h]
      · intro h' _ hh'
        rw [Matrix.single_mul_single_of_ne _ _ _ _ hh'.symm, TC.Sectors.coreOp_zero_mid]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hdiag]
    rw [Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid]
    have h1 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1]
    rfl
  rw [hret]
  have hP' : P * (LC.pauli s.2)ᴴ = 1 := hP
  rw [hP']
  have h11 : S.coreOp (Matrix.single .one .one 1) 1 1 = S.pathProj .one := rfl
  have hbb : S.coreOp (Matrix.single .bot .bot 1) 1 1 = S.pathProj .bot := rfl
  rw [h11, hbb, add_comm (S.pathProj .one) (S.pathProj .zero)]
  exact S.pathProj_three_add_unusedProj

/-- One unitary in the low-regime live ensemble. -/
def lowGoU (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (s : LowSample k) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨S.coreOp (Matrix.single .one .zero 1) 1 (LC.pauli s.2) +
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
        ((U.get h : CMatrix (TC.Dat k)) *
          ((L s.1.1 : CMatrix (TC.Dat k)) * (LC.pauli s.2)ᵀ * (R s.1.2 : CMatrix (TC.Dat k))))) +
      S.pathProj .bot + S.unusedProj,
    lowGoU_mem S L R U s⟩

/-- Low-regime live path-swapping mixed-unitary channel. -/
def lowGo (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k)) : MatrixMap (Fin D) (Fin D) :=
  uniformMix (lowGoU S L R U)

theorem lowGo_isMixedUnitary (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k)) :
    TD.IsMixedUnitary (lowGo S L R U) :=
  isMixedUnitary_uniformMix (lowGoU S L R U)

private theorem lowGoU_mul_bot (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (s : LowSample k) :
    (lowGoU S L R U s : CMatrix (Fin D)) * S.pathProj .bot = S.pathProj .bot := by
  simp only [lowGoU, add_mul, Finset.sum_mul, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
    TC.Sectors.unusedProj_mul_coreOp, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
    TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, mul_one, add_zero, zero_add]

private theorem lowGoU_mul_unused (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k))
    (s : LowSample k) :
    (lowGoU S L R U s : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
  simp only [lowGoU, add_mul, Finset.sum_mul, TC.Sectors.coreOp_mul_unusedProj,
    TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_unusedProj,
    Finset.sum_const_zero, zero_add]

theorem lowGo_bot (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k)) (X : CMatrix (Fin D)) :
    lowGo S L R U (S.pathProj .bot * X * S.pathProj .bot) = S.pathProj .bot * X * S.pathProj .bot := by
  rw [lowGo, uniformMix_apply]
  have hterm : ∀ s : LowSample k,
      (lowGoU S L R U s : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
        (lowGoU S L R U s : CMatrix (Fin D))ᴴ = S.pathProj .bot * X * S.pathProj .bot := by
    intro s
    have hR : S.pathProj .bot * (lowGoU S L R U s : CMatrix (Fin D))ᴴ = S.pathProj .bot := by
      have h := congrArg Matrix.conjTranspose (lowGoU_mul_bot S L R U s)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj] using h
    calc (lowGoU S L R U s : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
          (lowGoU S L R U s : CMatrix (Fin D))ᴴ
        = ((lowGoU S L R U s : CMatrix (Fin D)) * S.pathProj .bot) * X *
          (S.pathProj .bot * (lowGoU S L R U s : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = S.pathProj .bot * X * S.pathProj .bot := by rw [lowGoU_mul_bot, hR]
  simp_rw [hterm]
  have hne : (Fintype.card (LowSample k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem lowGo_unused (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k)) (X : CMatrix (Fin D)) :
    lowGo S L R U (S.unusedProj * X * S.unusedProj) = S.unusedProj * X * S.unusedProj := by
  rw [lowGo, uniformMix_apply]
  have hterm : ∀ s : LowSample k,
      (lowGoU S L R U s : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
        (lowGoU S L R U s : CMatrix (Fin D))ᴴ = S.unusedProj * X * S.unusedProj := by
    intro s
    have hR : S.unusedProj * (lowGoU S L R U s : CMatrix (Fin D))ᴴ = S.unusedProj := by
      have h := congrArg Matrix.conjTranspose (lowGoU_mul_unused S L R U s)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_unusedProj] using h
    calc (lowGoU S L R U s : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
          (lowGoU S L R U s : CMatrix (Fin D))ᴴ
        = ((lowGoU S L R U s : CMatrix (Fin D)) * S.unusedProj) * X *
          (S.unusedProj * (lowGoU S L R U s : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = S.unusedProj * X * S.unusedProj := by rw [lowGoU_mul_unused, hR]
  simp_rw [hterm]
  have hne : (Fintype.card (LowSample k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem lowGo_pathProj_one (L R : Bool → LC.U (TC.Dat k)) (U : LC.Pair (TC.Dat k)) :
    lowGo S L R U (S.pathProj .one) = S.pathProj .zero := by
  rw [lowGo, uniformMix_apply]
  have hterm : ∀ s : LowSample k,
      (lowGoU S L R U s : CMatrix (Fin D)) * S.pathProj .one *
        (lowGoU S L R U s : CMatrix (Fin D))ᴴ = S.pathProj .zero := by
    intro s
    let Q := (L s.1.1 : CMatrix (TC.Dat k)) * (LC.pauli s.2)ᵀ * (R s.1.2 : CMatrix (TC.Dat k))
    have hQ : Q * Qᴴ = 1 := by
      have hL : (L s.1.1 : CMatrix (TC.Dat k)) * (L s.1.1 : CMatrix (TC.Dat k))ᴴ = 1 := by
        have h := Matrix.mem_unitaryGroup_iff.mp (L s.1.1).2
        rwa [Matrix.star_eq_conjTranspose] at h
      have hR : (R s.1.2 : CMatrix (TC.Dat k)) * (R s.1.2 : CMatrix (TC.Dat k))ᴴ = 1 := by
        have h := Matrix.mem_unitaryGroup_iff.mp (R s.1.2).2
        rwa [Matrix.star_eq_conjTranspose] at h
      have hPt : (LC.pauli s.2)ᵀ * ((LC.pauli s.2)ᵀ)ᴴ = 1 := by
        rw [(LC.pauli_transpose_isHermitian _).eq, LC.pauli_transpose_mul_self]
      calc Q * Qᴴ
          = (L s.1.1 : CMatrix (TC.Dat k)) * (LC.pauli s.2)ᵀ *
              ((R s.1.2 : CMatrix (TC.Dat k)) * (R s.1.2 : CMatrix (TC.Dat k))ᴴ) *
              ((LC.pauli s.2)ᵀ)ᴴ * (L s.1.1 : CMatrix (TC.Dat k))ᴴ := by
              simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (L s.1.1 : CMatrix (TC.Dat k)) * ((LC.pauli s.2)ᵀ * ((LC.pauli s.2)ᵀ)ᴴ) *
              (L s.1.1 : CMatrix (TC.Dat k))ᴴ := by
              rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPt, Matrix.mul_one, hL]
    have hmul : (lowGoU S L R U s : CMatrix (Fin D)) * S.pathProj .one =
        ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
          ((U.get h : CMatrix (TC.Dat k)) * Q) := by
      simp only [lowGoU, add_mul, Finset.sum_mul, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
        TC.Sectors.unusedProj_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
        TC.Sectors.coreOp_zero_left, mul_one, zero_add, add_zero, Q]
    have hmulR : S.pathProj .one * (lowGoU S L R U s : CMatrix (Fin D))ᴴ =
        ∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single h h 1)
          ((U.get h : CMatrix (TC.Dat k)) * Q)ᴴ := by
      have h := congrArg Matrix.conjTranspose hmul
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj,
        Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
        Matrix.conjTranspose_single] using h
    calc (lowGoU S L R U s : CMatrix (Fin D)) * S.pathProj .one *
          (lowGoU S L R U s : CMatrix (Fin D))ᴴ
        = ((lowGoU S L R U s : CMatrix (Fin D)) * S.pathProj .one) *
          (S.pathProj .one * (lowGoU S L R U s : CMatrix (Fin D))ᴴ) := by
            conv_lhs => rw [← TC.Sectors.pathProj_mul_pathProj_self S .one]
            simp only [Matrix.mul_assoc]
      _ = ∑ h : Fin 2, ∑ h' : Fin 2,
          S.coreOp (Matrix.single .zero .zero 1)
            (Matrix.single h h 1 * Matrix.single h' h' 1)
            ((U.get h : CMatrix (TC.Dat k)) * Q * ((U.get h' : CMatrix (TC.Dat k)) * Q)ᴴ) := by
            rw [hmul, hmulR, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h' _ => ?_
            simp only [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
      _ = S.pathProj .zero := by
            have hdiag : ∀ h : Fin 2,
                ∑ h' : Fin 2,
                  S.coreOp (Matrix.single .zero .zero 1)
                    (Matrix.single h h 1 * Matrix.single h' h' 1)
                    ((U.get h : CMatrix (TC.Dat k)) * Q * ((U.get h' : CMatrix (TC.Dat k)) * Q)ᴴ) =
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := by
              intro h
              rw [Finset.sum_eq_single h]
              · rw [Matrix.single_mul_single_same, mul_one]
                have hU : (U.get h : CMatrix (TC.Dat k)) * (U.get h : CMatrix (TC.Dat k))ᴴ = 1 := by
                  have hm := Matrix.mem_unitaryGroup_iff.mp (U.get h).2
                  rwa [Matrix.star_eq_conjTranspose] at hm
                have hUQ : (U.get h : CMatrix (TC.Dat k)) * Q *
                    ((U.get h : CMatrix (TC.Dat k)) * Q)ᴴ = 1 := by
                  calc _ = (U.get h : CMatrix (TC.Dat k)) * (Q * Qᴴ) *
                        (U.get h : CMatrix (TC.Dat k))ᴴ := by
                        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                    _ = 1 := by rw [hQ, Matrix.mul_one, hU]
                rw [hUQ]
              · intro h' _ hh'
                rw [Matrix.single_mul_single_of_ne _ _ _ _ hh'.symm, TC.Sectors.coreOp_zero_mid]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            simp_rw [hdiag]
            rw [Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid]
            have h1 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
                Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = 1 := by
              ext i j; fin_cases i <;> fin_cases j <;> simp
            rw [h1]; rfl
  simp_rw [hterm]
  have hne : (Fintype.card (LowSample k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

private theorem sum_single_eq_mat (A : CMatrix (TC.Dat k)) :
    ∑ u : TC.Dat k, ∑ a : TC.Dat k, A a u • Matrix.single a u (1 : ℂ) = A := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro u _ hu
    exact Finset.sum_eq_zero fun a _ => by simp [hu]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact agreement between `lowGo` on the attenuated live block and the live output of `LC.box1`. -/
theorem lowGo_live_eq {p η : ℝ} (_hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Xh Zh : LC.U (TC.Dat k ⊕ κ)) (U : LC.Pair (TC.Dat k))
    (L R : Bool → LC.U (TC.Dat k))
    (hL : (1 / 2 : ℂ) • ∑ b : Bool, (L b : CMatrix (TC.Dat k)) = (η : ℂ) • TC.block Xh)
    (hR : (1 / 2 : ℂ) • ∑ b : Bool, (R b : CMatrix (TC.Dat k)) = (TC.block Zh)ᴴ)
    (ρ : CMatrix (Fin D)) :
    let Mp := S.pathProj .zero + (Real.sqrt p : ℂ) • S.pathProj .one
    lowGo S L R U (Mp * (liveProj S * ρ * liveProj S) * Mp) =
      liveProj S *
        MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 Xh Zh U).iso) (liveProj S * ρ * liveProj S) *
        liveProj S := by
  intro Mp
  let box := LC.box1 S p η 1 Xh Zh U
  -- Coefficients on live branches `(Dat × Dat) ⊕ (Dat × Dat)`
  let β := (TC.Dat k × TC.Dat k) ⊕ (TC.Dat k × TC.Dat k)
  let B : β → CMatrix (Fin D) := Sum.elim (fun p => box.B (.out p.1 p.2))
    (fun p => box.B (.ret p.1 p.2))
  let outCoef : TC.Dat k × TC.Dat k → LowSample k → ℂ := fun p s => pauliPad s.2 p.1 p.2
  let retCoef : TC.Dat k × TC.Dat k → LowSample k → ℂ := fun p s =>
    ((L s.1.1 : CMatrix (TC.Dat k)) * pauliPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) p.2 p.1
  let F : β → LowSample k → ℂ := Sum.elim outCoef retCoef
  -- Verify `(lowGoU s) * Mp = ∑ b : β, F b s • B b`
  have hK : ∀ s : LowSample k,
      (lowGoU S L R U s : CMatrix (Fin D)) * Mp = ∑ b : β, F b s • B b := by
    intro s
    have hsqrt : (Real.sqrt (2 ^ k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hout_sum : ∑ p : TC.Dat k × TC.Dat k, outCoef p s • box.B (.out p.1 p.2) =
        S.coreOp (Matrix.single .one .zero 1) 1 (LC.pauli s.2) := by
      rw [Fintype.sum_prod_type]
      have ht : ∀ j v : TC.Dat k, outCoef (j, v) s • box.B (.out j v) =
          S.coreOp (Matrix.single .one .zero 1) 1 (LC.pauli s.2 v j • Matrix.single v j 1) := by
        intro j v
        simp only [outCoef, pauliPad, box, LC.box1, Real.sqrt_one, Complex.ofReal_one, one_mul,
          Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, smul_smul,
          TC.Sectors.coreOp_smul_right]
        congr 1
        rw [mul_comm _ (Real.sqrt (2 ^ k) : ℂ)⁻¹, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
      simp_rw [ht, ← LC.LCFamily1Aux.coreOp_sum_right]
      congr 1
      exact sum_single_eq_mat (LC.pauli s.2)
    have hret_sum : ∑ p : TC.Dat k × TC.Dat k, retCoef p s • box.B (.ret p.1 p.2) =
        (Real.sqrt p : ℂ) • ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1)
          (Matrix.single h h 1)
          ((U.get h : CMatrix (TC.Dat k)) *
            ((L s.1.1 : CMatrix (TC.Dat k)) * (LC.pauli s.2)ᵀ *
              (R s.1.2 : CMatrix (TC.Dat k)))) := by
      let Q := (L s.1.1 : CMatrix (TC.Dat k)) * (LC.pauli s.2)ᵀ * (R s.1.2 : CMatrix (TC.Dat k))
      rw [Fintype.sum_prod_type]
      have ht : ∀ u a : TC.Dat k, retCoef (u, a) s • box.B (.ret u a) =
          (Real.sqrt p : ℂ) • ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1)
            (Matrix.single h h 1)
            ((U.get h : CMatrix (TC.Dat k)) * (Q a u • Matrix.single a u 1)) := by
        intro u a
        have hrc : retCoef (u, a) s = (Real.sqrt (2 ^ k) : ℂ) * Q a u := by
          simp only [retCoef, pauliPad, Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
            smul_eq_mul]
        rw [hrc]
        simp only [box, LC.box1, Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Matrix.mul_smul, TC.Sectors.coreOp_smul_right, smul_smul]
        congr 1
        have hmul : (Real.sqrt (2 ^ k) : ℂ) * Q a u *
            ((Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) = (Real.sqrt p : ℂ) * Q a u := by
          field_simp [hsqrt]
        exact hmul
      simp_rw [ht, ← Finset.smul_sum]
      congr 1
      rw [sum_sum_sum_pull]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp_rw [← LC.LCFamily1Aux.coreOp_sum_right, ← Finset.mul_sum]
      rw [sum_single_eq_mat Q]
    rw [Fintype.sum_sum_type]
    change (lowGoU S L R U s : CMatrix (Fin D)) * Mp =
      (∑ p : TC.Dat k × TC.Dat k, outCoef p s • box.B (.out p.1 p.2)) +
      (∑ p : TC.Dat k × TC.Dat k, retCoef p s • box.B (.ret p.1 p.2))
    rw [hout_sum, hret_sum]
    simp only [lowGoU, Mp, mul_add, add_mul, Matrix.mul_smul, Finset.sum_mul,
      TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, TC.Sectors.unusedProj_mul_coreOp,
      Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, mul_one,
      smul_zero, add_zero, zero_add, Finset.smul_sum]
  -- Second moments of F match box.gram on out/ret
  have hmeanL : ∀ a j : TC.Dat k,
      av (fun b : Bool => (L b : CMatrix (TC.Dat k)) a j) = ((η : ℂ) • TC.block Xh) a j := by
    intro a j
    rw [← hL]
    simp [av]
  have hmeanR : ∀ v u : TC.Dat k,
      av (fun b : Bool => (R b : CMatrix (TC.Dat k)) v u) = (TC.block Zh)ᴴ v u := by
    intro v u
    rw [← hR]
    simp [av]
  have hmom_oo : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (outCoef p s) * outCoef q s) =
        box.gram (.out p.1 p.2) (.out q.1 q.2) := by
    intro ⟨j, v⟩ ⟨j', v'⟩
    change av (fun s : LowSample k => star (pauliPad s.2 j v) * pauliPad s.2 j' v') = _
    rw [av_prod]
    dsimp only
    rw [av_const, pauliPad_moment]
    simp [box, LC.box1, LC.envP_orthonormal hη]
  have hmom_rr : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (retCoef p s) * retCoef q s) =
        box.gram (.ret p.1 p.2) (.ret q.1 q.2) := by
    intro ⟨u, a⟩ ⟨u', a'⟩
    change av (fun s : LowSample k =>
      star (((L s.1.1 : CMatrix (TC.Dat k)) * pauliPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) a u) *
      ((L s.1.1 : CMatrix (TC.Dat k)) * pauliPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) a' u') = _
    rw [av_prod]
    dsimp only
    simp_rw [rotate_rotate pauliPad pauliPad_moment]
    rw [av_const]
    simp only [and_comm]
    simp [box, LC.box1, LC.envC_orthonormal hη]
  have hmom_or : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (outCoef p s) * retCoef q s) =
        box.gram (.out p.1 p.2) (.ret q.1 q.2) := by
    intro ⟨j, v⟩ ⟨u, a⟩
    change av (fun s : LowSample k =>
      star (pauliPad s.2 j v) *
        ((L s.1.1 : CMatrix (TC.Dat k)) * pauliPad s.2 * (R s.1.2 : CMatrix (TC.Dat k))) a u) = _
    rw [av_prod]
    dsimp only
    simp_rw [cross_rotate pauliPad pauliPad_moment]
    rw [av_prod]
    dsimp only
    simp_rw [av_smul]
    rw [av_mul, hmeanL, hmeanR]
    simp [box, LC.box1, LC.inner_envP_envC hη.1, Matrix.conjTranspose_apply]
  have hmom_ro : ∀ p q : TC.Dat k × TC.Dat k,
      av (fun s : LowSample k => star (retCoef p s) * outCoef q s) =
        box.gram (.ret p.1 p.2) (.out q.1 q.2) := by
    intro p q
    rw [av_conj_sym, hmom_or]
    simp only [TC.EnvBox.gram_apply, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- Evaluate LHS via av_sandwich_eq_gram
  have hMp_adj : Mpᴴ = Mp := by
    simp [Mp]
  have hLHS : lowGo S L R U (Mp * (liveProj S * ρ * liveProj S) * Mp) =
      ∑ b : β, ∑ c : β, av (fun s => star (F c s) * F b s) •
        (B b * (liveProj S * ρ * liveProj S) * (B c)ᴴ) := by
    rw [lowGo, uniformMix_apply]
    have hmul : ∀ s : LowSample k,
        (lowGoU S L R U s : CMatrix (Fin D)) * (Mp * (liveProj S * ρ * liveProj S) * Mp) *
          (lowGoU S L R U s : CMatrix (Fin D))ᴴ =
        ((lowGoU S L R U s : CMatrix (Fin D)) * Mp) * (liveProj S * ρ * liveProj S) *
          ((lowGoU S L R U s : CMatrix (Fin D)) * Mp)ᴴ := by
      intro s
      simp only [Matrix.conjTranspose_mul, hMp_adj, Matrix.mul_assoc]
    simp_rw [hmul]
    exact av_sandwich_eq_gram (fun s => (lowGoU S L R U s : CMatrix (Fin D)) * Mp) B F hK _
  -- Evaluate RHS via TC.EnvBox.channel_eq_gram and Br1.sum_univ
  have hliveB : ∀ b : LC.Br1 k,
      liveProj S * box.B b = match b with
        | .out j v => box.B (.out j v)
        | .ret u a => box.B (.ret u a)
        | _ => 0 := by
    intro b
    cases b with
    | out j v =>
      simp only [box, LC.box1, Matrix.mul_smul, liveProj, TC.Sectors.pathProj, add_mul,
        TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
        TC.Sectors.coreOp_zero_left, mul_one, Matrix.one_mul, smul_zero, zero_add]
    | ret u a =>
      simp only [box, LC.box1, Matrix.mul_smul, Finset.mul_sum, liveProj, TC.Sectors.pathProj,
        add_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
        TC.Sectors.coreOp_zero_left, mul_one, Matrix.one_mul, Finset.sum_const_zero, smul_zero,
        add_zero]
    | fail u =>
      simp only [box, LC.box1, Matrix.mul_smul, liveProj, TC.Sectors.pathProj, add_mul,
        TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
        TC.Sectors.coreOp_zero_left, add_zero, smul_zero]
    | idle => simp [box, LC.box1]
    | bot => simp [box, LC.box1, liveProj_mul_bot]
    | unused => simp [box, LC.box1, liveProj_mul_unused]
  have hRHS : liveProj S *
        MatrixMap.ofKraus (TC.krausOf box.iso) (liveProj S * ρ * liveProj S) * liveProj S =
      ∑ b : β, ∑ c : β, av (fun s => star (F c s) * F b s) •
        (B b * (liveProj S * ρ * liveProj S) * (B c)ᴴ) := by
    rw [TC.EnvBox.krausOf_iso, TC.EnvBox.channel_eq_gram, TC.gramMap_apply,
      Finset.mul_sum, Finset.sum_mul]
    have hpush : ∀ b : LC.Br1 k,
        liveProj S * (∑ c : LC.Br1 k, box.gram c b • (box.B b * (liveProj S * ρ * liveProj S) *
          (box.B c)ᴴ)) * liveProj S =
        ∑ c : LC.Br1 k, box.gram c b •
          ((liveProj S * box.B b) * (liveProj S * ρ * liveProj S) * (liveProj S * box.B c)ᴴ) := by
      intro b
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, conjTranspose_liveProj]
      simp only [Matrix.mul_assoc]
    simp_rw [hpush]
    simp only [LC.Br1.sum_univ, hliveB, zero_mul, Matrix.conjTranspose_zero, mul_zero,
      smul_zero, Finset.sum_const_zero, add_zero]
    dsimp only [β]
    simp only [F, B, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      hmom_oo, hmom_rr, hmom_or, hmom_ro]
  rw [hLHS, hRHS]

/-- Exact agreement between `flagDataErase` on the diverted path-1 block and the erased flag
output of `LC.box1`. -/
theorem lowFail_erase_eq {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (_hη : η ∈ Set.Icc (0 : ℝ) 1)
    (Xh Zh : LC.U (TC.Dat k ⊕ κ)) (U : LC.Pair (TC.Dat k)) (ρ : CMatrix (Fin D)) :
    let Ebr := pathOp S (Matrix.single .bot .one 1)
    let Erb := pathOp S (Matrix.single .one .bot 1)
    let Y := MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 Xh Zh U).iso)
      (liveProj S * ρ * liveProj S)
    flagDataErase S (((1 - p : ℝ) : ℂ) • (Ebr * ρ * Erb)) =
      ((2 : ℂ) ^ k)⁻¹ • S.coreOp (Matrix.single .bot .bot 1)
        (Matrix.of fun h g => ∑ u : TC.Dat k, Y (S.lvl .bot h u) (S.lvl .bot g u)) 1 := by
  intro Ebr Erb Y
  let box := LC.box1 S p η 1 Xh Zh U
  have hEproj : S.pathProj .bot * (Ebr * ρ * Erb) * S.pathProj .bot = Ebr * ρ * Erb := by
    have h1 : S.pathProj .bot * Ebr = Ebr := by simp [Ebr, pathOp, TC.Sectors.pathProj]
    have h2 : Erb * S.pathProj .bot = Erb := by simp [Erb, pathOp, TC.Sectors.pathProj]
    calc S.pathProj .bot * (Ebr * ρ * Erb) * S.pathProj .bot
        = (S.pathProj .bot * Ebr) * ρ * (Erb * S.pathProj .bot) := by simp only [Matrix.mul_assoc]
      _ = Ebr * ρ * Erb := by rw [h1, h2]
  rw [map_smul, ← hEproj, flagDataErase_bot, smul_comm, ← TC.Sectors.coreOp_smul_mid]
  congr 2
  -- Compute Y on (S.lvl .bot h w, S.lvl .bot g w)
  have hbotB : ∀ b : LC.Br1 k,
      S.pathProj .bot * box.B b * liveProj S = match b with
        | .fail u => box.B (.fail u)
        | _ => 0 := by
    intro b
    cases b with
    | out j v =>
      simp only [box, LC.box1, Matrix.mul_smul, TC.Sectors.pathProj,
        TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
        TC.Sectors.coreOp_zero_left, smul_zero, zero_mul]
    | ret u a =>
      simp only [box, LC.box1, Matrix.mul_smul, Finset.mul_sum,
        TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
        TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, smul_zero, zero_mul]
    | fail u =>
      have h1 : S.pathProj .bot * S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) =
          S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) := by
        simp [TC.Sectors.pathProj]
      have h2 : S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) * liveProj S =
          S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) := by
        simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_same,
          Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
          TC.Sectors.coreOp_zero_left, mul_one, zero_add]
      simp only [box, LC.box1, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
    | idle => simp [box, LC.box1]
    | bot => simp [box, LC.box1, bot_mul_liveProj]
    | unused => simp [box, LC.box1]
  have hYbot : S.pathProj .bot * Y * S.pathProj .bot =
      ((1 - p : ℝ) : ℂ) • ∑ u : TC.Dat k,
        S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) * ρ *
          S.coreOp (Matrix.single .one .bot 1) 1 (Matrix.single u 0 1) := by
    change S.pathProj .bot *
        MatrixMap.ofKraus (TC.krausOf box.iso) (liveProj S * ρ * liveProj S) *
        S.pathProj .bot = _
    rw [TC.EnvBox.krausOf_iso, TC.EnvBox.channel_eq_gram, TC.gramMap_apply,
      Finset.mul_sum, Finset.sum_mul]
    have hpush : ∀ b : LC.Br1 k,
        S.pathProj .bot * (∑ c : LC.Br1 k, box.gram c b •
          (box.B b * (liveProj S * ρ * liveProj S) * (box.B c)ᴴ)) * S.pathProj .bot =
        ∑ c : LC.Br1 k, box.gram c b •
          ((S.pathProj .bot * box.B b * liveProj S) * ρ *
            (S.pathProj .bot * box.B c * liveProj S)ᴴ) := by
      intro b
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        conjTranspose_liveProj, TC.Sectors.conjTranspose_pathProj]
      simp only [Matrix.mul_assoc]
    simp_rw [hpush, LC.Br1.sum_univ, hbotB, zero_mul, Matrix.conjTranspose_zero, mul_zero,
      smul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have hgram : ∀ u u' : TC.Dat k, box.gram (.fail u') (.fail u) = if u' = u then 1 else 0 := by
      intro u u'
      simp [box, LC.box1, TC.EnvBox.gram_apply, Pi.single_apply, eq_comm]
    simp_rw [hgram]
    have hcollapse : ∀ u : TC.Dat k,
        (∑ u' : TC.Dat k, (if u' = u then (1 : ℂ) else 0) •
          (box.B (.fail u) * ρ * (box.B (.fail u'))ᴴ)) =
        ((1 - p : ℝ) : ℂ) •
          (S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) * ρ *
            S.coreOp (Matrix.single .one .bot 1) 1 (Matrix.single u 0 1)) := by
      intro u
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, one_smul, box, LC.box1, Real.sqrt_one, Complex.ofReal_one, one_mul,
          Matrix.conjTranspose_smul, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
          star_one, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (sub_nonneg.mpr hp.2)]
      · intro u' _ hu'; simp [hu']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hcollapse, ← Finset.smul_sum, Finset.sum_const_zero, zero_add]
  ext h g
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hLHS_e : ∀ u : TC.Dat k,
      (Ebr * ρ * Erb) (S.lvl .bot h u) (S.lvl .bot g u) = ρ (S.lvl .one h u) (S.lvl .one g u) := by
    intro u
    rw [Matrix.mul_apply, S.sum_eq]
    simp only [Ebr, Erb, pathOp, TC.Sectors.coreOp_apply_unusedLvl_left, mul_zero,
      Finset.sum_const_zero, add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl,
      Matrix.single_apply, reduceCtorEq, false_and, ↓reduceIte, zero_mul, zero_add,
      add_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single g]
    · rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, mul_one]
        rw [Matrix.mul_apply, S.sum_eq]
        simp only [TC.Sectors.coreOp_apply_unusedLvl_right, zero_mul, Finset.sum_const_zero,
          add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
          reduceCtorEq, and_false, ↓reduceIte, zero_add, add_zero,
          Matrix.one_apply]
        rw [Finset.sum_eq_single h]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hv; simp [Ne.symm hv]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro h' _ hh'
          exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hh']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro v _ hv; simp [hv]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro h' _ hh'
      exact Finset.sum_eq_zero fun v _ => by simp [hh']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hRHS_e : ∀ w : TC.Dat k,
      Y (S.lvl .bot h w) (S.lvl .bot g w) =
        (S.pathProj .bot * Y * S.pathProj .bot) (S.lvl .bot h w) (S.lvl .bot g w) := by
    intro w
    simp [mul_pathProj_apply, pathProj_mul_apply]
  have hfail_e : ∀ (u w : TC.Dat k),
      (S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) * ρ *
        S.coreOp (Matrix.single .one .bot 1) 1 (Matrix.single u 0 1))
        (S.lvl .bot h w) (S.lvl .bot g w) =
      if w = 0 then ρ (S.lvl .one h u) (S.lvl .one g u) else 0 := by
    intro u w
    rw [Matrix.mul_apply, S.sum_eq]
    simp only [TC.Sectors.coreOp_apply_unusedLvl_left, mul_zero, Finset.sum_const_zero,
      add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
      reduceCtorEq, false_and, ↓reduceIte, zero_mul, zero_add, add_zero,
      Matrix.one_apply]
    by_cases hw : w = 0
    · subst hw
      rw [if_pos rfl, Finset.sum_eq_single g]
      · rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte, and_self, mul_one]
          rw [Matrix.mul_apply, S.sum_eq]
          simp only [TC.Sectors.coreOp_apply_unusedLvl_right, zero_mul, Finset.sum_const_zero,
            add_zero, TC.Path.sum_univ, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
            reduceCtorEq, and_false, ↓reduceIte, zero_add, add_zero,
            Matrix.one_apply]
          rw [Finset.sum_eq_single h]
          · rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hv; simp [Ne.symm hv]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro h' _ hh'
            exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hh']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro v _ hv; simp [Ne.symm hv]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro h' _ hh'
        exact Finset.sum_eq_zero fun v _ => by simp [hh']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [if_neg hw]
      refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun v _ => ?_
      simp [Ne.symm hw]
  simp_rw [hLHS_e, hRHS_e, hYbot, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hfail_e]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (0 : TC.Dat k)]
  · simp
  · intro w _ hw; simp [hw]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end LowActive

/-! ### Section 4: High-regime active channels (`highGoA`, `markMap`, `boxB2_isMixedUnitary`) -/

section HighActive

variable {k D : ℕ} (S : TC.Sectors k D)

/-- One-qubit Pauli `X = !![0, 1; 1, 0]`. -/
def pauliX2 : CMatrix (Fin 2) := !![0, 1; 1, 0]

theorem pauliX2_conjTranspose : (pauliX2 : CMatrix (Fin 2))ᴴ = pauliX2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2]

theorem pauliX2_mul_self : (pauliX2 : CMatrix (Fin 2)) * pauliX2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem fin2_add_cancel_r (h h' f : Fin 2) : h + f = h' + f ↔ h = h' := by
  fin_cases h <;> fin_cases h' <;> fin_cases f <;> decide

private theorem sum_single_add_f (f : Fin 2) :
    ∑ h : Fin 2, Matrix.single (h + f) (h + f) (1 : ℂ) = 1 := by
  ext i j; fin_cases f <;> fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- Helper for a unitary flipping `h` by `f` on both live paths with controlled data unitaries. -/
private theorem highFlipPath_mem (f : Fin 2) (A B : Fin 2 → CMatrix (TC.Dat k))
    (hA : ∀ h, A h * (A h)ᴴ = 1) (hB : ∀ h, B h * (B h)ᴴ = 1)
    (s t : Bool) :
    (∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1) (A h)) +
        (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1) (B h)) +
        signPhase s • S.pathProj .bot + signPhase t • S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj, star_signPhase,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, signPhase_mul_self, one_smul,
    Finset.sum_mul, Finset.mul_sum, TC.Sectors.coreOp_mul_coreOp,
    TC.Sectors.coreOp_mul_unusedProj, TC.Sectors.unusedProj_mul_coreOp,
    TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_pathProj,
    TC.Sectors.unusedProj_mul_unusedProj, TC.Sectors.pathProj_mul_pathProj_self,
    Matrix.single_mul_single_same, mul_one, smul_zero]
  simp only [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
    TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, smul_zero, add_zero, zero_add]
  have hsum : ∀ (x : TC.Path) (M : Fin 2 → CMatrix (TC.Dat k)), (∀ h, M h * (M h)ᴴ = 1) →
      ∑ h' : Fin 2, ∑ h : Fin 2,
        S.coreOp (Matrix.single x x 1)
          (Matrix.single (h + f) h 1 * Matrix.single h' (h' + f) 1) (M h * (M h')ᴴ) =
      S.pathProj x := by
    intro x M hM
    rw [Finset.sum_comm]
    have hdiag : ∀ h : Fin 2,
        ∑ h' : Fin 2,
          S.coreOp (Matrix.single x x 1)
            (Matrix.single (h + f) h 1 * Matrix.single h' (h' + f) 1) (M h * (M h')ᴴ) =
        S.coreOp (Matrix.single x x 1) (Matrix.single (h + f) (h + f) 1) 1 := by
      intro h
      rw [Finset.sum_eq_single h]
      · rw [Matrix.single_mul_single_same, mul_one, hM h]
      · intro h' _ hh'
        rw [Matrix.single_mul_single_of_ne _ _ _ _ hh'.symm, TC.Sectors.coreOp_zero_mid]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hdiag]
    rw [← LC.LCFamily1Aux.coreOp_sum_mid, sum_single_add_f]
    rfl
  rw [hsum .one A hA, hsum .zero B hB, add_comm (S.pathProj .one) (S.pathProj .zero)]
  exact S.pathProj_three_add_unusedProj

/-! #### High box B is mixed-unitary (`boxB2_isMixedUnitary`) -/

/-- Mixed-unitary certificate for `LC.boxB2 S θ`. -/
theorem boxB2_isMixedUnitary (θ : LC.Theta2 k) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (LC.boxB2 S θ))) := by
  change TD.IsMixedUnitary (MatrixMap.ofKraus (LC.boxB2Env S θ).kraus)
  let ι := (Fin 2 × LC.PIdx k) × (Bool × Bool)
  let F : LC.Lab2 k → ι → ℂ := fun b i =>
    match b with
    | .ord f u v => if f = i.1.1 then (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli i.1.2 v u else 0
    | .mark _ _ _ => 0
    | .bot => signPhase i.2.1
    | .unused => signPhase i.2.2
  have hsqrt_ne : (Real.sqrt (2 * 2 ^ k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hsqrt_amp : (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.amp2 k = 1 := by
    rw [LC.amp2, mul_inv_cancel₀ hsqrt_ne]
  refine mixed_of_gram (LC.boxB2Env S θ) F ?_ ?_
  · intro ⟨⟨f₀, P⟩, ⟨s, t⟩⟩
    change (∑ b : LC.Lab2 k, F b ((f₀, P), (s, t)) • LC.branchB2 S θ b) ∈
      Matrix.unitaryGroup (Fin D) ℂ
    rw [LC.Lab2.sum_univ]
    have hmark : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        F (.mark f u v) ((f₀, P), (s, t)) • LC.branchB2 S θ (.mark f u v) = 0 := by
      simp [F]
    have hord : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        F (.ord f u v) ((f₀, P), (s, t)) • LC.branchB2 S θ (.ord f u v) =
        (∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f₀) h 1)
          (LC.pauli P)) +
        (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f₀) h 1)
          (LC.gate2 θ.V (h + f₀) * (LC.pauli P)ᵀ * LC.gate2 θ.G h)) := by
      rw [Finset.sum_eq_single f₀]
      · have hterm : ∀ u v : TC.Dat k,
            F (.ord f₀ u v) ((f₀, P), (s, t)) • LC.branchB2 S θ (.ord f₀ u v) =
            (∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f₀) h 1)
              (LC.pauli P v u • Matrix.single v u 1)) +
            (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f₀) h 1)
              (LC.gate2 θ.V (h + f₀) * ((LC.pauli P)ᵀ u v • Matrix.single u v 1) *
                LC.gate2 θ.G h)) := by
          intro u v
          simp only [F, ↓reduceIte, LC.branchB2, smul_smul,
            show (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v u * LC.amp2 k = LC.pauli P v u by
              rw [mul_right_comm, hsqrt_amp, one_mul],
            smul_add, LC.flipWire, Finset.smul_sum, Pi.one_apply, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, TC.Sectors.coreOp_smul_right,
            Matrix.transpose_apply]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · rw [sum_sum_sum_pull]
          refine Finset.sum_congr rfl fun h _ => ?_
          simp_rw [← LC.LCFamily1Aux.coreOp_sum_right]
          rw [sum_single_eq_mat (LC.pauli P)]
        · rw [sum_sum_sum_pull]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← LC.LCFamily1Aux.coreOp_sum_right, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [sum_single_eq_mat (LC.pauli P)ᵀ]
      · intro f _ hf
        exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [F, hf]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hord, hmark, add_zero]
    change _ + _ + signPhase s • S.pathProj .bot + signPhase t • S.unusedProj ∈ _
    refine highFlipPath_mem S f₀ (fun _ => LC.pauli P)
      (fun h => LC.gate2 θ.V (h + f₀) * (LC.pauli P)ᵀ * LC.gate2 θ.G h) ?_ ?_ s t
    · intro _; rw [(LC.pauli_isHermitian _).eq, LC.pauli_mul_self]
    · intro h
      have hV := LC.gate2_mul_conjTranspose θ.V (h + f₀)
      have hG := LC.gate2_mul_conjTranspose θ.G h
      have hPt : (LC.pauli P)ᵀ * ((LC.pauli P)ᵀ)ᴴ = 1 := by
        rw [(LC.pauli_transpose_isHermitian _).eq, LC.pauli_transpose_mul_self]
      calc (LC.gate2 θ.V (h + f₀) * (LC.pauli P)ᵀ * LC.gate2 θ.G h) *
            (LC.gate2 θ.V (h + f₀) * (LC.pauli P)ᵀ * LC.gate2 θ.G h)ᴴ
          = LC.gate2 θ.V (h + f₀) * (LC.pauli P)ᵀ * (LC.gate2 θ.G h * (LC.gate2 θ.G h)ᴴ) *
              ((LC.pauli P)ᵀ)ᴴ * (LC.gate2 θ.V (h + f₀))ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = LC.gate2 θ.V (h + f₀) * ((LC.pauli P)ᵀ * ((LC.pauli P)ᵀ)ᴴ) *
              (LC.gate2 θ.V (h + f₀))ᴴ := by
              rw [hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPt, Matrix.mul_one, hV]
  · intro b c hb hc
    rw [LC.gram_boxB2Env]
    have hsign1 : av (fun p : Bool × Bool => signPhase p.1) = 0 := by
      simp only [av, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type,
        Fintype.sum_bool, signPhase]
      norm_num
    have hsign2 : av (fun p : Bool × Bool => signPhase p.2) = 0 := by
      simp only [av, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type,
        Fintype.sum_bool, signPhase]
      norm_num
    cases b with
    | mark _ _ _ => exact absurd rfl hb
    | ord f u v =>
      cases c with
      | mark _ _ _ => exact absurd rfl hc
      | ord f' u' v' =>
        simp only [Matrix.one_apply, LC.Lab2.ord.injEq, F]
        rw [av_prod]
        simp_rw [av_const]
        rw [av_prod]
        have hinner : ∀ f₀ : Fin 2,
            av (fun P : LC.PIdx k =>
              star (if f = f₀ then (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v u else 0) *
                (if f' = f₀ then (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v' u' else 0)) =
            if f = f₀ ∧ f' = f₀ ∧ u = u' ∧ v = v' then 2 else 0 := by
          intro f₀
          by_cases hf : f = f₀
          · by_cases hf' : f' = f₀
            · simp only [hf, hf', ↓reduceIte, true_and]
              have hsq : star (Real.sqrt (2 * 2 ^ k) : ℂ) * (Real.sqrt (2 * 2 ^ k) : ℂ) =
                  2 * (2 : ℂ) ^ k := by
                rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                  Real.mul_self_sqrt (by positivity)]
                push_cast; rfl
              have hs (P : LC.PIdx k) : star (LC.pauli P v u) = LC.pauli P u v :=
                congrArg (fun M : CMatrix (TC.Dat k) => M u v) (LC.pauli_isHermitian P).eq
              have hterm (P : LC.PIdx k) :
                  star ((Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v u) *
                    ((Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v' u') =
                  (2 * (2 : ℂ) ^ k) * (LC.pauli P u v * LC.pauli P v' u') := by
                rw [star_mul, hs, ← hsq]; ring
              simp only [av, hterm, ← Finset.mul_sum, LC.pauli_complete, LC.card_pidx,
                Nat.cast_pow, Nat.cast_ofNat]
              by_cases huv : u = u' ∧ v = v'
              · rw [if_pos huv, if_pos huv]
                have h2 := LC.LCPauliAux.pow2_ne_zero k
                have h4 := LC.LCPauliAux.pow4_eq k
                rw [h4]; field_simp [h2]
              · rw [if_neg huv, if_neg huv, mul_zero, mul_zero]
            · simp [hf, hf', av]
          · simp [hf, av]
        simp_rw [hinner]
        rw [av, Fintype.card_fin, Fin.sum_univ_two]
        fin_cases f <;> fin_cases f' <;> by_cases huv : u = u' ∧ v = v' <;> simp [huv]
      | bot =>
        simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        rw [av_prod]
        have h0 : ∀ a : Fin 2 × LC.PIdx k,
            av (fun p : Bool × Bool => star (F (.ord f u v) (a, p)) * F .bot (a, p)) = 0 := by
          intro a
          simp only [F]
          rw [av_smul, hsign1, mul_zero]
        simp_rw [h0, av_const]
      | unused =>
        simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        rw [av_prod]
        have h0 : ∀ a : Fin 2 × LC.PIdx k,
            av (fun p : Bool × Bool => star (F (.ord f u v) (a, p)) * F .unused (a, p)) = 0 := by
          intro a
          simp only [F]
          rw [av_smul, hsign2, mul_zero]
        simp_rw [h0, av_const]
    | bot =>
      cases c with
      | mark _ _ _ => exact absurd rfl hc
      | ord f' u' v' =>
        simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        rw [av_conj_sym, av_prod]
        have h0 : ∀ a : Fin 2 × LC.PIdx k,
            av (fun p : Bool × Bool => star (F (.ord f' u' v') (a, p)) * F .bot (a, p)) = 0 := by
          intro a
          simp only [F]
          rw [av_smul, hsign1, mul_zero]
        simp_rw [h0, av_const, star_zero]
      | bot =>
        simp only [Matrix.one_apply, ↓reduceIte, F]
        rw [av_prod]; dsimp only
        rw [av_const]
        simp only [av, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type,
          Fintype.sum_bool, signPhase]
        norm_num
      | unused =>
        simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte, F]
        rw [av_prod]; dsimp only
        rw [av_const]
        simp only [av, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type,
          Fintype.sum_bool, signPhase]
        norm_num
    | unused =>
      cases c with
      | mark _ _ _ => exact absurd rfl hc
      | ord f' u' v' =>
        simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        rw [av_conj_sym, av_prod]
        have h0 : ∀ a : Fin 2 × LC.PIdx k,
            av (fun p : Bool × Bool => star (F (.ord f' u' v') (a, p)) * F .unused (a, p)) = 0 := by
          intro a
          simp only [F]
          rw [av_smul, hsign2, mul_zero]
        simp_rw [h0, av_const, star_zero]
      | bot =>
        simp only [Matrix.one_apply, reduceCtorEq, ↓reduceIte, F]
        rw [av_prod]; dsimp only
        rw [av_const]
        simp only [av, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type,
          Fintype.sum_bool, signPhase]
        norm_num
      | unused =>
        simp only [Matrix.one_apply, ↓reduceIte, F]
        rw [av_prod]; dsimp only
        rw [av_const]
        simp only [av, Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type,
          Fintype.sum_bool, signPhase]
        norm_num

/-! #### High box A live unitary mixture (`highGoA`) -/

private theorem highGoAU_mem (θ : LC.Theta2 k) (fp : Fin 2 × LC.PIdx k) :
    (∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + fp.1) h 1)
        ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2)) +
      (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + fp.1) h 1)
        (LC.gate2 θ.U (h + fp.1) * (LC.pauli fp.2)ᵀ)) +
      S.pathProj .bot + S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  have h := highFlipPath_mem S fp.1
    (fun h => (LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2)
    (fun h => LC.gate2 θ.U (h + fp.1) * (LC.pauli fp.2)ᵀ) ?_ ?_ false false
  · simpa [signPhase] using h
  · intro h
    have hP : LC.pauli fp.2 * (LC.pauli fp.2)ᴴ = 1 := by
      rw [(LC.pauli_isHermitian _).eq, LC.pauli_mul_self]
    calc ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2) *
          ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2)ᴴ
        = (LC.gate2 θ.G (h + fp.1))ᴴ * (LC.pauli fp.2 * (LC.pauli fp.2)ᴴ) *
            LC.gate2 θ.G (h + fp.1) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = 1 := by rw [hP, Matrix.mul_one, LC.conjTranspose_gate2_mul]
  · intro h
    have hPt : (LC.pauli fp.2)ᵀ * ((LC.pauli fp.2)ᵀ)ᴴ = 1 := by
      rw [(LC.pauli_transpose_isHermitian _).eq, LC.pauli_transpose_mul_self]
    calc (LC.gate2 θ.U (h + fp.1) * (LC.pauli fp.2)ᵀ) *
          (LC.gate2 θ.U (h + fp.1) * (LC.pauli fp.2)ᵀ)ᴴ
        = LC.gate2 θ.U (h + fp.1) * ((LC.pauli fp.2)ᵀ * ((LC.pauli fp.2)ᵀ)ᴴ) *
            (LC.gate2 θ.U (h + fp.1))ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hPt, Matrix.mul_one, LC.gate2_mul_conjTranspose]

/-- One unitary in the high-regime A live ensemble. -/
def highGoAU (θ : LC.Theta2 k) (fp : Fin 2 × LC.PIdx k) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨(∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + fp.1) h 1)
      ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2)) +
    (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + fp.1) h 1)
      (LC.gate2 θ.U (h + fp.1) * (LC.pauli fp.2)ᵀ)) +
    S.pathProj .bot + S.unusedProj, highGoAU_mem S θ fp⟩

/-- High-regime A live path-swapping mixed-unitary channel. -/
def highGoA (θ : LC.Theta2 k) : MatrixMap (Fin D) (Fin D) :=
  uniformMix (highGoAU S θ)

theorem highGoA_isMixedUnitary (θ : LC.Theta2 k) : TD.IsMixedUnitary (highGoA S θ) :=
  isMixedUnitary_uniformMix (highGoAU S θ)

private theorem highGoAU_mul_bot (θ : LC.Theta2 k) (fp : Fin 2 × LC.PIdx k) :
    (highGoAU S θ fp : CMatrix (Fin D)) * S.pathProj .bot = S.pathProj .bot := by
  simp only [highGoAU, add_mul, Finset.sum_mul, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
    TC.Sectors.unusedProj_mul_coreOp, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
    Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
    TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, mul_one, add_zero, zero_add]

private theorem highGoAU_mul_unused (θ : LC.Theta2 k) (fp : Fin 2 × LC.PIdx k) :
    (highGoAU S θ fp : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
  simp only [highGoAU, add_mul, Finset.sum_mul, TC.Sectors.coreOp_mul_unusedProj,
    TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_unusedProj,
    Finset.sum_const_zero, zero_add]

theorem highGoA_bot (θ : LC.Theta2 k) (X : CMatrix (Fin D)) :
    highGoA S θ (S.pathProj .bot * X * S.pathProj .bot) = S.pathProj .bot * X * S.pathProj .bot := by
  rw [highGoA, uniformMix_apply]
  have hterm : ∀ fp : Fin 2 × LC.PIdx k,
      (highGoAU S θ fp : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
        (highGoAU S θ fp : CMatrix (Fin D))ᴴ = S.pathProj .bot * X * S.pathProj .bot := by
    intro fp
    have hR : S.pathProj .bot * (highGoAU S θ fp : CMatrix (Fin D))ᴴ = S.pathProj .bot := by
      have h := congrArg Matrix.conjTranspose (highGoAU_mul_bot S θ fp)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj] using h
    calc (highGoAU S θ fp : CMatrix (Fin D)) * (S.pathProj .bot * X * S.pathProj .bot) *
          (highGoAU S θ fp : CMatrix (Fin D))ᴴ
        = ((highGoAU S θ fp : CMatrix (Fin D)) * S.pathProj .bot) * X *
          (S.pathProj .bot * (highGoAU S θ fp : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = S.pathProj .bot * X * S.pathProj .bot := by rw [highGoAU_mul_bot, hR]
  simp_rw [hterm]
  have hne : (Fintype.card (Fin 2 × LC.PIdx k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem highGoA_unused (θ : LC.Theta2 k) (X : CMatrix (Fin D)) :
    highGoA S θ (S.unusedProj * X * S.unusedProj) = S.unusedProj * X * S.unusedProj := by
  rw [highGoA, uniformMix_apply]
  have hterm : ∀ fp : Fin 2 × LC.PIdx k,
      (highGoAU S θ fp : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
        (highGoAU S θ fp : CMatrix (Fin D))ᴴ = S.unusedProj * X * S.unusedProj := by
    intro fp
    have hR : S.unusedProj * (highGoAU S θ fp : CMatrix (Fin D))ᴴ = S.unusedProj := by
      have h := congrArg Matrix.conjTranspose (highGoAU_mul_unused S θ fp)
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_unusedProj] using h
    calc (highGoAU S θ fp : CMatrix (Fin D)) * (S.unusedProj * X * S.unusedProj) *
          (highGoAU S θ fp : CMatrix (Fin D))ᴴ
        = ((highGoAU S θ fp : CMatrix (Fin D)) * S.unusedProj) * X *
          (S.unusedProj * (highGoAU S θ fp : CMatrix (Fin D))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = S.unusedProj * X * S.unusedProj := by rw [highGoAU_mul_unused, hR]
  simp_rw [hterm]
  have hne : (Fintype.card (Fin 2 × LC.PIdx k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem highGoA_pathProj_zero (θ : LC.Theta2 k) :
    highGoA S θ (S.pathProj .zero) = S.pathProj .one := by
  rw [highGoA, uniformMix_apply]
  have hterm : ∀ fp : Fin 2 × LC.PIdx k,
      (highGoAU S θ fp : CMatrix (Fin D)) * S.pathProj .zero *
        (highGoAU S θ fp : CMatrix (Fin D))ᴴ = S.pathProj .one := by
    intro fp
    have hmul : (highGoAU S θ fp : CMatrix (Fin D)) * S.pathProj .zero =
        ∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + fp.1) h 1)
          ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2) := by
      simp only [highGoAU, add_mul, Finset.sum_mul, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp,
        TC.Sectors.unusedProj_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
        TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, mul_one, add_zero]
    have hmulR : S.pathProj .zero * (highGoAU S θ fp : CMatrix (Fin D))ᴴ =
        ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h (h + fp.1) 1)
          ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2)ᴴ := by
      have h := congrArg Matrix.conjTranspose hmul
      simpa [Matrix.conjTranspose_mul, TC.Sectors.conjTranspose_pathProj,
        Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
        Matrix.conjTranspose_single] using h
    calc (highGoAU S θ fp : CMatrix (Fin D)) * S.pathProj .zero *
          (highGoAU S θ fp : CMatrix (Fin D))ᴴ
        = ((highGoAU S θ fp : CMatrix (Fin D)) * S.pathProj .zero) *
          (S.pathProj .zero * (highGoAU S θ fp : CMatrix (Fin D))ᴴ) := by
            conv_lhs => rw [← TC.Sectors.pathProj_mul_pathProj_self S .zero]
            simp only [Matrix.mul_assoc]
      _ = ∑ h : Fin 2, ∑ h' : Fin 2,
          S.coreOp (Matrix.single .one .one 1)
            (Matrix.single (h + fp.1) h 1 * Matrix.single h' (h' + fp.1) 1)
            (((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2) *
              ((LC.gate2 θ.G (h' + fp.1))ᴴ * LC.pauli fp.2)ᴴ) := by
            rw [hmul, hmulR, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h' _ => ?_
            simp only [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
      _ = S.pathProj .one := by
            have hdiag : ∀ h : Fin 2,
                ∑ h' : Fin 2,
                  S.coreOp (Matrix.single .one .one 1)
                    (Matrix.single (h + fp.1) h 1 * Matrix.single h' (h' + fp.1) 1)
                    (((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2) *
                      ((LC.gate2 θ.G (h' + fp.1))ᴴ * LC.pauli fp.2)ᴴ) =
                S.coreOp (Matrix.single .one .one 1)
                  (Matrix.single (h + fp.1) (h + fp.1) 1) 1 := by
              intro h
              rw [Finset.sum_eq_single h]
              · rw [Matrix.single_mul_single_same, mul_one]
                have hP : LC.pauli fp.2 * (LC.pauli fp.2)ᴴ = 1 := by
                  rw [(LC.pauli_isHermitian _).eq, LC.pauli_mul_self]
                have hGP : ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2) *
                    ((LC.gate2 θ.G (h + fp.1))ᴴ * LC.pauli fp.2)ᴴ = 1 := by
                  calc _ = (LC.gate2 θ.G (h + fp.1))ᴴ * (LC.pauli fp.2 * (LC.pauli fp.2)ᴴ) *
                        LC.gate2 θ.G (h + fp.1) := by
                        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                          Matrix.mul_assoc]
                    _ = 1 := by rw [hP, Matrix.mul_one, LC.conjTranspose_gate2_mul]
                rw [hGP]
              · intro h' _ hh'
                rw [Matrix.single_mul_single_of_ne _ _ _ _ hh'.symm, TC.Sectors.coreOp_zero_mid]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            simp_rw [hdiag]
            rw [← LC.LCFamily1Aux.coreOp_sum_mid, sum_single_add_f]
            rfl
  simp_rw [hterm]
  have hne : (Fintype.card (Fin 2 × LC.PIdx k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- Exact agreement between `highGoA` on the attenuated live block and the ordinary branches of
`LC.branchA2`. -/
theorem highGoA_live_eq (p : ℝ) (θ : LC.Theta2 k) (ρ : CMatrix (Fin D)) :
    let Np := (Real.sqrt (1 - p) : ℂ) • S.pathProj .zero + S.pathProj .one
    highGoA S θ (Np * (liveProj S * ρ * liveProj S) * Np) =
      ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        LC.branchA2 S p θ (.ord f u v) * (liveProj S * ρ * liveProj S) *
          (LC.branchA2 S p θ (.ord f u v))ᴴ := by
  intro Np
  let β := Fin 2 × TC.Dat k × TC.Dat k
  let B : β → CMatrix (Fin D) := fun q => LC.branchA2 S p θ (.ord q.1 q.2.1 q.2.2)
  let F : β → Fin 2 × LC.PIdx k → ℂ := fun q fp =>
    if q.1 = fp.1 then (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli fp.2 q.2.2 q.2.1 else 0
  have hsqrt_ne : (Real.sqrt (2 * 2 ^ k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hsqrt_amp : (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.amp2 k = 1 := by
    rw [LC.amp2, mul_inv_cancel₀ hsqrt_ne]
  have hK : ∀ fp : Fin 2 × LC.PIdx k,
      (highGoAU S θ fp : CMatrix (Fin D)) * Np = ∑ q : β, F q fp • B q := by
    intro ⟨f₀, P⟩
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single f₀]
    · have hterm : ∀ u v : TC.Dat k,
          F (f₀, u, v) (f₀, P) • B (f₀, u, v) =
          (Real.sqrt (1 - p) : ℂ) •
            (∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f₀) h 1)
              ((LC.gate2 θ.G (h + f₀))ᴴ * (LC.pauli P v u • Matrix.single v u 1))) +
          (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f₀) h 1)
            (LC.gate2 θ.U (h + f₀) * ((LC.pauli P)ᵀ u v • Matrix.single u v 1))) := by
        intro u v
        simp only [F, B, ↓reduceIte, LC.branchA2, smul_smul,
          show (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v u * LC.amp2 k = LC.pauli P v u by
            rw [mul_right_comm, hsqrt_amp, one_mul],
          smul_add, LC.flipWire, Finset.smul_sum, Pi.one_apply, Matrix.mul_one,
          Matrix.mul_smul, TC.Sectors.coreOp_smul_right, Matrix.transpose_apply]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        congr 1
        calc (Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v u * (LC.amp2 k * (Real.sqrt (1 - p) : ℂ))
            = ((Real.sqrt (2 * 2 ^ k) : ℂ) * LC.amp2 k) * ((Real.sqrt (1 - p) : ℂ) * LC.pauli P v u) := by ring
          _ = (Real.sqrt (1 - p) : ℂ) * LC.pauli P v u := by rw [hsqrt_amp, one_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
      have h1 : ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          ∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f₀) h 1)
            ((LC.gate2 θ.G (h + f₀))ᴴ * (LC.pauli P v u • Matrix.single v u 1)) =
          ∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f₀) h 1)
            ((LC.gate2 θ.G (h + f₀))ᴴ * LC.pauli P) := by
        rw [sum_sum_sum_pull]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp_rw [← LC.LCFamily1Aux.coreOp_sum_right, ← Finset.mul_sum]
        rw [sum_single_eq_mat (LC.pauli P)]
      have h2 : ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f₀) h 1)
            (LC.gate2 θ.U (h + f₀) * ((LC.pauli P)ᵀ u v • Matrix.single u v 1)) =
          ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f₀) h 1)
            (LC.gate2 θ.U (h + f₀) * (LC.pauli P)ᵀ) := by
        rw [sum_sum_sum_pull]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_comm]
        simp_rw [← LC.LCFamily1Aux.coreOp_sum_right, ← Finset.mul_sum]
        rw [sum_single_eq_mat (LC.pauli P)ᵀ]
      rw [h1, h2]
      simp only [highGoAU, Np, mul_add, add_mul, Matrix.mul_smul, Finset.sum_mul,
        TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, TC.Sectors.unusedProj_mul_coreOp,
        Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
        TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, mul_one,
        smul_zero, add_zero, zero_add, Finset.smul_sum]
    · intro f _ hf
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [F, hf]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hmom : ∀ q q' : β, av (fun fp : Fin 2 × LC.PIdx k => star (F q' fp) * F q fp) =
      if q' = q then 1 else 0 := by
    intro ⟨f, u, v⟩ ⟨f', u', v'⟩
    rw [av_prod]
    have hinner : ∀ f₀ : Fin 2,
        av (fun P : LC.PIdx k =>
          star (F (f', u', v') (f₀, P)) * F (f, u, v) (f₀, P)) =
        if f' = f₀ ∧ f = f₀ ∧ u' = u ∧ v' = v then 2 else 0 := by
      intro f₀
      by_cases hf' : f' = f₀
      · by_cases hf : f = f₀
        · simp only [F, hf', hf, ↓reduceIte, true_and]
          have hsq : star (Real.sqrt (2 * 2 ^ k) : ℂ) * (Real.sqrt (2 * 2 ^ k) : ℂ) =
              2 * (2 : ℂ) ^ k := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (by positivity)]
            push_cast; rfl
          have hs (P : LC.PIdx k) : star (LC.pauli P v' u') = LC.pauli P u' v' :=
            congrArg (fun M : CMatrix (TC.Dat k) => M u' v') (LC.pauli_isHermitian P).eq
          have hterm (P : LC.PIdx k) :
              star ((Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v' u') *
                ((Real.sqrt (2 * 2 ^ k) : ℂ) * LC.pauli P v u) =
              (2 * (2 : ℂ) ^ k) * (LC.pauli P u' v' * LC.pauli P v u) := by
            rw [star_mul, hs, ← hsq]; ring
          simp only [av, hterm, ← Finset.mul_sum, LC.pauli_complete, LC.card_pidx,
            Nat.cast_pow, Nat.cast_ofNat]
          by_cases huv : u' = u ∧ v' = v
          · rw [if_pos huv, if_pos huv]
            have h2 := LC.LCPauliAux.pow2_ne_zero k
            have h4 := LC.LCPauliAux.pow4_eq k
            rw [h4]; field_simp [h2]
          · rw [if_neg huv, if_neg huv, mul_zero, mul_zero]
        · simp [F, hf', hf, av]
      · simp [F, hf', av]
    simp_rw [hinner]
    rw [av, Fintype.card_fin, Fin.sum_univ_two]
    dsimp only [β]
    fin_cases f <;> fin_cases f' <;> by_cases huv : u' = u ∧ v' = v <;>
      simp [huv]
  have hNp_adj : Npᴴ = Np := by
    simp [Np]
  rw [highGoA, uniformMix_apply]
  have hmul : ∀ fp : Fin 2 × LC.PIdx k,
      (highGoAU S θ fp : CMatrix (Fin D)) * (Np * (liveProj S * ρ * liveProj S) * Np) *
        (highGoAU S θ fp : CMatrix (Fin D))ᴴ =
      ((highGoAU S θ fp : CMatrix (Fin D)) * Np) * (liveProj S * ρ * liveProj S) *
        ((highGoAU S θ fp : CMatrix (Fin D)) * Np)ᴴ := by
    intro fp
    simp only [Matrix.conjTranspose_mul, hNp_adj, Matrix.mul_assoc]
  simp_rw [hmul]
  rw [av_sandwich_eq_gram (fun fp => (highGoAU S θ fp : CMatrix (Fin D)) * Np) B F hK _]
  simp_rw [hmom]
  have hcol : ∀ q : β,
      ∑ q' : β, (if q' = q then (1 : ℂ) else 0) •
        (B q * (liveProj S * ρ * liveProj S) * (B q')ᴴ) =
      B q * (liveProj S * ρ * liveProj S) * (B q)ᴴ := by
    intro q
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [hq']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hcol]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-! #### High box A biased mark circuit (`markMap`) -/

private theorem condFlipU_mem (P : LC.PIdx k) :
    liveProj S +
        S.coreOp (Matrix.single .bot .bot 1) 1 ((1 / 2 : ℂ) • (1 + LC.pauli P)) +
        S.coreOp (Matrix.single .bot .bot 1) pauliX2 ((1 / 2 : ℂ) • (1 - LC.pauli P)) +
        S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  let Pp : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 + LC.pauli P)
  let Pm : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 - LC.pauli P)
  have hH : (LC.pauli P)ᴴ = LC.pauli P := (LC.pauli_isHermitian P).eq
  have h2 : LC.pauli P * LC.pauli P = 1 := LC.pauli_mul_self P
  have hPp_adj : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH]
    congr 1; norm_num
  have hPm_adj : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
    congr 1; norm_num
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, h2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, h2]
    ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPpm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, h2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, h2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPsum : Pp + Pm = 1 := by
    ext x y
    simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hlb : ∀ Q A, liveProj S * S.coreOp (Matrix.single .bot .bot 1) Q A = 0 := by
    intro Q A
    simp only [liveProj, TC.Sectors.pathProj, add_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  have hbl : ∀ Q A, S.coreOp (Matrix.single .bot .bot 1) Q A * liveProj S = 0 := by
    intro Q A
    simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  change (liveProj S + S.coreOp (Matrix.single .bot .bot 1) 1 Pp +
      S.coreOp (Matrix.single .bot .bot 1) pauliX2 Pm + S.unusedProj) *
    (liveProj S + S.coreOp (Matrix.single .bot .bot 1) 1 Pp +
      S.coreOp (Matrix.single .bot .bot 1) pauliX2 Pm + S.unusedProj)ᴴ = 1
  simp only [Matrix.conjTranspose_add, conjTranspose_liveProj, TC.Sectors.conjTranspose_coreOp,
    Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_one, pauliX2_conjTranspose,
    hPp_adj, hPm_adj, TC.Sectors.conjTranspose_unusedProj, add_mul, mul_add,
    liveProj_mul_self, liveProj_mul_unused, unused_mul_liveProj, hlb, hbl,
    TC.Sectors.coreOp_mul_unusedProj, TC.Sectors.unusedProj_mul_coreOp,
    TC.Sectors.unusedProj_mul_unusedProj, TC.Sectors.coreOp_mul_coreOp,
    Matrix.single_mul_single_same, mul_one, Matrix.one_mul, pauliX2_mul_self,
    hPp2, hPm2, hPpm, hPmp, TC.Sectors.coreOp_zero_right, add_zero, zero_add]
  rw [add_assoc (liveProj S), ← TC.Sectors.coreOp_add_right, hPsum]
  exact liveProj_add_bot_add_unused S

/-- Controlled-flip unitary on `⊥`: flips `h` on the `-1` eigenspace of `LC.pauli P`. -/
def condFlipU (P : LC.PIdx k) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨liveProj S +
    S.coreOp (Matrix.single .bot .bot 1) 1 ((1 / 2 : ℂ) • (1 + LC.pauli P)) +
    S.coreOp (Matrix.single .bot .bot 1) pauliX2 ((1 / 2 : ℂ) • (1 - LC.pauli P)) +
    S.unusedProj, condFlipU_mem S P⟩

private theorem flagFlipU_mem :
    liveProj S + S.coreOp (Matrix.single .bot .bot 1) pauliX2 1 + S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  have h := flagPad_mem S ((1, 0), 0)
  have hx : LC.pauli1 1 0 = pauliX2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LC.pauli1, pauliX2]
  simpa [hx, LC.pauli_zero] using h

/-- Unitary flipping `h` on path `⊥`, identity elsewhere. -/
def flagFlipU : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨liveProj S + S.coreOp (Matrix.single .bot .bot 1) pauliX2 1 + S.unusedProj, flagFlipU_mem S⟩

/-- Biased flip of `h` on path `⊥`: identity with weight `(1 + τ) / 2`, flip with weight
`(1 - τ) / 2`. -/
def biasFlip (τ : ℝ) : MatrixMap (Fin D) (Fin D) :=
  (((1 + τ) / 2 : ℝ) : ℂ) • (LinearMap.id : MatrixMap (Fin D) (Fin D)) +
    (((1 - τ) / 2 : ℝ) : ℂ) • TD.unitaryConj (flagFlipU S : CMatrix (Fin D))

theorem biasFlip_isMixedUnitary {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    TD.IsMixedUnitary (biasFlip S τ) := by
  let w : Bool → ℝ := fun b => if b then (1 + τ) / 2 else (1 - τ) / 2
  let Φ : Bool → MatrixMap (Fin D) (Fin D) := fun b =>
    if b then LinearMap.id else TD.unitaryConj (flagFlipU S : CMatrix (Fin D))
  have hsum : ∑ b : Bool, (w b : ℂ) • Φ b = biasFlip S τ := by
    simp [w, Φ, biasFlip]
  rw [← hsum]
  refine isMixedUnitary_convex w Φ ?_ ?_ ?_
  · intro b; cases b <;> simp only [w, ↓reduceIte, Bool.false_eq_true] <;> linarith [hτ.1, hτ.2]
  · simp only [Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]; ring
  · intro b; cases b
    · exact TD.isMixedUnitary_unitaryConj (flagFlipU S)
    · exact isMixedUnitary_id

private theorem flagRotWU_mem (W : LC.Pair (TC.Dat k)) :
    liveProj S +
        (∑ h : Fin 2, S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) (LC.gate2 W h)) +
        S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  have hlb' : ∀ h : Fin 2, liveProj S *
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) (LC.gate2 W h)ᴴ = 0 := by
    intro h
    simp only [liveProj, TC.Sectors.pathProj, add_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  have hbl : ∀ h : Fin 2,
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) (LC.gate2 W h) * liveProj S = 0 := by
    intro h
    simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, conjTranspose_liveProj,
    TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
    TC.Sectors.conjTranspose_unusedProj, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    liveProj_mul_self, liveProj_mul_unused, unused_mul_liveProj, hlb', hbl,
    TC.Sectors.coreOp_mul_unusedProj, TC.Sectors.unusedProj_mul_coreOp,
    TC.Sectors.unusedProj_mul_unusedProj, Finset.sum_const_zero, add_zero, zero_add]
  have hbot : ∑ h' : Fin 2, ∑ h : Fin 2,
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) (LC.gate2 W h) *
        S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h' h' 1) (LC.gate2 W h')ᴴ =
      S.pathProj .bot := by
    rw [Finset.sum_comm]
    have hdiag : ∀ h : Fin 2,
        ∑ h' : Fin 2,
          S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) (LC.gate2 W h) *
            S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h' h' 1) (LC.gate2 W h')ᴴ =
        S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) 1 := by
      intro h
      rw [Finset.sum_eq_single h]
      · simp [TC.Sectors.coreOp_mul_coreOp, LC.gate2_mul_conjTranspose]
      · intro h' _ hh'
        rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hh'.symm,
          TC.Sectors.coreOp_zero_mid]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hdiag]
    rw [Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid]
    have h1 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1]; rfl
  rw [hbot]
  exact liveProj_add_bot_add_unused S

/-- Conditional `W_h` rotation on path `⊥`, identity on live and unused sectors. -/
def flagRotWU (W : LC.Pair (TC.Dat k)) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨liveProj S +
    (∑ h : Fin 2, S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) (LC.gate2 W h)) +
    S.unusedProj, flagRotWU_mem S W⟩

/-- The full high-regime biased mark post-processing channel on `⊥`, fixing `L`, `P_unused`, and
`Π_⊥`. -/
def markMap (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : MatrixMap (Fin D) (Fin D) :=
  TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D)) ∘ₗ
    TD.unitaryConj (condFlipU S Y : CMatrix (Fin D)) ∘ₗ
    flagDataErase S ∘ₗ
    biasFlip S τ ∘ₗ
    TD.unitaryConj (condFlipU S H : CMatrix (Fin D))

theorem markMap_isMixedUnitary {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) : TD.IsMixedUnitary (markMap S τ H Y θ) :=
  (TD.isMixedUnitary_unitaryConj _).comp
    ((TD.isMixedUnitary_unitaryConj _).comp
      ((flagDataErase_isMixedUnitary S).comp
        ((biasFlip_isMixedUnitary S hτ).comp (TD.isMixedUnitary_unitaryConj _))))

private theorem unitary_fix_sector (U : Matrix.unitaryGroup (Fin D) ℂ) (P : CMatrix (Fin D))
    (hP : Pᴴ = P) (hUP : (U : CMatrix (Fin D)) * P = P) (X : CMatrix (Fin D)) :
    TD.unitaryConj (U : CMatrix (Fin D)) (P * X * P) = P * X * P := by
  have hPU : P * (U : CMatrix (Fin D))ᴴ = P := by
    have h := congrArg Matrix.conjTranspose hUP
    simpa [Matrix.conjTranspose_mul, hP] using h
  rw [TD.unitaryConj_apply]
  calc (U : CMatrix (Fin D)) * (P * X * P) * (U : CMatrix (Fin D))ᴴ
      = ((U : CMatrix (Fin D)) * P) * X * (P * (U : CMatrix (Fin D))ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = P * X * P := by rw [hUP, hPU]

private theorem unitary_fix_proj (U : Matrix.unitaryGroup (Fin D) ℂ) (P : CMatrix (Fin D))
    (hcomm : (U : CMatrix (Fin D)) * P = P * (U : CMatrix (Fin D))) :
    TD.unitaryConj (U : CMatrix (Fin D)) P = P := by
  rw [TD.unitaryConj_apply, hcomm, Matrix.mul_assoc]
  have hU : (U : CMatrix (Fin D)) * (U : CMatrix (Fin D))ᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [hU, Matrix.mul_one]

private theorem condFlipU_mul_live (P : LC.PIdx k) :
    (condFlipU S P : CMatrix (Fin D)) * liveProj S = liveProj S := by
  have hbl : ∀ Q A, S.coreOp (Matrix.single .bot .bot 1) Q A * liveProj S = 0 := by
    intro Q A
    simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  simp only [condFlipU, add_mul, liveProj_mul_self, hbl, unused_mul_liveProj, add_zero]

private theorem condFlipU_mul_unused (P : LC.PIdx k) :
    (condFlipU S P : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
  simp only [condFlipU, add_mul, liveProj_mul_unused, TC.Sectors.coreOp_mul_unusedProj,
    TC.Sectors.unusedProj_mul_unusedProj, zero_add]

private theorem condFlipU_comm_bot (P : LC.PIdx k) :
    (condFlipU S P : CMatrix (Fin D)) * S.pathProj .bot =
      S.pathProj .bot * (condFlipU S P : CMatrix (Fin D)) := by
  simp only [condFlipU, add_mul, mul_add, liveProj_mul_bot, bot_mul_liveProj,
    TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_pathProj, zero_add, add_zero]
  simp [TC.Sectors.pathProj]

private theorem flagFlipU_mul_live :
    (flagFlipU S : CMatrix (Fin D)) * liveProj S = liveProj S := by
  have h := flagPadU_mul_live S ((1, 0), 0)
  have hx : LC.pauli1 1 0 = pauliX2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LC.pauli1, pauliX2]
  simpa [flagFlipU, flagPadU, hx, LC.pauli_zero] using h

private theorem flagFlipU_mul_unused :
    (flagFlipU S : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
  have h := flagPadU_mul_unused S ((1, 0), 0)
  have hx : LC.pauli1 1 0 = pauliX2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LC.pauli1, pauliX2]
  simpa [flagFlipU, flagPadU, hx, LC.pauli_zero] using h

private theorem flagFlipU_comm_bot :
    (flagFlipU S : CMatrix (Fin D)) * S.pathProj .bot =
      S.pathProj .bot * (flagFlipU S : CMatrix (Fin D)) := by
  simp only [flagFlipU, add_mul, mul_add, liveProj_mul_bot, bot_mul_liveProj,
    TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_pathProj, zero_add, add_zero]
  simp [TC.Sectors.pathProj]

private theorem flagRotWU_mul_live (W : LC.Pair (TC.Dat k)) :
    (flagRotWU S W : CMatrix (Fin D)) * liveProj S = liveProj S := by
  have hbl : ∀ h : Fin 2,
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h 1) (LC.gate2 W h) * liveProj S = 0 := by
    intro h
    simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  simp only [flagRotWU, add_mul, Finset.sum_mul, liveProj_mul_self, hbl, Finset.sum_const_zero,
    unused_mul_liveProj, add_zero]

private theorem flagRotWU_mul_unused (W : LC.Pair (TC.Dat k)) :
    (flagRotWU S W : CMatrix (Fin D)) * S.unusedProj = S.unusedProj := by
  simp only [flagRotWU, add_mul, Finset.sum_mul, liveProj_mul_unused,
    TC.Sectors.coreOp_mul_unusedProj, Finset.sum_const_zero, TC.Sectors.unusedProj_mul_unusedProj,
    zero_add]

private theorem flagRotWU_comm_bot (W : LC.Pair (TC.Dat k)) :
    (flagRotWU S W : CMatrix (Fin D)) * S.pathProj .bot =
      S.pathProj .bot * (flagRotWU S W : CMatrix (Fin D)) := by
  simp only [flagRotWU, add_mul, mul_add, liveProj_mul_bot, bot_mul_liveProj,
    TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_pathProj, zero_add, add_zero]
  simp [add_mul, mul_add, TC.Sectors.pathProj]

theorem markMap_live (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) (X : CMatrix (Fin D)) :
    markMap S τ H Y θ (liveProj S * X * liveProj S) = liveProj S * X * liveProj S := by
  have hbias : biasFlip S τ (liveProj S * X * liveProj S) = liveProj S * X * liveProj S := by
    simp only [biasFlip, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      unitary_fix_sector (flagFlipU S) (liveProj S) (conjTranspose_liveProj S)
        (flagFlipU_mul_live S), ← add_smul]
    have h1 : (((1 + τ) / 2 : ℝ) : ℂ) + (((1 - τ) / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add]; norm_cast; ring
    rw [h1, one_smul]
  simp only [markMap, LinearMap.comp_apply,
    unitary_fix_sector (condFlipU S H) (liveProj S) (conjTranspose_liveProj S)
      (condFlipU_mul_live S H),
    hbias, flagDataErase_live,
    unitary_fix_sector (condFlipU S Y) (liveProj S) (conjTranspose_liveProj S)
      (condFlipU_mul_live S Y),
    unitary_fix_sector (flagRotWU S θ.W) (liveProj S) (conjTranspose_liveProj S)
      (flagRotWU_mul_live S θ.W)]

theorem markMap_unused (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) (X : CMatrix (Fin D)) :
    markMap S τ H Y θ (S.unusedProj * X * S.unusedProj) = S.unusedProj * X * S.unusedProj := by
  have hbias : biasFlip S τ (S.unusedProj * X * S.unusedProj) = S.unusedProj * X * S.unusedProj := by
    simp only [biasFlip, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      unitary_fix_sector (flagFlipU S) S.unusedProj S.conjTranspose_unusedProj
        (flagFlipU_mul_unused S), ← add_smul]
    have h1 : (((1 + τ) / 2 : ℝ) : ℂ) + (((1 - τ) / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add]; norm_cast; ring
    rw [h1, one_smul]
  simp only [markMap, LinearMap.comp_apply,
    unitary_fix_sector (condFlipU S H) S.unusedProj S.conjTranspose_unusedProj
      (condFlipU_mul_unused S H),
    hbias, flagDataErase_unused,
    unitary_fix_sector (condFlipU S Y) S.unusedProj S.conjTranspose_unusedProj
      (condFlipU_mul_unused S Y),
    unitary_fix_sector (flagRotWU S θ.W) S.unusedProj S.conjTranspose_unusedProj
      (flagRotWU_mul_unused S θ.W)]

theorem markMap_pathProj_bot (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    markMap S τ H Y θ (S.pathProj .bot) = S.pathProj .bot := by
  have hbias : biasFlip S τ (S.pathProj .bot) = S.pathProj .bot := by
    simp only [biasFlip, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      unitary_fix_proj (flagFlipU S) (S.pathProj .bot) (flagFlipU_comm_bot S), ← add_smul]
    have h1 : (((1 + τ) / 2 : ℝ) : ℂ) + (((1 - τ) / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add]; norm_cast; ring
    rw [h1, one_smul]
  simp only [markMap, LinearMap.comp_apply,
    unitary_fix_proj (condFlipU S H) (S.pathProj .bot) (condFlipU_comm_bot S H),
    hbias, flagDataErase_pathProj_bot,
    unitary_fix_proj (condFlipU S Y) (S.pathProj .bot) (condFlipU_comm_bot S Y),
    unitary_fix_proj (flagRotWU S θ.W) (S.pathProj .bot) (flagRotWU_comm_bot S θ.W)]

/-- Conjugation by `X^f` on `Fin 2`. -/
def flipC (f : Fin 2) (C : CMatrix (Fin 2)) : CMatrix (Fin 2) :=
  if f = 0 then C else pauliX2 * C * pauliX2

theorem flipC_single (f h h' : Fin 2) :
    flipC f (Matrix.single h h' (1 : ℂ)) = Matrix.single (h + f) (h' + f) 1 := by
  fin_cases f <;> fin_cases h <;> fin_cases h' <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [flipC, pauliX2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem condFlipU_coreOp_bot (P : LC.PIdx k) (C : CMatrix (Fin 2)) (R : CMatrix (TC.Dat k)) :
    let Pp : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 + LC.pauli P)
    let Pm : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 - LC.pauli P)
    TD.unitaryConj (condFlipU S P : CMatrix (Fin D)) (S.coreOp (Matrix.single .bot .bot 1) C R) =
      S.coreOp (Matrix.single .bot .bot 1) C (Pp * R * Pp) +
      S.coreOp (Matrix.single .bot .bot 1) (C * pauliX2) (Pp * R * Pm) +
      S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C) (Pm * R * Pp) +
      S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C * pauliX2) (Pm * R * Pm) := by
  intro Pp Pm
  have hH : (LC.pauli P)ᴴ = LC.pauli P := (LC.pauli_isHermitian P).eq
  have hPp_adj : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH]
    congr 1; norm_num
  have hPm_adj : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
    congr 1; norm_num
  have hL : (condFlipU S P : CMatrix (Fin D)) * S.coreOp (Matrix.single .bot .bot 1) C R =
      S.coreOp (Matrix.single .bot .bot 1) C (Pp * R) +
      S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C) (Pm * R) := by
    have hlb : liveProj S * S.coreOp (Matrix.single .bot .bot 1) C R = 0 := by
      simp only [liveProj, TC.Sectors.pathProj, add_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
        TC.Sectors.coreOp_zero_left, add_zero]
    simp only [condFlipU, add_mul, hlb, TC.Sectors.unusedProj_mul_coreOp,
      TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one, Matrix.one_mul,
      zero_add, add_zero, Pp, Pm]
  have hR : ∀ Q A, S.coreOp (Matrix.single .bot .bot 1) Q A *
      (condFlipU S P : CMatrix (Fin D))ᴴ =
      S.coreOp (Matrix.single .bot .bot 1) Q (A * Pp) +
      S.coreOp (Matrix.single .bot .bot 1) (Q * pauliX2) (A * Pm) := by
    intro Q A
    have hbl : S.coreOp (Matrix.single .bot .bot 1) Q A * liveProj S = 0 := by
      simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
        TC.Sectors.coreOp_zero_left, add_zero]
    simp only [condFlipU, Matrix.conjTranspose_add, conjTranspose_liveProj,
      TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
      Matrix.conjTranspose_one, pauliX2_conjTranspose, TC.Sectors.conjTranspose_unusedProj,
      mul_add, hbl, TC.Sectors.coreOp_mul_unusedProj, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, mul_one, zero_add, add_zero]
    change S.coreOp (Matrix.single .bot .bot 1) Q (A * Ppᴴ) +
      S.coreOp (Matrix.single .bot .bot 1) (Q * pauliX2) (A * Pmᴴ) = _
    rw [hPp_adj, hPm_adj]
  rw [TD.unitaryConj_apply, hL, add_mul, hR, hR]
  abel

private theorem flagFlipU_coreOp_bot (C : CMatrix (Fin 2)) (R : CMatrix (TC.Dat k)) :
    TD.unitaryConj (flagFlipU S : CMatrix (Fin D)) (S.coreOp (Matrix.single .bot .bot 1) C R) =
      S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C * pauliX2) R := by
  have hlb : liveProj S * S.coreOp (Matrix.single .bot .bot 1) C R = 0 := by
    simp only [liveProj, TC.Sectors.pathProj, add_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  have hbl : S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C) R * liveProj S = 0 := by
    simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, add_zero]
  rw [TD.unitaryConj_apply]
  simp only [flagFlipU, add_mul, hlb, TC.Sectors.unusedProj_mul_coreOp,
    TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one, Matrix.one_mul,
    zero_add, add_zero, Matrix.conjTranspose_add, conjTranspose_liveProj,
    TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one, pauliX2_conjTranspose,
    Matrix.conjTranspose_one, TC.Sectors.conjTranspose_unusedProj, mul_add, hbl,
    TC.Sectors.coreOp_mul_unusedProj]

/-- Closed-form action of `markMap` on a simple tensor `|⊥⟩⟨⊥| ⊗ C ⊗ R`. -/
theorem markMap_coreOp_bot (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (C : CMatrix (Fin 2)) (R : CMatrix (TC.Dat k)) :
    markMap S τ H Y θ (S.coreOp (Matrix.single .bot .bot 1) C R) =
      TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D))
        ((2 * (2 : ℂ) ^ k)⁻¹ • ∑ f : Fin 2,
          S.coreOp (Matrix.single .bot .bot 1) (flipC f C)
            (R.trace • 1 + ((LC.flowSign f : ℂ) * (τ : ℂ) * (LC.pauli H * R).trace) • LC.pauli Y)) := by
  let PHp : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 + LC.pauli H)
  let PHm : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 - LC.pauli H)
  let PYp : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 + LC.pauli Y)
  let PYm : CMatrix (TC.Dat k) := (1 / 2 : ℂ) • (1 - LC.pauli Y)
  have hH2 : LC.pauli H * LC.pauli H = 1 := LC.pauli_mul_self H
  have hY2 : LC.pauli Y * LC.pauli Y = 1 := LC.pauli_mul_self Y
  -- Traces after condFlipU H
  have hHp2 : PHp * PHp = PHp := by
    simp only [PHp, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, hH2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hHm2 : PHm * PHm = PHm := by
    simp only [PHm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hH2]
    ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hHpm : PHp * PHm = 0 := by
    simp only [PHp, PHm, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hH2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hHmp : PHm * PHp = 0 := by
    simp only [PHp, PHm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, hH2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have htr_pp : (PHp * R * PHp).trace = (R.trace + (LC.pauli H * R).trace) / 2 := by
    rw [Matrix.trace_mul_cycle, hHp2]
    simp only [PHp, Matrix.smul_mul, add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul]
    ring
  have htr_mm : (PHm * R * PHm).trace = (R.trace - (LC.pauli H * R).trace) / 2 := by
    rw [Matrix.trace_mul_cycle, hHm2]
    simp only [PHm, Matrix.smul_mul, sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul]
    ring
  have htr_pm : (PHp * R * PHm).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hHmp, Matrix.zero_mul, Matrix.trace_zero]
  have htr_mp : (PHm * R * PHp).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hHpm, Matrix.zero_mul, Matrix.trace_zero]
  -- Identities for PYp, PYm
  have hYp2 : PYp * PYp = PYp := by
    simp only [PYp, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, hY2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hYm2 : PYm * PYm = PYm := by
    simp only [PYm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hY2]
    ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hYpm : PYp * PYm = 0 := by
    simp only [PYp, PYm, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hY2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hYmp : PYm * PYp = 0 := by
    simp only [PYp, PYm, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, hY2]
    ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  -- Helper: biasFlip commutes with flagDataErase on coreOp bot
  have h_erase_bias : ∀ (B : CMatrix (Fin 2)) (A : CMatrix (TC.Dat k)),
      flagDataErase S (biasFlip S τ (S.coreOp (Matrix.single .bot .bot 1) B A)) =
        (((1 + τ) / 2 : ℝ) : ℂ) • ((A.trace / (2 : ℂ) ^ k) • S.coreOp (Matrix.single .bot .bot 1) B 1) +
        (((1 - τ) / 2 : ℝ) : ℂ) • ((A.trace / (2 : ℂ) ^ k) •
          S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * B * pauliX2) 1) := by
    intro B A
    simp only [biasFlip, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      flagFlipU_coreOp_bot, map_add, map_smul, flagDataErase_coreOp_bot]
  have hXX : pauliX2 * (pauliX2 * C * pauliX2) * pauliX2 = C := by
    calc pauliX2 * (pauliX2 * C * pauliX2) * pauliX2
        = (pauliX2 * pauliX2) * C * (pauliX2 * pauliX2) := by simp only [Matrix.mul_assoc]
      _ = C := by rw [pauliX2_mul_self, Matrix.one_mul, Matrix.mul_one]
  -- Evaluate the inner 4 steps (before flagRotWU)
  dsimp only [PHp, PHm] at htr_pp htr_mm htr_pm htr_mp
  simp only [markMap, LinearMap.comp_apply]
  congr 1
  rw [condFlipU_coreOp_bot]
  simp only [map_add, h_erase_bias, htr_pp, htr_mm, htr_pm, htr_mp, zero_div, zero_smul,
    smul_zero, add_zero, hXX, map_smul]
  have hYact : ∀ (B : CMatrix (Fin 2)),
      TD.unitaryConj (condFlipU S Y : CMatrix (Fin D))
        (S.coreOp (Matrix.single .bot .bot 1) B 1) =
      S.coreOp (Matrix.single .bot .bot 1) B PYp +
        S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * B * pauliX2) PYm := by
    intro B
    rw [condFlipU_coreOp_bot]
    change S.coreOp (Matrix.single .bot .bot 1) B (PYp * 1 * PYp) +
        S.coreOp (Matrix.single .bot .bot 1) (B * pauliX2) (PYp * 1 * PYm) +
        S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * B) (PYm * 1 * PYp) +
        S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * B * pauliX2) (PYm * 1 * PYm) = _
    simp only [Matrix.mul_one, hYp2, hYm2, hYpm, hYmp, TC.Sectors.coreOp_zero_right, add_zero]
  simp only [hYact, hXX, smul_add, smul_smul, ← TC.Sectors.coreOp_smul_right]
  -- Collect into C-block and (X C X)-block
  rw [Finset.smul_sum, Fin.sum_univ_two]
  simp only [flipC, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, LC.flowSign,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul,
    ← TC.Sectors.coreOp_smul_right]
  -- Both sides are sums of `coreOp (single .bot .bot 1) C _` and `coreOp (single .bot .bot 1) (X C X) _`
  have hrearr : ∀ (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : CMatrix (TC.Dat k)),
      (S.coreOp (Matrix.single .bot .bot 1) C A₁ +
        S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C * pauliX2) B₁) +
      (S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C * pauliX2) B₂ +
        S.coreOp (Matrix.single .bot .bot 1) C A₂) +
      ((S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C * pauliX2) B₃ +
        S.coreOp (Matrix.single .bot .bot 1) C A₃) +
      (S.coreOp (Matrix.single .bot .bot 1) C A₄ +
        S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C * pauliX2) B₄)) =
      S.coreOp (Matrix.single .bot .bot 1) C (A₁ + A₂ + A₃ + A₄) +
        S.coreOp (Matrix.single .bot .bot 1) (pauliX2 * C * pauliX2) (B₁ + B₂ + B₃ + B₄) := by
    intro A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄
    simp only [TC.Sectors.coreOp_add_right]
    abel
  rw [hrearr]
  have h2k : (2 : ℂ) ^ k ≠ 0 := LC.LCPauliAux.pow2_ne_zero k
  congr 1
  · congr 1
    ext x y
    simp only [PYp, PYm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [h2k]
    ring
  · congr 1
    ext x y
    simp only [PYp, PYm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [h2k]
    ring

private theorem pathProj_zero_decomp (ρ : CMatrix (Fin D)) :
    S.pathProj .zero * ρ * S.pathProj .zero =
      ∑ h : Fin 2, ∑ h' : Fin 2, ∑ u : TC.Dat k, ∑ u' : TC.Dat k,
        ρ (S.lvl .zero h u) (S.lvl .zero h' u') •
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h' 1) (Matrix.single u u' 1) := by
  ext i j
  simp only [mul_pathProj_apply, pathProj_mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨y, h', u', rfl⟩ | ⟨b, rfl⟩
  · by_cases hx : x = .zero
    · subst hx
      by_cases hy : y = .zero
      · subst hy
        simp only [TC.Sectors.path_lvl, ↓reduceIte, TC.Sectors.coreOp_apply_lvl_lvl,
          Matrix.single_apply, and_self, one_mul]
        rw [Finset.sum_eq_single h]
        · rw [Finset.sum_eq_single h']
          · rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single u']
              · simp
              · intro u1 _ hu1; simp [hu1]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro u1 _ hu1
              exact Finset.sum_eq_zero fun u2 _ => by simp [hu1]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro h2 _ hh2
            exact Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => by simp [hh2]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro h1 _ hh1
          exact Finset.sum_eq_zero fun h2 _ => Finset.sum_eq_zero fun u1 _ =>
            Finset.sum_eq_zero fun u2 _ => by simp [hh1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp [TC.Sectors.path_lvl, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hy, Ne.symm hy]
    · simp [TC.Sectors.path_lvl, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hx, Ne.symm hx]
  · simp [TC.Sectors.path_unusedLvl, TC.Sectors.coreOp_apply_unusedLvl_right]
  · simp [TC.Sectors.path_unusedLvl, TC.Sectors.coreOp_apply_unusedLvl_left]
  · simp [TC.Sectors.path_unusedLvl]

private theorem flagRotWU_coreOp_bot (W : LC.Pair (TC.Dat k)) (h h' : Fin 2)
    (A : CMatrix (TC.Dat k)) :
    TD.unitaryConj (flagRotWU S W : CMatrix (Fin D))
      (S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1) A) =
    S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1)
      (LC.gate2 W h * A * (LC.gate2 W h')ᴴ) := by
  have hL : (flagRotWU S W : CMatrix (Fin D)) *
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1) A =
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1) (LC.gate2 W h * A) := by
    have hlb : liveProj S * S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1) A = 0 := by
      simp only [liveProj, TC.Sectors.pathProj, add_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .bot by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .bot by decide),
        TC.Sectors.coreOp_zero_left, add_zero]
    simp only [flagRotWU, add_mul, Finset.sum_mul, hlb, TC.Sectors.unusedProj_mul_coreOp,
      zero_add, add_zero, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
    rw [Finset.sum_eq_single h]
    · rw [Matrix.single_mul_single_same, mul_one]
    · intro g _ hg
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hg, TC.Sectors.coreOp_zero_mid]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR : S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1) (LC.gate2 W h * A) *
      (flagRotWU S W : CMatrix (Fin D))ᴴ =
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1)
        (LC.gate2 W h * A * (LC.gate2 W h')ᴴ) := by
    have hbl : S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1) (LC.gate2 W h * A) *
        liveProj S = 0 := by
      simp only [liveProj, TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .zero by decide),
        Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.bot : TC.Path) ≠ .one by decide),
        TC.Sectors.coreOp_zero_left, add_zero]
    simp only [flagRotWU, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
      conjTranspose_liveProj, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single,
      star_one, TC.Sectors.conjTranspose_unusedProj, mul_add, Finset.mul_sum, hbl,
      TC.Sectors.coreOp_mul_unusedProj, zero_add, add_zero, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, mul_one]
    rw [Finset.sum_eq_single h']
    · rw [Matrix.single_mul_single_same, mul_one]
    · intro g _ hg
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hg.symm, TC.Sectors.coreOp_zero_mid]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [TD.unitaryConj_apply, hL, hR]

private theorem sum_single_diag_eq_one :
    ∑ v : TC.Dat k, Matrix.single v v (1 : ℂ) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro v _ hv; simp [hv]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem trace_single_dat (u0 u0' : TC.Dat k) :
    (Matrix.single u0 u0' (1 : ℂ)).trace = if u0 = u0' then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single u0]
  · by_cases h : u0 = u0' <;> simp [h, eq_comm]
  · intro a _ ha; simp [Ne.symm ha]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem trace_pauli_mul_single (H : LC.PIdx k) (u0 u0' : TC.Dat k) :
    (LC.pauli H * Matrix.single u0 u0' (1 : ℂ)).trace = LC.pauli H u0' u0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single u0']
  · rw [Finset.sum_eq_single u0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem sum_single_sandwich_eq_trace_one (u0 u0' : TC.Dat k) :
    ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      Matrix.single v u (1 : ℂ) * Matrix.single u0 u0' 1 * Matrix.single u v 1 =
      (Matrix.single u0 u0' (1 : ℂ)).trace • 1 := by
  rw [Finset.sum_eq_single u0]
  · simp only [Matrix.single_mul_single_same, mul_one, trace_single_dat]
    by_cases hu : u0 = u0'
    · subst hu
      simp only [↓reduceIte, one_smul, Matrix.single_mul_single_same, mul_one]
      exact sum_single_diag_eq_one
    · rw [if_neg hu, zero_smul]
      exact Finset.sum_eq_zero fun v _ =>
        Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hu) _
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => by
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hu, Matrix.zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem sum_single_sandwich_pauli (H Y : LC.PIdx k) (u0 u0' : TC.Dat k) :
    ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
      (LC.pauli H u' u * (LC.pauli Y)ᵀ v' v) •
        (Matrix.single v u (1 : ℂ) * Matrix.single u0 u0' 1 * Matrix.single u' v' 1) =
      (LC.pauli H * Matrix.single u0 u0' 1).trace • LC.pauli Y := by
  rw [Finset.sum_eq_single u0]
  · simp only [Matrix.single_mul_single_same, mul_one, trace_pauli_mul_single]
    have hcol : ∀ v : TC.Dat k,
        ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
          (LC.pauli H u' u0 * (LC.pauli Y)ᵀ v' v) •
            (Matrix.single v u0' (1 : ℂ) * Matrix.single u' v' 1) =
        LC.pauli H u0' u0 • ∑ v' : TC.Dat k, LC.pauli Y v v' • Matrix.single v v' (1 : ℂ) := by
      intro v
      rw [Finset.sum_eq_single u0']
      · simp only [Matrix.single_mul_single_same, mul_one, Matrix.transpose_apply,
          Finset.smul_sum, smul_smul]
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun v' _ => by
          rw [Matrix.single_mul_single_of_ne _ _ _ _ hu'.symm, smul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hcol, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact sum_single_eq_mat (LC.pauli Y)
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u' _ =>
      Finset.sum_eq_zero fun v' _ => by
        rw [Matrix.single_mul_single_of_ne _ _ _ _ hu, Matrix.zero_mul, smul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem highMark_eq_basis {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) (h h' : Fin 2) (u0 u0' : TC.Dat k) :
    let Ebr := pathOp S (Matrix.single .bot .zero 1)
    let Erb := pathOp S (Matrix.single .zero .bot 1)
    let Z := S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h' 1) (Matrix.single u0 u0' 1)
    markMap S τ H Y θ ((p : ℂ) • (Ebr * Z * Erb)) =
      (∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        LC.branchA2 S p θ (.mark f u v) * Z * (LC.branchA2 S p θ (.mark f u v))ᴴ) +
      (τ : ℂ) • LC.markTerm S p H Y θ Z := by
  intro Ebr Erb Z
  have hp_sq : (Real.sqrt p : ℂ) * star (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.1]
  have hamp_sq : LC.amp2 k * star (LC.amp2 k) = (2 * (2 : ℂ) ^ k)⁻¹ := by
    have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
    simp only [LC.amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    push_cast; rfl
  have hEZ : Ebr * Z * Erb =
      S.coreOp (Matrix.single .bot .bot 1) (Matrix.single h h' 1) (Matrix.single u0 u0' 1) := by
    simp [Ebr, Erb, pathOp, Z]
  have hbr_mul : ∀ (f : Fin 2) (u v u' v' : TC.Dat k),
      LC.branchA2 S p θ (.mark f u v) * Z * (LC.branchA2 S p θ (.mark f u' v'))ᴴ =
      ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) •
        S.coreOp (Matrix.single .bot .bot 1) (Matrix.single (h + f) (h' + f) 1)
          (LC.gate2 θ.W (h + f) *
            (Matrix.single v u 1 * Matrix.single u0 u0' 1 * Matrix.single u' v' 1) *
            (LC.gate2 θ.W (h' + f))ᴴ) := by
    intro f u v u' v'
    have hL : LC.flipWire S .zero .bot f (LC.gate2 θ.W) 1 v u * Z =
        S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h' 1)
          (LC.gate2 θ.W (h + f) * Matrix.single v u 1 * Matrix.single u0 u0' 1) := by
      simp only [LC.flipWire, Z, Finset.sum_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one, Pi.one_apply]
      rw [Finset.sum_eq_single h]
      · rw [Matrix.single_mul_single_same, mul_one]
      · intro g _ hg
        rw [Matrix.single_mul_single_of_ne _ _ _ _ hg, TC.Sectors.coreOp_zero_mid]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hR : S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h' 1)
          (LC.gate2 θ.W (h + f) * Matrix.single v u 1 * Matrix.single u0 u0' 1) *
          (LC.flipWire S .zero .bot f (LC.gate2 θ.W) 1 v' u')ᴴ =
        S.coreOp (Matrix.single .bot .bot 1) (Matrix.single (h + f) (h' + f) 1)
          (LC.gate2 θ.W (h + f) *
            (Matrix.single v u 1 * Matrix.single u0 u0' 1 * Matrix.single u' v' 1) *
            (LC.gate2 θ.W (h' + f))ᴴ) := by
      simp only [LC.flipWire, Matrix.conjTranspose_sum, TC.Sectors.conjTranspose_coreOp,
        Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_mul, Pi.one_apply,
        Finset.mul_sum, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
      rw [Finset.sum_eq_single h']
      · rw [Matrix.single_mul_single_same, mul_one]
        simp only [Matrix.mul_assoc]
      · intro g _ hg
        rw [Matrix.single_mul_single_of_ne _ _ _ _ hg.symm, TC.Sectors.coreOp_zero_mid]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [LC.branchA2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hL, hR]
    congr 1
    calc star (LC.amp2 k * (Real.sqrt p : ℂ)) * (LC.amp2 k * (Real.sqrt p : ℂ))
        = ((Real.sqrt p : ℂ) * star (Real.sqrt p : ℂ)) * (LC.amp2 k * star (LC.amp2 k)) := by
            rw [star_mul]; ring
      _ = (p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹ := by rw [hp_sq, hamp_sq]
  have hsum0 : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
      LC.branchA2 S p θ (.mark f u v) * Z * (LC.branchA2 S p θ (.mark f u v))ᴴ =
      ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) • ∑ f : Fin 2,
        TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D))
          (S.coreOp (Matrix.single .bot .bot 1) (flipC f (Matrix.single h h' 1))
            ((Matrix.single u0 u0' (1 : ℂ)).trace • 1)) := by
    simp_rw [hbr_mul, ← Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [flipC_single, flagRotWU_coreOp_bot]
    simp_rw [← LC.LCFamily1Aux.coreOp_sum_right, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 3
    exact sum_single_sandwich_eq_trace_one u0 u0'
  have hsum1 : LC.markTerm S p H Y θ Z =
      ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) • ∑ f : Fin 2,
        TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D))
          (S.coreOp (Matrix.single .bot .bot 1) (flipC f (Matrix.single h h' 1))
            (((LC.flowSign f : ℂ) * (LC.pauli H * Matrix.single u0 u0' 1).trace) •
              LC.pauli Y)) := by
    rw [LC.markTerm, TC.gramMap_apply, LC.Lab2.sum_univ]
    have hmarkX_eq_zero : ∀ l j : LC.Lab2 k, l.isMark = false → LC.markX H Y j l = 0 := by
      intro l j hl
      cases l with
      | mark _ _ _ => simp [LC.Lab2.isMark] at hl
      | ord _ _ _ => cases j <;> simp [LC.markX]
      | bot => cases j <;> simp [LC.markX]
      | unused => cases j <;> simp [LC.markX]
    have hnon : ∀ l : LC.Lab2 k, l.isMark = false →
        ∑ j : LC.Lab2 k, LC.markX H Y j l • (LC.branchA2 S p θ l * Z * (LC.branchA2 S p θ j)ᴴ) =
          0 := by
      intro l hl
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hmarkX_eq_zero l j hl, zero_smul]
    have hord : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        ∑ j : LC.Lab2 k, LC.markX H Y j (.ord f u v) •
          (LC.branchA2 S p θ (.ord f u v) * Z * (LC.branchA2 S p θ j)ᴴ) = 0 :=
      Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
        hnon (.ord f u v) rfl
    rw [hord, hnon .bot rfl, hnon .unused rfl, zero_add, add_zero, add_zero]
    have hinner_j : ∀ f u v,
        ∑ j : LC.Lab2 k, LC.markX H Y j (.mark f u v) •
          (LC.branchA2 S p θ (.mark f u v) * Z * (LC.branchA2 S p θ j)ᴴ) =
        ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
          ((LC.flowSign f : ℂ) * (LC.pauli H u' u * (LC.pauli Y)ᵀ v' v)) •
            (LC.branchA2 S p θ (.mark f u v) * Z * (LC.branchA2 S p θ (.mark f u' v'))ᴴ) := by
      intro f u v
      rw [LC.Lab2.sum_univ]
      simp only [LC.markX, Matrix.of_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_eq_single f]
      · simp only [↓reduceIte]
      · intro f' _ hf'
        exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by simp [hf']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hinner_j, hbr_mul, smul_smul]
    have hpull : ∀ f : Fin 2,
        ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
          ((LC.flowSign f : ℂ) * (LC.pauli H u' u * (LC.pauli Y)ᵀ v' v) *
            ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹)) •
            S.coreOp (Matrix.single .bot .bot 1) (Matrix.single (h + f) (h' + f) 1)
              (LC.gate2 θ.W (h + f) *
                (Matrix.single v u 1 * Matrix.single u0 u0' 1 * Matrix.single u' v' 1) *
                (LC.gate2 θ.W (h' + f))ᴴ) =
        ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) •
          TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D))
            (S.coreOp (Matrix.single .bot .bot 1) (flipC f (Matrix.single h h' 1))
              (((LC.flowSign f : ℂ) * (LC.pauli H * Matrix.single u0 u0' 1).trace) •
                LC.pauli Y)) := by
      intro f
      rw [flipC_single, flagRotWU_coreOp_bot]
      have hre : ∀ u v u' v' : TC.Dat k,
          ((LC.flowSign f : ℂ) * (LC.pauli H u' u * (LC.pauli Y)ᵀ v' v) *
            ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹)) •
            S.coreOp (Matrix.single .bot .bot 1) (Matrix.single (h + f) (h' + f) 1)
              (LC.gate2 θ.W (h + f) *
                (Matrix.single v u 1 * Matrix.single u0 u0' 1 * Matrix.single u' v' 1) *
                (LC.gate2 θ.W (h' + f))ᴴ) =
          ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) • (LC.flowSign f : ℂ) •
            S.coreOp (Matrix.single .bot .bot 1) (Matrix.single (h + f) (h' + f) 1)
              (LC.gate2 θ.W (h + f) *
                ((LC.pauli H u' u * (LC.pauli Y)ᵀ v' v) •
                  (Matrix.single v u 1 * Matrix.single u0 u0' 1 * Matrix.single u' v' 1)) *
                (LC.gate2 θ.W (h' + f))ᴴ) := by
        intro u v u' v'
        rw [Matrix.mul_smul, Matrix.smul_mul, TC.Sectors.coreOp_smul_right, smul_smul, smul_smul]
        congr 1; ring
      simp_rw [hre, ← Finset.smul_sum]
      congr 1
      simp_rw [← LC.LCFamily1Aux.coreOp_sum_right, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← TC.Sectors.coreOp_smul_right, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 3
      rw [sum_single_sandwich_pauli H Y u0 u0', smul_smul]
    simp_rw [hpull, ← Finset.smul_sum]
  rw [hEZ, map_smul, markMap_coreOp_bot, hsum0, hsum1, map_smul, map_sum, smul_smul, smul_smul]
  have hcomb :
      ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) • ∑ f : Fin 2,
        TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D))
          (S.coreOp (Matrix.single .bot .bot 1) (flipC f (Matrix.single h h' 1))
            ((Matrix.single u0 u0' (1 : ℂ)).trace • 1)) +
      ((τ : ℂ) * ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹)) • ∑ f : Fin 2,
        TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D))
          (S.coreOp (Matrix.single .bot .bot 1) (flipC f (Matrix.single h h' 1))
            (((LC.flowSign f : ℂ) * (LC.pauli H * Matrix.single u0 u0' 1).trace) •
              LC.pauli Y)) =
      ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) • ∑ f : Fin 2,
        TD.unitaryConj (flagRotWU S θ.W : CMatrix (Fin D))
          (S.coreOp (Matrix.single .bot .bot 1) (flipC f (Matrix.single h h' 1))
            ((Matrix.single u0 u0' (1 : ℂ)).trace • 1 +
              ((LC.flowSign f : ℂ) * (τ : ℂ) * (LC.pauli H * Matrix.single u0 u0' 1).trace) •
                LC.pauli Y)) := by
    have hcomm : (τ : ℂ) * ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) =
        ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) * (τ : ℂ) := by ring
    rw [hcomm, ← smul_smul ((p : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) (τ : ℂ), ← smul_add]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← map_smul, ← map_add, ← TC.Sectors.coreOp_smul_right, ← TC.Sectors.coreOp_add_right,
      smul_smul]
    congr 3
    ring
  exact hcomb.symm

/-- Exact agreement between `markMap` on the diverted path-0 block and the mark part of
`LC.boxA2` (including all biased correlations `τ ∈ [-1, 1]` and all `H, Y`). -/
theorem highMark_eq {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (_hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) (ρ : CMatrix (Fin D)) :
    let Ebr := pathOp S (Matrix.single .bot .zero 1)
    let Erb := pathOp S (Matrix.single .zero .bot 1)
    markMap S τ H Y θ ((p : ℂ) • (Ebr * ρ * Erb)) =
      (∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        LC.branchA2 S p θ (.mark f u v) * (liveProj S * ρ * liveProj S) *
          (LC.branchA2 S p θ (.mark f u v))ᴴ) +
      (τ : ℂ) • LC.markTerm S p H Y θ (liveProj S * ρ * liveProj S) := by
  intro Ebr Erb
  have hE_zero : Ebr * ρ * Erb = Ebr * (S.pathProj .zero * ρ * S.pathProj .zero) * Erb := by
    have h1 : Ebr * S.pathProj .zero = Ebr := by simp [Ebr, pathOp, TC.Sectors.pathProj]
    have h2 : S.pathProj .zero * Erb = Erb := by simp [Erb, pathOp, TC.Sectors.pathProj]
    calc Ebr * ρ * Erb = (Ebr * S.pathProj .zero) * ρ * (S.pathProj .zero * Erb) := by rw [h1, h2]
      _ = Ebr * (S.pathProj .zero * ρ * S.pathProj .zero) * Erb := by simp only [Matrix.mul_assoc]
  have hmark_zero : ∀ f u v,
      LC.branchA2 S p θ (.mark f u v) * liveProj S =
        LC.branchA2 S p θ (.mark f u v) * S.pathProj .zero := by
    intro f u v
    simp only [LC.branchA2, LC.flipWire, Matrix.smul_mul, Finset.sum_mul, liveProj,
      TC.Sectors.pathProj, mul_add, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, smul_zero, add_zero]
  have hmark_zero_adj : ∀ f u v,
      liveProj S * (LC.branchA2 S p θ (.mark f u v))ᴴ =
        S.pathProj .zero * (LC.branchA2 S p θ (.mark f u v))ᴴ := by
    intro f u v
    have h := congrArg Matrix.conjTranspose (hmark_zero f u v)
    simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj, TC.Sectors.conjTranspose_pathProj] using h
  -- Lift from basis elements to arbitrary ρ via pathProj_zero_decomp
  have hRHS_zero :
      (∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        LC.branchA2 S p θ (.mark f u v) * (liveProj S * ρ * liveProj S) *
          (LC.branchA2 S p θ (.mark f u v))ᴴ) +
      (τ : ℂ) • LC.markTerm S p H Y θ (liveProj S * ρ * liveProj S) =
      (∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        LC.branchA2 S p θ (.mark f u v) * (S.pathProj .zero * ρ * S.pathProj .zero) *
          (LC.branchA2 S p θ (.mark f u v))ᴴ) +
      (τ : ℂ) • LC.markTerm S p H Y θ (S.pathProj .zero * ρ * S.pathProj .zero) := by
    have h1 : ∀ f u v f' u' v',
        LC.branchA2 S p θ (.mark f u v) * (liveProj S * ρ * liveProj S) *
          (LC.branchA2 S p θ (.mark f' u' v'))ᴴ =
        LC.branchA2 S p θ (.mark f u v) * (S.pathProj .zero * ρ * S.pathProj .zero) *
          (LC.branchA2 S p θ (.mark f' u' v'))ᴴ := by
      intro f u v f' u' v'
      calc LC.branchA2 S p θ (.mark f u v) * (liveProj S * ρ * liveProj S) *
            (LC.branchA2 S p θ (.mark f' u' v'))ᴴ
          = (LC.branchA2 S p θ (.mark f u v) * liveProj S) * ρ *
            (liveProj S * (LC.branchA2 S p θ (.mark f' u' v'))ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (LC.branchA2 S p θ (.mark f u v) * S.pathProj .zero) * ρ *
            (S.pathProj .zero * (LC.branchA2 S p θ (.mark f' u' v'))ᴴ) := by
              rw [hmark_zero, hmark_zero_adj]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hsum_eq :
        ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          LC.branchA2 S p θ (.mark f u v) * (liveProj S * ρ * liveProj S) *
            (LC.branchA2 S p θ (.mark f u v))ᴴ =
        ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          LC.branchA2 S p θ (.mark f u v) * (S.pathProj .zero * ρ * S.pathProj .zero) *
            (LC.branchA2 S p θ (.mark f u v))ᴴ :=
      Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => h1 f u v f u v
    have hterm_eq :
        LC.markTerm S p H Y θ (liveProj S * ρ * liveProj S) =
        LC.markTerm S p H Y θ (S.pathProj .zero * ρ * S.pathProj .zero) := by
      rw [LC.markTerm, TC.gramMap_apply, TC.gramMap_apply]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      cases b with
      | mark f u v =>
        cases c with
        | mark f' u' v' => rw [h1]
        | ord _ _ _ => simp only [LC.markX, Matrix.of_apply, zero_smul]
        | bot => simp only [LC.markX, Matrix.of_apply, zero_smul]
        | unused => simp only [LC.markX, Matrix.of_apply, zero_smul]
      | ord f u v =>
        have h0 : LC.markX H Y c (.ord f u v) = 0 := by cases c <;> simp [LC.markX]
        rw [h0, zero_smul, zero_smul]
      | bot =>
        have h0 : LC.markX H Y c .bot = 0 := by cases c <;> simp [LC.markX]
        rw [h0, zero_smul, zero_smul]
      | unused =>
        have h0 : LC.markX H Y c .unused = 0 := by cases c <;> simp [LC.markX]
        rw [h0, zero_smul, zero_smul]
    rw [hsum_eq, hterm_eq]
  rw [hE_zero, hRHS_zero, pathProj_zero_decomp S ρ]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
    map_sum, map_smul]
  -- Pull sums over (h, h', u0, u0') outside the (f, u, v) sum on RHS
  have hrhs_pull :
      (∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
        ∑ h : Fin 2, ∑ h' : Fin 2, ∑ u0 : TC.Dat k, ∑ u0' : TC.Dat k,
          ρ (S.lvl .zero h u0) (S.lvl .zero h' u0') •
            (LC.branchA2 S p θ (.mark f u v) *
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h' 1) (Matrix.single u0 u0' 1) *
              (LC.branchA2 S p θ (.mark f u v))ᴴ)) =
      ∑ h : Fin 2, ∑ h' : Fin 2, ∑ u0 : TC.Dat k, ∑ u0' : TC.Dat k,
        ρ (S.lvl .zero h u0) (S.lvl .zero h' u0') •
          (∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            LC.branchA2 S p θ (.mark f u v) *
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h' 1) (Matrix.single u0 u0' 1) *
              (LC.branchA2 S p θ (.mark f u v))ᴴ) := by
    let G : Fin 2 → TC.Dat k → TC.Dat k → Fin 2 → Fin 2 → TC.Dat k → TC.Dat k → CMatrix (Fin D) :=
      fun f u v h h' u0 u0' =>
        ρ (S.lvl .zero h u0) (S.lvl .zero h' u0') •
          (LC.branchA2 S p θ (.mark f u v) *
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h' 1) (Matrix.single u0 u0' 1) *
            (LC.branchA2 S p θ (.mark f u v))ᴴ)
    have hsw : (∑ f, ∑ u, ∑ v, ∑ h, ∑ h', ∑ u0, ∑ u0', G f u v h h' u0 u0') =
        ∑ h, ∑ h', ∑ u0, ∑ u0', ∑ f, ∑ u, ∑ v, G f u v h h' u0 u0' := by
      have h1 : (∑ f, ∑ u, ∑ v, ∑ h, ∑ h', ∑ u0, ∑ u0', G f u v h h' u0 u0') =
          ∑ p1 : Fin 2 × TC.Dat k × TC.Dat k, ∑ p2 : Fin 2 × Fin 2 × TC.Dat k × TC.Dat k,
            G p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2 := by
        simp only [Fintype.sum_prod_type]
      have h2 : (∑ h, ∑ h', ∑ u0, ∑ u0', ∑ f, ∑ u, ∑ v, G f u v h h' u0 u0') =
          ∑ p2 : Fin 2 × Fin 2 × TC.Dat k × TC.Dat k, ∑ p1 : Fin 2 × TC.Dat k × TC.Dat k,
            G p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2 := by
        simp only [Fintype.sum_prod_type]
      rw [h1, h2, Finset.sum_comm]
    change (∑ f, ∑ u, ∑ v, ∑ h, ∑ h', ∑ u0, ∑ u0', G f u v h h' u0 u0') = _
    rw [hsw]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ =>
      Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u0' _ => ?_
    simp only [G, Finset.smul_sum]
  rw [hrhs_pull, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u0 _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u0' _ => ?_
  rw [smul_comm (τ : ℂ), ← smul_add, ← highMark_eq_basis S hp H Y θ h h' u0 u0']
  simp only [smul_comm (p : ℂ), map_smul]
  rfl

/-- Total live action of `LC.boxA2` decomposes into `highGoA` on the attenuated live block plus
`markMap` on the diverted path-0 block. -/
theorem boxA2_live_decomp {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) (ρ : CMatrix (Fin D)) :
    let Np := (Real.sqrt (1 - p) : ℂ) • S.pathProj .zero + S.pathProj .one
    let Ebr := pathOp S (Matrix.single .bot .zero 1)
    let Erb := pathOp S (Matrix.single .zero .bot 1)
    MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (liveProj S * ρ * liveProj S) =
      highGoA S θ (Np * (liveProj S * ρ * liveProj S) * Np) +
        markMap S τ H Y θ ((p : ℂ) • (Ebr * ρ * Erb)) := by
  intro Np Ebr Erb
  rw [LC.boxA2_affine S hτ p H Y θ, LinearMap.add_apply, LinearMap.smul_apply,
    LC.boxA2_tau_zero, TC.krausOf_stine, TC.ofKraus_apply, LC.Lab2.sum_univ]
  have hbot : LC.branchA2 S p θ .bot * (liveProj S * ρ * liveProj S) *
      (LC.branchA2 S p θ .bot)ᴴ = 0 := by
    simp only [LC.branchA2, ← Matrix.mul_assoc, bot_mul_liveProj, zero_mul]
  have hun : LC.branchA2 S p θ .unused * (liveProj S * ρ * liveProj S) *
      (LC.branchA2 S p θ .unused)ᴴ = 0 := by
    simp only [LC.branchA2, ← Matrix.mul_assoc, unused_mul_liveProj, zero_mul]
  rw [hbot, hun, add_zero, add_zero, highGoA_live_eq, highMark_eq S hp hτ H Y θ ρ, add_assoc]

end HighActive

end

end Indefinite.V2
