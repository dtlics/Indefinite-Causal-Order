import Indefinite.PBTGroupAlgebra
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.GroupTheory.Perm.Sign

/-!
# PBT track 3: Coxeter relations and the degenerate affine Hecke algebra `H(2)`

**Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
register?" (`app:port`), bound `eq:portbound`, cited there from Christandl et al. (CMP 2021,
Lemmas 3.6–3.7): on each Young diagram the transposition sum acts by the total content, and
branching adds one box. Along the Okounkov–Vershik route this content rule starts from the local
structure studied here: the Jucys–Murphy elements `X_i`, `X_{i+1}` and the Coxeter generator
`s_i = (i, i+1)` satisfy the relations of the degenerate affine Hecke algebra `H(2)`, and in a
unitary representation these relations force the joint eigenvalues ("weights") to move by the
rules below.

**Plan.** Tier C outline Part 5.11, row `PBTCoxeter` ("`s_iX_is_i = X_{i+1} − s_i`;
`[s_i, X_j] = 0` for `j ∉ {i,i+1}`; the degenerate affine Hecke `H(2)` lemmas"), for the external
results X1 and X2 of Part 6 (the one- and two-sided port-based-teleportation spectrum behind
`PortBound` and `PortBoundTwoSided`). It replaces `LAppJMElements` and the local part of the
`LAppOVSpectrum*` modules of the `LAppYoung*` track (lower-bound appendix outline, Part 3 item E1,
and §5.1).

**Contents.**
* Adjacent transpositions `sAdj i = (i, i+1) ∈ ℂ[S_{n+1}]` for `i : Fin n` (sites `i.castSucc`
  and `i.succ`) and the Coxeter relations: `sAdj_mul_self` (`s_i² = 1`), `commute_sAdj_sAdj`
  (`s_is_j = s_js_i` for `|i − j| ≥ 2`), `sAdj_braid` (`s_is_{i+1}s_i = s_{i+1}s_is_{i+1}`); the
  `s_i` generate `S_{n+1}` (`perm_induction_sAdj`, `commute_of_commute_sAdj`).
* The relations with the Jucys–Murphy elements: `sAdj_jm_sAdj` (`s_iX_is_i = X_{i+1} − s_i`) and
  its equivalent forms `jm_succ_eq_sAdj`, `sAdj_mul_jm_castSucc` (`s_iX_i + 1 = X_{i+1}s_i`),
  `jm_castSucc_mul_sAdj` (`X_is_i + 1 = s_iX_{i+1}`), `sAdj_jm_succ_sAdj`; `commute_sAdj_jm`
  (`[s_i, X_j] = 0` for `j ∉ {i, i+1}`); `s_i` commutes with `X_i + X_{i+1}` and `X_iX_{i+1}`.
* The `H(2)` lemmas, for operators `s`, `X`, `Y` on a complex inner product space with `s² = 1`,
  `sX + 1 = Ys` and `s`, `X` symmetric (`IsH2`). For `v ≠ 0` with `Xv = av` and `Yv = bv`:
  `a ≠ b` (`IsH2.weight_ne`); `b = a + 1 ⇒ sv = v` and `b = a − 1 ⇒ sv = −v`
  (`IsH2.apply_eq_self`, `IsH2.apply_eq_neg`, with the converses `IsH2.succ_of_apply_eq_self`,
  `IsH2.pred_of_apply_eq_neg`); otherwise the swapped vector `heckeSwap s a b v = sv − (b − a)⁻¹v`
  is nonzero and has weight `(b, a)` (`IsH2.heckeSwap_ne_zero`, `IsH2.X_heckeSwap`,
  `IsH2.Y_heckeSwap`), and it keeps the eigenvalue of every operator commuting with `s`
  (`heckeSwap_eigen_of_commute`).
* Instances from representations: for an algebra map `ρ : ℂ[S_{n+1}] → End E` in which the
  transpositions act by symmetric operators (`IsH2.ofAlgHom`), or the permutations act
  isometrically (`IsH2.ofIsometry`), `IsH2 (ρ s_i) (ρ X_i) (ρ X_{i+1})` holds.

**Conventions.** As in `PBTGroupAlgebra`, indices are 0-based: for `i : Fin n`, `sAdj i` swaps the
sites `i.castSucc` and `i.succ` of `Fin (n + 1)` (the paper's `s_{i+1} = (i+1, i+2)`), and
`jm i.castSucc`, `jm i.succ` are the paper's `X_{i+1}`, `X_{i+2}`. In the docstrings below
`s_i = sAdj i`, `X_i = jm i.castSucc` and `X_{i+1} = jm i.succ`. Weights are complex numbers and
eigenvector hypotheses are pointwise (`X v = a • v`); the operators are linear endomorphisms
(`Module.End ℂ E`) of an arbitrary complex inner product space (no completeness or finite
dimension is needed), with symmetry in the sense of `LinearMap.IsSymmetric`.

**Consumers.** `PBTWeightsLocal` (joint weights of a unitary representation: `a₁ = 0` from
`jm_zero`; `a_{i+1} ≠ a_i`; `a_{i+1} = a_i ± 1 ⇒ s_iv = ±v`; otherwise the swapped weight occurs,
through `IsH2.ofAlgHom`/`IsH2.ofIsometry`, `commute_sAdj_jm` and `heckeSwap_eigen_of_commute`;
the pattern `(a, a ± 1, a)` is excluded with `sAdj_braid`); later `PBTContentVectors2` and
`PBTShapeProjections` (generation of `S_{n+1}` by the `s_i`).
-/

namespace Indefinite
namespace PBT

noncomputable section

/-! ### Adjacent transpositions and the Coxeter relations -/

variable {n : ℕ}

/-- The adjacent transposition `s_i = (i, i+1) ∈ ℂ[S_{n+1}]` for `i : Fin n` (0-based sites
`i.castSucc` and `i.succ`): the Coxeter generators of `S_{n+1}`. -/
def sAdj (i : Fin n) : PermAlg (n + 1) := transp i.castSucc i.succ

theorem sAdj_def (i : Fin n) : sAdj i = transp i.castSucc i.succ := rfl

theorem sAdj_eq_ofPerm (i : Fin n) : sAdj i = ofPerm (Equiv.swap i.castSucc i.succ) := rfl

/-- Coxeter relation `s_i² = 1`. -/
@[simp] theorem sAdj_mul_self (i : Fin n) : sAdj i * sAdj i = 1 :=
  transp_mul_self _ _

/-- Transpositions with disjoint supports commute. -/
private theorem commute_transp_transp {k : ℕ} {a b c d : Fin k} (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : Commute (transp a b) (transp c d) := by
  show transp a b * transp c d = transp c d * transp a b
  rw [transp, ofPerm_mul_transp, Equiv.swap_apply_of_ne_of_ne hca hcb,
    Equiv.swap_apply_of_ne_of_ne hda hdb]

/-- Coxeter relation for distant generators: `s_is_j = s_js_i` when `|i − j| ≥ 2`. -/
theorem commute_sAdj_sAdj {i j : Fin n} (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    Commute (sAdj i) (sAdj j) := by
  unfold sAdj
  apply commute_transp_transp <;> refine Fin.ne_of_val_ne ?_ <;>
    simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

/-- Coxeter (braid) relation: `s_is_{i+1}s_i = s_{i+1}s_is_{i+1}`; both sides are the
transposition `(i, i+2)`. -/
theorem sAdj_braid {i j : Fin n} (h : (j : ℕ) = i + 1) :
    sAdj i * sAdj j * sAdj i = sAdj j * sAdj i * sAdj j := by
  have hj : j.castSucc = i.succ := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have h1 : j.succ ≠ i.castSucc :=
    Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have h2 : j.succ ≠ i.succ := Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega)
  have h3 : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  simp only [sAdj, hj, transp_conj, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h1.symm]

/-- Induction along words in the adjacent transpositions: the `s_i` generate `S_{n+1}` as a
monoid (`Equiv.Perm.mclosure_swap_castSucc_succ`). -/
@[elab_as_elim]
theorem perm_induction_sAdj {p : Equiv.Perm (Fin (n + 1)) → Prop} (σ : Equiv.Perm (Fin (n + 1)))
    (one : p 1) (mul : ∀ τ (i : Fin n), p τ → p (τ * Equiv.swap i.castSucc i.succ)) : p σ :=
  Submonoid.induction_of_closure_eq_top_right (Equiv.Perm.mclosure_swap_castSucc_succ n) σ one
    fun τ _ ⟨i, hi⟩ hτ => by subst hi; exact mul τ i hτ

/-- An element commuting with the image of every `s_i` under an algebra map out of `ℂ[S_{n+1}]`
commutes with the whole image (for `ρ = AlgHom.id`: an element commuting with every `s_i` is
central). -/
theorem commute_of_commute_sAdj {A : Type*} [Semiring A] [Algebra ℂ A]
    (ρ : PermAlg (n + 1) →ₐ[ℂ] A) {T : A} (h : ∀ i, Commute (ρ (sAdj i)) T)
    (x : PermAlg (n + 1)) : Commute (ρ x) T := by
  induction x using induction_ofPerm with
  | hσ σ =>
    induction σ using perm_induction_sAdj with
    | one => simp only [map_one]; exact Commute.one_left T
    | mul τ i hτ => simp only [map_mul]; exact hτ.mul_left (h i)
  | hadd x y hx hy => rw [map_add]; exact hx.add_left hy
  | hsmul c x hx => rw [map_smul]; exact hx.smul_left c

/-! ### Adjacent transpositions and Jucys–Murphy elements -/

/-- **`s_iX_is_i = X_{i+1} − s_i`.** Conjugation by `s_i` maps the transpositions `(j, i)`,
`j < i`, to `(j, i+1)`, and `X_{i+1}` has the one extra term `(i, i+1) = s_i`. -/
theorem sAdj_jm_sAdj (i : Fin n) : sAdj i * jm i.castSucc * sAdj i = jm i.succ - sAdj i := by
  -- `{j < i + 1} = {j ≤ i} = {i} ∪ {j < i}`
  have hI : (Finset.Iio i.succ : Finset (Fin (n + 1))) = Finset.Iic i.castSucc := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.le_castSucc_iff]
  -- `X_{i+1} = s_i + Σ_{j < i} (j, i+1)`
  have hsucc : jm i.succ = sAdj i + ∑ j ∈ Finset.Iio i.castSucc, transp j i.succ := by
    rw [jm, hI, Finset.Iic_eq_cons_Iio, Finset.sum_cons, sAdj_def]
  rw [hsucc, add_sub_cancel_left, jm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < i.castSucc := Finset.mem_Iio.mp hj
  rw [sAdj_def, transp_conj, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hj'.ne (hj'.trans Fin.castSucc_lt_succ).ne]

/-- The recursion `X_{i+1} = s_iX_is_i + s_i` (Okounkov–Vershik's definition of the Jucys–Murphy
elements from `X_1 = 0`). -/
theorem jm_succ_eq_sAdj (i : Fin n) :
    jm i.succ = sAdj i * jm i.castSucc * sAdj i + sAdj i :=
  sub_eq_iff_eq_add.mp (sAdj_jm_sAdj i).symm

/-- Degenerate affine Hecke relation `s_iX_i + 1 = X_{i+1}s_i`. -/
theorem sAdj_mul_jm_castSucc (i : Fin n) : sAdj i * jm i.castSucc + 1 = jm i.succ * sAdj i := by
  have h := congrArg (· * sAdj i) (sAdj_jm_sAdj i)
  simp only [mul_assoc, sAdj_mul_self, mul_one, sub_mul] at h
  rw [h, sub_add_cancel]

/-- Degenerate affine Hecke relation `X_is_i + 1 = s_iX_{i+1}`. -/
theorem jm_castSucc_mul_sAdj (i : Fin n) : jm i.castSucc * sAdj i + 1 = sAdj i * jm i.succ := by
  have h := congrArg (sAdj i * ·) (sAdj_jm_sAdj i)
  simp only [← mul_assoc, sAdj_mul_self, one_mul, mul_sub] at h
  rw [h, sub_add_cancel]

/-- `s_iX_{i+1}s_i = X_i + s_i`. -/
theorem sAdj_jm_succ_sAdj (i : Fin n) : sAdj i * jm i.succ * sAdj i = jm i.castSucc + sAdj i := by
  rw [← jm_castSucc_mul_sAdj, add_mul, mul_assoc, sAdj_mul_self, mul_one, one_mul]

/-- `[s_i, X_j] = 0` for `j ∉ {i, i+1}`. -/
theorem commute_sAdj_jm {i : Fin n} {j : Fin (n + 1)} (h₁ : j ≠ i.castSucc) (h₂ : j ≠ i.succ) :
    Commute (sAdj i) (jm j) :=
  commute_transp_jm (Ne.symm h₁) (Ne.symm h₂)
    ⟨fun hlt => lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp hlt) (Ne.symm h₂),
      fun hlt => Fin.castSucc_lt_succ.trans hlt⟩

/-- `s_i` commutes with `X_i + X_{i+1}`. -/
theorem commute_sAdj_jm_add (i : Fin n) : Commute (sAdj i) (jm i.castSucc + jm i.succ) := by
  show sAdj i * (jm i.castSucc + jm i.succ) = (jm i.castSucc + jm i.succ) * sAdj i
  rw [mul_add, add_mul, ← jm_castSucc_mul_sAdj, eq_sub_of_add_eq (sAdj_mul_jm_castSucc i)]
  abel

/-- `s_i` commutes with `X_iX_{i+1}`. -/
theorem commute_sAdj_jm_mul (i : Fin n) : Commute (sAdj i) (jm i.castSucc * jm i.succ) := by
  show sAdj i * (jm i.castSucc * jm i.succ) = jm i.castSucc * jm i.succ * sAdj i
  rw [← mul_assoc, eq_sub_of_add_eq (sAdj_mul_jm_castSucc i), sub_mul, one_mul, mul_assoc,
    ← jm_castSucc_mul_sAdj, mul_add, mul_one, ← mul_assoc, add_sub_cancel_right,
    (jm_commute i.castSucc i.succ).eq]

/-! ### The degenerate affine Hecke algebra `H(2)` and its self-adjoint representations -/

section H2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `IsH2 s X Y`: the operators `s`, `X`, `Y` on a complex inner product space satisfy the
relations of the degenerate affine Hecke algebra `H(2)` used below, `s² = 1` and `sX + 1 = Ys`,
and `s` and `X` are symmetric. (In the applications `s = ρ(s_i)`, `X = ρ(X_i)`, `Y = ρ(X_{i+1})`
for a unitary representation `ρ`; then also `XY = YX` and `Y` is symmetric, but the lemmas below
do not need this.) -/
structure IsH2 (s X Y : Module.End ℂ E) : Prop where
  /-- `s² = 1`. -/
  sq : s * s = 1
  /-- The degenerate affine Hecke relation `sX + 1 = Ys`. -/
  hecke : s * X + 1 = Y * s
  /-- `s` is symmetric. -/
  symm_s : LinearMap.IsSymmetric s
  /-- `X` is symmetric. -/
  symm_X : LinearMap.IsSymmetric X

/-- The Okounkov–Vershik swap of a vector `v` of weight `(a, b)`: `s v − (b − a)⁻¹ v`. When
`a ≠ b` it has weight `(b, a)` (`IsH2.X_heckeSwap`, `IsH2.Y_heckeSwap`), and it is nonzero unless
`b = a ± 1` (`IsH2.heckeSwap_ne_zero`). -/
def heckeSwap (s : Module.End ℂ E) (a b : ℂ) (v : E) : E := s v - (b - a)⁻¹ • v

/-- `s v = heckeSwap s a b v + (b − a)⁻¹ v`: the action of `s` on a weight vector in terms of its
swap. -/
theorem apply_eq_heckeSwap_add (s : Module.End ℂ E) (a b : ℂ) (v : E) :
    s v = heckeSwap s a b v + (b - a)⁻¹ • v :=
  (sub_add_cancel _ _).symm

/-- The swap keeps the eigenvalue of every operator `Z` commuting with `s` (for the joint weights:
`X_j` with `j ∉ {i, i+1}`, by `commute_sAdj_jm`). -/
theorem heckeSwap_eigen_of_commute {s Z : Module.End ℂ E} (hZ : Commute Z s) {v : E} {c : ℂ}
    (hZv : Z v = c • v) (a b : ℂ) : Z (heckeSwap s a b v) = c • heckeSwap s a b v := by
  have h1 : Z (s v) = c • s v := by
    rw [← Module.End.mul_apply, hZ.eq, Module.End.mul_apply, hZv, map_smul]
  rw [heckeSwap, map_sub, map_smul, h1, hZv, smul_sub, smul_comm c]

/-- An eigenvalue of a symmetric operator on a nonzero vector is real. -/
private theorem conj_eq_of_apply_eq_smul {X : Module.End ℂ E} (hX : LinearMap.IsSymmetric X)
    {v : E} (hv : v ≠ 0) {a : ℂ} (h : X v = a • v) : (starRingEnd ℂ) a = a := by
  have h1 := hX v v
  rw [h, inner_smul_left, inner_smul_right] at h1
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv : inner ℂ v v ≠ 0) h1

namespace IsH2

variable {s X Y : Module.End ℂ E}

theorem apply_apply (h : IsH2 s X Y) (v : E) : s (s v) = v := by
  rw [← Module.End.mul_apply, h.sq, Module.End.one_apply]

/-- The other Hecke relation `Xs + 1 = sY` (conjugate `sX + 1 = Ys` by `s`). -/
theorem X_mul_s (h : IsH2 s X Y) : X * s + 1 = s * Y := by
  calc X * s + 1 = s * (s * X + 1) * s := by
        rw [mul_add, add_mul, ← mul_assoc s s X, h.sq, one_mul, mul_one, h.sq]
    _ = s * Y := by rw [h.hecke, mul_assoc, mul_assoc, h.sq, mul_one]

theorem hecke_apply (h : IsH2 s X Y) (v : E) : s (X v) + v = Y (s v) := by
  simpa only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] using
    DFunLike.congr_fun h.hecke v

theorem X_mul_s_apply (h : IsH2 s X Y) (v : E) : X (s v) + v = s (Y v) := by
  simpa only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] using
    DFunLike.congr_fun h.X_mul_s v

/-- **`H(2)` lemma 1: `a ≠ b`.** If `a = b`, then `(X − a)(sv) = −v`, so `‖v‖² = 0` because `X` is
symmetric with the real eigenvalue `a`. (For the joint weights: `a_{i+1} ≠ a_i`.) -/
theorem weight_ne (h : IsH2 s X Y) {v : E} (hv : v ≠ 0) {a b : ℂ} (hX : X v = a • v)
    (hY : Y v = b • v) : a ≠ b := by
  intro hab
  rw [← hab] at hY
  have ha := conj_eq_of_apply_eq_smul h.symm_X hv hX
  have h1 := h.X_mul_s_apply v
  rw [hY, map_smul] at h1
  -- `X (s v) = a • s v − v`
  have h2 : X (s v) = a • s v - v := eq_sub_of_add_eq h1
  have h3 := h.symm_X v (s v)
  rw [hX, h2, inner_smul_left, inner_sub_right, inner_smul_right, ha] at h3
  have h4 : inner ℂ v v = 0 := by linear_combination h3
  exact hv (inner_self_eq_zero.mp h4)

/-- **`H(2)` lemma 2: `b = a + 1 ⇒ sv = v`.** The vector `w = sv − v` satisfies `Xw = (a + 1)w`,
so `⟪v, w⟫ = 0`; and `sw = −w`, so `‖w‖² = ⟪sv, w⟫ = ⟪v, sw⟫ = −⟪v, w⟫ = 0`. -/
theorem apply_eq_self (h : IsH2 s X Y) {v : E} {a b : ℂ} (hX : X v = a • v) (hY : Y v = b • v)
    (hb : b = a + 1) : s v = v := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
  have ha := conj_eq_of_apply_eq_smul h.symm_X hv hX
  have h1 := h.X_mul_s_apply v
  rw [hY, map_smul, hb] at h1
  have h2 : X (s v) = (a + 1) • s v - v := eq_sub_of_add_eq h1
  -- `w = s v − v` has `X`-eigenvalue `a + 1` and `s w = −w`
  have hXw : X (s v - v) = (a + 1) • (s v - v) := by
    rw [map_sub, hX, h2]
    simp only [smul_sub, add_smul, one_smul]
    abel
  have hsw : s (s v - v) = -(s v - v) := by
    rw [map_sub, h.apply_apply, neg_sub]
  have hvw : inner ℂ v (s v - v) = 0 := by
    have h3 := h.symm_X v (s v - v)
    rw [hX, hXw, inner_smul_left, inner_smul_right, ha] at h3
    linear_combination -h3
  have hww : inner ℂ (s v - v) (s v - v) = 0 := by
    have h4 := h.symm_s v (s v - v)
    rw [hsw, inner_neg_right, hvw, neg_zero] at h4
    rw [inner_sub_left, h4, hvw, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)

/-- **`H(2)` lemma 2′: `b = a − 1 ⇒ sv = −v`.** As `apply_eq_self` with `w = sv + v`. -/
theorem apply_eq_neg (h : IsH2 s X Y) {v : E} {a b : ℂ} (hX : X v = a • v) (hY : Y v = b • v)
    (hb : b = a - 1) : s v = -v := by
  by_cases hv : v = 0
  · rw [hv, map_zero, neg_zero]
  have ha := conj_eq_of_apply_eq_smul h.symm_X hv hX
  have h1 := h.X_mul_s_apply v
  rw [hY, map_smul, hb] at h1
  have h2 : X (s v) = (a - 1) • s v - v := eq_sub_of_add_eq h1
  -- `w = s v + v` has `X`-eigenvalue `a − 1` and `s w = w`
  have hXw : X (s v + v) = (a - 1) • (s v + v) := by
    rw [map_add, hX, h2]
    simp only [smul_add, sub_smul, one_smul]
    abel
  have hsw : s (s v + v) = s v + v := by
    rw [map_add, h.apply_apply, add_comm]
  have hvw : inner ℂ v (s v + v) = 0 := by
    have h3 := h.symm_X v (s v + v)
    rw [hX, hXw, inner_smul_left, inner_smul_right, ha] at h3
    linear_combination h3
  have hww : inner ℂ (s v + v) (s v + v) = 0 := by
    have h4 := h.symm_s v (s v + v)
    rw [hsw, hvw] at h4
    rw [inner_add_left, h4, hvw, add_zero]
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hww)

/-- Converse of `apply_eq_self`: if `sv = v` with `v ≠ 0`, then `b = a + 1`. -/
theorem succ_of_apply_eq_self (h : IsH2 s X Y) {v : E} (hv : v ≠ 0) {a b : ℂ}
    (hX : X v = a • v) (hY : Y v = b • v) (hs : s v = v) : b = a + 1 := by
  have h1 := h.hecke_apply v
  rw [hX, map_smul, hs, hY] at h1
  have h2 : (a + 1 - b) • v = 0 := by rw [sub_smul, add_smul, one_smul, h1, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)).symm

/-- Converse of `apply_eq_neg`: if `sv = −v` with `v ≠ 0`, then `b = a − 1`. -/
theorem pred_of_apply_eq_neg (h : IsH2 s X Y) {v : E} (hv : v ≠ 0) {a b : ℂ}
    (hX : X v = a • v) (hY : Y v = b • v) (hs : s v = -v) : b = a - 1 := by
  have h1 := h.hecke_apply v
  rw [hX, map_smul, hs, smul_neg, map_neg, hY] at h1
  have h2 : (b - a + 1) • v = 0 := by
    rw [add_smul, sub_smul, one_smul, sub_eq_add_neg, add_assoc, h1, add_neg_cancel]
  have h3 := (smul_eq_zero.mp h2).resolve_right hv
  linear_combination h3

/-- **`H(2)` lemma 3, first half: the swap has `X`-eigenvalue `b`.** Purely algebraic:
`Xsv = sYv − v = b·sv − v`. -/
theorem X_heckeSwap (h : IsH2 s X Y) {v : E} {a b : ℂ} (hX : X v = a • v) (hY : Y v = b • v)
    (hab : a ≠ b) : X (heckeSwap s a b v) = b • heckeSwap s a b v := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 := h.X_mul_s_apply v
  rw [hY, map_smul] at h1
  have h2 : X (s v) = b • s v - v := eq_sub_of_add_eq h1
  have key : b * (b - a)⁻¹ = 1 + (b - a)⁻¹ * a := by
    have hc : (b - a) * (b - a)⁻¹ = 1 := mul_inv_cancel₀ hba
    linear_combination hc
  rw [heckeSwap, map_sub, map_smul, hX, h2, smul_sub, smul_smul, smul_smul, key, add_smul,
    one_smul]
  abel

/-- **`H(2)` lemma 3, second half: the swap has `Y`-eigenvalue `a`.** Purely algebraic:
`Ysv = sXv + v = a·sv + v`. -/
theorem Y_heckeSwap (h : IsH2 s X Y) {v : E} {a b : ℂ} (hX : X v = a • v) (hY : Y v = b • v)
    (hab : a ≠ b) : Y (heckeSwap s a b v) = a • heckeSwap s a b v := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 := h.hecke_apply v
  rw [hX, map_smul] at h1
  -- `h1 : a • s v + v = Y (s v)`
  have key : (b - a)⁻¹ * b = 1 + a * (b - a)⁻¹ := by
    have hc : (b - a) * (b - a)⁻¹ = 1 := mul_inv_cancel₀ hba
    linear_combination hc
  rw [heckeSwap, map_sub, map_smul, hY, ← h1, smul_sub, smul_smul, smul_smul, key, add_smul,
    one_smul]
  abel

/-- **`H(2)` lemma 3, nonvanishing: unless `b = a ± 1` the swap of `v ≠ 0` is nonzero.** If
`sv = cv` with `c = (b − a)⁻¹`, then `v = s²v = c²v`, so `c = ±1`. (If `a = b` then `c = 0` and
`sv = 0` is impossible since `s² = 1`.) -/
theorem heckeSwap_ne_zero (h : IsH2 s X Y) {v : E} (hv : v ≠ 0) {a b : ℂ} (h₁ : b ≠ a + 1)
    (h₂ : b ≠ a - 1) : heckeSwap s a b v ≠ 0 := by
  intro h0
  rw [heckeSwap] at h0
  have hs : s v = (b - a)⁻¹ • v := sub_eq_zero.mp h0
  -- `v = s (s v) = c² v` with `c = (b − a)⁻¹`
  have h3 : v = ((b - a)⁻¹ * (b - a)⁻¹) • v := by
    calc v = s (s v) := (h.apply_apply v).symm
      _ = ((b - a)⁻¹ * (b - a)⁻¹) • v := by rw [hs, map_smul, hs, smul_smul]
  have h4 : ((b - a)⁻¹ * (b - a)⁻¹ - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← h3, sub_self]
  have h5 : (b - a)⁻¹ * (b - a)⁻¹ = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hv)
  rcases mul_self_eq_one_iff.mp h5 with h6 | h6
  · apply h₁
    have h7 : b - a = 1 := by rw [← inv_inv (b - a), h6, inv_one]
    linear_combination h7
  · apply h₂
    have h7 : b - a = -1 := by rw [← inv_inv (b - a), h6, inv_neg_one]
    linear_combination h7

/-- Transpositions act by symmetric operators when the permutations act isometrically: a
transposition is an isometric involution. -/
private theorem transp_isSymmetric_of_isometry {k : ℕ} (ρ : PermAlg k →ₐ[ℂ] Module.End ℂ E)
    (hρ : ∀ (σ : Equiv.Perm (Fin k)) (x y : E),
      inner ℂ (ρ (ofPerm σ) x) (ρ (ofPerm σ) y) = inner ℂ x y) (a b : Fin k) :
    LinearMap.IsSymmetric (ρ (transp a b)) := by
  intro x y
  have hy : ρ (transp a b) (ρ (transp a b) y) = y := by
    rw [← Module.End.mul_apply, ← map_mul ρ, transp_mul_self, map_one, Module.End.one_apply]
  calc inner ℂ (ρ (transp a b) x) y
      = inner ℂ (ρ (transp a b) x) (ρ (transp a b) (ρ (transp a b) y)) := by rw [hy]
    _ = inner ℂ x (ρ (transp a b) y) := hρ (Equiv.swap a b) x _

/-- **`H(2)` from a representation.** For an algebra map `ρ : ℂ[S_{n+1}] → End E` in which every
transposition acts by a symmetric operator, `(ρ s_i, ρ X_i, ρ X_{i+1})` satisfies `IsH2`. -/
theorem ofAlgHom (ρ : PermAlg (n + 1) →ₐ[ℂ] Module.End ℂ E)
    (hρ : ∀ a b : Fin (n + 1), LinearMap.IsSymmetric (ρ (transp a b))) (i : Fin n) :
    IsH2 (ρ (sAdj i)) (ρ (jm i.castSucc)) (ρ (jm i.succ)) where
  sq := by simpa only [map_mul, map_one] using congrArg ρ (sAdj_mul_self i)
  hecke := by simpa only [map_mul, map_add, map_one] using congrArg ρ (sAdj_mul_jm_castSucc i)
  symm_s := hρ i.castSucc i.succ
  symm_X := by
    rw [jm, map_sum]
    exact LinearMap.isSymmetric_sum _ fun j _ => hρ j _

/-- **`H(2)` from a unitary representation.** For an algebra map `ρ : ℂ[S_{n+1}] → End E` in which
every permutation acts isometrically, `(ρ s_i, ρ X_i, ρ X_{i+1})` satisfies `IsH2`. -/
theorem ofIsometry (ρ : PermAlg (n + 1) →ₐ[ℂ] Module.End ℂ E)
    (hρ : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x y : E),
      inner ℂ (ρ (ofPerm σ) x) (ρ (ofPerm σ) y) = inner ℂ x y) (i : Fin n) :
    IsH2 (ρ (sAdj i)) (ρ (jm i.castSucc)) (ρ (jm i.succ)) :=
  ofAlgHom ρ (transp_isSymmetric_of_isometry ρ hρ) i

end IsH2

end H2

end

end PBT
end Indefinite
