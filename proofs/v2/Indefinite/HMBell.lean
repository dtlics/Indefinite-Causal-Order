import Indefinite.HMGamma

/-!
# Lemma 7 blueprint: Bell insertions and the recorded measurement

Section 5.3 and Appendix H (`sec:errproof`) of the paper.

* `insMat i` is the insertion `A_i` of `|Φ⟩_{X_i Q}` (input registers `X_i = 0`, `Q = 0`);
* `moveQMat j` moves the query register into the new register `Y_j` (the map `T_j`);
* `retDom S i`: "restrict the insertion `A_i` to tensors annihilated by every remaining `X`–`Y`
  contraction, including those with the unpaired `Y_i`";
* on the direct sum (`BigT`, index `(i, z)`), `A v = Σ_i A_i v_i`, `B = H A`, `W = B G^{-1/2}`
  with `G = B†B` (pseudo-inverse square root via the functional calculus);
* `v = W† w` (`retPart`), `w₀ = (I - W W†) w` (`restPart`), and the split (eq. `noise-ideal`)
  `w'_j = V_j v_j` for `j ∈ S`, `w'_j = V_j T_j w₀ / √(d - k)` for `j ∉ S`, with the single-block
  polar parts `V_j = B_j (B_j† B_j)^{-1/2}` (formed on `S ∪ {j}` for new labels);
* `errE`, `errR`: the errors `e_j` and `R_j` of eq. (`noise-step`).

The exact rules (`noise-new`) and (`noise-return`) are `pj_gam_new` and `pj_gam_ins`.
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- The insertion `A_i` of the Bell pair `|Φ⟩_{X_i Q}`:
`(A_i u)(x, y, q, m) = d^{-1/2} [x_i = q] u(x[i ↦ 0], y, 0, m)`. -/
def insMat (i : Fin d) : Matrix (Idx d M) (Idx d M) ℂ := fun z z' =>
  if z.1.1 i = z.2.1 ∧ z'.1.1 = Function.update z.1.1 i 0 ∧ z'.1.2 = z.1.2 ∧ z'.2.1 = 0 ∧
      z'.2.2 = z.2.2
  then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- The map `T_j` moving `Q` into the new register `Y_j`:
`(T_j w)(x, y, q, m) = [q = 0] w(x, y[j ↦ 0], y_j, m)`. -/
def moveQMat (j : Fin d) : Matrix (Idx d M) (Idx d M) ℂ := fun z z' =>
  if z.2.1 = 0 ∧ z'.1.1 = z.1.1 ∧ z'.1.2 = Function.update z.1.2 j 0 ∧ z'.2.1 = z.1.2 j ∧
      z'.2.2 = z.2.2
  then 1 else 0

/-- The domain of the return test for label `i`. -/
def retDom (S : Finset (Fin d)) (i : Fin d) : Submodule ℂ (Ten d M) :=
  suppSub S ⊓ (⨅ (z : Idx d M) (_ : z.1.1 i ≠ 0 ∨ z.2.1 ≠ 0), LinearMap.ker (coord z)) ⊓
    ⨅ (l : Fin d) (_ : l ∈ S.erase i) (m : Fin d) (_ : m ∈ S) (z : Idx d M),
      LinearMap.ker (contrF l m z)

/-- The matrix of the orthogonal projection onto a subspace. -/
def projMat {ι : Type} [Fintype ι] [DecidableEq ι] (K : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM :
    Matrix ι ι ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)).symm K.starProjection

/-- The projector `H` onto traceless tensors. -/
def tlMat (S : Finset (Fin d)) : Matrix (Idx d M) (Idx d M) ℂ := projMat (tlSub (M := M) S)

/-- The direct sum of copies of `Ten d M`, indexed by the label. -/
abbrev BigT (d : ℕ) (M : Type) [Fintype M] := EuclideanSpace ℂ (Fin d × Idx d M)

/-- The block `j` of the direct sum. -/
def sliceMat (j : Fin d) : Matrix (Idx d M) (Fin d × Idx d M) ℂ :=
  fun z p => if p = (j, z) then 1 else 0

def slice (u : BigT d M) (j : Fin d) : Ten d M := mact (sliceMat j) u

/-- The direct sum of the return domains. -/
def bigDom (S : Finset (Fin d)) : Submodule ℂ (BigT d M) :=
  ⨅ j : Fin d, Submodule.comap (Matrix.toEuclideanLin (sliceMat (M := M) j))
    (if j ∈ S then retDom S j else ⊥)

/-- `A v = Σ_{i ∈ S} A_i v_i` (restricted to the return domains). -/
def bigA (S : Finset (Fin d)) : Matrix (Idx d M) (Fin d × Idx d M) ℂ := fun z p =>
  if p.1 ∈ S then
    ((insMat (M := M) p.1 * projMat (retDom (M := M) S p.1) : Matrix (Idx d M) (Idx d M) ℂ) z p.2)
  else 0

/-- `B = H A`. -/
def bigB (S : Finset (Fin d)) : Matrix (Idx d M) (Fin d × Idx d M) ℂ := tlMat S * bigA S

/-- `x ↦ x^{-1/2}` on `(0, ∞)`, `0` elsewhere. -/
def invSqrtFn (x : ℝ) : ℝ := if 0 < x then (Real.sqrt x)⁻¹ else 0

/-- The polar part `B (B†B)^{-1/2}` (pseudo-inverse on the kernel). -/
def polarPart {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    Matrix m n ℂ :=
  B * (Matrix.isHermitian_conjTranspose_mul_self B).cfc invSqrtFn

/-- `W = B G^{-1/2}`. -/
def bigW (S : Finset (Fin d)) : Matrix (Idx d M) (Fin d × Idx d M) ℂ := polarPart (bigB S)

/-- The return components `v = W† w`. -/
def retPart (S : Finset (Fin d)) (w : Ten d M) : BigT d M := mact (bigW S)ᴴ w

/-- The orthogonal remainder `w₀ = (I - W W†) w`. -/
def restPart (S : Finset (Fin d)) (w : Ten d M) : Ten d M := w - mact (bigW S) (retPart S w)

/-- The single-block polar part `V_i = B_i (B_i† B_i)^{-1/2}`. -/
def blkV (S : Finset (Fin d)) (i : Fin d) : Matrix (Idx d M) (Idx d M) ℂ :=
  polarPart (tlMat S * insMat i * projMat (retDom (M := M) S i))

/-- The recorded measurement (eq. `noise-ideal`). -/
def split (S : Finset (Fin d)) (w : Ten d M) (j : Fin d) : Ten d M :=
  if j ∈ S then mact (blkV S j) (slice (retPart S w) j)
  else (((Real.sqrt ((d - S.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
    mact (blkV (insert j S) j) (mact (moveQMat j) (restPart S w))

/-- The error `e_j = P_j Γ_S w₀` for old labels, `0` for new labels. -/
def errE (S : Finset (Fin d)) (w : Ten d M) (j : Fin d) (U : UG d) : Vis d M :=
  if j ∈ S then pj U j (gam S (restPart S w) U) else 0

/-- The remainder `R_j` of eq. (`noise-step`). -/
def errR (S : Finset (Fin d)) (w : Ten d M) (j : Fin d) (U : UG d) : Vis d M :=
  pj U j (gam S w U) - gam (insert j S) (split S w j) U - errE S w j U

/-! ### Auxiliary lemmas (private) -/

/-- Reindexing a sum over functions: move the value of coordinate `i` from `a` to `b`. -/
private theorem hmb_sum_update_ite {ι α R : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [AddCommMonoid R] (i : ι) (a b : α) (F : (ι → α) → R) :
    ∑ x : ι → α, (if x i = a then F (Function.update x i b) else 0) =
      ∑ x : ι → α, (if x i = b then F x else 0) := by
  have hinv : Function.Involutive
      (fun x : ι → α => Function.update x i (Equiv.swap a b (x i))) := by
    intro x
    simp only [Function.update_self, Equiv.swap_apply_self, Function.update_idem,
      Function.update_eq_self]
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ (fun x => ?_)
  simp only [Function.Involutive.coe_toPerm, Function.update_self]
  by_cases hx : x i = a
  · rw [if_pos hx, hx, Equiv.swap_apply_left, if_pos rfl]
  · have hne : ¬ Equiv.swap a b (x i) = b := by
      intro h
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
      exact hx h
    rw [if_neg hx, if_neg hne]

/-- Splitting a sum over functions at coordinate `i`. -/
private theorem hmb_sum_update_zero {ι α R : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [AddCommMonoid R] (i : ι) (o : α) (F : (ι → α) → α → R) :
    ∑ x : ι → α, F (Function.update x i o) (x i) =
      ∑ a : α, ∑ x : ι → α, (if x i = o then F x a else 0) := by
  have h1 : ∀ x : ι → α, F (Function.update x i o) (x i) =
      ∑ a : α, (if x i = a then F (Function.update x i o) a else 0) := by
    intro x
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => hmb_sum_update_ite i a o (fun x => F x a))

private theorem hmb_mact_apply {m n : Type} [Fintype n] (A : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) (i : m) : mact A v i = ∑ j, A i j * v j := rfl

private theorem hmb_coord_apply (z : Idx d M) (w : Ten d M) : coord z w = w z := rfl

private theorem hmb_gam_apply (S : Finset (Fin d)) (w : Ten d M) (U : UG d) (c : Fin d × M) :
    gam S w U c = (d : ℂ) ^ S.card * ∑ z : Hid d, w (z, c) *
      ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) l *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) l)) := rfl

private theorem hmb_insMat_entry (i : Fin d) (z z' : Idx d M) :
    insMat (M := M) i z z' =
      if z.1.1 i = z.2.1 ∧ z'.1.1 = Function.update z.1.1 i 0 ∧ z'.1.2 = z.1.2 ∧ z'.2.1 = 0 ∧
          z'.2.2 = z.2.2
      then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) else 0 := rfl

private theorem hmb_moveQMat_entry (j : Fin d) (z z' : Idx d M) :
    moveQMat (M := M) j z z' =
      if z.2.1 = 0 ∧ z'.1.1 = z.1.1 ∧ z'.1.2 = Function.update z.1.2 j 0 ∧ z'.2.1 = z.1.2 j ∧
          z'.2.2 = z.2.2
      then 1 else 0 := rfl

/-- `(A_i u)(x, y, q, m) = d^{-1/2} [x_i = q] u(x[i ↦ 0], y, 0, m)`. -/
private theorem hmb_insMat_apply (i : Fin d) (u : Ten d M) (x y : Fin d → Fin d) (q : Fin d)
    (m : M) :
    mact (insMat i) u ((x, y), (q, m)) =
      if x i = q then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * u ((Function.update x i 0, y), (0, m))
      else 0 := by
  rw [hmb_mact_apply, Fintype.sum_eq_single ((Function.update x i 0, y), ((0 : Fin d), m))]
  · rw [hmb_insMat_entry]
    by_cases hq : x i = q
    · simp [hq]
    · simp [hq]
  · intro z' hz'
    rw [hmb_insMat_entry, if_neg, zero_mul]
    rintro ⟨-, h1, h2, h3, h4⟩
    exact hz' (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))

/-- `(T_j w)(x, y, q, m) = [q = 0] w(x, y[j ↦ 0], y_j, m)`. -/
private theorem hmb_moveQMat_apply (j : Fin d) (w : Ten d M) (x y : Fin d → Fin d) (q : Fin d)
    (m : M) :
    mact (moveQMat j) w ((x, y), (q, m)) =
      if q = 0 then w ((x, Function.update y j 0), (y j, m)) else 0 := by
  rw [hmb_mact_apply, Fintype.sum_eq_single ((x, Function.update y j 0), (y j, m))]
  · rw [hmb_moveQMat_entry]
    by_cases hq : q = 0
    · simp [hq]
    · simp [hq]
  · intro z' hz'
    rw [hmb_moveQMat_entry, if_neg, zero_mul]
    rintro ⟨-, h1, h2, h3, h4⟩
    exact hz' (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))

private theorem hmb_moveQMat_apply_zero (j : Fin d) (w : Ten d M) (x y : Fin d → Fin d)
    (m : M) :
    mact (moveQMat j) w ((x, y), (0, m)) = w ((x, Function.update y j 0), (y j, m)) := by
  rw [hmb_moveQMat_apply, if_pos rfl]

private theorem hmb_basisProjection_apply (V : Matrix (Fin d) (Fin d) ℂ) (j a b : Fin d) :
    ICO.SwitchObservable.basisProjection V j a b = V a j * star (V b j) := by
  simp [ICO.SwitchObservable.basisProjection, Matrix.mul_apply, Matrix.single,
    Matrix.conjTranspose_apply, ite_and]

private theorem hmb_kron_apply {l m n p : Type} (A : Matrix l m ℂ) (B : Matrix n p ℂ)
    (i₁ : l) (i₂ : n) (j₁ : m) (j₂ : p) :
    Matrix.kronecker A B (i₁, i₂) (j₁, j₂) = A i₁ j₁ * B i₂ j₂ := rfl

/-- `(P_j v)(q, m) = u_j(q) ⟨u_j, v(·, m)⟩`. -/
private theorem hmb_pj_apply (U : UG d) (j : Fin d) (v : Vis d M) (q : Fin d) (m : M) :
    pj U j v (q, m) = (U : Matrix (Fin d) (Fin d) ℂ) q j *
      ∑ q' : Fin d, star ((U : Matrix (Fin d) (Fin d) ℂ) q' j) * v (q', m) := by
  rw [pj, colProj, hmb_mact_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q' _ => ?_)
  rw [Fintype.sum_eq_single m]
  · rw [hmb_kron_apply, hmb_basisProjection_apply, Matrix.one_apply_eq, mul_one,
      mul_assoc]
  · intro m' hm'
    rw [hmb_kron_apply, Matrix.one_apply_ne (Ne.symm hm'), mul_zero, zero_mul]

/-- A vector whose query part is proportional to the column `u_i` is an eigenvector of every
`P_j`. -/
private theorem hmb_pj_col (U : UG d) (i j : Fin d) (v : Vis d M) (c : M → ℂ)
    (hv : ∀ q m, v (q, m) = (U : Matrix (Fin d) (Fin d) ℂ) q i * c m) :
    pj U j v = if j = i then v else 0 := by
  have hU : ∑ k : Fin d, star ((U : Matrix (Fin d) (Fin d) ℂ) k j) *
      (U : Matrix (Fin d) (Fin d) ℂ) k i = if j = i then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Matrix.star_apply] using h
  ext ⟨q, m⟩
  rw [hmb_pj_apply]
  have hs : ∑ q' : Fin d, star ((U : Matrix (Fin d) (Fin d) ℂ) q' j) * v (q', m) =
      (if j = i then 1 else 0) * c m := by
    rw [← hU, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q' _ => ?_)
    rw [hv, mul_assoc]
  rw [hs]
  split_ifs with hji
  · rw [hv, hji, one_mul]
  · simp

private theorem hmb_cc :
    ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd, Complex.ofReal_inv,
    Complex.ofReal_natCast]

private theorem hmb_suppSub_zero {S : Finset (Fin d)} {w : Ten d M}
    (hw : w ∈ suppSub (M := M) S) (z : Idx d M) (hz : ¬ Good S z.1) : w z = 0 := by
  simp only [suppSub, Submodule.mem_iInf, LinearMap.mem_ker] at hw
  exact hw z hz

private theorem hmb_retDom_zero {S : Finset (Fin d)} {i : Fin d} {u : Ten d M}
    (hu : u ∈ retDom (M := M) S i) (z : Idx d M) (hz : z.1.1 i ≠ 0 ∨ z.2.1 ≠ 0) :
    u z = 0 := by
  simp only [retDom, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu.1.2 z hz

private theorem hmb_contrF_apply (i j : Fin d) (z : Idx d M) (w : Ten d M) :
    contrF i j z w = ∑ a : Fin d,
      w ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2) := by
  simp only [contrF, LinearMap.sum_apply, hmb_coord_apply]

private theorem hmb_contrQF_apply (i : Fin d) (z : Idx d M) (w : Ten d M) :
    contrQF i z w = ∑ a : Fin d, w ((Function.update z.1.1 i a, z.1.2), (a, z.2.2)) := by
  simp only [contrQF, LinearMap.sum_apply, hmb_coord_apply]

/-- The core sum identity behind rule (`noise-new`). -/
private theorem hmb_new_core (j q : Fin d) (u : Fin d → ℂ)
    (W : (Fin d → Fin d) → (Fin d → Fin d) → Fin d → ℂ)
    (P : (Fin d → Fin d) → (Fin d → Fin d) → ℂ)
    (hW : ∀ (x y : Fin d → Fin d) (b : Fin d), (x j ≠ 0 ∨ y j ≠ 0) → W x y b = 0)
    (hP : ∀ x y : Fin d → Fin d, P (Function.update x j 0) (Function.update y j 0) = P x y)
    (c : ℂ) :
    ∑ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      (if x j = q then c * W (Function.update x j 0) (Function.update y j 0) (y j) else 0) *
        (u (x j) * star (u (y j)) * P x y) =
    c * u q * ∑ x : Fin d → Fin d, ∑ b : Fin d, ∑ y : Fin d → Fin d,
      W x y b * star (u b) * P x y := by
  have h1 : ∀ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      (if x j = q then c * W (Function.update x j 0) (Function.update y j 0) (y j) else 0) *
        (u (x j) * star (u (y j)) * P x y) =
      if x j = q then c * u q * ∑ y : Fin d → Fin d,
        W (Function.update x j 0) (Function.update y j 0) (y j) * star (u (y j)) *
          P (Function.update x j 0) (Function.update y j 0) else 0 := by
    intro x
    by_cases hx : x j = q
    · rw [if_pos hx, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [if_pos hx, hx, hP]
      ring
    · rw [if_neg hx]
      exact Finset.sum_eq_zero (fun y _ => by rw [if_neg hx, zero_mul])
  have h2 : ∀ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      W x (Function.update y j 0) (y j) * star (u (y j)) * P x (Function.update y j 0) =
      ∑ b : Fin d, ∑ y : Fin d → Fin d, W x y b * star (u b) * P x y := by
    intro x
    refine (hmb_sum_update_zero j 0 (fun y' b => W x y' b * star (u b) * P x y')).trans ?_
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases hy : y j = 0
    · rw [if_pos hy]
    · rw [if_neg hy, hW x y b (Or.inr hy), zero_mul, zero_mul]
  have h3 : ∀ x : Fin d → Fin d, (if x j = 0 then c * u q * ∑ y : Fin d → Fin d,
      W x (Function.update y j 0) (y j) * star (u (y j)) * P x (Function.update y j 0)
      else 0) =
      c * u q * ∑ b : Fin d, ∑ y : Fin d → Fin d, W x y b * star (u b) * P x y := by
    intro x
    by_cases hx : x j = 0
    · rw [if_pos hx, h2]
    · rw [if_neg hx]
      refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun b _ =>
        Finset.sum_eq_zero (fun y _ => ?_)))).symm
      rw [hW x y b (Or.inl hx), zero_mul, zero_mul]
  calc ∑ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
        (if x j = q then c * W (Function.update x j 0) (Function.update y j 0) (y j) else 0) *
          (u (x j) * star (u (y j)) * P x y)
      = ∑ x : Fin d → Fin d, (if x j = q then c * u q * ∑ y : Fin d → Fin d,
          W (Function.update x j 0) (Function.update y j 0) (y j) * star (u (y j)) *
            P (Function.update x j 0) (Function.update y j 0) else 0) :=
        Finset.sum_congr rfl (fun x _ => h1 x)
    _ = ∑ x : Fin d → Fin d, (if x j = 0 then c * u q * ∑ y : Fin d → Fin d,
          W x (Function.update y j 0) (y j) * star (u (y j)) * P x (Function.update y j 0)
          else 0) :=
        hmb_sum_update_ite j q 0 (fun x' => c * u q * ∑ y : Fin d → Fin d,
          W x' (Function.update y j 0) (y j) * star (u (y j)) * P x' (Function.update y j 0))
    _ = ∑ x : Fin d → Fin d, c * u q * ∑ b : Fin d, ∑ y : Fin d → Fin d,
          W x y b * star (u b) * P x y :=
        Finset.sum_congr rfl (fun x _ => h3 x)
    _ = c * u q * ∑ x : Fin d → Fin d, ∑ b : Fin d, ∑ y : Fin d → Fin d,
          W x y b * star (u b) * P x y := (Finset.mul_sum _ _ _).symm

/-- Reordering the sums on the left-hand side of rule (`noise-new`). -/
private theorem hmb_sum_comm_left (u : Fin d → ℂ)
    (W : (Fin d → Fin d) → (Fin d → Fin d) → Fin d → ℂ)
    (P : (Fin d → Fin d) → (Fin d → Fin d) → ℂ) (D : ℂ) :
    ∑ q' : Fin d, star (u q') * (D * ∑ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      W x y q' * P x y) =
    D * ∑ x : Fin d → Fin d, ∑ b : Fin d, ∑ y : Fin d → Fin d,
      W x y b * star (u b) * P x y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun y _ => ?_)))
  ring

private theorem hmb_final_alg (A Z c : ℂ) (n : ℕ) (hcc : c * c * (d : ℂ) = 1) :
    A * ((d : ℂ) ^ n * Z) = c * ((d : ℂ) ^ (n + 1) * (c * A * Z)) := by
  linear_combination (-(A * (d : ℂ) ^ n * Z)) * hcc

/-- The trace of the reduced state is the squared norm. -/
private theorem hmb_trace_hidTrace (v : Ten d M) :
    ∑ c : Fin d × M, hidTrace v c c = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ z : Idx d M, v z * star (v z) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    rfl
  rw [h1]
  calc ∑ c : Fin d × M, hidTrace v c c
      = ∑ c : Fin d × M, ∑ h : Hid d, v (h, c) * star (v (h, c)) := rfl
    _ = ∑ h : Hid d, ∑ c : Fin d × M, v (h, c) * star (v (h, c)) := Finset.sum_comm
    _ = ∑ z : Idx d M, v z * star (v z) :=
        (Fintype.sum_prod_type (fun z : Idx d M => v z * star (v z))).symm

/-- `Ω ⊗ id` preserves the trace. -/
private theorem hmb_trace_omegaQ (X : CMatrix (Fin d × M)) :
    ∑ c : Fin d × M, omegaQ X c c = ∑ c : Fin d × M, X c c := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  calc ∑ c : Fin d × M, omegaQ X c c
      = ∑ q : Fin d, ∑ m : M, (d : ℂ)⁻¹ * ∑ a : Fin d, X (a, m) (a, m) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun m _ => if_pos rfl))
    _ = ∑ m : M, ∑ a : Fin d, X (a, m) (a, m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    _ = ∑ a : Fin d, ∑ m : M, X (a, m) (a, m) := Finset.sum_comm
    _ = ∑ c : Fin d × M, X c c := (Fintype.sum_prod_type (fun c : Fin d × M => X c c)).symm

private theorem hmb_norm_eq_of_trace (v v' : Ten d M)
    (h : ∑ c : Fin d × M, hidTrace v c c = ∑ c : Fin d × M, hidTrace v' c c) :
    ‖v‖ = ‖v'‖ := by
  rw [hmb_trace_hidTrace, hmb_trace_hidTrace] at h
  have h2 : ‖v‖ ^ 2 = ‖v'‖ ^ 2 := Complex.ofReal_injective h
  rw [← Real.sqrt_sq (norm_nonneg v), h2, Real.sqrt_sq (norm_nonneg v')]

/-- The reduced state after a Bell insertion. -/
private theorem hmb_hidTrace_insMat (S : Finset (Fin d)) (i : Fin d) (u : Ten d M)
    (hu : u ∈ retDom (M := M) S i) :
    hidTrace (mact (insMat i) u) = omegaQ (hidTrace u) := by
  have hu0 : ∀ (x y : Fin d → Fin d) (a : Fin d) (m : M), (x i ≠ 0 ∨ a ≠ 0) →
      u ((x, y), (a, m)) = 0 := fun x y a m h => hmb_retDom_zero hu ((x, y), (a, m)) h
  have hstar : star ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  ext ⟨q, m⟩ ⟨q', m'⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin d → Fin d) → ℂ, ∀ x, F x = (d : ℂ)⁻¹ * ∑ y : Fin d → Fin d,
      u ((x, y), (0, m)) * star (u ((x, y), (0, m'))) := ⟨_, fun _ => rfl⟩
  have hR : ∑ a : Fin d, ∑ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      u ((x, y), (a, m)) * star (u ((x, y), (a, m'))) =
      ∑ x : Fin d → Fin d, (if x i = 0 then ∑ y : Fin d → Fin d,
        u ((x, y), (0, m)) * star (u ((x, y), (0, m'))) else 0) := by
    rw [Fintype.sum_eq_single (0 : Fin d)]
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x i = 0
      · rw [if_pos hx]
      · rw [if_neg hx]
        exact Finset.sum_eq_zero (fun y _ => by rw [hu0 x y 0 m (Or.inl hx), zero_mul])
    · intro a ha
      exact Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => by
        rw [hu0 x y a m (Or.inr ha), zero_mul]))
  simp only [hidTrace, omegaQ, Fintype.sum_prod_type]
  rw [hR]
  by_cases hqq : q = q'
  · rw [if_pos hqq, ← hqq]
    have h1 : ∀ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
        mact (insMat i) u ((x, y), (q, m)) * star (mact (insMat i) u ((x, y), (q, m'))) =
        if x i = q then F (Function.update x i 0) else 0 := by
      intro x
      by_cases hx : x i = q
      · rw [if_pos hx, hF, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [hmb_insMat_apply, hmb_insMat_apply, if_pos hx, if_pos hx, star_mul, hstar,
          ← hmb_cc (d := d)]
        ring
      · rw [if_neg hx]
        exact Finset.sum_eq_zero (fun y _ => by rw [hmb_insMat_apply, if_neg hx, zero_mul])
    rw [Finset.sum_congr rfl (fun x _ => h1 x), hmb_sum_update_ite i q 0 F, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x i = 0
    · rw [if_pos hx, if_pos hx, hF]
    · rw [if_neg hx, if_neg hx, mul_zero]
  · rw [if_neg hqq]
    refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
    rw [hmb_insMat_apply, hmb_insMat_apply]
    by_cases hx : x i = q
    · have hx' : ¬ x i = q' := fun h => hqq (hx.symm.trans h)
      rw [if_neg hx', star_zero, mul_zero]
    · rw [if_neg hx, zero_mul]

/-- The memory marginal (query traced out) is unchanged by `T_j`. -/
private theorem hmb_trQ_moveQ (S : Finset (Fin d)) (j : Fin d) (hj : j ∉ S) (w : Ten d M)
    (hw : w ∈ suppSub (M := M) S) (m m' : M) :
    ∑ a : Fin d, hidTrace (mact (moveQMat j) w) (a, m) (a, m') =
      ∑ a : Fin d, hidTrace w (a, m) (a, m') := by
  have hw0 : ∀ (x y : Fin d → Fin d) (c : Fin d × M), y j ≠ 0 → w ((x, y), c) = 0 := by
    intro x y c hy
    apply hmb_suppSub_zero hw
    intro hg
    exact hy (hg j hj).2
  simp only [hidTrace, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (0 : Fin d)]
  · simp only [hmb_moveQMat_apply_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine (hmb_sum_update_zero j 0
      (fun y' b => w ((x, y'), (b, m)) * star (w ((x, y'), (b, m'))))).trans ?_
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases hy : y j = 0
    · rw [if_pos hy]
    · rw [if_neg hy, hw0 x y (b, m) hy, zero_mul]
  · intro a ha
    exact Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => by
      rw [hmb_moveQMat_apply, if_neg ha, zero_mul]))

/-- `T_j` maps `Q`-traceless tensors into the return domain of the new label. -/
private theorem hmb_moveQ_retDom (S : Finset (Fin d)) (j : Fin d) (hj : j ∉ S) (w : Ten d M)
    (hw : w ∈ suppSub (M := M) S) (hq : IsQTL S w) :
    mact (moveQMat j) w ∈ retDom (M := M) (insert j S) j := by
  obtain ⟨htl, hqc⟩ := hq
  have htl' : w ∈ tlSub (M := M) S := htl
  simp only [tlSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at htl'
  have hcontr : ∀ l ∈ S, ∀ m ∈ S, ∀ z : Idx d M, contrF l m z w = 0 := htl'.2
  have hw0 : ∀ z : Idx d M, ¬ Good S z.1 → w z = 0 := fun z hz => hmb_suppSub_zero hw z hz
  simp only [retDom, suppSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨x, y⟩, ⟨q, mm⟩⟩ hg
    rw [hmb_coord_apply, hmb_moveQMat_apply]
    split_ifs with hq0
    · apply hw0
      intro hg'
      apply hg
      intro l hl
      have hlS : l ∉ S := fun h => hl (Finset.mem_insert_of_mem h)
      have hlj : l ≠ j := fun h => hl (h ▸ Finset.mem_insert_self j S)
      have h2 := hg' l hlS
      simp only [Function.update_of_ne hlj] at h2
      exact h2
    · rfl
  · rintro ⟨⟨x, y⟩, ⟨q, mm⟩⟩ hz
    rw [hmb_coord_apply, hmb_moveQMat_apply]
    split_ifs with hq0
    · apply hw0
      intro hg'
      rcases hz with hz | hz
      · exact hz (hg' j hj).1
      · exact hz hq0
    · rfl
  · intro l hl m hm z
    rw [Finset.erase_insert hj] at hl
    obtain ⟨⟨x, y⟩, ⟨q, mm⟩⟩ := z
    rw [hmb_contrF_apply]
    by_cases hq0 : q = 0
    · rcases Finset.mem_insert.mp hm with hmj | hmS
      · have h := hqc l hl ((x, Function.update y j 0), (0, mm))
        rw [hmb_contrQF_apply] at h
        rw [hmj]
        simp only [hmb_moveQMat_apply, if_pos hq0, Function.update_idem, Function.update_self]
        exact h
      · have hmj : m ≠ j := fun h => hj (h ▸ hmS)
        have h := hcontr l hl m hmS ((x, Function.update y j 0), (y j, mm))
        rw [hmb_contrF_apply] at h
        simp only [hmb_moveQMat_apply, if_pos hq0, Function.update_comm hmj,
          Function.update_of_ne hmj.symm]
        exact h
    · simp only [hmb_moveQMat_apply, if_neg hq0, Finset.sum_const_zero]

private theorem hmb_invSqrtFn_cube (x : ℝ) :
    invSqrtFn x * invSqrtFn x * x * invSqrtFn x = invSqrtFn x := by
  unfold invSqrtFn
  split_ifs with hx
  · rw [← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne', one_mul]
  · simp

/-! ### Exact rules -/

/-- Rule (`noise-new`): `P_j Γ_S w = d^{-1/2} Γ_{S ∪ {j}} A_j T_j w` for `j ∉ S`. -/
theorem pj_gam_new (S : Finset (Fin d)) (j : Fin d) (hj : j ∉ S) (w : Ten d M)
    (hw : w ∈ suppSub (M := M) S) (U : UG d) :
    pj U j (gam S w U) = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
      gam (insert j S) (mact (insMat j) (mact (moveQMat j) w)) U := by
  have hcc : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
      (d : ℂ) = 1 := by
    rw [hmb_cc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  ext ⟨q, m⟩
  have hPu : ∀ x y : Fin d → Fin d,
      ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (Function.update x j 0 l) l *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (Function.update y j 0 l) l)) =
      ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (x l) l *
        star ((U : Matrix (Fin d) (Fin d) ℂ) (y l) l)) := by
    intro x y
    refine Finset.prod_congr rfl (fun l hl => ?_)
    have hlj : l ≠ j := fun h => hj (h ▸ hl)
    rw [Function.update_of_ne hlj, Function.update_of_ne hlj]
  have hW : ∀ (x y : Fin d → Fin d) (b : Fin d), (x j ≠ 0 ∨ y j ≠ 0) →
      w ((x, y), (b, m)) = 0 := by
    intro x y b hxy
    apply hmb_suppSub_zero hw
    intro hg
    rcases hxy with h | h
    · exact h (hg j hj).1
    · exact h (hg j hj).2
  have key := hmb_new_core j q (fun a => (U : Matrix (Fin d) (Fin d) ℂ) a j)
    (fun x y b => w ((x, y), (b, m)))
    (fun x y => ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (x l) l *
      star ((U : Matrix (Fin d) (Fin d) ℂ) (y l) l))) hW hPu (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)
  have keyL := hmb_sum_comm_left (fun a => (U : Matrix (Fin d) (Fin d) ℂ) a j)
    (fun x y b => w ((x, y), (b, m)))
    (fun x y => ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (x l) l *
      star ((U : Matrix (Fin d) (Fin d) ℂ) (y l) l))) ((d : ℂ) ^ S.card)
  beta_reduce at key keyL
  simp only [hmb_pj_apply, PiLp.smul_apply, smul_eq_mul, hmb_gam_apply, Fintype.sum_prod_type,
    hmb_insMat_apply, hmb_moveQMat_apply_zero, Finset.prod_insert hj,
    Finset.card_insert_of_notMem hj]
  rw [key, keyL]
  exact hmb_final_alg _ _ _ _ hcc

/-- Rule (`noise-return`): `P_j Γ_S A_i u = 1_{j = i} Γ_S A_i u` for `i ∈ S`. -/
theorem pj_gam_ins (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (u : Ten d M) (U : UG d) :
    pj U j (gam S (mact (insMat i) u) U) =
      if j = i then gam S (mact (insMat i) u) U else 0 := by
  obtain ⟨K, hK⟩ : ∃ K : M → (Fin d → Fin d) → ℂ, ∀ m x, K m x = ∑ y : Fin d → Fin d,
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * u ((x, y), (0, m)) *
        (star ((U : Matrix (Fin d) (Fin d) ℂ) (y i) i) *
          ∏ l ∈ S.erase i, ((U : Matrix (Fin d) (Fin d) ℂ) (x l) l *
            star ((U : Matrix (Fin d) (Fin d) ℂ) (y l) l))) := ⟨_, fun _ _ => rfl⟩
  refine hmb_pj_col U i j _ (fun m => (d : ℂ) ^ S.card * ∑ x : Fin d → Fin d,
    if x i = 0 then K m x else 0) (fun q m => ?_)
  show gam S (mact (insMat i) u) U (q, m) = (U : Matrix (Fin d) (Fin d) ℂ) q i *
    ((d : ℂ) ^ S.card * ∑ x : Fin d → Fin d, if x i = 0 then K m x else 0)
  have step : ∀ x : Fin d → Fin d, ∑ y : Fin d → Fin d,
      mact (insMat i) u ((x, y), (q, m)) *
        ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (x l) l *
          star ((U : Matrix (Fin d) (Fin d) ℂ) (y l) l)) =
      (U : Matrix (Fin d) (Fin d) ℂ) q i *
        (if x i = q then K m (Function.update x i 0) else 0) := by
    intro x
    by_cases hx : x i = q
    · rw [if_pos hx, hK, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [hmb_insMat_apply, if_pos hx, ← Finset.mul_prod_erase S _ hi]
      have hp : ∏ l ∈ S.erase i, ((U : Matrix (Fin d) (Fin d) ℂ) (x l) l *
            star ((U : Matrix (Fin d) (Fin d) ℂ) (y l) l)) =
          ∏ l ∈ S.erase i, ((U : Matrix (Fin d) (Fin d) ℂ) (Function.update x i 0 l) l *
            star ((U : Matrix (Fin d) (Fin d) ℂ) (y l) l)) :=
        Finset.prod_congr rfl (fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
      rw [hp, hx]
      ring
    · rw [if_neg hx, mul_zero]
      exact Finset.sum_eq_zero (fun y _ => by rw [hmb_insMat_apply, if_neg hx, zero_mul])
  rw [hmb_gam_apply]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun x _ => step x), ← Finset.mul_sum,
    hmb_sum_update_ite i q 0 (K m)]
  ring

/-- `A_i` is isometric on its domain, and its output has a maximally mixed query register. -/
theorem insMat_props (S : Finset (Fin d)) (i : Fin d) (u : Ten d M) (hu : u ∈ retDom (M := M) S i) :
    ‖mact (insMat i) u‖ = ‖u‖ ∧ hidTrace (mact (insMat i) u) = omegaQ (hidTrace u) := by
  have h2 := hmb_hidTrace_insMat S i u hu
  refine ⟨hmb_norm_eq_of_trace _ _ ?_, h2⟩
  rw [h2, hmb_trace_omegaQ]

/-- `T_j` is isometric on tensors supported on `S ∌ j`, preserves the memory marginal, and maps
`Q`-traceless tensors into the return domain of the new label. -/
theorem moveQ_props (S : Finset (Fin d)) (j : Fin d) (hj : j ∉ S) (w : Ten d M)
    (hw : w ∈ suppSub (M := M) S) :
    ‖mact (moveQMat j) w‖ = ‖w‖ ∧
      omegaQ (hidTrace (mact (moveQMat j) w)) = omegaQ (hidTrace w) ∧
      (IsQTL S w → mact (moveQMat j) w ∈ retDom (M := M) (insert j S) j) := by
  have h2 : omegaQ (hidTrace (mact (moveQMat j) w)) = omegaQ (hidTrace w) := by
    ext ⟨q, m⟩ ⟨q', m'⟩
    simp only [omegaQ]
    rw [hmb_trQ_moveQ S j hj w hw m m']
  refine ⟨hmb_norm_eq_of_trace _ _ ?_, h2, hmb_moveQ_retDom S j hj w hw⟩
  rw [← hmb_trace_omegaQ (hidTrace (mact (moveQMat j) w)), h2, hmb_trace_omegaQ]

/-- Polar parts are partial isometries: `W W† W = W`. -/
theorem polarPart_partialIsometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : polarPart B * (polarPart B)ᴴ * polarPart B = polarPart B := by
  have hG : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hsa : IsSelfAdjoint (Bᴴ * B) := hG
  have hfin : (spectrum ℝ (Bᴴ * B)).Finite := by
    rw [hG.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ (Bᴴ * B)) :=
    fun f => hfin.continuousOn f
  have hF : (Matrix.isHermitian_conjTranspose_mul_self B).cfc invSqrtFn =
      cfc invSqrtFn (Bᴴ * B) := (hG.cfc_eq invSqrtFn).symm
  have hFsa : (cfc invSqrtFn (Bᴴ * B))ᴴ = cfc invSqrtFn (Bᴴ * B) :=
    (cfc_predicate invSqrtFn (Bᴴ * B) : IsSelfAdjoint (cfc invSqrtFn (Bᴴ * B))).star_eq
  have e1 : cfc (fun x => invSqrtFn x * invSqrtFn x) (Bᴴ * B) =
      cfc invSqrtFn (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) :=
    cfc_mul invSqrtFn invSqrtFn (Bᴴ * B) (hcont _) (hcont _)
  have e2 : cfc (fun x => invSqrtFn x * invSqrtFn x * x) (Bᴴ * B) =
      cfc (fun x => invSqrtFn x * invSqrtFn x) (Bᴴ * B) * cfc (fun x : ℝ => x) (Bᴴ * B) :=
    cfc_mul (fun x => invSqrtFn x * invSqrtFn x) (fun x : ℝ => x) (Bᴴ * B) (hcont _) (hcont _)
  have e3 : cfc (fun x => invSqrtFn x * invSqrtFn x * x * invSqrtFn x) (Bᴴ * B) =
      cfc (fun x => invSqrtFn x * invSqrtFn x * x) (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) :=
    cfc_mul (fun x => invSqrtFn x * invSqrtFn x * x) invSqrtFn (Bᴴ * B) (hcont _) (hcont _)
  have e4 : cfc (fun x : ℝ => x) (Bᴴ * B) = Bᴴ * B := cfc_id' ℝ (Bᴴ * B) hsa
  have e5 : cfc (fun x => invSqrtFn x * invSqrtFn x * x * invSqrtFn x) (Bᴴ * B) =
      cfc invSqrtFn (Bᴴ * B) := cfc_congr (fun x _ => hmb_invSqrtFn_cube x)
  have key : cfc invSqrtFn (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) * (Bᴴ * B) *
      cfc invSqrtFn (Bᴴ * B) = cfc invSqrtFn (Bᴴ * B) := by
    calc cfc invSqrtFn (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) * (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B)
        = cfc (fun x => invSqrtFn x * invSqrtFn x) (Bᴴ * B) * cfc (fun x : ℝ => x) (Bᴴ * B) *
            cfc invSqrtFn (Bᴴ * B) := by rw [e1, e4]
      _ = cfc (fun x => invSqrtFn x * invSqrtFn x * x) (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) := by
            rw [e2]
      _ = cfc (fun x => invSqrtFn x * invSqrtFn x * x * invSqrtFn x) (Bᴴ * B) := by rw [e3]
      _ = cfc invSqrtFn (Bᴴ * B) := e5
  unfold polarPart
  rw [hF, Matrix.conjTranspose_mul, hFsa]
  calc B * cfc invSqrtFn (Bᴴ * B) * (cfc invSqrtFn (Bᴴ * B) * Bᴴ) * (B * cfc invSqrtFn (Bᴴ * B))
      = B * (cfc invSqrtFn (Bᴴ * B) * cfc invSqrtFn (Bᴴ * B) * (Bᴴ * B) *
          cfc invSqrtFn (Bᴴ * B)) := by simp only [Matrix.mul_assoc]
    _ = B * cfc invSqrtFn (Bᴴ * B) := by rw [key]

end

end Indefinite.HM
