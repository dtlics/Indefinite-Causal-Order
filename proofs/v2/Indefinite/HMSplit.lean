import Indefinite.HMInsertB
import QIT.States.TraceNorm.Variational

/-!
# Lemma 7 blueprint: the recorded measurement is an isometry with the right reduced state

Appendix H (`sec:errproof`):

* `restPart_QTL`: "since contracting `Q, X_i` in `w₀` leaves a traceless tensor, `B_i† w₀ = 0`
  implies `⟨Φ|_{Q X_i} w₀ = 0` for every `i`";
* `split_norm`, `split_tl`: the split (eq. `noise-ideal`) is an isometry from traceless tensors,
  with `w'_j` traceless on the pairs for `S ∪ {j}`;
* `ideal_state`: "replacing `V_j` by `A_j` would give the circuit exactly `Ω`";
* `split_state`: the reduced state differs from `Ω` by at most `16 (k+1) ‖w‖² / d`.
-/

open Matrix QIT MeasureTheory

/-! ## Helpers -/

namespace Indefinite.HMSplitAux

open Indefinite.HM
open scoped ComplexOrder

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-! ### Matrix actions -/

theorem mact_apply {m n : Type} [Fintype n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) (i : m) :
    (mact A v) i = ∑ j, A i j * v j := rfl

theorem mact_add {m n : Type} [Fintype n] (A : Matrix m n ℂ) (u v : EuclideanSpace ℂ n) :
    mact A (u + v) = mact A u + mact A v := by
  ext i
  simp only [mact_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem mact_smul {m n : Type} [Fintype n] (A : Matrix m n ℂ) (c : ℂ) (u : EuclideanSpace ℂ n) :
    mact A (c • u) = c • mact A u := by
  ext i
  simp only [mact_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mact_sub {m n : Type} [Fintype n] (A : Matrix m n ℂ) (u v : EuclideanSpace ℂ n) :
    mact A (u - v) = mact A u - mact A v := by
  ext i
  simp only [mact_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem mact_zero {m n : Type} [Fintype n] (A : Matrix m n ℂ) :
    mact A (0 : EuclideanSpace ℂ n) = 0 := by
  ext i
  simp [mact_apply]

theorem mact_mul {l m n : Type} [Fintype m] [Fintype n] (A : Matrix l m ℂ) (B : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : mact (A * B) v = mact A (mact B v) := by
  simp only [mact, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem inner_mact_left {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (u : EuclideanSpace ℂ n) (v : EuclideanSpace ℂ m) :
    inner ℂ (mact A u) v = inner ℂ u (mact Aᴴ v) := by
  simp only [PiLp.inner_apply, mact_apply, RCLike.inner_apply, Matrix.conjTranspose_apply,
    map_sum, map_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [starRingEnd_apply]
  ring

theorem inner_mact_right {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    inner ℂ u (mact A v) = inner ℂ (mact Aᴴ u) v := by
  rw [inner_mact_left, Matrix.conjTranspose_conjTranspose]

theorem mat_ext_mact {m n : Type} [Fintype n] [DecidableEq n] {A B : Matrix m n ℂ}
    (h : ∀ v : EuclideanSpace ℂ n, mact A v = mact B v) : A = B := by
  ext i j
  have := congrArg (fun v : EuclideanSpace ℂ m => v i) (h (WithLp.toLp 2 (Pi.single j 1)))
  simpa [mact_apply, Pi.single_apply] using this

/-! ### Projections -/

theorem mact_projMat {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    mact (projMat K) v = K.starProjection v := by
  show (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (projMat K)) v = _
  simp [projMat]

theorem projMat_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) : (projMat K)ᴴ = projMat K := by
  rw [← Matrix.star_eq_conjTranspose, projMat, ← map_star,
    (isSelfAdjoint_starProjection K).star_eq]

theorem projMat_comm {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (E : Matrix ι ι ℂ)
    (h1 : ∀ x ∈ K, mact E x ∈ K) (h2 : ∀ x ∈ K, mact Eᴴ x ∈ K) :
    projMat K * E = E * projMat K := by
  apply mat_ext_mact
  intro v
  rw [mact_mul, mact_mul, mact_projMat, mact_projMat]
  have hpK : K.starProjection v ∈ K := K.starProjection_apply_mem v
  have hr : v - K.starProjection v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
  have hEr : mact E (v - K.starProjection v) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [inner_mact_right]
    exact (Submodule.mem_orthogonal _ _).1 hr _ (h2 y hy)
  have hv : mact E v = mact E (K.starProjection v) + mact E (v - K.starProjection v) := by
    rw [← mact_add, add_sub_cancel]
  rw [hv, map_add, Submodule.starProjection_eq_self_iff.2 (h1 _ hpK),
    (Submodule.starProjection_apply_eq_zero_iff K).2 hEr, add_zero]

/-! ### The polar part -/

theorem polarPart_eq {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    polarPart B = B * cfc invSqrtFn (Bᴴ * B) := by
  rw [polarPart, Matrix.IsHermitian.cfc_eq (Matrix.isHermitian_conjTranspose_mul_self B)]

theorem mul_cfc_pos {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    B * cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) = B := by
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self B
  have hG : IsSelfAdjoint (Bᴴ * B) := hPSD.1
  have hfin : (spectrum ℝ (Bᴴ * B)).Finite := Matrix.finite_real_spectrum
  have hnn : ∀ x ∈ spectrum ℝ (Bᴴ * B), 0 ≤ x := by
    intro x hx
    have hx' : x ∈ Set.range hPSD.1.eigenvalues := hPSD.1.spectrum_real_eq_range_eigenvalues ▸ hx
    obtain ⟨i, rfl⟩ := hx'
    exact hPSD.eigenvalues_nonneg i
  have hK : (1 : Matrix n n ℂ) - cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) =
      cfc (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (Bᴴ * B)
      (hfin.continuousOn _) (hfin.continuousOn _), cfc_const_one ℝ (Bᴴ * B) hG]
  have hGK : (Bᴴ * B) * cfc (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) = 0 := by
    have hid : cfc (fun x : ℝ => x) (Bᴴ * B) = Bᴴ * B := cfc_id' ℝ (Bᴴ * B) hG
    calc (Bᴴ * B) * cfc (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B)
        = cfc (fun x : ℝ => x) (Bᴴ * B) *
            cfc (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) := by rw [hid]
      _ = 0 := ?_
    rw [← cfc_mul (fun x : ℝ => x) (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B)
      (hfin.continuousOn _) (hfin.continuousOn _)]
    rw [cfc_congr (g := fun _ : ℝ => (0 : ℝ)) ?_, cfc_const_zero]
    intro x hx
    have h0 := hnn x hx
    by_cases h : 0 < x
    · simp [h]
    · have : x = 0 := le_antisymm (not_lt.1 h) h0
      simp [this]
  have hKs : (cfc (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B))ᴴ =
      cfc (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) :=
    (cfc_predicate (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) :
      IsSelfAdjoint _)
  have hBK : B * cfc (fun x : ℝ => 1 - if 0 < x then (1 : ℝ) else 0) (Bᴴ * B) = 0 := by
    rw [← Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_mul, hKs, Matrix.mul_assoc,
      ← Matrix.mul_assoc Bᴴ, hGK, Matrix.mul_zero]
  rw [← hK, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hBK
  exact hBK.symm

theorem polarPart_mul_sqrt {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : polarPart B * cfc Real.sqrt (Bᴴ * B) = B := by
  have hfin : (spectrum ℝ (Bᴴ * B)).Finite := Matrix.finite_real_spectrum
  rw [polarPart_eq, Matrix.mul_assoc, ← cfc_mul invSqrtFn Real.sqrt (Bᴴ * B)
    (hfin.continuousOn _) (hfin.continuousOn _)]
  have h : (fun x => invSqrtFn x * Real.sqrt x) = fun x : ℝ => if 0 < x then (1 : ℝ) else 0 := by
    funext x
    unfold invSqrtFn
    split_ifs with hx
    · exact inv_mul_cancel₀ (Real.sqrt_pos.2 hx).ne'
    · simp
  rw [h, mul_cfc_pos]

/-! ### Memory operators -/

/-- `1_hidden ⊗ 1_Q ⊗ R` on tensors. -/
def memOp (R : Matrix M M ℂ) : Matrix (Idx d M) (Idx d M) ℂ := fun z z' =>
  if z.1 = z'.1 ∧ z.2.1 = z'.2.1 then R z.2.2 z'.2.2 else 0

/-- The block-diagonal memory operator on the direct sum. -/
def bigMemOp (R : Matrix M M ℂ) : Matrix (Fin d × Idx d M) (Fin d × Idx d M) ℂ := fun p p' =>
  if p.1 = p'.1 then memOp R p.2 p'.2 else 0

theorem mact_memOp_apply (R : Matrix M M ℂ) (x : Ten d M) (z : Idx d M) :
    (mact (memOp (d := d) R) x) z = ∑ n, R z.2.2 n * x (z.1, (z.2.1, n)) := by
  rw [mact_apply, Fintype.sum_prod_type, Finset.sum_eq_single z.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single z.2.1]
    · simp [memOp]
    · intro q _ hq
      apply Finset.sum_eq_zero
      intro n _
      simp [memOp, Ne.symm hq]
    · simp
  · intro h _ hh
    apply Finset.sum_eq_zero
    intro c _
    simp [memOp, Ne.symm hh]
  · simp

theorem memOp_conjTranspose (R : Matrix M M ℂ) : (memOp (d := d) R)ᴴ = memOp Rᴴ := by
  ext z z'
  simp only [Matrix.conjTranspose_apply, memOp]
  by_cases h : z.1 = z'.1 ∧ z.2.1 = z'.2.1
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

theorem bigMemOp_conjTranspose (R : Matrix M M ℂ) : (bigMemOp (d := d) R)ᴴ = bigMemOp Rᴴ := by
  ext p p'
  simp only [Matrix.conjTranspose_apply, bigMemOp, ← memOp_conjTranspose]
  by_cases h : p.1 = p'.1
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem slice_apply (u : BigT d M) (j : Fin d) (z : Idx d M) : slice u j z = u (j, z) := by
  simp [slice, mact_apply, sliceMat]

theorem slice_bigMemOp (R : Matrix M M ℂ) (u : BigT d M) (j : Fin d) :
    slice (mact (bigMemOp R) u) j = mact (memOp R) (slice u j) := by
  ext z
  rw [slice_apply, mact_apply, mact_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [bigMemOp, slice_apply]
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun y _ => by simp [bigMemOp, Ne.symm hj']
  · simp

theorem inner_bigT (X Y : BigT d M) :
    inner ℂ X Y = ∑ j, inner ℂ (slice X j) (slice Y j) := by
  simp only [PiLp.inner_apply, slice_apply]
  rw [Fintype.sum_prod_type]

theorem norm_sq_bigT (X : BigT d M) : ‖X‖ ^ 2 = ∑ j, ‖slice X j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, slice_apply]
  rw [Fintype.sum_prod_type]

theorem slice_zero (j : Fin d) : slice (0 : BigT d M) j = 0 := mact_zero _

theorem slice_add_smul (a : ℂ) (u₁ u₂ : BigT d M) (j : Fin d) :
    slice (a • u₁ + u₂) j = a • slice u₁ j + slice u₂ j := by
  simp only [slice, mact_add, mact_smul]

theorem sum_idx2 (f : Idx d M → ℂ) : ∑ i, f i = ∑ h : Hid d, ∑ c : Fin d × M, f (h, c) :=
  Fintype.sum_prod_type f

theorem sum_idx (f : Idx d M → ℂ) :
    ∑ i, f i = ∑ h : Hid d, ∑ q : Fin d, ∑ n : M, f (h, (q, n)) := by
  rw [sum_idx2]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact Fintype.sum_prod_type _

/-! ### Membership -/

theorem mem_suppSub (S : Finset (Fin d)) (x : Ten d M) :
    x ∈ suppSub (M := M) S ↔ ∀ z : Idx d M, ¬ Good S z.1 → x z = 0 := by
  simp only [suppSub, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem mem_tlSub (S : Finset (Fin d)) (x : Ten d M) :
    x ∈ tlSub (M := M) S ↔ x ∈ suppSub (M := M) S ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ z : Idx d M, contrF i j z x = 0 := by
  simp only [tlSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_retDom (S : Finset (Fin d)) (i : Fin d) (x : Ten d M) :
    x ∈ retDom (M := M) S i ↔ (x ∈ suppSub (M := M) S ∧
      ∀ z : Idx d M, (z.1.1 i ≠ 0 ∨ z.2.1 ≠ 0) → x z = 0) ∧
      ∀ l ∈ S.erase i, ∀ m ∈ S, ∀ z : Idx d M, contrF l m z x = 0 := by
  simp only [retDom, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem contrF_apply (i j : Fin d) (z : Idx d M) (x : Ten d M) :
    contrF i j z x = ∑ a : Fin d,
      x ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2) := by
  rw [contrF, LinearMap.sum_apply]
  rfl

theorem contrQF_apply (i : Fin d) (z : Idx d M) (x : Ten d M) :
    contrQF i z x = ∑ a : Fin d, x ((Function.update z.1.1 i a, z.1.2), (a, z.2.2)) := by
  rw [contrQF, LinearMap.sum_apply]
  rfl

/-! ### Invariance under memory operators -/

theorem memOp_suppSub (R : Matrix M M ℂ) (S : Finset (Fin d)) (x : Ten d M)
    (hx : x ∈ suppSub (M := M) S) : mact (memOp R) x ∈ suppSub (M := M) S := by
  rw [mem_suppSub] at hx ⊢
  intro z hz
  rw [mact_memOp_apply]
  exact Finset.sum_eq_zero fun n _ => by rw [hx (z.1, (z.2.1, n)) hz, mul_zero]

theorem memOp_contrF (R : Matrix M M ℂ) (i j : Fin d) (z : Idx d M) (x : Ten d M) :
    contrF i j z (mact (memOp R) x) = ∑ n, R z.2.2 n * contrF i j (z.1, (z.2.1, n)) x := by
  simp only [contrF_apply, mact_memOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem memOp_tlSub (R : Matrix M M ℂ) (S : Finset (Fin d)) (x : Ten d M)
    (hx : x ∈ tlSub (M := M) S) : mact (memOp R) x ∈ tlSub (M := M) S := by
  rw [mem_tlSub] at hx ⊢
  refine ⟨memOp_suppSub R S x hx.1, fun i hi j hj z => ?_⟩
  rw [memOp_contrF]
  exact Finset.sum_eq_zero fun n _ => by rw [hx.2 i hi j hj _, mul_zero]

theorem memOp_retDom (R : Matrix M M ℂ) (S : Finset (Fin d)) (i : Fin d) (x : Ten d M)
    (hx : x ∈ retDom (M := M) S i) : mact (memOp R) x ∈ retDom (M := M) S i := by
  rw [mem_retDom] at hx ⊢
  refine ⟨⟨memOp_suppSub R S x hx.1.1, fun z hz => ?_⟩, fun l hl m hm z => ?_⟩
  · rw [mact_memOp_apply]
    exact Finset.sum_eq_zero fun n _ => by rw [hx.1.2 (z.1, (z.2.1, n)) hz, mul_zero]
  · rw [memOp_contrF]
    exact Finset.sum_eq_zero fun n _ => by rw [hx.2 l hl m hm _, mul_zero]

theorem memOp_tlMat (R : Matrix M M ℂ) (S : Finset (Fin d)) :
    memOp R * tlMat (M := M) S = tlMat S * memOp R := by
  unfold tlMat
  refine (projMat_comm _ _ (fun x hx => memOp_tlSub R S x hx) (fun x hx => ?_)).symm
  rw [memOp_conjTranspose]
  exact memOp_tlSub _ S x hx

theorem memOp_retMat (R : Matrix M M ℂ) (S : Finset (Fin d)) (i : Fin d) :
    memOp R * projMat (retDom (M := M) S i) = projMat (retDom (M := M) S i) * memOp R := by
  refine (projMat_comm _ _ (fun x hx => memOp_retDom R S i x hx) (fun x hx => ?_)).symm
  rw [memOp_conjTranspose]
  exact memOp_retDom _ S i x hx

/-! ### Insertions -/

theorem mact_insMat_apply (i : Fin d) (u : Ten d M) (z : Idx d M) :
    (mact (insMat i) u) z = if z.1.1 i = z.2.1 then
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * u ((Function.update z.1.1 i 0, z.1.2), (0, z.2.2))
      else 0 := by
  rw [mact_apply, Finset.sum_eq_single ((Function.update z.1.1 i 0, z.1.2), (0, z.2.2))]
  · simp only [insMat]
    by_cases h : z.1.1 i = z.2.1 <;> simp [h]
  · intro z' _ hz'
    simp only [insMat]
    rw [if_neg, zero_mul]
    rintro ⟨-, h1, h2, h3, h4⟩
    exact hz' (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))
  · simp

theorem memOp_insMat (R : Matrix M M ℂ) (i : Fin d) :
    memOp R * insMat (M := M) i = insMat i * memOp R := by
  apply mat_ext_mact
  intro v
  rw [mact_mul, mact_mul]
  ext z
  simp only [mact_insMat_apply, mact_memOp_apply]
  by_cases h : z.1.1 i = z.2.1
  · simp only [h, if_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · simp [h]

theorem memOp_bigA (R : Matrix M M ℂ) (S : Finset (Fin d)) :
    memOp R * bigA (M := M) S = bigA S * bigMemOp R := by
  have hX : ∀ j, memOp R * (insMat (M := M) j * projMat (retDom (M := M) S j)) =
      (insMat j * projMat (retDom S j)) * memOp R := by
    intro j
    rw [← Matrix.mul_assoc, memOp_insMat, Matrix.mul_assoc, memOp_retMat, Matrix.mul_assoc]
  ext z p
  obtain ⟨j, y⟩ := p
  have hR : ((bigA (M := M) S * bigMemOp (d := d) R :
      Matrix (Idx d M) (Fin d × Idx d M) ℂ)) z (j, y) =
      ∑ y', bigA (M := M) S z (j, y') * memOp (d := d) R y' y := by
    rw [Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : Fin d × Idx d M => bigA (M := M) S z p * bigMemOp R p (j, y)),
      Finset.sum_eq_single j]
    · simp [bigMemOp]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun y' _ => by simp [bigMemOp, hj']
    · simp
  rw [hR, Matrix.mul_apply]
  by_cases hj : j ∈ S
  · simp only [bigA, hj, if_true]
    have := congrFun (congrFun (hX j) z) y
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    exact this
  · simp [bigA, hj]

theorem memOp_bigB (R : Matrix M M ℂ) (S : Finset (Fin d)) :
    memOp R * bigB (M := M) S = bigB S * bigMemOp R := by
  unfold bigB
  rw [← Matrix.mul_assoc, memOp_tlMat, Matrix.mul_assoc, memOp_bigA, ← Matrix.mul_assoc]

theorem bigB_conj_memOp (R : Matrix M M ℂ) (S : Finset (Fin d)) :
    (bigB (M := M) S)ᴴ * memOp R = bigMemOp R * (bigB S)ᴴ := by
  have h := congrArg Matrix.conjTranspose (memOp_bigB (d := d) Rᴴ S)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, memOp_conjTranspose,
    bigMemOp_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

theorem commute_gram (R : Matrix M M ℂ) (S : Finset (Fin d)) :
    Commute ((bigB (M := M) S)ᴴ * bigB S) (bigMemOp R) := by
  show (bigB (M := M) S)ᴴ * bigB S * bigMemOp R = bigMemOp R * ((bigB S)ᴴ * bigB S)
  rw [Matrix.mul_assoc, ← memOp_bigB, ← Matrix.mul_assoc, bigB_conj_memOp, Matrix.mul_assoc]

theorem memOp_bigW (R : Matrix M M ℂ) (S : Finset (Fin d)) :
    memOp R * bigW (M := M) S = bigW S * bigMemOp R := by
  unfold bigW
  rw [polarPart_eq, ← Matrix.mul_assoc, memOp_bigB, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  exact ((commute_gram R S).cfc_real invSqrtFn).eq.symm

theorem bigW_conj_memOp (R : Matrix M M ℂ) (S : Finset (Fin d)) :
    (bigW (M := M) S)ᴴ * memOp R = bigMemOp R * (bigW S)ᴴ := by
  have h := congrArg Matrix.conjTranspose (memOp_bigW (d := d) Rᴴ S)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, memOp_conjTranspose,
    bigMemOp_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

/-! ### Partial isometry -/

theorem bigW_adj_idem (S : Finset (Fin d)) :
    (bigW (M := M) S)ᴴ * bigW S * (bigW S)ᴴ = (bigW S)ᴴ := by
  have h := congrArg Matrix.conjTranspose (polarPart_partialIsometry (bigB (M := M) S))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc] at h
  exact h

theorem adj_restPart (S : Finset (Fin d)) (w : Ten d M) :
    mact (bigW (M := M) S)ᴴ (restPart S w) = 0 := by
  rw [restPart, mact_sub, retPart, ← mact_mul, ← mact_mul, bigW_adj_idem, sub_self]

theorem adj_W_retPart (S : Finset (Fin d)) (w : Ten d M) :
    mact (bigW (M := M) S)ᴴ (mact (bigW S) (retPart S w)) = retPart S w := by
  rw [retPart, ← mact_mul, ← mact_mul, bigW_adj_idem]

theorem adjB_restPart (S : Finset (Fin d)) (w : Ten d M) :
    mact (bigB (M := M) S)ᴴ (restPart S w) = 0 := by
  have h := polarPart_mul_sqrt (bigB (M := M) S)
  have hB : (bigB (M := M) S)ᴴ =
      (cfc Real.sqrt ((bigB (M := M) S)ᴴ * bigB S))ᴴ * (bigW (M := M) S)ᴴ := by
    conv_lhs => rw [← h]
    rw [Matrix.conjTranspose_mul]
    rfl
  rw [hB, mact_mul, adj_restPart, mact_zero]


/-! ### Sizes -/

theorem small_400 (S : Finset (Fin d)) (hS : Indefinite.HM.Small d S.card) :
    400 * S.card ^ 2 ≤ d := by
  unfold Indefinite.HM.Small at hS
  have h1 : S.card ^ 2 ≤ (S.card + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
  exact le_trans (Nat.mul_le_mul (by norm_num) h1) hS

theorem small_insert (S : Finset (Fin d)) (hS : Indefinite.HM.Small d S.card) (j : Fin d) :
    400 * (insert j S).card ^ 2 ≤ d := by
  have h1 : (insert j S).card ≤ S.card + 1 := Finset.card_insert_le j S
  have h2 : (insert j S).card ^ 2 ≤ (S.card + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  unfold Indefinite.HM.Small at hS
  exact le_trans (Nat.mul_le_mul (by norm_num) h2) hS

theorem card_lt (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) : S.card < d := by
  have h1 : S.card ≤ S.card ^ 2 := Nat.le_self_pow two_ne_zero _
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  nlinarith

theorem card_univ_sdiff (S : Finset (Fin d)) : (Finset.univ \ S).card = d - S.card := by
  rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]

/-! ### Return components -/

theorem bigDom_slice (S : Finset (Fin d)) (u : BigT d M) (hu : u ∈ bigDom (M := M) S)
    (j : Fin d) : slice u j ∈ (if j ∈ S then retDom (M := M) S j else ⊥) := by
  have h := (Submodule.mem_iInf _).1 hu j
  rw [Submodule.mem_comap] at h
  exact h

theorem slice_retPart_mem (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (j : Fin d) (hj : j ∈ S) : slice (retPart S w) j ∈ retDom (M := M) S j := by
  have h := bigDom_slice S _ ((bigW_props (M := M) S hS).2 w).1 j
  rwa [if_pos hj] at h

theorem slice_retPart_zero (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (j : Fin d) (hj : j ∉ S) : slice (retPart S w) j = 0 := by
  have h := bigDom_slice S _ ((bigW_props (M := M) S hS).2 w).1 j
  rwa [if_neg hj, Submodule.mem_bot] at h

theorem restPart_TL (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) : restPart S w ∈ tlSub (M := M) S := by
  have hb := bigW_props (M := M) S hS
  exact Submodule.sub_mem _ hw (hb.1 _ (hb.2 w).1).2

theorem retPart_add_smul (S : Finset (Fin d)) (a : ℂ) (w₁ w₂ : Ten d M) :
    retPart S (a • w₁ + w₂) = a • retPart S w₁ + retPart S w₂ := by
  simp only [retPart, mact_add, mact_smul]

theorem restPart_add_smul (S : Finset (Fin d)) (a : ℂ) (w₁ w₂ : Ten d M) :
    restPart S (a • w₁ + w₂) = a • restPart S w₁ + restPart S w₂ := by
  simp only [restPart, retPart_add_smul, mact_add, mact_smul, smul_sub]
  abel

/-! ### The adjoint insertion -/

theorem adjIns_apply (i : Fin d) (x : Ten d M) (z' : Idx d M) :
    (mact (insMat (M := M) i)ᴴ x) z' = if z'.1.1 i = 0 ∧ z'.2.1 = 0 then
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ a : Fin d, x ((Function.update z'.1.1 i a, z'.1.2), (a, z'.2.2)) else 0 := by
  have hcs : star ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp
  have hterm : ∀ z : Idx d M, (insMat (M := M) i)ᴴ z' z * x z =
      if (z.1.1 i = z.2.1 ∧ z'.1.1 = Function.update z.1.1 i 0 ∧ z'.1.2 = z.1.2 ∧
          z'.2.1 = 0 ∧ z'.2.2 = z.2.2) then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * x z else 0 := by
    intro z
    rw [Matrix.conjTranspose_apply]
    simp only [insMat]
    split_ifs
    · rw [hcs]
    · rw [star_zero, zero_mul]
  rw [mact_apply, Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.sum_filter]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have himg : Finset.univ.filter (fun z : Idx d M => z.1.1 i = z.2.1 ∧
        z'.1.1 = Function.update z.1.1 i 0 ∧ z'.1.2 = z.1.2 ∧ z'.2.1 = 0 ∧ z'.2.2 = z.2.2) =
        Finset.univ.image (fun a : Fin d =>
          (((Function.update z'.1.1 i a, z'.1.2), (a, z'.2.2)) : Idx d M)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨e1, e2, e3, -, e5⟩
        refine ⟨z.2.1, ?_⟩
        have hu : Function.update z.1.1 i z.2.1 = z.1.1 :=
          Function.update_eq_self_iff.2 e1.symm
        rw [e2, e3, e5, Function.update_idem, hu]
      · rintro ⟨a, rfl⟩
        refine ⟨Function.update_self _ _ _, ?_, rfl, h2, rfl⟩
        show z'.1.1 = Function.update (Function.update z'.1.1 i a) i 0
        rw [Function.update_idem]
        exact (Function.update_eq_self_iff.2 h1.symm).symm
    rw [himg, Finset.sum_image, Finset.mul_sum]
    intro a _ b _ hab
    exact congrArg (fun z : Idx d M => z.2.1) hab
  · refine Finset.sum_eq_zero fun z hz => ?_
    exfalso
    apply h
    obtain ⟨-, e2, -, e4, -⟩ := (Finset.mem_filter.1 hz).2
    refine ⟨?_, e4⟩
    rw [e2, Function.update_self]

theorem adjIns_apply_base (i : Fin d) (x : Ten d M) (z : Idx d M) :
    (mact (insMat (M := M) i)ᴴ x) ((Function.update z.1.1 i 0, z.1.2), (0, z.2.2)) =
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * contrQF i z x := by
  rw [adjIns_apply, if_pos, contrQF_apply]
  · simp only [Function.update_idem]
  · exact ⟨Function.update_self _ _ _, rfl⟩

theorem adjB_eq (S : Finset (Fin d)) (y : Ten d M) (hy : y ∈ tlSub (M := M) S) :
    mact (bigB (M := M) S)ᴴ y = mact (bigA (M := M) S)ᴴ y := by
  rw [bigB, Matrix.conjTranspose_mul, mact_mul, tlMat, projMat_conjTranspose, mact_projMat,
    Submodule.starProjection_eq_self_iff.2 hy]

theorem slice_adjA (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (y : Ten d M) :
    slice (mact (bigA (M := M) S)ᴴ y) i =
      mact (projMat (retDom (M := M) S i)) (mact (insMat i)ᴴ y) := by
  rw [← mact_mul, ← projMat_conjTranspose (retDom (M := M) S i), ← Matrix.conjTranspose_mul]
  ext z
  rw [slice_apply, mact_apply, mact_apply]
  refine Finset.sum_congr rfl fun z' _ => ?_
  simp only [Matrix.conjTranspose_apply, bigA, if_pos hi]

theorem adjIns_mem_retDom (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) (x : Ten d M)
    (hx : x ∈ tlSub (M := M) S) : mact (insMat (M := M) i)ᴴ x ∈ retDom (M := M) S i := by
  have hx' := (mem_tlSub S x).1 hx
  rw [mem_retDom]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_suppSub]
    intro z hz
    rw [adjIns_apply]
    split_ifs with h
    · rw [Finset.sum_eq_zero, mul_zero]
      intro a _
      apply (mem_suppSub S x).1 hx'.1
      intro hg
      apply hz
      intro l hl
      have hli : l ≠ i := fun h' => hl (h' ▸ hi)
      have h2 := hg l hl
      simp only [Function.update_of_ne hli] at h2
      exact h2
    · rfl
  · intro z hz
    rw [adjIns_apply, if_neg]
    rintro ⟨h1, h2⟩
    rcases hz with h | h
    · exact h h1
    · exact h h2
  · intro l hl m hm z
    have hli : l ≠ i := Finset.ne_of_mem_erase hl
    have hlS : l ∈ S := Finset.mem_of_mem_erase hl
    rw [contrF_apply]
    have key : ∀ b : Fin d, (mact (insMat (M := M) i)ᴴ x)
        ((Function.update z.1.1 l b, Function.update z.1.2 m b), z.2) =
        if z.1.1 i = 0 ∧ z.2.1 = 0 then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ a : Fin d, x ((Function.update (Function.update z.1.1 i a) l b,
            Function.update z.1.2 m b), (a, z.2.2)) else 0 := by
      intro b
      rw [adjIns_apply]
      simp only [Function.update_of_ne (Ne.symm hli), Function.update_comm hli]
    rw [Finset.sum_congr rfl (fun b _ => key b)]
    by_cases h : z.1.1 i = 0 ∧ z.2.1 = 0
    · simp only [if_pos h]
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero, mul_zero]
      intro a _
      have h3 := hx'.2 l hlS m hm ((Function.update z.1.1 i a, z.1.2), (a, z.2.2))
      rw [contrF_apply] at h3
      exact h3
    · simp only [if_neg h, Finset.sum_const_zero]

theorem adjIns_restPart_eq_zero (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) (i : Fin d) (hi : i ∈ S) :
    mact (insMat (M := M) i)ᴴ (restPart S w) = 0 := by
  have hTL := restPart_TL S hS w hw
  have hmem := adjIns_mem_retDom S i hi _ hTL
  have hP : mact (projMat (retDom (M := M) S i)) (mact (insMat i)ᴴ (restPart S w)) = 0 := by
    rw [← slice_adjA S i hi, ← adjB_eq S _ hTL, adjB_restPart, slice_zero]
  rwa [mact_projMat, Submodule.starProjection_eq_self_iff.2 hmem] at hP

/-! ### The query marginal -/

/-- The matrix unit `|m⟩⟨m'|` on the memory. -/
def tauR (m m' : M) : Matrix M M ℂ := fun n n' => if n = m ∧ n' = m' then 1 else 0

theorem mact_memOp_tauR_apply (m m' : M) (x : Ten d M) (z : Idx d M) :
    (mact (memOp (tauR m m')) x) z = if z.2.2 = m then x (z.1, (z.2.1, m')) else 0 := by
  rw [mact_memOp_apply]
  by_cases h : z.2.2 = m
  · rw [if_pos h, Finset.sum_eq_single m']
    · simp [tauR, h]
    · intro n _ hn
      simp [tauR, hn]
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun n _ => by simp [tauR, h]

theorem tau_eq_inner (m m' : M) (x : Ten d M) :
    ∑ a : Fin d, hidTrace x (a, m) (a, m') = inner ℂ (mact (memOp (tauR m m')) x) x := by
  rw [PiLp.inner_apply, sum_idx]
  simp only [RCLike.inner_apply, mact_memOp_tauR_apply, hidTrace]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hn
    simp [hn]
  · simp

theorem tau_decomp (S : Finset (Fin d)) (w : Ten d M) (R : Matrix M M ℂ) :
    inner ℂ (mact (memOp R) w) w =
      ∑ j, inner ℂ (mact (memOp R) (slice (retPart S w) j)) (slice (retPart S w) j) +
      inner ℂ (mact (memOp R) (restPart S w)) (restPart S w) := by
  have hw : w = mact (bigW (M := M) S) (retPart S w) + restPart S w := by
    rw [restPart, add_sub_cancel]
  have hEW : ∀ u, mact (memOp R) (mact (bigW (M := M) S) u) =
      mact (bigW S) (mact (bigMemOp R) u) := by
    intro u
    rw [← mact_mul, ← mact_mul, memOp_bigW]
  have hWE : ∀ x : Ten d M, mact (bigW (M := M) S)ᴴ (mact (memOp R) x) =
      mact (bigMemOp R) (mact (bigW S)ᴴ x) := by
    intro x
    rw [← mact_mul, ← mact_mul, bigW_conj_memOp]
  have hWv := adj_W_retPart S w
  have hW0 := adj_restPart S w
  have e1 : inner ℂ (mact (memOp R) (mact (bigW S) (retPart S w))) (mact (bigW S) (retPart S w)) =
      inner ℂ (mact (bigMemOp R) (retPart S w)) (retPart S w) := by
    rw [hEW, inner_mact_left, hWv]
  have e2 : inner ℂ (mact (memOp R) (mact (bigW S) (retPart S w))) (restPart S w) = 0 := by
    rw [hEW, inner_mact_left, hW0, inner_zero_right]
  have e3 : inner ℂ (mact (memOp R) (restPart S w)) (mact (bigW S) (retPart S w)) = 0 := by
    rw [inner_mact_right, hWE, hW0, mact_zero, inner_zero_left]
  have e4 : inner ℂ (mact (bigMemOp R) (retPart S w)) (retPart S w) =
      ∑ j, inner ℂ (mact (memOp R) (slice (retPart S w) j)) (slice (retPart S w) j) := by
    rw [inner_bigT]
    simp only [slice_bigMemOp]
  conv_lhs => rw [hw]
  rw [mact_add, inner_add_left, inner_add_right, inner_add_right, e1, e2, e3, e4, add_zero,
    zero_add]

theorem hidTrace_zero : hidTrace (0 : Ten d M) = 0 := by
  ext c c'
  simp [hidTrace]

theorem omegaQ_zero : omegaQ (0 : CMatrix (Fin d × M)) = 0 := by
  ext c c'
  simp [omegaQ]

theorem omegaQ_decomp (S : Finset (Fin d)) (w : Ten d M) :
    omegaQ (hidTrace w) = ∑ j, omegaQ (hidTrace (slice (retPart S w) j)) +
      omegaQ (hidTrace (restPart S w)) := by
  ext c c'
  simp only [Matrix.add_apply, Matrix.sum_apply, omegaQ]
  by_cases h : c.1 = c'.1
  · simp only [if_pos h, tau_eq_inner]
    rw [tau_decomp S w, mul_add, Finset.mul_sum]
  · simp only [if_neg h, Finset.sum_const_zero, add_zero]

/-! ### Trace-norm estimates -/

/-- The cross term `Tr_hidden |a⟩⟨b|`. -/
def hidCross (a b : Ten d M) : CMatrix (Fin d × M) :=
  fun c c' => ∑ z : Hid d, a (z, c) * star (b (z, c'))

theorem hidTrace_sub_eq (x y : Ten d M) :
    hidTrace x - hidTrace y = hidCross (x - y) x + hidCross y (x - y) := by
  ext c c'
  simp only [hidTrace, hidCross, Matrix.sub_apply, Matrix.add_apply, PiLp.sub_apply, star_sub,
    sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

theorem trace_hidCross_mul (a b : Ten d M) (U : Matrix (Fin d × M) (Fin d × M) ℂ) :
    (hidCross a b * U).trace = inner ℂ b (visAct U a) := by
  have e1 : (hidCross a b * U).trace =
      ∑ c : Fin d × M, ∑ c' : Fin d × M, ∑ z : Hid d, a (z, c) * star (b (z, c')) * U c' c := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hidCross, Finset.sum_mul]
  have e2 : inner ℂ b (visAct U a) =
      ∑ z : Hid d, ∑ c' : Fin d × M, ∑ c : Fin d × M, a (z, c) * star (b (z, c')) * U c' c := by
    rw [PiLp.inner_apply, sum_idx2]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c' _ => ?_
    simp only [visAct, RCLike.inner_apply, PiLp.toLp_apply, Finset.sum_mul, starRingEnd_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e1, e2]
  calc ∑ c : Fin d × M, ∑ c' : Fin d × M, ∑ z : Hid d, a (z, c) * star (b (z, c')) * U c' c
      = ∑ c : Fin d × M, ∑ z : Hid d, ∑ c' : Fin d × M, a (z, c) * star (b (z, c')) * U c' c :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ z : Hid d, ∑ c : Fin d × M, ∑ c' : Fin d × M, a (z, c) * star (b (z, c')) * U c' c :=
        Finset.sum_comm
    _ = ∑ z : Hid d, ∑ c' : Fin d × M, ∑ c : Fin d × M, a (z, c) * star (b (z, c')) * U c' c :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm

theorem traceNorm_hidCross_le (a b : Ten d M) : traceNorm (hidCross a b) ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨U, hU⟩ := QIT.traceNorm_variational_exists_unitary_abs_trace (hidCross a b)
  have hUU : (U : Matrix (Fin d × M) (Fin d × M) ℂ)ᴴ *
      (U : Matrix (Fin d × M) (Fin d × M) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  have h1 : traceNorm (hidCross a b) =
      ‖inner ℂ b (visAct (U : Matrix (Fin d × M) (Fin d × M) ℂ) a)‖ := by
    rw [← trace_hidCross_mul]
    exact hU.symm
  rw [h1]
  calc ‖inner ℂ b (visAct (U : Matrix (Fin d × M) (Fin d × M) ℂ) a)‖
      ≤ ‖b‖ * ‖visAct (U : Matrix (Fin d × M) (Fin d × M) ℂ) a‖ := norm_inner_le_norm _ _
    _ = ‖a‖ * ‖b‖ := by rw [(norm_visAct _ hUU a).1, mul_comm]

theorem traceNorm_hidTrace_sub_le (x y : Ten d M) :
    traceNorm (hidTrace x - hidTrace y) ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  rw [hidTrace_sub_eq]
  calc traceNorm (hidCross (x - y) x + hidCross y (x - y))
      ≤ traceNorm (hidCross (x - y) x) + traceNorm (hidCross y (x - y)) :=
        QIT.traceNorm_add_le _ _
    _ ≤ ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ :=
        add_le_add (traceNorm_hidCross_le _ _) (traceNorm_hidCross_le _ _)
    _ = ‖x - y‖ * (‖x‖ + ‖y‖) := by ring

theorem hidTrace_smul_real (r : ℝ) (x : Ten d M) :
    hidTrace ((r : ℂ) • x) = ((r ^ 2 : ℝ) : ℂ) • hidTrace x := by
  ext c c'
  simp only [hidTrace, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

end

end Indefinite.HMSplitAux

namespace Indefinite.HM

open Indefinite.HMSplitAux

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

theorem restPart_QTL (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) : IsQTL S (restPart S w) := by
  refine ⟨restPart_TL S hS w hw, fun i hi z => ?_⟩
  have h1 := adjIns_apply_base (M := M) i (restPart S w) z
  rw [adjIns_restPart_eq_zero S hS w hw i hi, PiLp.zero_apply] at h1
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 hd))
  exact (mul_eq_zero.1 h1.symm).resolve_left hc

theorem split_add_smul (S : Finset (Fin d)) (a : ℂ) (w₁ w₂ : Ten d M) (j : Fin d) :
    split S (a • w₁ + w₂) j = a • split S w₁ j + split S w₂ j := by
  by_cases hj : j ∈ S
  · simp only [split, if_pos hj, retPart_add_smul, slice_add_smul, mact_add, mact_smul]
  · simp only [split, if_neg hj, restPart_add_smul, mact_add, mact_smul, smul_add, smul_smul,
      mul_comm]

theorem split_norm (S : Finset (Fin d)) (hS : Small d S.card) (w : Ten d M) (hw : IsTL S w) :
    ∑ j : Fin d, ‖split S w j‖ ^ 2 = ‖w‖ ^ 2 := by
  have hS4 := small_400 S hS
  have hk := card_lt S hS4
  have hb := bigW_props (M := M) S hS4
  have hQ := restPart_QTL S hS4 w hw
  have hsupp : restPart S w ∈ suppSub (M := M) S := ((mem_tlSub S _).1 hQ.1).1
  have hn : (0 : ℝ) < ((d - S.card : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
  have hA : ∀ j ∈ S, ‖split S w j‖ ^ 2 = ‖slice (retPart S w) j‖ ^ 2 := by
    intro j hj
    rw [split, if_pos hj, (blkV_props S hS4 j hj _ (slice_retPart_mem S hS4 w j hj)).1]
  have hB : ∀ j ∈ Finset.univ \ S, ‖split S w j‖ ^ 2 =
      ((d - S.card : ℕ) : ℝ)⁻¹ * ‖restPart S w‖ ^ 2 := by
    intro j hj
    have hjS : j ∉ S := (Finset.mem_sdiff.1 hj).2
    have hm := moveQ_props S j hjS (restPart S w) hsupp
    rw [split, if_neg hjS, norm_smul, mul_pow,
      (blkV_props (insert j S) (small_insert S hS j) j (Finset.mem_insert_self j S) _
        (hm.2.2 hQ)).1, hm.1, Complex.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hn.le]
  rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_congr rfl hA,
    Finset.sum_congr rfl hB, Finset.sum_const, card_univ_sdiff S, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hn.ne', one_mul, ← (hb.2 w).2, norm_sq_bigT, add_comm]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ S) ?_
  intro j _ hj
  rw [slice_retPart_zero S hS4 w j hj]
  simp

theorem split_tl (S : Finset (Fin d)) (hS : Small d S.card) (w : Ten d M) (hw : IsTL S w)
    (j : Fin d) : IsTL (insert j S) (split S w j) := by
  have hS4 := small_400 S hS
  by_cases hj : j ∈ S
  · rw [split, if_pos hj, Finset.insert_eq_of_mem hj]
    exact (blkV_props S hS4 j hj _ (slice_retPart_mem S hS4 w j hj)).2.1
  · have hQ := restPart_QTL S hS4 w hw
    have hsupp : restPart S w ∈ suppSub (M := M) S := ((mem_tlSub S _).1 hQ.1).1
    have hm := moveQ_props S j hj (restPart S w) hsupp
    rw [split, if_neg hj]
    exact Submodule.smul_mem _ _
      (blkV_props (insert j S) (small_insert S hS j) j (Finset.mem_insert_self j S) _
        (hm.2.2 hQ)).2.1

/-- The ideal split (`A_j` in place of `V_j`) gives the circuit exactly `Ω` on the query. -/
theorem ideal_state (S : Finset (Fin d)) (hS : 400 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) :
    ∑ j ∈ S, hidTrace (mact (insMat j) (slice (retPart S w) j)) +
      ∑ j ∈ Finset.univ \ S, (((d - S.card : ℕ) : ℂ)⁻¹) •
        hidTrace (mact (insMat j) (mact (moveQMat j) (restPart S w))) =
      omegaQ (hidTrace w) := by
  have hQ := restPart_QTL S hS w hw
  have hsupp : restPart S w ∈ suppSub (M := M) S := ((mem_tlSub S _).1 hQ.1).1
  have hk := card_lt S hS
  have hn : (((d - S.card : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt hk)
  have h1 : ∀ j ∈ S, hidTrace (mact (insMat j) (slice (retPart S w) j)) =
      omegaQ (hidTrace (slice (retPart S w) j)) :=
    fun j hj => (insMat_props S j _ (slice_retPart_mem S hS w j hj)).2
  have h2 : ∀ j ∈ Finset.univ \ S, (((d - S.card : ℕ) : ℂ)⁻¹) •
      hidTrace (mact (insMat j) (mact (moveQMat j) (restPart S w))) =
      (((d - S.card : ℕ) : ℂ)⁻¹) • omegaQ (hidTrace (restPart S w)) := by
    intro j hj
    have hjS : j ∉ S := (Finset.mem_sdiff.1 hj).2
    have hm := moveQ_props S j hjS (restPart S w) hsupp
    rw [(insMat_props (insert j S) j _ (hm.2.2 hQ)).2, hm.2.1]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, card_univ_sdiff S,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn, one_smul, omegaQ_decomp S w]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ S) ?_
  intro j _ hj
  rw [slice_retPart_zero S hS w j hj, hidTrace_zero, omegaQ_zero]

private theorem split_old_bound (S : Finset (Fin d)) (hS4 : 400 * S.card ^ 2 ≤ d)
    (w : Ten d M) (j : Fin d) (hj : j ∈ S) :
    traceNorm (hidTrace (split S w j) -
      hidTrace (mact (insMat j) (slice (retPart S w) j))) ≤
      8 * Real.sqrt (S.card : ℝ) / d * ‖slice (retPart S w) j‖ ^ 2 := by
  have hvj := slice_retPart_mem S hS4 w j hj
  obtain ⟨hn1, -, hn3⟩ := blkV_props S hS4 j hj _ hvj
  have hn2 := (insMat_props S j _ hvj).1
  rw [split, if_pos hj]
  refine (traceNorm_hidTrace_sub_le _ _).trans ?_
  rw [hn1, hn2]
  calc ‖mact (blkV S j) (slice (retPart S w) j) - mact (insMat j) (slice (retPart S w) j)‖ *
        (‖slice (retPart S w) j‖ + ‖slice (retPart S w) j‖)
      ≤ (4 * Real.sqrt (S.card : ℝ) / d * ‖slice (retPart S w) j‖) *
        (‖slice (retPart S w) j‖ + ‖slice (retPart S w) j‖) :=
        mul_le_mul_of_nonneg_right hn3 (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 8 * Real.sqrt (S.card : ℝ) / d * ‖slice (retPart S w) j‖ ^ 2 := by ring

private theorem split_new_bound (S : Finset (Fin d)) (hS : Small d S.card) (w : Ten d M)
    (hw : IsTL S w) (j : Fin d) (hjS : j ∉ S) :
    traceNorm (hidTrace (split S w j) -
      (((d - S.card : ℕ) : ℂ)⁻¹) •
        hidTrace (mact (insMat j) (mact (moveQMat j) (restPart S w)))) ≤
      ((d - S.card : ℕ) : ℝ)⁻¹ *
        (8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖restPart S w‖ ^ 2) := by
  have hS4 := small_400 S hS
  have hk := card_lt S hS4
  have hQ := restPart_QTL S hS4 w hw
  have hsupp : restPart S w ∈ suppSub (M := M) S := ((mem_tlSub S _).1 hQ.1).1
  have hn : (0 : ℝ) < ((d - S.card : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
  have hcast : (((((Real.sqrt ((d - S.card : ℕ) : ℝ))⁻¹) ^ 2 : ℝ)) : ℂ) =
      (((d - S.card : ℕ) : ℂ))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hn.le, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hcast2 : (((d - S.card : ℕ) : ℂ))⁻¹ = (((((d - S.card : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have hm := moveQ_props S j hjS (restPart S w) hsupp
  have hmem := hm.2.2 hQ
  obtain ⟨hn1, -, hn3⟩ := blkV_props (insert j S) (small_insert S hS j) j
    (Finset.mem_insert_self j S) _ hmem
  have hn2 := (insMat_props (insert j S) j _ hmem).1
  rw [hm.1] at hn1 hn2 hn3
  rw [Finset.card_insert_of_notMem hjS] at hn3
  push_cast at hn3
  rw [split, if_neg hjS, hidTrace_smul_real, hcast, hcast2, ← smul_sub,
    QIT.traceNorm_real_smul_eq (inv_nonneg.2 hn.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn.le)
  refine (traceNorm_hidTrace_sub_le _ _).trans ?_
  rw [hn1, hn2]
  calc _ ≤ (4 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖restPart S w‖) *
        (‖restPart S w‖ + ‖restPart S w‖) :=
        mul_le_mul_of_nonneg_right hn3 (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖restPart S w‖ ^ 2 := by ring

/-- The reduced-state claim of Lemma 12 with `C = 16`. -/
theorem split_state (S : Finset (Fin d)) (hS : Small d S.card) (w : Ten d M) (hw : IsTL S w) :
    traceNorm (∑ j : Fin d, hidTrace (split S w j) - omegaQ (hidTrace w)) ≤
      16 * ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 := by
  have hS4 := small_400 S hS
  have hk := card_lt S hS4
  have hb := bigW_props (M := M) S hS4
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hn : (0 : ℝ) < ((d - S.card : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)
  have hk0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hS1 : ∀ j ∈ S, traceNorm (hidTrace (split S w j) -
      hidTrace (mact (insMat j) (slice (retPart S w) j))) ≤
      8 * Real.sqrt (S.card : ℝ) / d * ‖slice (retPart S w) j‖ ^ 2 :=
    fun j hj => split_old_bound S hS4 w j hj
  have hS2 : ∀ j ∈ Finset.univ \ S, traceNorm (hidTrace (split S w j) -
      (((d - S.card : ℕ) : ℂ)⁻¹) •
        hidTrace (mact (insMat j) (mact (moveQMat j) (restPart S w)))) ≤
      ((d - S.card : ℕ) : ℝ)⁻¹ *
        (8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖restPart S w‖ ^ 2) :=
    fun j hj => split_new_bound S hS w hw j (Finset.mem_sdiff.1 hj).2
  have hsumS : ∑ j ∈ S, ‖slice (retPart S w) j‖ ^ 2 ≤ ‖retPart S w‖ ^ 2 := by
    rw [norm_sq_bigT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun j _ _ => sq_nonneg _)
  have hsq : Real.sqrt (S.card : ℝ) ≤ Real.sqrt ((S.card : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq1 : Real.sqrt ((S.card : ℝ) + 1) ≤ (S.card : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith
    rw [Real.sqrt_le_left h0]
    exact le_self_pow₀ (by linarith) two_ne_zero
  calc traceNorm (∑ j : Fin d, hidTrace (split S w j) - omegaQ (hidTrace w))
      = traceNorm (∑ j ∈ S, (hidTrace (split S w j) -
            hidTrace (mact (insMat j) (slice (retPart S w) j))) +
          ∑ j ∈ Finset.univ \ S, (hidTrace (split S w j) -
            (((d - S.card : ℕ) : ℂ)⁻¹) •
              hidTrace (mact (insMat j) (mact (moveQMat j) (restPart S w))))) := by
        rw [← ideal_state S hS4 w hw, ← Finset.sum_sdiff (Finset.subset_univ S),
          Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        congr 1
        abel
    _ ≤ traceNorm (∑ j ∈ S, (hidTrace (split S w j) -
            hidTrace (mact (insMat j) (slice (retPart S w) j)))) +
        traceNorm (∑ j ∈ Finset.univ \ S, (hidTrace (split S w j) -
            (((d - S.card : ℕ) : ℂ)⁻¹) •
              hidTrace (mact (insMat j) (mact (moveQMat j) (restPart S w))))) :=
        QIT.traceNorm_add_le _ _
    _ ≤ ∑ j ∈ S, 8 * Real.sqrt (S.card : ℝ) / d * ‖slice (retPart S w) j‖ ^ 2 +
        ∑ j ∈ Finset.univ \ S, ((d - S.card : ℕ) : ℝ)⁻¹ *
          (8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖restPart S w‖ ^ 2) :=
        add_le_add ((QIT.traceNorm_sum_le_sum_traceNorm _ _).trans (Finset.sum_le_sum hS1))
          ((QIT.traceNorm_sum_le_sum_traceNorm _ _).trans (Finset.sum_le_sum hS2))
    _ = 8 * Real.sqrt (S.card : ℝ) / d * ∑ j ∈ S, ‖slice (retPart S w) j‖ ^ 2 +
        8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖restPart S w‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_const, card_univ_sdiff S, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hn.ne', one_mul]
    _ ≤ 8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖retPart S w‖ ^ 2 +
        8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖restPart S w‖ ^ 2 := by
        have h1 : 8 * Real.sqrt (S.card : ℝ) / d ≤ 8 * Real.sqrt ((S.card : ℝ) + 1) / d :=
          div_le_div_of_nonneg_right (by linarith) hd.le
        have h2 : 8 * Real.sqrt (S.card : ℝ) / d * ∑ j ∈ S, ‖slice (retPart S w) j‖ ^ 2 ≤
            8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖retPart S w‖ ^ 2 :=
          mul_le_mul h1 hsumS (Finset.sum_nonneg fun j _ => sq_nonneg _)
            (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hd.le)
        linarith
    _ = 8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 := by
        rw [← mul_add, (hb.2 w).2]
    _ ≤ 16 * ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 := by
        have e1 : 8 * Real.sqrt ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 =
            (8 * Real.sqrt ((S.card : ℝ) + 1)) * (‖w‖ ^ 2 / d) := by ring
        have e2 : 16 * ((S.card : ℝ) + 1) / d * ‖w‖ ^ 2 =
            (16 * ((S.card : ℝ) + 1)) * (‖w‖ ^ 2 / d) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) hd.le)

end

end Indefinite.HM
