import Indefinite.OTListCross
import Indefinite.OTSpectral

/-!
# Proposition 13 blueprint: the pair projections and the collision operator

On the address register `Fin t → Fin r` (one address per call):
* `otPiPow t A = A^{⊗t}`;
* `otQ r a b = 1 - |v⟩⟨v|` with `v = (e_a - e_b)/√2`, the projection that kills the
  antisymmetric combination of addresses `a, b`;
* `D_ab = otPiPow t (otQ r a b)` and `Z = Σ_{a<b} D_ab` (`otZ`), the collision operator;
* `E = f(Z)` with `f = min(max(·,0),1)` (`otEffect`), the effect of the final measurement;
* `otAcc d r t N = Re Tr(E ρ_N)`, the acceptance probability of one run (`ρ_N = otAddrState`);
* `otColl j` = the number of pairs `a < b` with `j_a = j_b` (collisions of the list `j`).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OrdTest

noncomputable section

/-- The tensor power `A^{⊗t}` on `Fin t → Fin r`. -/
def otPiPow {r : ℕ} (t : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ :=
  fun α α' => ∏ s, A (α s) (α' s)

/-- `Q_ab = 1 - ½ (e_a - e_b)(e_a - e_b)ᵀ`. -/
def otQ (r : ℕ) (a b : Fin r) : Matrix (Fin r) (Fin r) ℂ := fun c c' =>
  (if c = c' then 1 else 0) -
    (1 / 2 : ℂ) * ((if c = a then 1 else 0) - (if c = b then 1 else 0)) *
      ((if c' = a then 1 else 0) - (if c' = b then 1 else 0))

/-- The `C(r,2)` pairs `a < b`. -/
def otPairs (r : ℕ) : Finset (Fin r × Fin r) := Finset.univ.filter (fun ab => ab.1 < ab.2)

/-- The collision operator `Z = Σ_{a<b} Q_ab^{⊗t}`. -/
def otZ (r t : ℕ) : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ :=
  ∑ ab ∈ otPairs r, otPiPow t (otQ r ab.1 ab.2)

/-- The final effect `E = min(Z, 1)`. -/
def otEffect (r t : ℕ) : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ := cfc otClamp (otZ r t)

/-- The acceptance probability of one run when the averaged channel is `N`. -/
def otAcc (d r t : ℕ) (N : MatrixMap (Fin d) (Fin d)) : ℝ :=
  (trace (otEffect r t * otAddrState d r t N)).re

/-- The number of collisions `#{a < b : j_a = j_b}` of a list `j`. -/
def otColl {d r : ℕ} (j : Fin r → Fin d) : ℕ :=
  ((otPairs r).filter (fun ab => j ab.1 = j ab.2)).card

variable {r : ℕ}

/-- `A^{⊗t} B^{⊗t} = (AB)^{⊗t}`. -/
theorem otPiPow_mul (t : ℕ) (A B : Matrix (Fin r) (Fin r) ℂ) :
    otPiPow t A * otPiPow t B = otPiPow t (A * B) := by
  ext α α''
  have h := Fintype.prod_sum (fun (s : Fin t) (k : Fin r) => A (α s) k * B k (α'' s))
  simp only [Finset.prod_mul_distrib] at h
  simp only [otPiPow, Matrix.mul_apply]
  exact h.symm

/-- `Tr A^{⊗t} = (Tr A)^t`. -/
theorem otPiPow_trace (t : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) :
    trace (otPiPow t A) = trace A ^ t := by
  simp only [Matrix.trace, Matrix.diag_apply, otPiPow]
  rw [Fintype.sum_pow]

/-- `(A^{⊗t})† = (A†)^{⊗t}`. -/
theorem otPiPow_conjTranspose (t : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) :
    (otPiPow t A)ᴴ = otPiPow t Aᴴ := by
  ext α α'
  simp only [Matrix.conjTranspose_apply, otPiPow, star_prod]

/-- Tensor powers of positive matrices are positive (write `A = B†B`). -/
theorem otPiPow_posSemidef (t : ℕ) {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.PosSemidef) :
    (otPiPow t A).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose, ← otPiPow_mul, ← otPiPow_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `Q_ab` is a real symmetric orthogonal projection (for `a = b` it is `1`). -/
theorem otQ_props (a b : Fin r) :
    (otQ r a b)ᴴ = otQ r a b ∧ otQ r a b * otQ r a b = otQ r a b ∧ (otQ r a b)ᵀ = otQ r a b := by
  obtain ⟨v, hv⟩ : ∃ v : Fin r → ℂ, v = Pi.single a 1 - Pi.single b 1 := ⟨_, rfl⟩
  have hQ : otQ r a b = 1 - (1 / 2 : ℂ) • vecMulVec v v := by
    ext c c'
    simp only [otQ, hv, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_assoc]
  have hsv : star v = v := by
    rw [hv]
    funext c
    simp only [Pi.star_apply, Pi.sub_apply, Pi.single_apply, star_sub]
    split_ifs <;> simp
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hV : vecMulVec v v * vecMulVec v v = (v ⬝ᵥ v) • vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec,
      hsv, hhalf]
  · by_cases hab : a = b
    · have hv0 : v = 0 := by rw [hv, hab, sub_self]
      rw [hQ, hv0]
      simp
    · have hvv : v ⬝ᵥ v = 2 := by
        rw [hv]
        simp only [dotProduct_sub, dotProduct_single, Pi.sub_apply, Pi.single_apply, if_neg hab,
          if_neg (Ne.symm hab)]
        norm_num
      rw [hQ]
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hV, hvv,
        smul_smul]
      norm_num
  · rw [hQ, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

/-- `Z ≥ 0`. -/
theorem otZ_posSemidef (t : ℕ) : (otZ r t).PosSemidef := by
  unfold otZ
  refine Matrix.posSemidef_sum _ fun ab _ => otPiPow_posSemidef t ?_
  obtain ⟨h1, h2, -⟩ := otQ_props (r := r) ab.1 ab.2
  have h3 : otQ r ab.1 ab.2 = (otQ r ab.1 ab.2)ᴴ * otQ r ab.1 ab.2 := by rw [h1, h2]
  rw [h3]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- There are `C(r,2)` pairs. -/
theorem otPairs_card : (otPairs r).card = r.choose 2 := by
  have h1 : (otPairs r).card =
      ∑ b : Fin r, (Finset.univ.filter (fun a : Fin r => a < b)).card := by
    rw [otPairs, Finset.card_filter, Fintype.sum_prod_type_right]
    simp only [Finset.card_filter]
  have h2 : ∀ b : Fin r, (Finset.univ.filter (fun a : Fin r => a < b)).card = (b : ℕ) := by
    intro b
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [h1, Finset.sum_congr rfl (fun b _ => h2 b), Fin.sum_univ_eq_sum_range (fun i => i) r,
    Finset.sum_range_id, Nat.choose_two_right]

end

end OrdTest
end Indefinite
