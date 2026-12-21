import Indefinite.V2ActiveBoxes

/-!
# The real Pauli key and the two independent low-regime coins

The key in the manuscript is `D = X^a Z^z`. The phase in a Hermitian
Pauli cancels from the second moments because the same key is used on
both paths. The two independent unitaries act on the input side.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.V2.PathZero

noncomputable section

/-- Entries of `D = X^a Z^z` with their real signs. -/
def keyPad {k : ℕ} (P : LC.PIdx k) : CMatrix (TC.Dat k) :=
  Matrix.of fun x y => (-1 : ℂ) ^ LC.wt P.2 y * if x = y + P.1 then 1 else 0

theorem pauli_eq_phase_keyPad {k : ℕ} (P : LC.PIdx k) :
    LC.pauli P = Complex.I ^ LC.wt P.1 P.2 • keyPad P := by
  ext x y
  simp only [LC.pauli_apply, Matrix.smul_apply, keyPad, Matrix.of_apply, smul_eq_mul, mul_assoc]

def scaledPad {k : ℕ} (P : LC.PIdx k) : CMatrix (TC.Dat k) :=
  (Real.sqrt (2 ^ k) : ℂ) • (keyPad P)ᵀ

theorem phase_unit (n : ℕ) : star (Complex.I ^ n) * Complex.I ^ n = 1 := by
  rw [star_pow, ← mul_pow, ← starRingEnd_apply, Complex.conj_I, neg_mul,
    Complex.I_mul_I, neg_neg, one_pow]

theorem scaledPad_moment {k : ℕ} (x y z t : TC.Dat k) :
    av (fun P : LC.PIdx k => star (scaledPad P x y) * scaledPad P z t) =
      if x = z ∧ y = t then 1 else 0 := by
  rw [← pauliPad_moment]
  refine congrArg av (funext fun P => ?_)
  have hh : pauliPad P = Complex.I ^ LC.wt P.1 P.2 • scaledPad P := by
    rw [pauliPad, pauli_eq_phase_keyPad, Matrix.transpose_smul, smul_comm]
    rfl
  rw [hh, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul']
  rw [mul_mul_mul_comm, phase_unit, one_mul]

section Moments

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

theorem moment_cross (F : ι → CMatrix n)
    (h : ∀ x y z t, av (fun p => star (F p x y) * F p z t) =
      if x = z ∧ y = t then 1 else 0)
    (L R : CMatrix n) (j v a u : n) :
    av (fun p => star ((Lᵀ * F p) j v) * ((F p * R) a u)) = star (L a j) * R v u := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  simp_rw [av_sum]
  have hterm : ∀ i l : n,
      av (fun p => star (L i j) * star (F p i v) * (F p a l * R l u)) =
        star (L i j) * (if i = a ∧ v = l then 1 else 0) * R l u := by
    intro i l
    rw [← h, ← av_smul, ← av_mul]
    refine congrArg av (funext fun p => ?_)
    ring
  simp_rw [hterm]
  simp [ite_and]

theorem moment_out (F : ι → CMatrix n)
    (h : ∀ x y z t, av (fun p => star (F p x y) * F p z t) =
      if x = z ∧ y = t then 1 else 0)
    (L : LC.U n) (j v j' v' : n) :
    av (fun p => star (((L : CMatrix n)ᵀ * F p) j v) *
      (((L : CMatrix n)ᵀ * F p) j' v')) = if j = j' ∧ v = v' then 1 else 0 := by
  simpa using rotate_rotate F h (Matrix.UnitaryGroup.transpose L) 1 j v j' v'

theorem moment_ret (F : ι → CMatrix n)
    (h : ∀ x y z t, av (fun p => star (F p x y) * F p z t) =
      if x = z ∧ y = t then 1 else 0)
    (R : LC.U n) (a u a' u' : n) :
    av (fun p => star ((F p * (R : CMatrix n)) a u) *
      ((F p * (R : CMatrix n)) a' u')) = if a = a' ∧ u = u' then 1 else 0 := by
  simpa using rotate_rotate F h 1 R a u a' u'

end Moments

end

end Indefinite.V2.PathZero
