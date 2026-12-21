import Indefinite.V2HaarCompressKraus
import Indefinite.V2HaarCompressMask

/-!
# Completeness of the full finite sampling instrument

The same coin and direction records used to compress the seven observables
give a complete family of Kraus maps. We prove completeness first on the
environment, then tensor with the reference and final output identities.
-/

set_option autoImplicit false
open Matrix QIT
open scoped Matrix

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L D : ℕ}

private def finiteEnv (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    CMatrix (LC.Env2 L k) :=
  Matrix.of fun κ' κ => ∏ t, regKraus des (r t) (κ' t) (κ t)

/-- Sum the whole sample instrument by factoring the two finite sums over
environments and records into one use of completeness at each slot. -/
private theorem finiteEnv_complete (des : Design (TC.Dat k)) :
    ∑ r : SampleSeq L des, (finiteEnv des r)ᴴ * finiteEnv des r = 1 := by
  ext κ₁ κ₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, finiteEnv,
    Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have hinner : ∀ κ' : LC.Env2 L k,
      ∑ r : SampleSeq L des, ∏ j : Fin L,
          star (regKraus des (r j) (κ' j) (κ₁ j)) * regKraus des (r j) (κ' j) (κ₂ j) =
        ∏ j : Fin L, ∑ x : SampleRec des,
          star (regKraus des x (κ' j) (κ₁ j)) * regKraus des x (κ' j) (κ₂ j) :=
    fun κ' => (Fintype.prod_sum fun j x =>
      star (regKraus des x (κ' j) (κ₁ j)) * regKraus des x (κ' j) (κ₂ j)).symm
  simp_rw [hinner]
  have houter := (Fintype.prod_sum fun (j : Fin L) (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) =>
    ∑ x : SampleRec des, star (regKraus des x c (κ₁ j)) * regKraus des x c (κ₂ j)).symm
  rw [houter]
  have hfactor : ∀ j : Fin L,
      ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ x : SampleRec des,
          star (regKraus des x c (κ₁ j)) * regKraus des x c (κ₂ j) =
        (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (κ₁ j) (κ₂ j) := by
    intro j
    rw [Finset.sum_comm]
    have hc := congrFun (congrFun (regKraus_complete des) (κ₁ j)) (κ₂ j)
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using hc
  simp_rw [hfactor]
  rw [Matrix.one_apply]
  by_cases h : κ₁ = κ₂
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ j : Fin L, κ₁ j ≠ κ₂ j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

private theorem gram_mass (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    recMass des r • ((rawEnv (mask des r) (dirs des r))ᴴ * rawEnv (mask des r) (dirs des r)) =
      (finiteEnv des r)ᴴ * finiteEnv des r := by
  rw [finiteEnv, finiteEnv_eq_mass, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (recMass_nonneg des r),
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The weighted sum of all sample effects on the environment is the identity. -/
theorem gramEnv_design (des : Design (TC.Dat k)) :
    (∑ j : Fin L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      (∑ b : Fin L → Bool, (rawEnv b (fun i => des.g (j i)))ᴴ *
        rawEnv b (fun i => des.g (j i)))) = 1 := by
  have h := sum_pickRec (L := L) des (fun r =>
    (rawEnv (mask des r) (dirs des r))ᴴ * rawEnv (mask des r) (dirs des r))
  simp only [gram_mass, finiteEnv_complete, mask_pickRec, rawEnv_pickRec] at h
  exact h.symm

/-- Completeness after adjoining the untouched reference. -/
theorem gramRef_design (des : Design (TC.Dat k)) :
    (∑ j : Fin L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      (∑ b : Fin L → Bool, (rawRef b (fun i => des.g (j i)))ᴴ *
        rawRef b (fun i => des.g (j i)))) = 1 := by
  have h := congrArg LC.envToRefEnv (gramEnv_design (L := L) des)
  simp only [rawRef, LC.envToRefEnv_sum, LC.envToRefEnv_mul, LC.envToRefEnv_one,
    LC.envToRefEnv_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ),
    LC.envToRefEnv_smul] at h ⊢
  exact h

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

private theorem liftRef_sum {ι : Type*} (s : Finset ι) (X : ι → CMatrix (LC.RefEnv2 P.L k)) :
    LC.lift P (∑ i ∈ s, X i) = ∑ i ∈ s, LC.lift P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LC.lift]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LC.lift_add, ih]

/-- Completeness on the full output space of the protocol. -/
theorem gramOut_design (des : Design (TC.Dat k)) :
    (∑ j : Fin P.L × Bool → Fin des.K, (∏ i, des.w (j i)) •
      (∑ b : Fin P.L → Bool, (rawOut P b (fun i => des.g (j i)))ᴴ *
        rawOut P b (fun i => des.g (j i)))) = 1 := by
  have h := congrArg (LC.lift P) (gramRef_design (L := P.L) des)
  simp only [rawOut, liftRef_sum, LC.lift_mul, LC.lift_one,
    LC.lift_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ), LC.lift_smul] at h ⊢
  exact h

end

end Indefinite.LApp.Haar
