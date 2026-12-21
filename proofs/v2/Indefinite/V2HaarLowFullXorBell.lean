import Batteries.Tactic.OpenPrivate
import Indefinite.V2HaarLowFullXorCore
import Indefinite.V2HaarFullXorBell

/-!
# Both tagged-pair branches in a single Bell experiment

The family is arbitrary, so the identities hold on the physical simulator
with all the wrapper ancillas present. The two blocks of the reference
control fix the relative phase of the two basis branches.
-/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Kronecker

namespace Indefinite.LApp.LowFull
noncomputable section

open LC
open private Haar.Full.kron_one_apply Haar.Full.one_kron_apply Haar.Full.unitary_select
  from Indefinite.V2HaarFullXorBell

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (fam : Family D)

private abbrev Env := TC.Env P.L (fam.LA ⊕ fam.LB)
private abbrev Out (k : ℕ) := OmegaOut P (Ref k) fam.LA fam.LB

private theorem out_tensor (T : CMatrix (Fin 2 × Fin D)) :
    outRefOp P fam.LA fam.LB (T ⊗ₖ (1 : CMatrix (Ref k))) =
      (T ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (Ref k × Env P fam)) := by
  ext ω ω'
  simp only [outRefOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ω.1.2 = ω'.1.2 <;> by_cases h2 : ω.2.1 = ω'.2.1 <;>
    by_cases h3 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3]

def controlXor (k : ℕ) (π : Bool) : CMatrix (Out P fam k) :=
  outRefOp P fam.LA fam.LB
    ((xorGate π ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (Ref k)))

theorem controlXor_apply (π : Bool) (v : Out P fam k → ℂ)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : Ref k) (κ : Env P fam) :
    (controlXor P fam k π *ᵥ v) (((c, i), z), r, κ) =
      v ((((if π then 1 - c else c), i), z), r, κ) := by
  simp only [controlXor, out_tensor, Haar.Full.kron_one_apply]
  cases π
  · simp [xorGate]
  · fin_cases c <;> simp [xorGate, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem undo_eq (S : TC.Sectors k D) (π : Bool) (ϕ : Theta1 k (TC.Dat k)) :
    (outRefOp P fam.LA fam.LB (lowCorr S π ϕ))ᴴ =
      (((1 : CMatrix (Fin 2)) ⊗ₖ (TC.lowPath0Rot S (TC.lowRetPair π ϕ))ᴴ) ⊗ₖ
        (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (Ref k × Env P fam)) := by
  simp only [lowCorr, lowCorrOut, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, out_tensor]

theorem undo_apply (S : TC.Sectors k D) (π : Bool) (ϕ : Theta1 k (TC.Dat k)) (v : Out P fam k → ℂ)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : Ref k) (κ : Env P fam) :
    ((outRefOp P fam.LA fam.LB (lowCorr S π ϕ))ᴴ *ᵥ v) (((c, i), z), r, κ) =
      ((TC.lowPath0Rot S (TC.lowRetPair π ϕ))ᴴ *ᵥ fun j => v (((c, j), z), r, κ)) i := by
  simp only [undo_eq, Haar.Full.kron_one_apply, Haar.Full.one_kron_apply]

def refOrder (ω : Out P fam k) : Bool := decide (ω.2.1.1 = 1)

def bellXor (k : ℕ) : CMatrix (Out P fam k) :=
  Matrix.of fun i j => controlXor P fam k (refOrder P fam i) i j

def bellUndo (S : TC.Sectors k D) (ϕ : Theta1 k (TC.Dat k)) : CMatrix (Out P fam k) :=
  Matrix.of fun i j => (outRefOp P fam.LA fam.LB (lowCorr S (refOrder P fam i) ϕ))ᴴ i j

private theorem select_apply {ι : Type} [Fintype ι] (tag : ι → Bool) (A : Bool → CMatrix ι)
    (v : ι → ℂ) (i : ι) :
    ((Matrix.of fun x y => A (tag x) x y) *ᵥ v) i = (A (tag i) *ᵥ v) i := rfl

private theorem bellUndo_mulVec (S : TC.Sectors k D) (ϕ : Theta1 k (TC.Dat k))
    (v : Out P fam k → ℂ) (ω : Out P fam k) :
    (bellUndo P fam S ϕ *ᵥ v) ω =
      ((outRefOp P fam.LA fam.LB (lowCorr S (refOrder P fam ω) ϕ))ᴴ *ᵥ v) ω :=
  select_apply (refOrder P fam) (fun π => (outRefOp P fam.LA fam.LB (lowCorr S π ϕ))ᴴ) v ω

private theorem refEnv_ne {i j : Out P fam k} (h : refOrder P fam i ≠ refOrder P fam j) :
    i.2 ≠ j.2 := by
  intro e
  apply h
  unfold refOrder
  rw [e]

theorem bellXor_unitary (k : ℕ) :
    bellXor P fam k ∈ Matrix.unitaryGroup (Out P fam k) ℂ := by
  refine Haar.Full.unitary_select (refOrder P fam) (controlXor P fam k) ?_ ?_
  · intro π
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [controlXor, outRefOp_conjTranspose, outRefOp_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, xorGate_unitary,
      Matrix.one_kronecker_one, LCErrorTestsAux.outRefOp_one]
  · intro π i j h
    simp only [controlXor, out_tensor, Matrix.kroneckerMap_apply,
      Matrix.one_apply_ne (refEnv_ne P fam h), mul_zero]

theorem bellUndo_unitary (S : TC.Sectors k D) (ϕ : Theta1 k (TC.Dat k)) :
    bellUndo P fam S ϕ ∈ Matrix.unitaryGroup (Out P fam k) ℂ := by
  refine Haar.Full.unitary_select (refOrder P fam)
    (fun π => (outRefOp P fam.LA fam.LB (lowCorr S π ϕ))ᴴ) ?_ ?_
  · intro π
    change (outRefOp P fam.LA fam.LB (lowCorr S π ϕ))ᴴ ∈ Matrix.unitaryGroup _ ℂ
    have h := lowCorr_unitary S π ϕ
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, outRefOp_conjTranspose, outRefOp_mul, h,
      LCErrorTestsAux.outRefOp_one]
  · intro π i j h
    change (outRefOp P fam.LA fam.LB (lowCorr S π ϕ))ᴴ i j = 0
    rw [undo_eq, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (refEnv_ne P fam h), mul_zero]

variable (S : TC.Sectors k D)

def branchFinal (π : Bool) (θ : fam.Θ) : Out P fam k → ℂ :=
  controlXor P fam k π *ᵥ final P (fam.VA θ) (fam.VB θ) (basisInput S π)

def branchCorrected (π : Bool) (θ : fam.Θ) (ϕ : Theta1 k (TC.Dat k)) : Out P fam k → ℂ :=
  (outRefOp P fam.LA fam.LB (lowCorr S π ϕ))ᴴ *ᵥ branchFinal P fam S π θ

/-- Identification with the branch used by the derivative in Lemma 16. -/
theorem branchFinal_eq {π : Bool} {𝒜 : Type} [Fintype 𝒜]
    (B : BackwardData S P π fam 𝒜) (θ : fam.Θ) :
    branchFinal P fam S π θ = outputWithControl B (xorGate π) θ := rfl

/-- Identification with the corrected branch used by the test in Lemma 16. -/
theorem branchCorrected_eq {π : Bool} {𝒜 : Type} [Fintype 𝒜]
    (B : BackwardData S P π fam 𝒜) (θ : fam.Θ) (ϕ : Theta1 k (TC.Dat k))
    (h : B.corr θ = lowCorr S π ϕ) :
    branchCorrected P fam S π θ ϕ = correctedWithControl B (xorGate π) θ := by
  rw [correctedWithControl, h]
  rfl

def bellXorFinal (θ : fam.Θ) : Out P fam k → ℂ :=
  bellXor P fam k *ᵥ final P (fam.VA θ) (fam.VB θ) (bellInput S)

def bellXorCorrected (θ : fam.Θ) (ϕ : Theta1 k (TC.Dat k)) : Out P fam k → ℂ :=
  bellUndo P fam S ϕ *ᵥ bellXorFinal P fam S θ

theorem bellXorFinal_split (π : Bool) (θ : fam.Θ)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env P fam) :
    bellXorFinal P fam S θ (((c, i), z), (orderCtrl π, r), κ) =
      (Real.sqrt 2 : ℂ)⁻¹ * branchFinal P fam S π θ (((c, i), z), (0, r), κ) := by
  have hπ : refOrder P fam (((c, i), z), (orderCtrl π, r), κ) = π := by cases π <;> rfl
  unfold bellXorFinal branchFinal
  change (controlXor P fam k (refOrder P fam (((c, i), z), (orderCtrl π, r), κ)) *ᵥ
    final P (fam.VA θ) (fam.VB θ) (bellInput S)) _ = _
  rw [hπ, controlXor_apply, controlXor_apply]
  exact bellInput_split P _ _ S π _ r κ

theorem bellXorCorrected_split (π : Bool) (θ : fam.Θ) (ϕ : Theta1 k (TC.Dat k))
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env P fam) :
    bellXorCorrected P fam S θ ϕ (((c, i), z), (orderCtrl π, r), κ) =
      (Real.sqrt 2 : ℂ)⁻¹ * branchCorrected P fam S π θ ϕ (((c, i), z), (0, r), κ) := by
  have hπ : refOrder P fam (((c, i), z), (orderCtrl π, r), κ) = π := by cases π <;> rfl
  unfold bellXorCorrected branchCorrected
  rw [bellUndo_mulVec, hπ, undo_apply, undo_apply]
  simp_rw [bellXorFinal_split]
  change ((TC.lowPath0Rot S (TC.lowRetPair π ϕ))ᴴ *ᵥ ((Real.sqrt 2 : ℂ)⁻¹ •
    (fun j => branchFinal P fam S π θ (((c, j), z), (0, r), κ)))) i = _
  rw [Matrix.mulVec_smul]
  rfl

theorem branchFinal_ref_one (π : Bool) (θ : fam.Θ)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env P fam) :
    branchFinal P fam S π θ (((c, i), z), (1, r), κ) = 0 := by
  rw [branchFinal, controlXor_apply]
  exact final_basisInput_of_ne P _ _ S π (by decide) _ r κ

theorem branchCorrected_ref_one (π : Bool) (θ : fam.Θ) (ϕ : Theta1 k (TC.Dat k))
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env P fam) :
    branchCorrected P fam S π θ ϕ (((c, i), z), (1, r), κ) = 0 := by
  rw [branchCorrected, undo_apply]
  simp only [Matrix.mulVec, dotProduct, branchFinal_ref_one, mul_zero, Finset.sum_const_zero]

def flipReference (v : Out P fam k → ℂ) : Out P fam k → ℂ :=
  fun ω => v (ω.1, (1 - ω.2.1.1, ω.2.1.2), ω.2.2)

private theorem assemble (joint : Out P fam k → ℂ) (v : Bool → Out P fam k → ℂ)
    (hs : ∀ π c i z r κ, joint (((c, i), z), (orderCtrl π, r), κ) =
      (Real.sqrt 2 : ℂ)⁻¹ * v π (((c, i), z), (0, r), κ))
    (hz : ∀ π c i z r κ, v π (((c, i), z), (1, r), κ) = 0) :
    joint = (Real.sqrt 2 : ℂ)⁻¹ • (v false + flipReference P fam (v true)) := by
  funext ⟨⟨⟨c, i⟩, z⟩, ⟨b, r⟩, κ⟩
  fin_cases b
  · simpa [flipReference, hz, orderCtrl] using hs false c i z r κ
  · simpa [flipReference, hz, orderCtrl] using hs true c i z r κ

theorem bellXorFinal_eq (θ : fam.Θ) :
    bellXorFinal P fam S θ = (Real.sqrt 2 : ℂ)⁻¹ •
      (branchFinal P fam S false θ + flipReference P fam (branchFinal P fam S true θ)) :=
  assemble P fam _ (fun π => branchFinal P fam S π θ)
    (fun π => bellXorFinal_split P fam S π θ) (fun π => branchFinal_ref_one P fam S π θ)

theorem bellXorCorrected_eq (θ : fam.Θ) (ϕ : Theta1 k (TC.Dat k)) :
    bellXorCorrected P fam S θ ϕ = (Real.sqrt 2 : ℂ)⁻¹ •
      (branchCorrected P fam S false θ ϕ + flipReference P fam (branchCorrected P fam S true θ ϕ)) :=
  assemble P fam _ (fun π => branchCorrected P fam S π θ ϕ)
    (fun π => bellXorCorrected_split P fam S π θ ϕ)
    (fun π => branchCorrected_ref_one P fam S π θ ϕ)

open Indefinite.V2

/-- For the physical mixed-unitary family in Lemma 16 the hidden gates that
select the two channel isometries also select the correction. -/
theorem mixed_corrected_split {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (θ : Theta1 k (TC.Dat k)) :
    let GA := lowCoherentGadget S p hp
    let F := CoherentGadget.wrapFamily GA GA (fam1Eq S p η hp hη)
    ∀ (B : BackwardData S P π F {H : PIdx k // H ≠ 0}), B.corr = lowCorr S π →
    ∀ (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env P F),
      bellXorCorrected P F S θ θ (((c, i), z), (orderCtrl π, r), κ) =
        (Real.sqrt 2 : ℂ)⁻¹ * correctedWithControl B (xorGate π) θ (((c, i), z), (0, r), κ) := by
  intro GA F B h c i z r κ
  rw [bellXorCorrected_split, branchCorrected_eq P F S B θ θ (congrFun h θ)]

end
end Indefinite.LApp.LowFull
