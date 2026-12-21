import Indefinite.V2MixedBounds
import Indefinite.V2HaarCentered

/-!
# The nonidentity Pauli tests of the backward bound

The hidden variables split as the two independent Haar rotations of the
returning box and two blocks of auxiliary parameters. On this product space
the coefficients are literally unchanged under arbitrary replacement of
the returning pair. The requested control is retained in the purified
protocol. On its complement the correction is the identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


variable {k D : ℕ} {S : TC.Sectors k D} {P : Protocol D}

/-- Terminal correction on the requested control sector. The qubit h selects
the matrix U_h on path zero. Both orthogonal complements are fixed. -/
def returnRotation (S : TC.Sectors k D) (π : Bool) (U : LC.Pair (TC.Dat k)) :
    CMatrix (ControlTarget D × LC.Ref k) :=
  let Q : CMatrix (Fin 2) := Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1
  let R : CMatrix (Fin D) :=
    (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
      (U.get h : CMatrix (TC.Dat k))) + (1 - S.pathProj .zero)
  (Q ⊗ₖ R + (1 - Q) ⊗ₖ (1 : CMatrix (Fin D))) ⊗ₖ (1 : CMatrix (LC.Ref k))

/-- The full generator on the data with the order and path projections. -/
def returnGenerator (S : TC.Sectors k D) (π : Bool) (H : LC.PIdx k) :
    CMatrix (ControlTarget D × LC.Ref k) :=
  let Q : CMatrix (Fin 2) := Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1
  ((Q ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))) *
    (((1 : CMatrix (Fin 2)) ⊗ₖ S.dataOp (LC.pauli H)) ⊗ₖ (1 : CMatrix (LC.Ref k)))

/-- All nonzero labels denote traceless, nonidentity Hermitian involutions. -/
theorem nonzero_pauli_properties (H : {H : LC.PIdx k // H ≠ 0}) :
    (LC.pauli H.1).IsHermitian ∧ LC.pauli H.1 * LC.pauli H.1 = 1 ∧
      (LC.pauli H.1).trace = 0 ∧ LC.pauli H.1 ≠ 1 := by
  have htr : (LC.pauli H.1).trace = 0 := by rw [LC.trace_pauli, if_neg H.2]
  refine ⟨LC.pauli_isHermitian _, LC.pauli_mul_self _, htr, ?_⟩
  intro he
  rw [he, Matrix.trace_one] at htr
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) htr

/-- The right multiplication on each h factor, with opposite signs. -/
theorem return_flow_get (H : LC.PIdx k) (z : ℝ) (U : LC.Pair (TC.Dat k)) (h : Fin 2) :
    ((LC.pauliRightFlow H z U).get h : CMatrix (TC.Dat k)) =
      (U.get h : CMatrix (TC.Dat k)) * LC.pexp (LC.pauli H) (LC.flowSign h * z) := by
  rw [LC.pauliRightFlow, LC.rightFlow_get]
  rfl

/-- Product coordinates for the exact test, including independence of every
coefficient from the entire return pair, not just the chosen infinitesimal flow. -/
def PauliCoordinates (rot : Bool → LC.Pair (TC.Dat k) → CMatrix (ControlTarget D × LC.Ref k))
    (gen : Bool → LC.PIdx k → CMatrix (ControlTarget D × LC.Ref k))
    (I : TC.CenteredTestInstance S P) : Prop :=
  ∃ (idx : I.𝒜 ≃ {H : LC.PIdx k // H ≠ 0})
    (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
    (μ : Measure X) (ν : Measure Y)
    (e : ((LC.Pair (TC.Dat k) × X) × Y) ≃ I.fam.Θ),
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    MeasurePreserving e (((LC.haarPair (TC.Dat k)).prod μ).prod ν) I.fam.μ ∧
    (∀ a, I.back.gen a = gen I.π (idx a).1) ∧
    (∀ U x y, I.back.corr (e ((U,x),y)) = rot I.π U) ∧
    (∀ a z U x y, I.back.flow a z (e ((U,x),y)) =
      e ((LC.pauliRightFlow (idx a).1 z U,x),y)) ∧
    (∀ a t U V x y, I.back.coeff a t (e ((U,x),y)) = I.back.coeff a t (e ((V,x),y)))

/-- First the version restricted to the requested order. The path-only
version below replaces the two operators by identities on both controls. -/
abbrev PauliWitness (I : TC.CenteredTestInstance S P) : Prop :=
  PauliCoordinates (returnRotation S) (returnGenerator S) I

theorem PauliCoordinates.smul {rot : Bool → LC.Pair (TC.Dat k) → CMatrix (ControlTarget D × LC.Ref k)}
    {gen : Bool → LC.PIdx k → CMatrix (ControlTarget D × LC.Ref k)}
    {I : TC.CenteredTestInstance S P}
    (h : PauliCoordinates rot gen I) (c : ℝ) : PauliCoordinates rot gen (I.smul c) := by
  obtain ⟨idx, X, Y, mx, my, μ, ν, e, hx, hy, he, hg, hr, hf, hc⟩ := h
  refine ⟨idx, X, Y, mx, my, μ, ν, e, hx, hy, he, hg, hr, hf, ?_⟩
  intro a t U V x y
  exact congrArg (fun B => (c : ℂ) • B) (hc a t U V x y)

theorem PauliWitness.smul {I : TC.CenteredTestInstance S P}
    (h : PauliWitness I) (c : ℝ) : PauliWitness (I.smul c) :=
  PauliCoordinates.smul h c

theorem low_pauli_witness {p η : ℝ} {π : Bool}
    (T : TC.LowTest S p η P π) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ H t (θ θ' : LC.Theta1 k (TC.Dat k)), θ.1 = θ'.1 →
      T.coeff H t θ = T.coeff H t θ') :
    PauliWitness (T.toCenteredTestInstance hp hη hp hη ⟨zero_le_one, le_rfl⟩) := by
  let μ := LC.haarPair (TC.Dat k)
  let ν := TC.haarTriple (TC.Dat k) (TC.Dat k)
  let R := LC.Pair (TC.Dat k)
  let Y := TC.HiddenTriple (TC.Dat k) (TC.Dat k)
  have hs : MeasurePreserving (@Prod.swap (R × R) Y) ((μ.prod μ).prod ν) (ν.prod (μ.prod μ)) :=
    Measure.measurePreserving_swap
  cases π
  · let e := (Equiv.prodComm (R × R) Y).trans
      (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodComm R R))
    have hswap : MeasurePreserving (@Prod.swap R R) (μ.prod μ) (μ.prod μ) :=
      Measure.measurePreserving_swap
    refine ⟨Equiv.refl _, R, Y, inferInstance, inferInstance, μ, ν, e,
      inferInstance, inferInstance, ((MeasurePreserving.id ν).prod hswap).comp hs, ?_,
      fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
    · exact fun H => TC.lowGen_eq_ctrlPath0Proj_mul_dataOp S false H.1
    · exact fun H t _ _ _ _ => hc H t _ _ rfl
  · refine ⟨Equiv.refl _, R, Y, inferInstance, inferInstance, μ, ν, Equiv.prodComm (R × R) Y,
      inferInstance, inferInstance, hs, ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
    · exact fun H => TC.lowGen_eq_ctrlPath0Proj_mul_dataOp S true H.1
    · exact fun H t _ _ _ _ => hc H t _ _ rfl

theorem alignGen_eq_returnGenerator (S : TC.Sectors k D) (π : Bool) (H : LC.PIdx k) :
    LC.alignGen S π H = returnGenerator S π H := by
  have hone : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Eq.trans ?_ (TC.lowGen_eq_ctrlPath0Proj_mul_dataOp S π H)
  simp only [LC.alignGen, LC.alignRot, Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid,
    hone, TC.lowGen]

theorem high_pauli_witness {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
    (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) :
    PauliWitness (LApp.Haar.U_centeredTestInstance P S HP hk hlam hc i₀) := by
  let μ := LC.haarPair (TC.Dat k)
  let R := LC.Pair (TC.Dat k)
  have hs : MeasurePreserving (@Prod.swap R R) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  refine ⟨Equiv.refl _, R, R × R, inferInstance, inferInstance, μ, μ.prod μ,
    Equiv.prodCongr (Equiv.prodComm R R) (Equiv.refl (R × R)),
    inferInstance, inferInstance, hs.prod (MeasurePreserving.id (μ.prod μ)), ?_,
    fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  exact fun H => alignGen_eq_returnGenerator S true H.1

end

end Indefinite.V2
