import Indefinite.LAppCalibrationA

/-!
For each slot, fix two independent unit vectors. A coin mask indicates where
they are used. The two input lists are separate, the conjugated output list
is pooled, and all three inverses use only earlier slots.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp.Haar

noncomputable section

/-- The first vector at a slot measures its input, the second its output. -/
abbrev Draws (k L : ℕ) := Fin L × Bool → (TC.Dat k → ℂ)

/-- Measurement directions, sampled input inverses, scalar calibration and
trace-normalized output inverses for an entire record. -/
abbrev Inputs (k L : ℕ) :=
  Draws k L × (Fin L → CMatrix (TC.Dat k)) × (Fin L → ℝ) × (Fin L → CMatrix (TC.Dat k))

variable {k L : ℕ} (pat : Fin L → Bool) (a : ℝ) (b : Fin L → Bool) (x : Draws k L)

def contribution (ℓ : SampleList) (j : Fin L) : CMatrix (TC.Dat k) :=
  if b j then
    match ℓ with
    | .uA => if pat j then 0 else shadow (x (j, false))
    | .uB => if pat j then shadow (x (j, false)) else 0
    | .v => if pat j then shadow (star (x (j, true))) else shadow (x (j, true))
  else 0

def partialSum (ℓ : SampleList) (t : ℕ) : CMatrix (TC.Dat k) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L => (j : ℕ) < t), contribution pat b x ℓ j

open Classical in
def filterInv (ℓ : SampleList) (t : ℕ) : CMatrix (TC.Dat k) :=
  if (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • partialSum pat b x ℓ t then
    (1 + (a : ℂ) • partialSum pat b x ℓ t)⁻¹
  else 1

def uFilt (i : Fin L) : CMatrix (TC.Dat k) := filterInv pat a b x (uList (pat i)) i
def normU (i : Fin L) : ℝ := calibScalar (uFilt pat a b x i)
def rFilt (i : Fin L) : CMatrix (TC.Dat k) := normWeight (filterInv pat a b x .v i)

def inputs : Inputs k L := (x, uFilt pat a b x, normU pat a b x, rFilt pat a b x)

section Design

def slotMass (des : Design (TC.Dat k)) : SampleRec des → ℝ
  | none => 1
  | some (u,v) => des.w u * des.w v

def recMass (des : Design (TC.Dat k)) (r : SampleSeq L des) : ℝ :=
  ∏ t, slotMass des (r t)

def slotG (des : Design (TC.Dat k)) : SampleRec des → Bool → TC.Dat k → ℂ
  | none, _ => 0
  | some (u,v), b => if b then des.g v else des.g u

def dirs (des : Design (TC.Dat k)) (r : SampleSeq L des) : Draws k L :=
  fun z => slotG des (r z.1) z.2

def mask (des : Design (TC.Dat k)) (r : SampleSeq L des) : Fin L → Bool :=
  fun t => (r t).isSome

def pickRec (des : Design (TC.Dat k)) (b : Fin L → Bool) (j : Fin L × Bool → Fin des.K) :
    SampleSeq L des :=
  fun t => if b t then some (j (t, false), j (t, true)) else none

theorem filterInv_of_design (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (b : Fin L → Bool) (j : Fin L × Bool → Fin des.K) (ℓ : SampleList) (t : ℕ) :
    filterInv pat a b (fun i => des.g (j i)) ℓ t = Ci des pat a ℓ t (pickRec des b j) := by
  have hs : partialSum pat b (fun i => des.g (j i)) ℓ t =
      Si des pat ℓ t (pickRec des b j) := by
    apply Finset.sum_congr rfl
    intro i _
    cases ℓ <;> cases hb : b i <;> cases hp : pat i <;>
      simp [contribution, est, estU, estV, pickRec, hb, hp]
  rw [filterInv, Ci, hs]

theorem inputs_of_design (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (b : Fin L → Bool) (j : Fin L × Bool → Fin des.K) :
    let r := pickRec des b j
    inputs pat a b (fun i => des.g (j i)) =
      ((fun i => des.g (j i)), (fun i => Cu des pat a i r), (fun i => ci des pat a i r),
        (fun i => Rv des pat a i r)) := by
  dsimp only [inputs]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    exact filterInv_of_design des pat a b j _ _
  · funext i
    exact congrArg calibScalar (filterInv_of_design des pat a b j _ _)
  · funext i
    exact congrArg normWeight (filterInv_of_design des pat a b j _ _)

end Design

end

end Indefinite.LApp.Haar
