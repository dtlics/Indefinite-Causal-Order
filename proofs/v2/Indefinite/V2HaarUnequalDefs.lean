import Indefinite.LAppLemma10
import Indefinite.V2HaarCompressCook

/-!
# Short-list input weights in the high unequal-budget regime

The longer marked list is called A in the protocol coordinates. In the notation of
the unequal-budget appendix this corresponds to swapping the names of the two boxes.
The input filter on the shorter list uses the transferred inverse on earlier unsampled
wires. The longer list and the pooled output filter still use the same Haar record.
-/

set_option autoImplicit false

open Matrix QIT

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

variable {k L D : ℕ}

/-- Input wires of strictly earlier unsampled calls on the short list. -/
def priorInputs (pat b : Fin L → Bool) (t : Fin L) : Finset (TC.Addr L) :=
  priorRegs (Finset.univ.filter fun j : Fin L => pat j = true ∧ b j = false) TC.Addr.slotIn t

/-- The short-list input factors are independent of the directions once the mask is fixed.
The transfer coefficient is λ/β. -/
def weights (pat : Fin L → Bool) (θ : ℝ) (b : Fin L → Bool) (y : Inputs k L) : Weights k L :=
  ((fun i => if pat i = false then (Haar.weights b y).1 i
      else transferWeight (LC.wtEnvRegs L k) (.slotIn i) (priorInputs pat b i) θ),
   (fun i => if pat i = false then (Haar.weights b y).2.1 i
      else transNormalizer (LC.wtEnvRegs L k) (.slotIn i) (priorInputs pat b i) θ),
   (Haar.weights b y).2.2)

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- One coin mask, with the same pair of measurement directions for all coefficients. -/
def cook (θ : ℝ) (b : Fin P.L → Bool) (y : Inputs k P.L) : Coeff k P :=
  sandwich P S (rawRef b y.1) (rawOut P b y.1) (rawTests P S (weights P.pattern θ b y))

/-- Integrand for the continuous short-list variant before averaging over the directions. -/
def kernel (θ a : ℝ) (x : Draws k P.L) : Coeff k P :=
  ∑ b : Fin P.L → Bool, cook P S θ b (inputs P.pattern a b x)

theorem priorInputs_pickRec (des : Design (TC.Dat k)) (b : Fin P.L → Bool)
    (j : Fin P.L × Bool → Fin des.K) (i : Fin P.L) :
    priorInputs P.pattern b i = priorRegsB P des (pickRec des b j) i := by
  have h : Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ b t = false) =
      unsampB P des (pickRec des b j) := by
    ext t
    cases ht : b t <;> simp [unsampB, pickRec, ht]
  rw [priorInputs, priorRegsB, h]

end

end Indefinite.LApp.Haar.Unequal
