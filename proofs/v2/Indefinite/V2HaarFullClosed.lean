import Indefinite.V2HaarFullDefs
import Indefinite.V2HaarClosedCore
import Indefinite.V2HaarClosedAnalysis
import Mathlib.Analysis.Matrix.Normed

/-!
Closed convex constraints for tests that use the path projector and the
correction on both returned control values. The same hidden-gate derivatives
apply because the record and the circuit before correction are unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise Kronecker

namespace Indefinite.LApp.Haar.Full

noncomputable section

open Indefinite.LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (S : TC.Sectors k D) (p : ℝ)

/-- A target matrix entry is the corresponding entry of the restricted correction
at the intended control value and a fixed reference label. -/
theorem continuous_target (π : Bool) : Continuous (wtCorrTarget S π) := by
  refine continuous_matrix fun i j => ?_
  let r : Ref k := (0, 0, 0)
  have h := (continuous_alignCorr S π).matrix_elem ((orderCtrl π, i), r) ((orderCtrl π, j), r)
  change Continuous (fun θ => alignCorrTarget S π θ i j)
  simpa [alignCorr, alignCorrOut, alignAtCtrl, Matrix.kroneckerMap_apply] using h

theorem continuous_corr (π : Bool) : Continuous (corr S π) := by
  refine continuous_matrix fun i j => ?_
  change Continuous fun θ : Theta2 k =>
    ((1 : CMatrix (Fin 2)) i.1.1 j.1.1 * wtCorrTarget S π θ i.1.2 j.1.2) *
      (1 : CMatrix (Ref k)) i.2 j.2
  exact (continuous_const.mul ((continuous_target S π).matrix_elem _ _)).mul continuous_const

theorem continuous_corrected (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (π : Bool) :
    Continuous (corrected S p P π) :=
  (continuous_outRefOp P (continuous_corr S π)).matrix_conjTranspose.matrix_mulVec
    (TC.TCInterfacesAux.continuous_final_of_continuous P (continuous_boxA2 S p 0 0 0)
      (continuous_boxB2 S) (basisInput S π))

private theorem convex_output (π : Bool) (M : Coeff k P → CMatrix (OmegaOut2 P k))
    (hl : ∀ x y : Coeff k P, ∀ a b : ℝ, M (a • x + b • y) = a • M x + b • M y) :
    ConvexOn ℝ Set.univ (fun x => L2 (haar2 k) (fun θ => M x *ᵥ corrected S p P π θ)) := by
  refine convex_rms (E := Coeff k P) (haar2 k) (fun x θ => M x *ᵥ corrected S p P π θ)
    (fun _ => continuous_const.matrix_mulVec
    (continuous_corrected S p P π)) ?_
  intro x y a b θ
  change M (a • x + b • y) *ᵥ corrected S p P π θ =
    a • (M x *ᵥ corrected S p P π θ) + b • (M y *ᵥ corrected S p P π θ)
  rw [hl, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]

theorem mix_aStar : MixLinear (aStar (P := P) S p) :=
  mix_score (E := Coeff k P) (haar2 k) (corrected S p P false) (continuous_corrected S p P false)
    (outRefOp P (Lab2 k) (Lab2 k) (parityZ S)) Coeff.MW (fun _ _ _ _ => rfl)

theorem concave_aStar : ConcaveOn ℝ Set.univ (aStar (P := P) S p) :=
  (mix_aStar S p).concave

theorem convex_normW :
    ConvexOn ℝ Set.univ (normW (P := P) S p) :=
  (convex_output (P := P) S p false Coeff.MW (fun _ _ _ _ => rfl)).add
    (convex_rms (E := Coeff k P) (haar2 k) (Coeff.DW S p) (Coeff.continuous_DW S p) (Coeff.DW_mix S p))

theorem convex_normSecond :
    ConvexOn ℝ Set.univ (normSecond (P := P) S p) :=
  (convex_output (P := P) S p true Coeff.Msecond (fun _ _ _ _ => rfl)).add
    (convex_rms (E := Coeff k P) (haar2 k) (Coeff.DU S p) (Coeff.continuous_DU S p) (Coeff.DU_mix S p))

theorem convex_normFirst :
    ConvexOn ℝ Set.univ (normFirst (P := P) S p) :=
  (convex_output (P := P) S p false Coeff.Mfirst (fun _ _ _ _ => rfl)).add
    (convex_rms (E := Coeff k P) (haar2 k) (Coeff.DVG S p) (Coeff.continuous_DVG S p) (Coeff.DVG_mix S p))

private theorem upper_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (c : ℝ) (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {x | f x ≤ c} ∧ IsClosed {x | f x ≤ c} := by
  refine ⟨?_, isClosed_le (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) continuous_const⟩
  simpa only [Set.mem_univ, true_and] using hf.convex_le c

private theorem lower_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (c : ℝ) (hf : ConcaveOn ℝ Set.univ f) :
    Convex ℝ {x | c ≤ f x} ∧ IsClosed {x | c ≤ f x} := by
  refine ⟨?_, isClosed_le continuous_const (continuousOn_univ.mp (hf.continuousOn isOpen_univ))⟩
  simpa only [Set.mem_univ, true_and] using hf.convex_ge c

/-- All three norms obey the same constraints before any accuracy hypothesis. -/
theorem norm_set (w u : ℝ) :
    Convex ℝ {x : Coeff k P | normW S p x ≤ w ∧ normSecond S p x ≤ u ∧ normFirst S p x ≤ u} ∧
    IsClosed {x : Coeff k P | normW S p x ≤ w ∧ normSecond S p x ≤ u ∧ normFirst S p x ≤ u} := by
  have hw := upper_set (E := Coeff k P) (normW S p) w (convex_normW S p)
  have hu := upper_set (E := Coeff k P) (normSecond S p) u (convex_normSecond S p)
  have hv := upper_set (E := Coeff k P) (normFirst S p) u (convex_normFirst S p)
  exact ⟨hw.1.inter (hu.1.inter hv.1), hw.2.inter (hu.2.inter hv.2)⟩

theorem score_set (c : ℝ) :
    Convex ℝ {x : Coeff k P | c ≤ aStar S p x} ∧ IsClosed {x : Coeff k P | c ≤ aStar S p x} :=
  lower_set (E := Coeff k P) (aStar S p) c (concave_aStar S p)

/-- One common measurement satisfies both the score and the norm conditions. -/
theorem good_set (w u : ℝ) :
    Convex ℝ {x : Coeff k P | Good S p w u x} ∧ IsClosed {x : Coeff k P | Good S p w u x} := by
  have ha := score_set (P := P) S p (p / 2)
  have hn := norm_set (P := P) S p w u
  exact ⟨ha.1.inter hn.1, ha.2.inter hn.2⟩

theorem convex_good (w u : ℝ) : Convex ℝ {x : Coeff k P | Good S p w u x} :=
  (good_set S p w u).1

theorem isClosed_good (w u : ℝ) : IsClosed {x : Coeff k P | Good S p w u x} :=
  (good_set S p w u).2

theorem good_of_mem_closedConvexHull {w u : ℝ} {T : Set (Coeff k P)} {z : Coeff k P}
    (ht : ∀ x ∈ T, Good S p w u x)
    (hz : z ∈ closedConvexHull ℝ T) : Good S p w u z :=
  closedConvexHull_min (fun {x} hx => ht x hx) (convex_good S p w u) (isClosed_good S p w u) hz

end

end Indefinite.LApp.Haar.Full
