import Indefinite.V2HaarClosedCore
import Indefinite.V2HaarClosedAnalysis
import Mathlib.Analysis.Matrix.Normed

/-!
The simultaneous weighted-test bounds form a closed convex set of compressed
observables. Convexity uses the original root mean square norms. Continuity
then follows from finite dimensionality, without interchanging the two
expectations or imposing continuity on a measurement cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Coeff

noncomputable section

open Indefinite.LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  (S : TC.Sectors k D) (p : ℝ)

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

theorem concave_aStar :
    ConcaveOn ℝ Set.univ (aStar (P := P) S p) :=
  (mix_score (E := Coeff k P) (haar2 k) (corrected S p P false) (continuous_corrected S p P false)
    (outRefOp P (Lab2 k) (Lab2 k) (parityZ S)) MW (fun _ _ _ _ => rfl)).concave

theorem convex_normW :
    ConvexOn ℝ Set.univ (normW (P := P) S p) :=
  (convex_output (P := P) S p false MW (fun _ _ _ _ => rfl)).add
    (convex_rms (E := Coeff k P) (haar2 k) (DW S p) (continuous_DW S p) (DW_mix S p))

theorem convex_normSecond :
    ConvexOn ℝ Set.univ (normSecond (P := P) S p) :=
  (convex_output (P := P) S p true Msecond (fun _ _ _ _ => rfl)).add
    (convex_rms (E := Coeff k P) (haar2 k) (DU S p) (continuous_DU S p) (DU_mix S p))

theorem convex_normFirst :
    ConvexOn ℝ Set.univ (normFirst (P := P) S p) :=
  (convex_output (P := P) S p false Mfirst (fun _ _ _ _ => rfl)).add
    (convex_rms (E := Coeff k P) (haar2 k) (DVG S p) (continuous_DVG S p) (DVG_mix S p))

private theorem closed_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a f g h : E → ℝ) (r w u : ℝ) (ha : ConcaveOn ℝ Set.univ a)
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h) :
    IsClosed {x | r ≤ a x ∧ f x ≤ w ∧ g x ≤ u ∧ h x ≤ u} := by
  have hA := continuousOn_univ.mp (ha.continuousOn isOpen_univ)
  have hW := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hU := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have hV := continuousOn_univ.mp (hh.continuousOn isOpen_univ)
  exact (isClosed_le (continuous_const (y := r)) hA).inter
    ((isClosed_le hW (continuous_const (y := w))).inter
      ((isClosed_le hU (continuous_const (y := u))).inter
        (isClosed_le hV (continuous_const (y := u)))))

/-- Arbitrary convex combinations preserve all four inequalities simultaneously. -/
theorem convex_good (w u : ℝ) : Convex ℝ {x : Coeff k P | Good S p w u x} := by
  have hA : Convex ℝ {x : Coeff k P | p / 2 ≤ x.aStar S p} := by
    simpa only [Set.mem_univ, true_and] using
      (concave_aStar (P := P) S p).convex_ge (p / 2)
  have hW : Convex ℝ {x : Coeff k P | x.normW S p ≤ w} := by
    simpa only [Set.mem_univ, true_and] using (convex_normW (P := P) S p).convex_le w
  have hU : Convex ℝ {x : Coeff k P | x.normSecond S p ≤ u} := by
    simpa only [Set.mem_univ, true_and] using (convex_normSecond (P := P) S p).convex_le u
  have hV : Convex ℝ {x : Coeff k P | x.normFirst S p ≤ u} := by
    simpa only [Set.mem_univ, true_and] using (convex_normFirst (P := P) S p).convex_le u
  exact hA.inter (hW.inter (hU.inter hV))

/-- Limits of compressed observables preserve the score and all three norm inequalities. -/
theorem isClosed_good (w u : ℝ) : IsClosed {x : Coeff k P | Good S p w u x} :=
  closed_four (E := Coeff k P) (aStar S p) (normW S p) (normSecond S p) (normFirst S p)
    (p / 2) w u (concave_aStar S p) (convex_normW S p)
    (convex_normSecond S p) (convex_normFirst S p)

/-- It suffices to exhibit the target in the closed convex hull of verified finite tests. -/
theorem good_of_mem_closedConvexHull {w u : ℝ} {T : Set (Coeff k P)} {z : Coeff k P}
    (ht : ∀ x ∈ T, Good S p w u x)
    (hz : z ∈ closedConvexHull ℝ T) : Good S p w u z :=
  closedConvexHull_min (fun {x} hx => ht x hx) (convex_good S p w u) (isClosed_good S p w u) hz

end

end Indefinite.LApp.Haar.Coeff
