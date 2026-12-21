import Indefinite.V2HaarClosedBounds

/-!
# Closed convexity for the three norm bounds

The score estimate has a separate accuracy hypothesis. Isolating the three
norm estimates lets us state them for all protocols within the budgets.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 600000

open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Coeff
noncomputable section

private theorem three_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f g h : E → ℝ) (w u : ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h) :
    Convex ℝ {x | f x ≤ w ∧ g x ≤ u ∧ h x ≤ u} ∧
    IsClosed {x | f x ≤ w ∧ g x ≤ u ∧ h x ≤ u} := by
  have hwc : Convex ℝ {x | f x ≤ w} := by
    simpa only [Set.mem_univ, true_and] using hf.convex_le w
  have huc : Convex ℝ {x | g x ≤ u} := by
    simpa only [Set.mem_univ, true_and] using hg.convex_le u
  have hvc : Convex ℝ {x | h x ≤ u} := by
    simpa only [Set.mem_univ, true_and] using hh.convex_le u
  have cw := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have cu := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  have cv := continuousOn_univ.mp (hh.continuousOn isOpen_univ)
  exact ⟨hwc.inter (huc.inter hvc), (isClosed_le cw (continuous_const (y := w))).inter
    ((isClosed_le cu (continuous_const (y := u))).inter (isClosed_le cv (continuous_const (y := u))))⟩

theorem norm_set {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (S : TC.Sectors k D) (p w u : ℝ) :
    Convex ℝ {x : Coeff k P | x.normW S p ≤ w ∧ x.normSecond S p ≤ u ∧ x.normFirst S p ≤ u} ∧
    IsClosed {x : Coeff k P | x.normW S p ≤ w ∧ x.normSecond S p ≤ u ∧ x.normFirst S p ≤ u} :=
  three_bounds (E := Coeff k P) (normW S p) (normSecond S p) (normFirst S p) w u
    (convex_normW S p) (convex_normSecond S p) (convex_normFirst S p)

end
end Indefinite.LApp.Haar.Coeff
