import Indefinite.V2HaarCompressBase

/-!
# Pointwise properties of the Haar record

These identities hold before integration. They use a single mask and a single
array of measurement outcomes for both maps, including the conjugated entries
of the pooled output list. Values attached to a tails position are irrelevant.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder Matrix
open Matrix QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L : ℕ} (pat : Fin L → Bool) (a : ℝ) (b : Fin L → Bool) (x : Draws k L)

/-- Each input estimate contributes exactly to the list of its own box. -/
theorem contribution_u (i j : Fin L) :
    contribution pat b x (uList (pat i)) j =
      if b j = true ∧ pat j = pat i then shadow (x (j, false)) else 0 := by
  cases hi : pat i <;> cases hj : pat j <;> cases hb : b j <;>
    simp [contribution, uList, hj, hb]

/-- Every heads position contributes to the pooled list. Exactly the B
positions conjugate their output direction. -/
theorem contribution_v (j : Fin L) :
    contribution pat b x .v j =
      if b j then shadow (if pat j then star (x (j, true)) else x (j, true)) else 0 := by
  cases hj : pat j <;> simp [contribution, hj]

/-- On unit directions the trace is precisely the number of recorded
estimates in the corresponding list, including for the conjugated outputs. -/
theorem trace_partialSum (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (ℓ : SampleList) (t : ℕ) :
    (partialSum pat b x ℓ t).trace =
      ((Finset.univ.filter fun j : Fin L =>
        (j : ℕ) < t ∧ inList pat ℓ j = true ∧ b j = true).card : ℂ) := by
  rw [partialSum, Matrix.trace_sum]
  have htr : ∀ j : Fin L, (contribution pat b x ℓ j).trace =
      if inList pat ℓ j = true ∧ b j = true then 1 else 0 := by
    intro j
    have hs : star (star (x (j, true))) ⬝ᵥ star (x (j, true)) = 1 := by
      rw [star_star, dotProduct_comm]
      exact hx _
    cases ℓ <;> cases hp : pat j <;> cases hb : b j <;>
      simp [contribution, inList, hp, hb, trace_shadow (hx (j, false)),
        trace_shadow (hx (j, true)), trace_shadow hs]
  simp_rw [htr]
  rw [Finset.sum_boole, Finset.filter_filter]

/-- Only the recorded outcomes strictly preceding the slot enter its inverse. -/
theorem filterInv_past (ℓ : SampleList) (t : ℕ) {b' : Fin L → Bool} {x' : Draws k L}
    (hb : ∀ j : Fin L, (j : ℕ) < t → b j = b' j)
    (hx : ∀ j : Fin L, (j : ℕ) < t → b j = true → ∀ d, x (j, d) = x' (j, d)) :
    filterInv pat a b x ℓ t = filterInv pat a b' x' ℓ t := by
  have hs : partialSum pat b x ℓ t = partialSum pat b' x' ℓ t := by
    unfold partialSum
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjt := (Finset.mem_filter.mp hj).2
    unfold contribution
    rw [← hb j hjt]
    by_cases h : b j = true
    · cases ℓ <;> simp only [h, ↓reduceIte, hx j hjt h]
    · rw [if_neg h, if_neg h]
  rw [filterInv, filterInv, hs]

/-- At a slot, the input inverse, its scalar and the normalized output
inverse are fixed before the current coin is tossed. -/
theorem weights_past (i : Fin L) {b' : Fin L → Bool} {x' : Draws k L}
    (hb : ∀ j : Fin L, j < i → b j = b' j)
    (hx : ∀ j : Fin L, j < i → b j = true → ∀ d, x (j, d) = x' (j, d)) :
    uFilt pat a b x i = uFilt pat a b' x' i ∧
    normU pat a b x i = normU pat a b' x' i ∧
    rFilt pat a b x i = rFilt pat a b' x' i := by
  have hu := filterInv_past pat a b x (uList (pat i)) i hb hx
  have hv := filterInv_past pat a b x .v i hb hx
  exact ⟨hu, congrArg calibScalar hu, congrArg normWeight hv⟩

/-- The threshold is inclusive. The accepted matrix has a genuine two-sided inverse. -/
theorem filterInv_accepted (ℓ : SampleList) (t : ℕ)
    (h : (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • partialSum pat b x ℓ t) :
    let M := 1 + (a : ℂ) • partialSum pat b x ℓ t
    filterInv pat a b x ℓ t = M⁻¹ ∧
    M * filterInv pat a b x ℓ t = 1 ∧ filterInv pat a b x ℓ t * M = 1 := by
  let M := 1 + (a : ℂ) • partialSum pat b x ℓ t
  have hp : M.PosDef := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (by simpa [M] using h)
  have hd := (Matrix.isUnit_iff_isUnit_det (A := M)).1 hp.isUnit
  rw [filterInv, if_pos h]
  exact ⟨rfl, Matrix.mul_nonsing_inv M hd, Matrix.nonsing_inv_mul M hd⟩

theorem filterInv_reset (ℓ : SampleList) (t : ℕ)
    (h : ¬ (2⁻¹ : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 1 + (a : ℂ) • partialSum pat b x ℓ t) :
    filterInv pat a b x ℓ t = 1 := by
  rw [filterInv, if_neg h]

theorem filterInv_posDef (ℓ : SampleList) (t : ℕ) :
    (filterInv pat a b x ℓ t).PosDef := by
  unfold filterInv
  split_ifs with h
  · exact (posDef_of_scalar_le (by norm_num : (0 : ℝ) < 2⁻¹) (by simpa using h)).inv
  · exact Matrix.PosDef.one

theorem uFilt_posDef (i : Fin L) : (uFilt pat a b x i).PosDef :=
  filterInv_posDef pat a b x (uList (pat i)) i

theorem normU_pos (i : Fin L) (hk : 1 ≤ k) : 0 < normU pat a b x i :=
  calibScalar_pos hk (uFilt_posDef pat a b x i)

theorem rFilt_posDef (i : Fin L) : (rFilt pat a b x i).PosDef :=
  normWeight_posDef (filterInv_posDef pat a b x .v i)

/-- The real scalar stored for the input filter equals the complex trace
formula of the manuscript, for either choice of box. -/
theorem normU_trace_formula (i : Fin L) :
    let C := uFilt pat a b x i
    (normU pat a b x i : ℂ) =
      (1 - (4 ^ k : ℂ)⁻¹) / (avg C ^ 2 - avg (C ^ 2) / (4 ^ k : ℂ)) := by
  dsimp only [normU, calibScalar]
  rw [Complex.ofReal_div, ofReal_calibDenom (uFilt_posDef pat a b x i).isHermitian]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_ofNat]

/-- The output filter uses the full complex normalized trace of the pooled inverse. -/
theorem rFilt_trace_formula (i : Fin L) :
    let C := filterInv pat a b x .v i
    rFilt pat a b x i = (avg C)⁻¹ • C := by
  dsimp only [rFilt, normWeight]
  rw [ofReal_re_avg (filterInv_posDef pat a b x .v i).isHermitian]

theorem avg_rFilt (i : Fin L) : avg (rFilt pat a b x i) = 1 :=
  avg_normWeight (filterInv_posDef pat a b x .v i)

/-- Both Pauli calibration identities for the same continuous record. The
input average omits the identity Pauli and the output average includes it. -/
theorem record_calibration (i : Fin L) :
    let C := uFilt pat a b x i
    let c : ℂ := normU pat a b x i
    let R := rFilt pat a b x i
    (4 ^ k : ℂ)⁻¹ * ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        avg ((c • (C * (LC.pauli H)ᵀ * C)) * (LC.pauli H)ᵀ) =
      1 - (4 ^ k : ℂ)⁻¹ ∧
    (4 ^ k : ℂ)⁻¹ * ∑ M : LC.PIdx k, avg (R * LC.pauli M * R * LC.pauli M) = 1 :=
  ⟨calibU_calib (uFilt_posDef pat a b x i), calibD_calib (filterInv_posDef pat a b x .v i)⟩

end

end Indefinite.LApp.Haar
