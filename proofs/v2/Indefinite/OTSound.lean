import Indefinite.OTSoundOp
import Indefinite.OTFactor
import Indefinite.OTParams

/-!
# Proposition 13 blueprint: soundness of one run

If the averaged channel is `N = (1-p) id + p C` where `C` is unital, trace preserving, has a
swap-invariant cross operator `0 ≤ X_C ≤ 1`, and `N` has a Kraus form, then for every pair
`a ≠ b`
`Tr(D_ab ρ_N) ≤ Tr(X_C²)/d² + (1 - p/(2r))^t`
(`otPiPow_trace_addrState` + `otROp_*` + `otRecursion` with `τ = d^{-r} 1`, `κ = p/r`,
`Tr(X² τ) = d^{-r} d^{r-2} Tr X_C²`).  With `Tr X_C² = d(1 - S(C,C)) ≤ (7/8) d` and the
parameters of `OTParams` this gives `Tr(Z ρ_N) ≤ L (7/(8d) + 1/(64 d)) = 57λ/64`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OrdTest

noncomputable section

/-- One pair: `Tr(D_ab ρ_N) ≤ Tr(X_C²)/d² + (1 - p/(2r))^t`. -/
theorem otSound_pair {d r t : ℕ} (hd : 0 < d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (C : MatrixMap (Fin d) (Fin d)) {κ : Type} [Fintype κ] (K : κ → CMatrix (Fin d))
    (hNK : MatrixMap.ofKraus K = (1 - p) • LinearMap.id + p • C)
    (hC1 : C 1 = 1) (hCtp : MatrixMap.IsTracePreserving C)
    (hXh : (otCross C).IsHermitian) (hXle : (1 - otCross C).PosSemidef)
    (hsw : ∀ z z' : Fin d × Fin d, otCross C z.swap z'.swap = otCross C z z')
    {a b : Fin r} (hab : a ≠ b) :
    (trace (otPiPow t (otQ r a b) *
        otAddrState d r t ((1 - p) • LinearMap.id + p • C))).re ≤
      (trace (otCross C * otCross C)).re / (d : ℝ) ^ 2 + (1 - p / (2 * r)) ^ t := by
  -- `r ≥ 2` because `a ≠ b`
  have hr2 : 2 ≤ r := by
    have ha := a.isLt
    have hb := b.isLt
    have hne : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hrpos : (0 : ℝ) < r := by linarith
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdr0 : (d : ℂ) ^ r ≠ 0 := pow_ne_zero _ hd0
  -- `Tr(D_ab ρ_N) = Tr(R^t τ)` with `R = otROp N a b` and `τ = d^{-r} 1`
  have hQsym : (otQ r a b)ᵀ = otQ r a b := (otQ_props a b).2.2
  rw [otPiPow_trace_addrState _ _ hQsym t]
  change (trace ((otROp ((1 - p) • LinearMap.id + p • C) a b ^ t)
      (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r)))).re ≤ _
  -- the hypotheses of `otRecursion`
  have hcd : ((d : ℂ) ^ r)⁻¹ = (((d : ℝ) ^ r)⁻¹ : ℝ) := by push_cast; rfl
  have hcd0 : (0 : ℂ) ≤ ((d : ℂ) ^ r)⁻¹ := by
    rw [hcd]
    exact Complex.zero_le_real.mpr (by positivity)
  have hτ : (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r)).PosSemidef :=
    Matrix.PosSemidef.one.smul hcd0
  have hXH : (otEmbed2 (otCross C) a b).IsHermitian := by
    show (otEmbed2 (otCross C) a b)ᴴ = otEmbed2 (otCross C) a b
    rw [otEmbed2_conjTranspose, hXh.eq]
  have h1X : (1 - otEmbed2 (otCross C) a b).PosSemidef := by
    have h := otEmbed2_comb (1 : ℝ) (-1) 1 (otCross C) a b
    simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
    rw [otEmbed2_one hab] at h
    rw [← h]
    exact otEmbed2_posSemidef hab hXle
  have hR : ∀ Y : OTListM d r, Y.PosSemidef →
      (otROp ((1 - p) • LinearMap.id + p • C) a b Y).PosSemidef := by
    intro Y hY
    rw [← hNK]
    exact otROp_psd K a b Y hY
  have hRτ : (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r) -
      otROp ((1 - p) • LinearMap.id + p • C) a b
        (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r))).PosSemidef := by
    have hk : (0 : ℂ) ≤ ((p / r : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (div_nonneg hp0.le hrpos.le)
    have heq : ((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r) -
        otROp ((1 - p) • LinearMap.id + p • C) a b (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r)) =
        (((d : ℂ) ^ r)⁻¹ * ((p / r : ℝ) : ℂ)) • (1 - otEmbed2 (otCross C) a b) := by
      rw [map_smul, otROp_one (p := p) C hC1 hsw hab]
      simp only [smul_sub, smul_smul]
      abel
    rw [heq]
    exact h1X.smul (mul_nonneg hcd0 hk)
  have htr : ∀ Y : OTListM d r, trace (otROp ((1 - p) • LinearMap.id + p • C) a b Y) =
      trace Y - ((p / r : ℝ) : ℂ) * trace ((1 - otEmbed2 (otCross C) a b) * Y) :=
    fun Y => otROp_trace (p := p) C hCtp hsw hab Y
  have hκ2 : p / (r : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hrpos]
    linarith
  have key := otRecursion (otROp ((1 - p) • LinearMap.id + p • C) a b)
    (otEmbed2 (otCross C) a b) (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r)) (p / r)
    (div_nonneg hp0.le hrpos.le) hκ2 hXH hτ hR hRτ htr t
  -- evaluate the right-hand side: `Tr τ = 1`, `Tr(X² τ) = Tr(X_C²)/d²`
  have htrτ : (trace (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r))).re = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_one]
    have hcard : ((Fintype.card (Fin r → Fin d) : ℕ) : ℂ) = (d : ℂ) ^ r := by
      simp
    rw [hcard, smul_eq_mul, inv_mul_cancel₀ hdr0, Complex.one_re]
  have hXX : (trace (otEmbed2 (otCross C) a b * otEmbed2 (otCross C) a b *
      (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r)))).re =
      (trace (otCross C * otCross C)).re / (d : ℝ) ^ 2 := by
    have h1 : trace (otEmbed2 (otCross C) a b * otEmbed2 (otCross C) a b *
        (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r))) =
        ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * trace (otCross C * otCross C) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, otEmbed2_mul hab,
        otEmbed2_trace hab, smul_eq_mul, ← mul_assoc, pow_sub₀ _ hd0 hr2,
        inv_mul_cancel_left₀ hdr0]
      push_cast
      ring
    rw [h1, Complex.re_ofReal_mul, div_eq_inv_mul]
  have hκ : (1 : ℝ) - p / r / 2 = 1 - p / (2 * r) := by ring
  rw [htrτ, hXX, hκ, mul_one] at key
  exact key

/-- Soundness of one run with the parameters of `OTParams`: `Tr(Z ρ_N) ≤ 57λ/64` when
`Tr X_C² ≤ (7/8) d`. -/
theorem otSound_total {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (C : MatrixMap (Fin d) (Fin d)) {κ : Type} [Fintype κ] (K : κ → CMatrix (Fin d))
    (hNK : MatrixMap.ofKraus K = (1 - p) • LinearMap.id + p • C)
    (hC1 : C 1 = 1) (hCtp : MatrixMap.IsTracePreserving C)
    (hXh : (otCross C).IsHermitian) (hXle : (1 - otCross C).PosSemidef)
    (hsw : ∀ z z' : Fin d × Fin d, otCross C z.swap z'.swap = otCross C z z')
    (hX2 : (trace (otCross C * otCross C)).re ≤ 7 / 8 * d) :
    (trace (otZ (otR d) (otT d p) *
        otAddrState d (otR d) (otT d p) ((1 - p) • LinearMap.id + p • C))).re ≤
      57 * otLam d / 64 := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hη := otEta_le hd hp0 hp1
  have hX2' : (trace (otCross C * otCross C)).re / (d : ℝ) ^ 2 ≤ 7 / (8 * d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h57 : 7 / (8 * (d : ℝ)) + 1 / (64 * d) = 57 / (64 * d) := by ring
  have hpair : ∀ ab ∈ otPairs (otR d),
      (trace (otPiPow (otT d p) (otQ (otR d) ab.1 ab.2) *
        otAddrState d (otR d) (otT d p) ((1 - p) • LinearMap.id + p • C))).re ≤
        57 / (64 * (d : ℝ)) := by
    intro ab hab
    have hlt : ab.1 < ab.2 := by
      unfold otPairs at hab
      exact (Finset.mem_filter.mp hab).2
    have h := otSound_pair (t := otT d p) hd0 hp0 hp1 C K hNK hC1 hCtp hXh hXle hsw hlt.ne
    linarith
  unfold otZ
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  calc ∑ ab ∈ otPairs (otR d), (trace (otPiPow (otT d p) (otQ (otR d) ab.1 ab.2) *
        otAddrState d (otR d) (otT d p) ((1 - p) • LinearMap.id + p • C))).re
      ≤ ∑ _ab ∈ otPairs (otR d), 57 / (64 * (d : ℝ)) := Finset.sum_le_sum hpair
    _ = 57 * otLam d / 64 := by
      rw [Finset.sum_const, nsmul_eq_mul, otPairs_card]
      unfold otLam
      ring

end

end OrdTest
end Indefinite
