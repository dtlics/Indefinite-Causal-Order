import Indefinite.OTEmbed
import Indefinite.OTPairs

/-!
# Proposition 13 blueprint: the averaged call for one pair (soundness)

For a pair `a ≠ b`, `Tr(D_ab ρ_N) = Tr(R^t(d^{-r} 1))` (`otPiPow_trace_addrState`) with
`R = r⁻¹ Σ_{c,c'} Q_ab(c,c') otListCross N c c'` (`otROp`).  For
`N = (1-p) id + p C` with `C` unital, trace preserving and `X_C` swap invariant:
* `R` is completely positive (Kraus form, `Q_ab = Q_abᵀ Q_ab` real);
* `R(1) = 1 - (p/r)(1 - X)` with `X = otEmbed2 X_C a b`;
* `Tr R(Y) = Tr Y - (p/r) Tr((1 - X) Y)`.
The abstract recursion `otRecursion` then gives
`Tr R^t(τ) ≤ Tr(X² τ) + (1 - p/(2r))^t Tr τ`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OrdTest

noncomputable section

variable {d r : ℕ}

/-- `R = r⁻¹ Σ_{c,c'} Q_ab(c,c') otListCross N c c'`. -/
def otROp (N : MatrixMap (Fin d) (Fin d)) (a b : Fin r) : Module.End ℂ (OTListM d r) :=
  (r : ℂ)⁻¹ • ∑ c, ∑ c', otQ r a b c c' • otListCross N c c'

/-! ### Private helpers -/

/-- Applying `otROp` to a list operator. -/
private theorem otROp_apply (N : MatrixMap (Fin d) (Fin d)) (a b : Fin r) (Y : OTListM d r) :
    otROp N a b Y = (r : ℂ)⁻¹ • ∑ c, ∑ c', otQ r a b c c' • otListCross N c c' Y := by
  simp only [otROp, LinearMap.smul_apply, LinearMap.sum_apply]

/-- A `Q_ab`-weighted double sum: `Q_ab = 1 - ½ v vᵀ` with `v = e_a - e_b`. -/
private theorem otQ_sum_smul {M : Type*} [AddCommGroup M] [Module ℂ M] {a b : Fin r}
    (F : Fin r → Fin r → M) :
    ∑ c, ∑ c', otQ r a b c c' • F c c' =
      ∑ c, F c c - (1 / 2 : ℂ) • (F a a + F b b - F a b - F b a) := by
  obtain ⟨v, hv_def⟩ : ∃ v : Fin r → ℂ,
      v = fun c => (if c = a then 1 else 0) - (if c = b then 1 else 0) := ⟨_, rfl⟩
  have hQ : ∀ c c', otQ r a b c c' = (if c = c' then 1 else 0) - (1 / 2 : ℂ) * v c * v c' := by
    intro c c'
    rw [hv_def]
    rfl
  have hv : ∀ G : Fin r → M, ∑ c, v c • G c = G a - G b := by
    intro G
    rw [hv_def]
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc ∑ c, ∑ c', otQ r a b c c' • F c c'
      = ∑ c, ∑ c', ((if c = c' then (1 : ℂ) else 0) • F c c' -
          (1 / 2 : ℂ) • (v c • (v c' • F c c'))) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        rw [hQ, sub_smul, mul_smul, mul_smul]
    _ = ∑ c, F c c - (1 / 2 : ℂ) • ∑ c, v c • ∑ c', v c' • F c c' := by
        simp only [Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, Finset.smul_sum]
    _ = ∑ c, F c c - (1 / 2 : ℂ) • ((F a a - F a b) - (F b a - F b b)) := by
        simp only [hv]
    _ = ∑ c, F c c - (1 / 2 : ℂ) • (F a a + F b b - F a b - F b a) := by
        rw [show (F a a - F a b) - (F b a - F b b) = F a a + F b b - F a b - F b a by abel]

/-- `R(Y)` through the diagonal and the two off-diagonal calls. -/
private theorem otROp_apply_eq (N : MatrixMap (Fin d) (Fin d)) {a b : Fin r}
    (Y : OTListM d r) :
    otROp N a b Y = (r : ℂ)⁻¹ • (∑ c, otListCross N c c Y - (1 / 2 : ℂ) •
      (otListCross N a a Y + otListCross N b b Y - otListCross N a b Y -
        otListCross N b a Y)) := by
  rw [otROp_apply, otQ_sum_smul]

/-- `(Σ_c s_c A_c) Y (Σ_c s_c A_c)† = Σ_{c,c'} s_c s̄_{c'} A_c Y A_{c'}†`. -/
private theorem otSandwich_sum {ι n : Type*} [Fintype ι] [Fintype n] (s : ι → ℂ)
    (A : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    (∑ c, s c • A c) * Y * (∑ c, s c • A c)ᴴ =
      ∑ c, ∑ c', (s c * star (s c')) • (A c * Y * (A c')ᴴ) := by
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- With coefficients `Q(c,c') = Σ_e S̄(e,c) S(e,c')` the double sum is a sum of sandwiches. -/
private theorem otSum_coeff_sandwich {ι η n : Type*} [Fintype ι] [Fintype η] [Fintype n]
    (S : η → ι → ℂ) (A : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    ∑ c, ∑ c', (∑ e, star (S e c) * S e c') • (A c * Y * (A c')ᴴ) =
      ∑ e, (∑ c, star (S e c) • A c) * Y * (∑ c, star (S e c) • A c)ᴴ := by
  have h1 : ∀ e, (∑ c, star (S e c) • A c) * Y * (∑ c, star (S e c) • A c)ᴴ =
      ∑ c, ∑ c', (star (S e c) * S e c') • (A c * Y * (A c')ᴴ) := by
    intro e
    rw [otSandwich_sum]
    simp only [star_star]
  simp only [h1, Finset.sum_smul]
  calc _ = ∑ c, ∑ e, ∑ c', (star (S e c) * S e c') • (A c * Y * (A c')ᴴ) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Exchanging the two entries does not change `otEmbed2 X_C` for a swap-invariant `X_C`. -/
private theorem otEmbed2_cross_swap (C : MatrixMap (Fin d) (Fin d))
    (hsw : ∀ z z' : Fin d × Fin d, otCross C z.swap z'.swap = otCross C z z') (a b : Fin r) :
    otEmbed2 (otCross C) b a = otEmbed2 (otCross C) a b := by
  rw [otEmbed2_swap (otCross C) a b]
  congr 1
  ext z z'
  exact hsw z z'

/-- `Σ_c 1 = r • 1` on the list register. -/
private theorem otSum_one :
    ∑ _c : Fin r, (1 : OTListM d r) = (r : ℂ) • (1 : OTListM d r) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℂ]

/-! ### The operator `R` -/

/-- `R` preserves positivity when `N` has a Kraus form: with `L_{k,c} = otKrausLift K k c`,
`R(Y) = r⁻¹ Σ_k Σ_e (Σ_c Q(e,c) L_{k,c}) Y (Σ_c Q(e,c) L_{k,c})†`. -/
theorem otROp_psd {κ : Type} [Fintype κ] (K : κ → CMatrix (Fin d)) (a b : Fin r)
    (Y : OTListM d r) (hY : Y.PosSemidef) : (otROp (MatrixMap.ofKraus K) a b Y).PosSemidef := by
  obtain ⟨hQh, hQQ, -⟩ := otQ_props a b
  have hQ : ∀ c c', otQ r a b c c' = ∑ e, star (otQ r a b e c) * otQ r a b e c' := by
    intro c c'
    have h1 : (otQ r a b)ᴴ * otQ r a b = otQ r a b := by rw [hQh, hQQ]
    calc otQ r a b c c' = ((otQ r a b)ᴴ * otQ r a b) c c' := by rw [h1]
      _ = ∑ e, star (otQ r a b e c) * otQ r a b e c' := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hr0 : (0 : ℂ) ≤ (r : ℂ)⁻¹ := by
    have h : (r : ℂ)⁻¹ = (((r : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [h]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg r))
  have key : otROp (MatrixMap.ofKraus K) a b Y = (r : ℂ)⁻¹ • ∑ k, ∑ e,
      (∑ c, star (otQ r a b e c) • otKrausLift K k c) * Y *
        (∑ c, star (otQ r a b e c) • otKrausLift K k c)ᴴ := by
    rw [otROp_apply]
    congr 1
    calc ∑ c, ∑ c', otQ r a b c c' • otListCross (MatrixMap.ofKraus K) c c' Y
        = ∑ c, ∑ c', ∑ k, otQ r a b c c' •
            (otKrausLift K k c * Y * (otKrausLift K k c')ᴴ) := by
          simp only [otListCross_ofKraus, Finset.smul_sum]
      _ = ∑ c, ∑ k, ∑ c', otQ r a b c c' •
            (otKrausLift K k c * Y * (otKrausLift K k c')ᴴ) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ k, ∑ c, ∑ c', otQ r a b c c' •
            (otKrausLift K k c * Y * (otKrausLift K k c')ᴴ) :=
          Finset.sum_comm
      _ = ∑ k, ∑ e, (∑ c, star (otQ r a b e c) • otKrausLift K k c) * Y *
            (∑ c, star (otQ r a b e c) • otKrausLift K k c)ᴴ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← otSum_coeff_sandwich (otQ r a b) (otKrausLift K k) Y]
          simp only [← hQ]
  rw [key]
  exact Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ fun k _ =>
    Matrix.posSemidef_sum _ fun e _ => hY.mul_mul_conjTranspose_same _) hr0

/-- `R(1) = 1 - (p/r)(1 - X)` with `X = otEmbed2 X_C a b`. -/
theorem otROp_one {p : ℝ} (C : MatrixMap (Fin d) (Fin d)) (hC1 : C 1 = 1)
    (hsw : ∀ z z' : Fin d × Fin d, otCross C z.swap z'.swap = otCross C z z')
    {a b : Fin r} (hab : a ≠ b) :
    otROp ((1 - p) • LinearMap.id + p • C) a b 1 =
      1 - ((p / r : ℝ) : ℂ) • (1 - otEmbed2 (otCross C) a b) := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  have hE := otEmbed2_cross_swap C hsw a b
  have hdiag : ∀ c, otListCross ((1 - p) • LinearMap.id + p • C) c c (1 : OTListM d r) = 1 := by
    intro c
    rw [otListCross_comb, otListCross_diag_one C hC1, ← add_smul, sub_add_cancel, one_smul]
  rw [otROp_apply_eq]
  simp only [hdiag]
  simp only [otSum_one]
  simp only [otListCross_comb, otListCross_offdiag_one C hab, otListCross_offdiag_one C hab.symm,
    hE]
  ext j j'
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
    Complex.real_smul]
  generalize (1 : OTListM d r) j j' = u
  generalize otEmbed2 (otCross C) a b j j' = e
  push_cast
  have hinv : (r : ℂ)⁻¹ * r = 1 := inv_mul_cancel₀ hr
  linear_combination u * hinv

/-- `Tr R(Y) = Tr Y - (p/r) Tr((1 - X) Y)` with `X = otEmbed2 X_C a b`. -/
theorem otROp_trace {p : ℝ} (C : MatrixMap (Fin d) (Fin d))
    (hCtp : MatrixMap.IsTracePreserving C)
    (hsw : ∀ z z' : Fin d × Fin d, otCross C z.swap z'.swap = otCross C z z')
    {a b : Fin r} (hab : a ≠ b) (Y : OTListM d r) :
    trace (otROp ((1 - p) • LinearMap.id + p • C) a b Y) =
      trace Y - ((p / r : ℝ) : ℂ) * trace ((1 - otEmbed2 (otCross C) a b) * Y) := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  have hE := otEmbed2_cross_swap C hsw a b
  have hdiag : ∀ c, trace (otListCross ((1 - p) • LinearMap.id + p • C) c c Y) = trace Y := by
    intro c
    rw [otListCross_comb, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      otListCross_diag_trace C hCtp, ← add_smul, sub_add_cancel, one_smul]
  rw [otROp_apply_eq]
  simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sum]
  simp only [hdiag]
  simp only [otListCross_comb, Matrix.trace_add, Matrix.trace_smul,
    otListCross_offdiag_trace C hab, otListCross_offdiag_trace C hab.symm, hE]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    Complex.real_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  generalize trace Y = u
  generalize trace (otEmbed2 (otCross C) a b * Y) = e
  push_cast
  have hinv : (r : ℂ)⁻¹ * r = 1 := inv_mul_cancel₀ hr
  linear_combination u * hinv

/-- The abstract recursion.  With `τ_j = R^j τ`: `0 ≤ τ_j ≤ τ` (positivity of `R` and
`R τ ≤ τ`), and `1 - X ≥ (1 - X²)/2` gives
`Tr τ_{j+1} ≤ (1 - κ/2) Tr τ_j + (κ/2) Tr(X² τ)`. -/
theorem otRecursion {m : Type} [Fintype m] [DecidableEq m] (R : Module.End ℂ (Matrix m m ℂ))
    (X τ : Matrix m m ℂ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hX : X.IsHermitian)
    (hτ : τ.PosSemidef) (hR : ∀ Y, Y.PosSemidef → (R Y).PosSemidef) (hRτ : (τ - R τ).PosSemidef)
    (htr : ∀ Y, trace (R Y) = trace Y - (κ : ℂ) * trace ((1 - X) * Y)) (t : ℕ) :
    (trace ((R ^ t) τ)).re ≤ (trace (X * X * τ)).re + (1 - κ / 2) ^ t * (trace τ).re := by
  -- `Tr(B† B Y) ≥ 0` for `Y ≥ 0`.
  have hconj : ∀ B Y : Matrix m m ℂ, Y.PosSemidef → 0 ≤ (trace (Bᴴ * B * Y)).re := by
    intro B Y hY
    have h := (Complex.nonneg_iff.mp (hY.mul_mul_conjTranspose_same B).trace_nonneg).1
    rwa [Matrix.trace_mul_cycle] at h
  -- `0 ≤ R^j τ ≤ τ`.
  have hstep : ∀ j : ℕ, ((R ^ j) τ).PosSemidef ∧ (τ - (R ^ j) τ).PosSemidef := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, Module.End.one_apply, sub_self]
      exact ⟨hτ, Matrix.PosSemidef.zero⟩
    | succ j ih =>
      rw [pow_succ' R j, Module.End.mul_apply]
      refine ⟨hR _ ih.1, ?_⟩
      have h : τ - R ((R ^ j) τ) = (τ - R τ) + R (τ - (R ^ j) τ) := by
        rw [map_sub]
        abel
      rw [h]
      exact hRτ.add (hR _ ih.2)
  -- One step of the recursion.
  have hone : ∀ Y : Matrix m m ℂ, Y.PosSemidef → (τ - Y).PosSemidef →
      (trace (R Y)).re ≤ (1 - κ / 2) * (trace Y).re + κ / 2 * (trace (X * X * τ)).re := by
    intro Y hY hτY
    have h1 := hconj (1 - X) Y hY
    have h2 := hconj X (τ - Y) hτY
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hX.eq] at h1
    rw [hX.eq] at h2
    have e1 : trace ((1 - X) * (1 - X) * Y) =
        trace Y - trace (X * Y) - (trace (X * Y) - trace (X * X * Y)) := by
      rw [show (1 - X) * (1 - X) * Y = Y - X * Y - (X * Y - X * X * Y) by noncomm_ring]
      simp only [Matrix.trace_sub]
    have e2 : trace (X * X * (τ - Y)) = trace (X * X * τ) - trace (X * X * Y) := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    have e3 : trace ((1 - X) * Y) = trace Y - trace (X * Y) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
    rw [e1] at h1
    rw [e2] at h2
    rw [htr Y, e3]
    simp only [Complex.sub_re, Complex.re_ofReal_mul] at h1 h2 ⊢
    nlinarith [mul_nonneg hκ0 h1, mul_nonneg hκ0 h2]
  have hT : 0 ≤ (trace (X * X * τ)).re := by
    have h := hconj X τ hτ
    rwa [hX.eq] at h
  have hq : 0 ≤ 1 - κ / 2 := by linarith
  induction t with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, one_mul]
    linarith
  | succ j ih =>
    rw [pow_succ' R j, Module.End.mul_apply]
    have h := hone _ (hstep j).1 (hstep j).2
    have h' := mul_le_mul_of_nonneg_left ih hq
    calc (trace (R ((R ^ j) τ))).re
        ≤ (1 - κ / 2) * (trace ((R ^ j) τ)).re + κ / 2 * (trace (X * X * τ)).re := h
      _ ≤ (1 - κ / 2) * ((trace (X * X * τ)).re + (1 - κ / 2) ^ j * (trace τ).re) +
          κ / 2 * (trace (X * X * τ)).re := by linarith
      _ = (trace (X * X * τ)).re + (1 - κ / 2) ^ (j + 1) * (trace τ).re := by ring

end

end OrdTest
end Indefinite
