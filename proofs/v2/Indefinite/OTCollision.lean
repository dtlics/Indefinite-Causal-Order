import Indefinite.OTPairs

/-!
# Proposition 13 blueprint: one list in the complete case

When the averaged channel is `N = (1-p) id + p Δ_W`, the address state is an average over lists
`j` of product states `σ_j = ρ_j^{⊗t}` with `ρ_j(c,c') = (1 - p + p [j_c = j_{c'}]) / r`
(`otAddrState_dephasing`).  For one list `j` with `K = otColl j` collisions:
* a colliding pair `a < b` (`j_a = j_b`) has `D_ab σ_j = σ_j`;
* a non-colliding pair has `Tr(D_ab σ_j) = (1 - p/r)^t`;
* hence `Tr((Z - K)² σ_j) ≤ L² (1 - p/r)^t` (`L = C(r,2)`), using `(Σ_{i∈s} P_i)² ≤ |s| Σ P_i`
  for projections;
* and, `f` being `1`-Lipschitz, `Tr(f(Z) σ_j) ≥ min(K,1) - L (1 - p/(2r))^t`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OrdTest

noncomputable section

/-- `ρ_j(c,c') = (1 - p + p [j_c = j_{c'}]) / r`: the one-call address state for the list `j`. -/
def otRhoJ (r : ℕ) (p : ℝ) {d : ℕ} (j : Fin r → Fin d) : Matrix (Fin r) (Fin r) ℂ :=
  fun c c' => ((((1 - p) + p * (if j c = j c' then 1 else 0) : ℝ)) : ℂ) / (r : ℂ)

variable {d r : ℕ}

/-! ### Helpers -/

/-- The diagonal entries of `ρ_j` are `1/r`. -/
private lemma otRhoJ_diag (p : ℝ) (j : Fin r → Fin d) (c : Fin r) :
    otRhoJ r p j c c = 1 / (r : ℂ) := by
  simp only [otRhoJ, if_true, mul_one, sub_add_cancel, Complex.ofReal_one]

/-- `Tr ρ_j = 1` (for every `p`). -/
private lemma otRhoJ_trace (hr : 0 < r) (p : ℝ) (j : Fin r → Fin d) :
    trace (otRhoJ r p j) = 1 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [Matrix.trace, Matrix.diag_apply, otRhoJ_diag, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hrC

/-- The entries of `Q_ab M`: `(Q_ab M)(c,e) = M(c,e) - ½ (δ_ca - δ_cb) (M(a,e) - M(b,e))`. -/
private lemma otQ_mul_apply (a b : Fin r) (M : Matrix (Fin r) (Fin r) ℂ) (c e : Fin r) :
    (otQ r a b * M) c e = M c e - (1 / 2 : ℂ) * ((if c = a then 1 else 0) -
      (if c = b then 1 else 0)) * (M a e - M b e) := by
  have h1 : ∀ x : Fin r, otQ r a b c x * M x e =
      (if c = x then M x e else 0) - (1 / 2 : ℂ) * ((if c = a then 1 else 0) -
        (if c = b then 1 else 0)) *
          ((if x = a then M x e else 0) - (if x = b then M x e else 0)) := by
    intro x
    simp only [otQ]
    split_ifs <;> ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]

/-- `0 ≤ 1/2` in `ℂ`. -/
private lemma otHalf_nonneg : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
  have h : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have e : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rwa [e] at h

/-- `Re Tr(A B) ≥ 0` for positive semidefinite `A` and `B`. -/
private lemma otTrace_mul_re_nonneg {m : Type} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (trace (A * B)).re := by
  exact QIT.cMatrix_trace_mul_posSemidef_re_nonneg hA hB

/-! ### The statements -/

/-- `ρ_j` is a state: `ρ_j = ((1-p) J + p Π_j)/r` with `J` the all-ones matrix and
`Π_j(c,c') = [j_c = j_{c'}]`, both positive. -/
theorem otRhoJ_props (hr : 0 < r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin r → Fin d) :
    (otRhoJ r p j).PosSemidef ∧ trace (otRhoJ r p j) = 1 := by
  refine ⟨?_, otRhoJ_trace hr p j⟩
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hJ : ((1 : Matrix Unit Unit ℂ).submatrix (fun _ : Fin r => ())
      (fun _ : Fin r => ())).PosSemidef :=
    Matrix.PosSemidef.submatrix Matrix.PosSemidef.one _
  have hP : ((1 : Matrix (Fin d) (Fin d) ℂ).submatrix j j).PosSemidef :=
    Matrix.PosSemidef.submatrix Matrix.PosSemidef.one _
  have h1 : (0 : ℂ) ≤ (((1 - p) / r : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (div_nonneg (by linarith) hrR.le)
  have h2 : (0 : ℂ) ≤ ((p / r : ℝ) : ℂ) := Complex.zero_le_real.mpr (div_nonneg hp0 hrR.le)
  have heq : otRhoJ r p j =
      (((1 - p) / r : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ).submatrix (fun _ : Fin r => ())
        (fun _ : Fin r => ()) + ((p / r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ).submatrix j j := by
    ext c c'
    simp only [otRhoJ, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.one_apply, smul_eq_mul, if_true]
    by_cases h : j c = j c'
    · simp only [h, if_true]
      push_cast
      ring
    · simp only [h, if_false]
      push_cast
      ring
  rw [heq]
  exact (hJ.smul h1).add (hP.smul h2)

/-- For a colliding pair the rows `a` and `b` of `ρ_j` agree, so `Q_ab ρ_j = ρ_j`. -/
theorem otQ_mul_rhoJ (p : ℝ) (j : Fin r → Fin d) {a b : Fin r} (hj : j a = j b) :
    otQ r a b * otRhoJ r p j = otRhoJ r p j := by
  ext c e
  rw [otQ_mul_apply]
  have h : otRhoJ r p j a e = otRhoJ r p j b e := by simp only [otRhoJ, hj]
  rw [h, sub_self, mul_zero, sub_zero]

/-- For a non-colliding pair, `Tr(Q_ab ρ_j) = 1 - ½(ρ_aa - ρ_ab - ρ_ba + ρ_bb) = 1 - p/r`. -/
theorem otQ_rhoJ_trace (p : ℝ) (j : Fin r → Fin d) {a b : Fin r} (hab : a ≠ b)
    (hj : j a ≠ j b) : trace (otQ r a b * otRhoJ r p j) = 1 - (p : ℂ) / (r : ℂ) := by
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have htr := otRhoJ_trace hr p j
  have hsplit : ∀ c : Fin r, (otQ r a b * otRhoJ r p j) c c = otRhoJ r p j c c -
      (1 / 2 : ℂ) * ((if c = a then otRhoJ r p j a c - otRhoJ r p j b c else 0) -
        (if c = b then otRhoJ r p j a c - otRhoJ r p j b c else 0)) := by
    intro c
    rw [otQ_mul_apply]
    split_ifs <;> ring
  have hsum : trace (otQ r a b * otRhoJ r p j) = trace (otRhoJ r p j) -
      (1 / 2 : ℂ) * ((otRhoJ r p j a a - otRhoJ r p j b a) -
        (otRhoJ r p j a b - otRhoJ r p j b b)) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
  have hab' : otRhoJ r p j a b = (1 - (p : ℂ)) / (r : ℂ) := by
    simp only [otRhoJ, if_neg hj, mul_zero, add_zero, Complex.ofReal_sub, Complex.ofReal_one]
  have hba : otRhoJ r p j b a = (1 - (p : ℂ)) / (r : ℂ) := by
    simp only [otRhoJ, if_neg (Ne.symm hj), mul_zero, add_zero, Complex.ofReal_sub,
      Complex.ofReal_one]
  rw [hsum, htr, otRhoJ_diag, otRhoJ_diag, hab', hba]
  ring

/-- `|s| Σ_{i∈s} P_i - (Σ_{i∈s} P_i)² = Σ_{i<k} (P_i - P_k)² ≥ 0` for orthogonal projections. -/
theorem otProj_sum_sq {ι m : Type} [Fintype m] [DecidableEq m] (s : Finset ι)
    (P : ι → Matrix m m ℂ) (hP : ∀ i ∈ s, (P i)ᴴ = P i ∧ P i * P i = P i) :
    ((s.card : ℂ) • ∑ i ∈ s, P i - (∑ i ∈ s, P i) * (∑ i ∈ s, P i)).PosSemidef := by
  have hterm : ∀ i ∈ s, ∀ k ∈ s,
      (P i - P k)ᴴ * (P i - P k) = P i + P k - P i * P k - P k * P i := by
    intro i hi k hk
    rw [Matrix.conjTranspose_sub, (hP i hi).1, (hP k hk).1, sub_mul, mul_sub, mul_sub,
      (hP i hi).2, (hP k hk).2]
    abel
  have hA : ∑ i ∈ s, ∑ _k ∈ s, P i = (s.card : ℂ) • ∑ i ∈ s, P i := by
    simp only [Finset.sum_const]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ]
  have hB : ∑ _i ∈ s, ∑ k ∈ s, P k = (s.card : ℂ) • ∑ i ∈ s, P i := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hC : ∑ i ∈ s, ∑ k ∈ s, P i * P k = (∑ i ∈ s, P i) * (∑ i ∈ s, P i) := by
    rw [Finset.sum_mul_sum]
  have hD : ∑ i ∈ s, ∑ k ∈ s, P k * P i = (∑ i ∈ s, P i) * (∑ i ∈ s, P i) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have hsum : ∑ i ∈ s, ∑ k ∈ s, (P i - P k)ᴴ * (P i - P k) =
      (2 : ℂ) • ((s.card : ℂ) • ∑ i ∈ s, P i - (∑ i ∈ s, P i) * (∑ i ∈ s, P i)) := by
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun k hk => hterm i hi k hk))]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hA, hB, hC, hD, smul_sub, two_smul, two_smul]
    abel
  have hpsd : (∑ i ∈ s, ∑ k ∈ s, (P i - P k)ᴴ * (P i - P k)).PosSemidef :=
    Matrix.posSemidef_sum s (fun i _ => Matrix.posSemidef_sum s
      (fun k _ => Matrix.posSemidef_conjTranspose_mul_self (P i - P k)))
  have heq : (s.card : ℂ) • ∑ i ∈ s, P i - (∑ i ∈ s, P i) * (∑ i ∈ s, P i) =
      (1 / 2 : ℂ) • ∑ i ∈ s, ∑ k ∈ s, (P i - P k)ᴴ * (P i - P k) := by
    rw [hsum, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  rw [heq]
  exact hpsd.smul otHalf_nonneg

/-- `Tr((Z - K)² σ_j) ≤ L² (1 - p/r)^t` for `K = otColl j`: with `Z'` the sum over the
non-colliding pairs, `(Z - K) σ_j = Z' σ_j`, so `Tr((Z-K)² σ_j) = Tr(Z'² σ_j) ≤ n Tr(Z' σ_j)
= n² (1 - p/r)^t` with `n ≤ L` non-colliding pairs. -/
theorem otCollision_variance (hr : 0 < r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ)
    (j : Fin r → Fin d) :
    (trace ((otZ r t - (otColl j : ℂ) • 1) * (otZ r t - (otColl j : ℂ) • 1) *
        otPiPow t (otRhoJ r p j))).re ≤
      ((r.choose 2 : ℕ) : ℝ) ^ 2 * (1 - p / r) ^ t := by
  have hρ := otRhoJ_props hr hp0 hp1 j
  obtain ⟨σ, hσdef⟩ : ∃ σ : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ,
      σ = otPiPow t (otRhoJ r p j) := ⟨_, rfl⟩
  rw [← hσdef]
  have hσpsd : σ.PosSemidef := by rw [hσdef]; exact otPiPow_posSemidef t hρ.1
  obtain ⟨D, hD⟩ : ∃ D : Fin r × Fin r → Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ,
      D = fun ab => otPiPow t (otQ r ab.1 ab.2) := ⟨_, rfl⟩
  have hDab : ∀ ab, D ab = otPiPow t (otQ r ab.1 ab.2) := fun ab => by rw [hD]
  obtain ⟨Cs, hCs⟩ : ∃ s : Finset (Fin r × Fin r),
      s = (otPairs r).filter (fun ab => j ab.1 = j ab.2) := ⟨_, rfl⟩
  obtain ⟨Ns, hNs⟩ : ∃ s : Finset (Fin r × Fin r),
      s = (otPairs r).filter (fun ab => ¬ j ab.1 = j ab.2) := ⟨_, rfl⟩
  -- `Z` splits into the colliding and the non-colliding pairs
  have hZ : otZ r t = ∑ ab ∈ Cs, D ab + ∑ ab ∈ Ns, D ab := by
    rw [hCs, hNs, Finset.sum_filter_add_sum_filter_not]
    simp only [otZ, hDab]
  have hcard : otColl j = Cs.card := by subst hCs; rfl
  have hK : ((otColl j : ℕ) : ℂ) • (1 : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) =
      ∑ _ab ∈ Cs, (1 : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ) := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hcard]
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ,
      W = ∑ ab ∈ Cs, (D ab - 1) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Matrix (Fin t → Fin r) (Fin t → Fin r) ℂ,
      Z' = ∑ ab ∈ Ns, D ab := ⟨_, rfl⟩
  have hZK : otZ r t - ((otColl j : ℕ) : ℂ) • 1 = W + Z' := by
    rw [hZ, hK, hW, hZ', Finset.sum_sub_distrib]
    abel
  -- colliding pairs fix `σ` from both sides, so `W σ = σ W = 0`
  have hDσ : ∀ ab ∈ Cs, D ab * σ = σ := by
    intro ab hab
    rw [hCs, Finset.mem_filter] at hab
    rw [hDab, hσdef, otPiPow_mul, otQ_mul_rhoJ p j hab.2]
  have hσD : ∀ ab ∈ Cs, σ * D ab = σ := by
    intro ab hab
    rw [hCs, Finset.mem_filter] at hab
    have h1 : otQ r ab.1 ab.2 * otRhoJ r p j = otRhoJ r p j := otQ_mul_rhoJ p j hab.2
    have h2 : otRhoJ r p j * otQ r ab.1 ab.2 = otRhoJ r p j := by
      have h3 := congrArg Matrix.conjTranspose h1
      rwa [Matrix.conjTranspose_mul, hρ.1.isHermitian.eq, (otQ_props ab.1 ab.2).1] at h3
    rw [hDab, hσdef, otPiPow_mul, h2]
  have hWσ : W * σ = 0 := by
    rw [hW, Finset.sum_mul]
    exact Finset.sum_eq_zero (fun ab hab => by rw [sub_mul, hDσ ab hab, one_mul, sub_self])
  have hσW : σ * W = 0 := by
    rw [hW, Finset.mul_sum]
    exact Finset.sum_eq_zero (fun ab hab => by rw [mul_sub, hσD ab hab, mul_one, sub_self])
  have e1 : (W + Z') * σ = Z' * σ := by rw [add_mul, hWσ, zero_add]
  have e2 : trace (W * Z' * σ) = 0 := by
    rw [Matrix.trace_mul_cycle, hσW, zero_mul, Matrix.trace_zero]
  have htr : trace ((W + Z') * (W + Z') * σ) = trace (Z' * Z' * σ) := by
    rw [mul_assoc, e1, add_mul, Matrix.trace_add, ← mul_assoc, e2, zero_add, mul_assoc]
  rw [hZK, htr]
  -- the non-colliding pairs
  have hNmem : ∀ ab ∈ Ns, ab.1 ≠ ab.2 ∧ j ab.1 ≠ j ab.2 := by
    intro ab hab
    rw [hNs, Finset.mem_filter] at hab
    have h1 := hab.1
    simp only [otPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact ⟨ne_of_lt h1, hab.2⟩
  have hDproj : ∀ ab ∈ Ns, (D ab)ᴴ = D ab ∧ D ab * D ab = D ab := by
    intro ab _
    rw [hDab, otPiPow_conjTranspose, otPiPow_mul, (otQ_props ab.1 ab.2).1,
      (otQ_props ab.1 ab.2).2.1]
    exact ⟨rfl, rfl⟩
  have hZ'σ : trace (Z' * σ) = (Ns.card : ℂ) * (1 - (p : ℂ) / (r : ℂ)) ^ t := by
    have hterm : ∀ ab ∈ Ns, trace (D ab * σ) = (1 - (p : ℂ) / (r : ℂ)) ^ t := by
      intro ab hab
      rw [hDab, hσdef, otPiPow_mul, otPiPow_trace,
        otQ_rhoJ_trace p j (hNmem ab hab).1 (hNmem ab hab).2]
    rw [hZ', Finset.sum_mul, Matrix.trace_sum, Finset.sum_congr rfl hterm, Finset.sum_const,
      nsmul_eq_mul]
  have hproj : ((Ns.card : ℂ) • Z' - Z' * Z').PosSemidef := by
    rw [hZ']
    exact otProj_sum_sq Ns D hDproj
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr.ne'
  have hq0 : 0 ≤ 1 - p / r := by
    have : p / r ≤ 1 := by
      rw [div_le_one hrR]
      linarith
    linarith
  have hw : (1 - (p : ℂ) / (r : ℂ)) ^ t = (((1 - p / r) ^ t : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast]
  have hreal : (trace (((Ns.card : ℂ) • Z' - Z' * Z') * σ)).re =
      (Ns.card : ℝ) * ((Ns.card : ℝ) * (1 - p / r) ^ t) - (trace (Z' * Z' * σ)).re := by
    rw [sub_mul, Matrix.trace_sub, smul_mul_assoc, Matrix.trace_smul, hZ'σ, smul_eq_mul, hw,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sub_re,
      Complex.ofReal_re]
  have hnn := otTrace_mul_re_nonneg hproj hσpsd
  rw [hreal] at hnn
  have hcardle : (Ns.card : ℝ) ≤ ((r.choose 2 : ℕ) : ℝ) := by
    have h1 : Ns.card ≤ (otPairs r).card := by
      rw [hNs]
      exact Finset.card_filter_le _ _
    rw [otPairs_card] at h1
    exact_mod_cast h1
  have hq : 0 ≤ (1 - p / r) ^ t := pow_nonneg hq0 t
  have hn0 : (0 : ℝ) ≤ Ns.card := Nat.cast_nonneg _
  have h3 : (Ns.card : ℝ) * (Ns.card : ℝ) * (1 - p / r) ^ t ≤
      ((r.choose 2 : ℕ) : ℝ) * ((r.choose 2 : ℕ) : ℝ) * (1 - p / r) ^ t :=
    mul_le_mul_of_nonneg_right (mul_le_mul hcardle hcardle hn0 (Nat.cast_nonneg _)) hq
  linarith

/-- One list: `Tr(f(Z) σ_j) ≥ min(K, 1) - L (1 - p/(2r))^t` (from `otClampTrace_lipschitz`,
`otCollision_variance` and `√(1-x) ≤ 1 - x/2`). -/
theorem otCollision_term (hr : 0 < r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ)
    (j : Fin r → Fin d) :
    min (otColl j : ℝ) 1 - ((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t ≤
      (trace (otEffect r t * otPiPow t (otRhoJ r p j))).re := by
  have hρ := otRhoJ_props hr hp0 hp1 j
  have hσ : (otPiPow t (otRhoJ r p j)).PosSemidef := otPiPow_posSemidef t hρ.1
  have htr : trace (otPiPow t (otRhoJ r p j)) = 1 := by
    rw [otPiPow_trace, hρ.2, one_pow]
  have hZ : (otZ r t).IsHermitian := (otZ_posSemidef t).isHermitian
  have hlip := otClampTrace_lipschitz hZ hσ htr (otColl j : ℝ)
  rw [Complex.ofReal_natCast] at hlip
  have hK : otClamp (otColl j : ℝ) = min (otColl j : ℝ) 1 :=
    otClamp_props.2.2.2 _ (Nat.cast_nonneg _)
  have hvar := otCollision_variance hr hp0 hp1 t j
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr.ne'
  have hq0 : 0 ≤ 1 - p / r := by
    have : p / r ≤ 1 := by
      rw [div_le_one hrR]
      linarith
    linarith
  have hy : 0 ≤ 1 - p / (2 * r) := by
    have : p / (2 * r) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hx : p / r = 2 * (p / (2 * r)) := by
    rw [mul_div_assoc', mul_div_mul_left p (r : ℝ) two_ne_zero]
  have hsq : 1 - p / r ≤ (1 - p / (2 * r)) ^ 2 := by
    rw [hx]
    nlinarith [sq_nonneg (p / (2 * r))]
  have hpow : (1 - p / r) ^ t ≤ ((1 - p / (2 * r)) ^ t) ^ 2 := by
    rw [← pow_mul, mul_comm t 2, pow_mul]
    exact pow_le_pow_left₀ hq0 hsq t
  have hsq_le : Real.sqrt ((trace ((otZ r t - (otColl j : ℂ) • 1) *
      (otZ r t - (otColl j : ℂ) • 1) * otPiPow t (otRhoJ r p j))).re) ≤
      ((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t := by
    calc _ ≤ Real.sqrt (((r.choose 2 : ℕ) : ℝ) ^ 2 * (1 - p / r) ^ t) := Real.sqrt_le_sqrt hvar
      _ ≤ Real.sqrt ((((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = ((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t :=
        Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy t))
  have habs := (abs_le.mp (hlip.trans hsq_le)).1
  rw [hK] at habs
  unfold otEffect
  linarith

end

end OrdTest
end Indefinite
