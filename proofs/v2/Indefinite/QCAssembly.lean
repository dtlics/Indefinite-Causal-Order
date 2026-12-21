import Indefinite.QCExperiments
import Indefinite.QCNorms

/-!
# Proposition 8: assembly

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

* `qc_core_ineq` : if every channel of Kraus rank two is simulated with error at most `ε` on the
  Bell pair, then `1 ≤ 8 q² ε + 40 q √(q ε)` ("Thus `1 ≲ q²ε + q^{3/2}√ε`, as claimed").  Proof:
  `Tree.chain_identity` with `Y = X_C`, `P = tgt0`, `f = v₀`, `h = v₁'(0)`, together with
  `overlap_bound`, `test_leak`, `test_swap`, `tilt_bound`, `inner_v0_Th` and the norm bounds of
  `QCNorms`:
  `|⟨v₀|X_C T|v₀⟩| ≤ ‖T†v₀‖ ‖X_C a - ⟨0|h‖ + ‖b‖ (‖T h‖ + ‖T v₀‖)`.
* `qc_main` : Proposition 8 with `simErr` (constant `c = 1/4096`).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

open ICO.BudgetQueryTree

/-- The real-number bookkeeping at the end of the proof of Proposition 8.  In the application
`I = |⟨v₀, X_C T v₀⟩|`, `a = ‖T† v₀‖`, `b = ‖T h‖`, `c = ‖T v₀‖`, `A = ‖X_C a - c‖`,
`B = ‖⟨0|h - c‖` and `C = ‖b‖` (the paper's `a, b, c` inside the norms).  With `e = √ε` and
`r = √q ≥ 1`: `A ≤ 3e`, `B ≤ 6re`, `C ≤ 2e`, hence `I ≤ 5 r² e + 14 r³ e ≤ 19 r³ e`. -/
private theorem qc_core_real {q ε I a b c A B C : ℝ} (hq : 1 ≤ q) (hε : 0 ≤ ε)
    (ha : a ≤ q) (hb0 : 0 ≤ b) (hb : b ≤ 4 * q * Real.sqrt q) (hc0 : 0 ≤ c) (hc : c ≤ q)
    (hA0 : 0 ≤ A) (hA : A ^ 2 ≤ 8 * ε) (hB0 : 0 ≤ B) (hB : B ^ 2 ≤ 32 * q * ε)
    (hC0 : 0 ≤ C) (hC : C ^ 2 ≤ 4 * ε)
    (hI1 : 1 - 8 * q ^ 2 * ε ≤ 2 * I) (hI2 : I ≤ a * (A + B) + C * b + C * c) :
    1 ≤ 8 * q ^ 2 * ε + 40 * q * Real.sqrt (q * ε) := by
  obtain ⟨e, he0, rfl⟩ : ∃ e : ℝ, 0 ≤ e ∧ e ^ 2 = ε :=
    ⟨Real.sqrt ε, Real.sqrt_nonneg _, Real.sq_sqrt hε⟩
  obtain ⟨r, hr1, rfl⟩ : ∃ r : ℝ, 1 ≤ r ∧ r ^ 2 = q :=
    ⟨Real.sqrt q, Real.one_le_sqrt.mpr hq, Real.sq_sqrt (by linarith)⟩
  have hr0 : 0 ≤ r := by linarith
  have hre : 0 ≤ r * e := mul_nonneg hr0 he0
  rw [Real.sqrt_sq hr0] at hb
  have hs : Real.sqrt (r ^ 2 * e ^ 2) = r * e := by
    rw [← mul_pow]
    exact Real.sqrt_sq hre
  rw [hs]
  have hA' : A ≤ 3 * e :=
    (sq_le_sq₀ hA0 (by linarith)).mp (by linarith [sq_nonneg e])
  have hB' : B ≤ 6 * (r * e) :=
    (sq_le_sq₀ hB0 (by linarith)).mp (by linarith [sq_nonneg (r * e)])
  have hC' : C ≤ 2 * e :=
    (sq_le_sq₀ hC0 (by linarith)).mp (by linarith)
  have h1 : a * (A + B) ≤ r ^ 2 * (3 * e + 6 * (r * e)) :=
    (mul_le_mul_of_nonneg_right ha (add_nonneg hA0 hB0)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hA' hB') (sq_nonneg r))
  have h2 : C * b ≤ 2 * e * (4 * r ^ 2 * r) :=
    (mul_le_mul_of_nonneg_right hC' hb0).trans
      (mul_le_mul_of_nonneg_left hb (by linarith))
  have h3 : C * c ≤ 2 * e * r ^ 2 :=
    (mul_le_mul_of_nonneg_right hC' hc0).trans
      (mul_le_mul_of_nonneg_left hc (by linarith))
  have h4 : r ^ 2 * e ≤ r ^ 2 * (r * e) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he0 hr1) (sq_nonneg r)
  have h5 : 0 ≤ r ^ 2 * (r * e) := mul_nonneg (sq_nonneg r) hre
  linarith

/-- The abstract form of `qc_core_ineq`: the chain identity (`Tree.chain_identity` with
`Y = X_C`, `P = tgt0`, `f = v₀` and `h`), Cauchy–Schwarz on its three terms, and the bounds of the
tests, the experiments and `QCNorms`. -/
private theorem qc_core_of_bounds {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}
    (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε)
    (v0 v1 h : tree.Path → Fin 2 × Fin d → ℂ)
    (hov : 1 - 8 * (q : ℝ) ^ 2 * ε ≤ 2 * ‖pinner v0 (fib (ctrlX d) (tree.tOp v0))‖)
    (hleak : psq (fib (1 - tgt0 d) v0) ≤ 4 * ε)
    (hswap : psq (fib (ctrlX d) (fib (tgt0 d) v0) - fib (shift10 d) v1) ≤ 8 * ε)
    (htilt : psq (fib (tgt0 d) h - fib (shift10 d) v1) ≤ 32 * (q : ℝ) * ε)
    (horth : pinner v0 (tree.tOp h) = 0)
    (hTv0 : pnorm (tree.tOp v0) ≤ q) (hTadj : pnorm (tree.tAdj v0) ≤ q)
    (hTh : pnorm (tree.tOp h) ≤ 4 * (q : ℝ) * Real.sqrt q) :
    1 ≤ 8 * (q : ℝ) ^ 2 * ε + 40 * (q : ℝ) * Real.sqrt ((q : ℝ) * ε) := by
  obtain ⟨-, hPh, hXP⟩ := fibre_facts (d := d)
  have hchain := tree.chain_identity (ctrlX d) (tgt0 d) hPh hXP v0 h horth
  -- Cauchy–Schwarz on the three terms of the chain identity
  have h1 := norm_pinner_le (tree.tAdj v0) (fib (ctrlX d) (fib (tgt0 d) v0) - fib (tgt0 d) h)
  have h2 := norm_pinner_le (fib (1 - tgt0 d) v0) (tree.tOp h)
  have h3 := norm_pinner_le (fib (1 - tgt0 d) v0) (fib (ctrlX d) (tree.tOp v0))
  rw [pnorm_fib_ctrlX] at h3
  -- `‖X_C a - ⟨0|h‖ ≤ ‖X_C a - c‖ + ‖⟨0|h - c‖`
  have h4 := pnorm_add_le (fib (ctrlX d) (fib (tgt0 d) v0) - fib (shift10 d) v1)
    (fib (shift10 d) v1 - fib (tgt0 d) h)
  rw [sub_add_sub_cancel, pnorm_sub_comm (fib (shift10 d) v1) (fib (tgt0 d) h)] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (pnorm_nonneg (tree.tAdj v0))
  have h6 := norm_add_le
    (pinner (tree.tAdj v0) (fib (ctrlX d) (fib (tgt0 d) v0) - fib (tgt0 d) h) -
      pinner (fib (1 - tgt0 d) v0) (tree.tOp h))
    (pinner (fib (1 - tgt0 d) v0) (fib (ctrlX d) (tree.tOp v0)))
  have h7 := norm_sub_le
    (pinner (tree.tAdj v0) (fib (ctrlX d) (fib (tgt0 d) v0) - fib (tgt0 d) h))
    (pinner (fib (1 - tgt0 d) v0) (tree.tOp h))
  have hI2 : ‖pinner v0 (fib (ctrlX d) (tree.tOp v0))‖ ≤
      pnorm (tree.tAdj v0) * (pnorm (fib (ctrlX d) (fib (tgt0 d) v0) - fib (shift10 d) v1) +
          pnorm (fib (tgt0 d) h - fib (shift10 d) v1)) +
        pnorm (fib (1 - tgt0 d) v0) * pnorm (tree.tOp h) +
        pnorm (fib (1 - tgt0 d) v0) * pnorm (tree.tOp v0) := by
    rw [hchain]
    linarith
  have hA : pnorm (fib (ctrlX d) (fib (tgt0 d) v0) - fib (shift10 d) v1) ^ 2 ≤ 8 * ε := by
    rw [pnorm_sq]
    exact hswap
  have hB : pnorm (fib (tgt0 d) h - fib (shift10 d) v1) ^ 2 ≤ 32 * (q : ℝ) * ε := by
    rw [pnorm_sq]
    exact htilt
  have hC : pnorm (fib (1 - tgt0 d) v0) ^ 2 ≤ 4 * ε := by
    rw [pnorm_sq]
    exact hleak
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact qc_core_real hq' hε0 hTadj (pnorm_nonneg _) hTh (pnorm_nonneg _) hTv0 (pnorm_nonneg _) hA
    (pnorm_nonneg _) hB (pnorm_nonneg _) hC hov hI2

/-- **The final inequality of the proof of Proposition 8** ("Thus `1 ≲ q²ε + q^{3/2}√ε`, as
claimed"). -/
theorem qc_core_ineq {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1),
      simErr hd tree K hK ≤ ε) :
    1 ≤ 8 * (q : ℝ) ^ 2 * ε + 40 * (q : ℝ) * Real.sqrt ((q : ℝ) * ε) := by
  exact qc_core_of_bounds tree hq hε0 (tree.pv (liftK M (Kb d)) (eb hd 0))
    (tree.pv (liftK M (Kb d)) (eb hd 1)) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1))
    (overlap_bound hd hq tree (fun z hz => hε (ovKraus d z) (ovKraus_complete hd hz)))
    (test_leak hd tree (hε (Kb d) (Kb_complete hd)))
    (test_swap hd tree (hε (Kb d) (Kb_complete hd)))
    (tilt_bound hd hq tree hε0 (fun z => hε (tiltKraus d z) (tiltKraus_complete hd z)))
    (inner_v0_Th hd tree) (pnorm_T_v0 hd tree) (pnorm_Tadj_v0 hd tree) (pnorm_T_h hd tree)

/-- The numbers of `qc_main`: for `q ≥ 1` and `ε = (1/4096)/q³`,
`8 q² ε + 40 q √(q ε) = 1/(512 q) + 5/8 < 1`. -/
private theorem qc_main_real {q : ℝ} (hq : 1 ≤ q) :
    8 * q ^ 2 * (1 / 4096 / q ^ 3) + 40 * q * Real.sqrt (q * (1 / 4096 / q ^ 3)) < 1 := by
  have hq0 : 0 < q := by linarith
  have hqt : q * q⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq0)
  have ht0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have ht1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hc : (1 : ℝ) / 4096 / q ^ 3 = q⁻¹ ^ 3 / 4096 := by ring
  rw [hc]
  have hsq : Real.sqrt (q * (q⁻¹ ^ 3 / 4096)) = q⁻¹ / 64 := by
    rw [show q * (q⁻¹ ^ 3 / 4096) = (q⁻¹ / 64) ^ 2 by
      linear_combination (q⁻¹ ^ 2 / 4096) * hqt]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have h1 : 8 * q ^ 2 * (q⁻¹ ^ 3 / 4096) = q⁻¹ / 512 := by
    linear_combination (q⁻¹ / 512) * (q * q⁻¹ + 1) * hqt
  have h2 : 40 * q * (q⁻¹ / 64) = 5 / 8 := by
    linear_combination (5 / 8 : ℝ) * hqt
  rw [h1, h2]
  linarith

/-- **Proposition 8** (the cubic bound on a qubit), in terms of `simErr`: some channel of Kraus
rank at most two is simulated with error at least `c / q³`. -/
theorem qc_main : ∃ c : ℝ, 0 < c ∧
    ∀ {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d), 1 ≤ q →
      ∀ tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d),
        ∃ (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1),
          c / (q : ℝ) ^ 3 ≤ simErr hd tree K hK := by
  refine ⟨1 / 4096, by norm_num, ?_⟩
  intro M instM instM' d q hd hq tree
  by_contra hcon
  have hle : ∀ (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1),
      simErr hd tree K hK ≤ 1 / 4096 / (q : ℝ) ^ 3 :=
    fun K hK => le_of_lt (not_le.mp fun h => hcon ⟨K, hK, h⟩)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hε0 : (0 : ℝ) ≤ 1 / 4096 / (q : ℝ) ^ 3 := by positivity
  have key := qc_core_ineq hd hq tree hε0 hle
  exact absurd key (not_le.mpr (qc_main_real hq'))

end
end Indefinite
