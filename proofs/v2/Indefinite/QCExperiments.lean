import Indefinite.QCTests
import Indefinite.QCGram
import Indefinite.QCRepBound
import Indefinite.QCAnalysis

/-!
# Proposition 8: the overlap experiment and the tilt experiment

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).
`v_a = (T_π |a⟩)_π` are the path vectors of the circuit with oracle `Kb d` and `T = tOp`.

* `overlap_poly`, `overlap_bound` : "Bernstein's inequality therefore gives
  `2 Re⟨v₀|X_C T|v₀⟩ ≥ 1 - 2q²ε`" (here `1 - 8q²ε`, via Markov's inequality in `s = r²`);
* `tilt_poly`, `tilt_bound` : "giving `‖⟨0|h - c‖ = O(√(qε))`", with `h = v₁'(0)` the path vector of
  the replacement `L` (here `‖tgt0 h - (1 ⊗ |0⟩⟨1|) v₁‖² ≤ 32 q ε`).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

open ICO.BudgetQueryTree

variable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}

namespace QCExperimentsAux

/-! ### Scalar and averaging helpers -/

/-- `‖r ω^k‖ = r` for `r ≥ 0` and `‖ω‖ = 1`. -/
theorem norm_ofReal_mul_pow {r : ℝ} (hr : 0 ≤ r) {ω : ℂ} (hω : ‖ω‖ = 1) (k : ℕ) :
    ‖(r : ℂ) * ω ^ k‖ = r := by
  rw [norm_mul, norm_pow, hω, one_pow, mul_one, Complex.norm_of_nonneg hr]

/-- `star (r ω^k) = r ω̄^k` for real `r`. -/
theorem star_ofReal_mul_pow (r : ℝ) (ω : ℂ) (k : ℕ) :
    star ((r : ℂ) * ω ^ k) = (r : ℂ) * star ω ^ k := by
  have h : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  rw [star_mul', star_pow, h]

/-- `vsq (c • v) = ‖c‖² vsq v`. -/
theorem vsq_smul {X : Type*} [Fintype X] (c : ℂ) (v : X → ℂ) :
    vsq (c • v) = ‖c‖ ^ 2 * vsq v := by
  simp only [vsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Rescaling every path vector by a scalar of modulus squared at most `C`. -/
theorem psq_smul_le {P X : Type*} [Fintype P] [Fintype X] (w : P → ℂ) (F : P → X → ℂ) {C : ℝ}
    (hw : ∀ π, ‖w π‖ ^ 2 ≤ C) : psq (fun π => w π • F π) ≤ C * psq F := by
  simp only [psq, Finset.mul_sum, vsq_smul]
  exact Finset.sum_le_sum (fun π _ => mul_le_mul_of_nonneg_right (hw π) (vsq_nonneg _))

/-- `psq` as a sum over pairs (path, coordinate). -/
theorem psq_eq_sum_prod {P X : Type*} [Fintype P] [Fintype X] (F : P → X → ℂ) :
    psq F = ∑ i : P × X, ‖F i.1 i.2‖ ^ 2 :=
  (Fintype.sum_prod_type' (fun π x => ‖F π x‖ ^ 2)).symm

/-- Averaging: if `∑_{k<N} G k = N X` and every `G k` is within `δ` of `c`, then so is `X`. -/
theorem avg_bound {N : ℕ} (hN : 0 < N) (G : ℕ → ℂ) (X c : ℂ) {δ : ℝ}
    (hsum : ∑ k ∈ Finset.range N, G k = (N : ℂ) * X) (hG : ∀ k, ‖G k - c‖ ≤ δ) :
    ‖X - c‖ ≤ δ := by
  have h1 : ∑ k ∈ Finset.range N, (G k - c) = (N : ℂ) * (X - c) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub]
  have h2 : ‖∑ k ∈ Finset.range N, (G k - c)‖ ≤ (N : ℝ) * δ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => hG k)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1, norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 (Nat.cast_pos.mpr hN)

/-! ### The overlap experiment at one phase -/

/-- One phase of the overlap experiment: with `z = r ω^k` (`0 ≤ r ≤ 1`, `‖ω‖ = 1`),
`test_coherence` and `gram_identity` give `‖gramForm z z̄ v₀ (X_C v₀) - r²‖ ≤ 4ε`. -/
theorem overlap_phase (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : ∀ (z : ℂ) (hz : ‖z‖ ≤ 1), simErr hd tree (ovKraus d z) (ovKraus_complete hd hz) ≤ ε)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) (k : ℕ) :
    ‖tree.gramForm ((r : ℂ) * ω ^ k) ((r : ℂ) * star ω ^ k)
        (tree.pv (liftK M (Kb d)) (eb hd 0)) (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0))) -
      ((r ^ 2 : ℝ) : ℂ)‖ ≤ 4 * ε := by
  have hzn : ‖(r : ℂ) * ω ^ k‖ = r := norm_ofReal_mul_pow hr0 hω k
  have hz : ‖(r : ℂ) * ω ^ k‖ ≤ 1 := by rw [hzn]; exact hr1
  have h1 := test_coherence hd tree hz (hε _ hz)
  obtain ⟨h00, h11, h01, h10⟩ := ovMix_gram hz
  have h2 := Tree.gram_identity (liftK M (Kb d)) (liftK M (ovKraus d ((r : ℂ) * ω ^ k)))
    (ovMix ((r : ℂ) * ω ^ k)) (fun j => liftK_ovKraus_eq M _ j) h00 h11 (ctrlX d) tree
    (eb hd 0) (eb hd 0)
  rw [h01, h10, star_ofReal_mul_pow] at h2
  rw [h2, hzn] at h1
  exact h1

/-! ### The tilted polynomial -/

/-- `R_n = rv[L, …, L]` (`n` copies of `L = Lf M d`) applied to `|1⟩`. -/
def tiltR (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (n : ℕ) :
    tree.Path → Fin 2 × Fin d → ℂ :=
  tree.rv (liftK M (Kb d)) (List.replicate n (Lf M d)) (eb hd 1)

/-- The shifted part `(shift10 R_{n-1})_i` of the tilted coefficients (zero for `n = 0`). -/
def tiltShift (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (i : tree.Path × (Fin 2 × Fin d)) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (shift10 d *ᵥ tiltR hd tree n i.1) i.2

/-- The coefficient of `z^n` in the entry `i = (π, x)` of `tgt0 v₁(z) - z shift10 v₁(z)`, where
`v₁(z)` is the path vector of `|1⟩` for the unnormalized oracle `Kb + z L`. -/
def tiltCoef (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (i : tree.Path × (Fin 2 × Fin d)) (n : ℕ) : ℂ :=
  (tgt0 d *ᵥ tiltR hd tree n i.1) i.2 - tiltShift hd tree i n

theorem tiltShift_zero (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (i : tree.Path × (Fin 2 × Fin d)) : tiltShift hd tree i 0 = 0 := rfl

theorem tiltShift_succ (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (i : tree.Path × (Fin 2 × Fin d)) (n : ℕ) :
    tiltShift hd tree i (n + 1) = (shift10 d *ᵥ tiltR hd tree n i.1) i.2 := rfl

/-- More than `q` replacements vanish. -/
theorem tiltR_top (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (π : tree.Path) : tiltR hd tree (q + 1) π = 0 := by
  have h := Tree.repOp_eq_zero_of_length (liftK M (Kb d)) tree (List.replicate (q + 1) (Lf M d))
    (by rw [List.length_replicate]; omega) π
  simp only [tiltR, Tree.rv, h, Matrix.zero_mulVec]

/-- The path vectors of `Kb + z L` as a polynomial in `z`. -/
theorem pv_tilt_eq (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (z : ℂ)
    (π : tree.Path) :
    tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1) π =
      ∑ k ∈ Finset.range (q + 1), z ^ k • tiltR hd tree k π := by
  simp only [Tree.pv, tiltR, Tree.rv]
  rw [Tree.pathOp_add_smul (liftK M (Kb d)) (Lf M d) z tree π, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

/-- The tilted vector is a polynomial of degree `≤ q + 1` in `z` with coefficients `tiltCoef`. -/
theorem tilt_expand (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (z : ℂ)
    (i : tree.Path × (Fin 2 × Fin d)) :
    (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)))
          i.1 i.2 =
      ∑ n ∈ Finset.range (q + 1 + 1), tiltCoef hd tree i n * z ^ n := by
  have hA : ∑ n ∈ Finset.range (q + 1 + 1), (tgt0 d *ᵥ tiltR hd tree n i.1) i.2 * z ^ n =
      ∑ k ∈ Finset.range (q + 1), z ^ k * (tgt0 d *ᵥ tiltR hd tree k i.1) i.2 := by
    rw [Finset.sum_range_succ, tiltR_top hd tree i.1, Matrix.mulVec_zero, Pi.zero_apply,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hB : ∑ n ∈ Finset.range (q + 1 + 1), tiltShift hd tree i n * z ^ n =
      z * ∑ k ∈ Finset.range (q + 1), z ^ k * (shift10 d *ᵥ tiltR hd tree k i.1) i.2 := by
    rw [Finset.sum_range_succ', tiltShift_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [tiltShift_succ]
    ring
  have hL : (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)))
          i.1 i.2 =
      ∑ k ∈ Finset.range (q + 1), z ^ k * (tgt0 d *ᵥ tiltR hd tree k i.1) i.2 -
        z * ∑ k ∈ Finset.range (q + 1), z ^ k * (shift10 d *ᵥ tiltR hd tree k i.1) i.2 := by
    simp only [Pi.sub_apply, Pi.smul_apply, fib, pv_tilt_eq hd tree z, Matrix.mulVec_sum,
      Matrix.mulVec_smul, Finset.sum_apply, smul_eq_mul]
  rw [hL, ← hA, ← hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [tiltCoef]
  ring

/-- `psq` of the tilted vector as a sum of squared polynomials. -/
theorem psq_tilt_eq (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) (z : ℂ) :
    psq (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1))) =
      ∑ i : tree.Path × (Fin 2 × Fin d),
        ‖∑ n ∈ Finset.range (q + 1 + 1), tiltCoef hd tree i n * z ^ n‖ ^ 2 := by
  rw [psq_eq_sum_prod]
  exact Finset.sum_congr rfl (fun i _ => by rw [tilt_expand hd tree z i])

/-- The linear coefficient is the entry of `tgt0 h - shift10 v₁`, `h = rv[L] |1⟩`. -/
theorem tiltCoef_one (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (i : tree.Path × (Fin 2 × Fin d)) :
    tiltCoef hd tree i 1 =
      (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) i.1 i.2 := by
  have h0 : tiltR hd tree 0 = tree.pv (liftK M (Kb d)) (eb hd 1) := Tree.rv_nil _ _ _
  have h1 : tiltR hd tree 1 = tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1) := rfl
  show (tgt0 d *ᵥ tiltR hd tree 1 i.1) i.2 - (shift10 d *ᵥ tiltR hd tree 0 i.1) i.2 = _
  rw [h0, h1]
  rfl

end QCExperimentsAux

/-- The phase-averaged overlap experiment: for `s = r² ∈ [0,1]`, the polynomial
`∑_a Re(coef a a) s^a` (coefficients of `v₀` against `X_C v₀`) stays within `4ε` of `s`. -/
theorem overlap_poly (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : ∀ (z : ℂ) (hz : ‖z‖ ≤ 1), simErr hd tree (ovKraus d z) (ovKraus_complete hd hz) ≤ ε)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |∑ a ∈ Finset.range (q + 1),
        (tree.coef a a (tree.pv (liftK M (Kb d)) (eb hd 0))
          (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re * s ^ a - s| ≤ 4 * ε := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨r, hr0, hr1, hrs⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r ^ 2 = s :=
    ⟨Real.sqrt s, Real.sqrt_nonneg s, Real.sqrt_le_one.mpr hs1, Real.sq_sqrt hs0⟩
  obtain ⟨ω, hω⟩ := qc_exists_primitiveRoot (N := q + 1) (by omega)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hX := QCExperimentsAux.avg_bound (N := q + 1) (by omega) _ _ _
    (tree.phase_average (tree.pv (liftK M (Kb d)) (eb hd 0))
      (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0))) (N := q + 1) (by omega) hω r)
    (fun k => QCExperimentsAux.overlap_phase hd tree hε hr0 hr1 hω1 k)
  have hsum_re : (∑ a ∈ Finset.range (q + 1), (r : ℂ) ^ (2 * a) *
      tree.coef a a (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re =
      ∑ a ∈ Finset.range (q + 1), (tree.coef a a (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re * s ^ a := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, pow_mul, hrs, mul_comm]
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans hX)
  rw [Complex.sub_re, hsum_re, Complex.ofReal_re, hrs]

/-- **Overlap experiment** ("Bernstein's inequality therefore gives
`2 Re⟨v₀|X_C T|v₀⟩ ≥ 1 - 2q²ε`"). -/
theorem overlap_bound (hd : 2 ≤ d) (hq : 1 ≤ q)
    (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : ∀ (z : ℂ) (hz : ‖z‖ ≤ 1), simErr hd tree (ovKraus d z) (ovKraus_complete hd hz) ≤ ε) :
    1 - 8 * (q : ℝ) ^ 2 * ε ≤
      2 * ‖pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (tree.tOp (tree.pv (liftK M (Kb d)) (eb hd 0))))‖ := by
  have h1q : 1 < q + 1 := by omega
  have hp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |∑ a ∈ Finset.range (q + 1),
          ((tree.coef a a (tree.pv (liftK M (Kb d)) (eb hd 0))
            (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re -
              if a = 1 then 1 else 0) * s ^ a| ≤ 4 * ε := by
    intro s hs
    have e : ∑ a ∈ Finset.range (q + 1),
          ((tree.coef a a (tree.pv (liftK M (Kb d)) (eb hd 0))
            (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re -
              if a = 1 then 1 else 0) * s ^ a =
        ∑ a ∈ Finset.range (q + 1),
          (tree.coef a a (tree.pv (liftK M (Kb d)) (eb hd 0))
            (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re * s ^ a - s := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_range, if_pos h1q, pow_one]
    rw [e]
    exact overlap_poly hd tree hε s hs
  have hm := qc_markov_endpoint hq
    (fun a => (tree.coef a a (tree.pv (liftK M (Kb d)) (eb hd 0))
      (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re - if a = 1 then 1 else 0)
    (4 * ε) hp
  have hm' : |(tree.coef 1 1 (tree.pv (liftK M (Kb d)) (eb hd 0))
      (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re - 1| ≤
        2 * (q : ℝ) ^ 2 * (4 * ε) := by
    refine Eq.trans_le ?_ hm
    simp
  have h11 := Tree.coef_one_one tree (tree.pv (liftK M (Kb d)) (eb hd 0))
    (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))
  rw [Tree.tOp_fib] at h11
  have hconj : pinner (tree.tOp (tree.pv (liftK M (Kb d)) (eb hd 0)))
      (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0))) =
      star (pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (tree.tOp (tree.pv (liftK M (Kb d)) (eb hd 0))))) := by
    rw [pinner_conj, pinner_fib (ctrlX d) (tree.tOp (tree.pv (liftK M (Kb d)) (eb hd 0))),
      (fibre_facts (d := d)).1]
  rw [hconj] at h11
  have hstar : ∀ w : ℂ, (star w).re = w.re := fun w => Complex.conj_re w
  have hre : (tree.coef 1 1 (tree.pv (liftK M (Kb d)) (eb hd 0))
      (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0)))).re =
      2 * (pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (tree.tOp (tree.pv (liftK M (Kb d)) (eb hd 0))))).re := by
    rw [h11, Complex.add_re, hstar]
    ring
  have hle := Complex.re_le_norm (pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
    (fib (ctrlX d) (tree.tOp (tree.pv (liftK M (Kb d)) (eb hd 0)))))
  have hlow := (abs_le.mp hm').1
  linarith

/-- The tilted experiment with the unnormalized map `D + zL` ("this multiplies the physical vector
by `(1+|z|²)^{m/2}` ... Testing against the perpendicular state gives
`‖(⟨0| - z⟨1|) v₁(z)‖ ≤ (1+|z|²)^{(q+1)/2} √(2ε)`"). -/
theorem tilt_poly (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : ∀ z : ℂ, simErr hd tree (tiltKraus d z) (tiltKraus_complete hd z) ≤ ε) (z : ℂ) :
    psq (fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1))) ≤
      4 * (1 + ‖z‖ ^ 2) ^ (q + 1) * ε := by
  have hμ : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hfam : (fun j => liftK M (Kb d) j + z • Lf M d j) =
      (fun j => tiltScale z j • liftK M (tiltKraus d z) j) := funext (liftK_tilt_scale M z)
  choose w hw1 hw2 using fun π => Tree.pathOp_smul_family (liftK M (tiltKraus d z))
    (tiltScale z) hμ (tiltScale_norm_sq_le z) tree π
  have hw1' : ∀ π, tree.pathOp (fun j => liftK M (Kb d) j + z • Lf M d j) π =
      w π • tree.pathOp (liftK M (tiltKraus d z)) π :=
    fun π => (congrArg (fun K => tree.pathOp K π) hfam).trans (hw1 π)
  have heq : fib (tgt0 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) -
      z • fib (shift10 d) (tree.pv (fun j => liftK M (Kb d) j + z • Lf M d j) (eb hd 1)) =
      fun π => w π • (fib (tgt0 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1))) π := by
    funext π x
    simp only [Pi.sub_apply, Pi.smul_apply, fib, Tree.pv, hw1' π, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_eq_mul]
    ring
  rw [heq]
  refine le_trans (QCExperimentsAux.psq_smul_le w _ hw2) ?_
  have ht := test_tilt hd tree z (hε z)
  calc (1 + ‖z‖ ^ 2) ^ q * psq (fib (tgt0 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)) -
        z • fib (shift10 d) (tree.pv (liftK M (tiltKraus d z)) (eb hd 1)))
      ≤ (1 + ‖z‖ ^ 2) ^ q * (4 * (1 + ‖z‖ ^ 2) * ε) :=
        mul_le_mul_of_nonneg_left ht (pow_nonneg (by positivity) q)
    _ = 4 * (1 + ‖z‖ ^ 2) ^ (q + 1) * ε := by ring

/-- **Tilt experiment** ("Averaging the vector inside the norm after division by `z` picks out its
linear coefficient, giving `‖⟨0|h - c‖ = O(√(qε))`"), on the circle `|z| = 1/√q`. -/
theorem tilt_bound (hd : 2 ≤ d) (hq : 1 ≤ q)
    (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ z : ℂ, simErr hd tree (tiltKraus d z) (tiltKraus_complete hd z) ≤ ε) :
    psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) ≤ 32 * (q : ℝ) * ε := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = 1 / (q : ℝ) :=
    ⟨Real.sqrt (1 / (q : ℝ)), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨ω, hω⟩ := qc_exists_primitiveRoot (N := q + 2) (by omega)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have h8 := qc_one_add_inv_pow_le hq
  have hk : ∀ k ∈ Finset.range (q + 2), ∑ i : tree.Path × (Fin 2 × Fin d),
      ‖∑ n ∈ Finset.range (q + 1 + 1),
        QCExperimentsAux.tiltCoef hd tree i n * ((r : ℂ) * ω ^ k) ^ n‖ ^ 2 ≤ 32 * ε := by
    intro k _
    have hp := tilt_poly hd tree hε ((r : ℂ) * ω ^ k)
    rw [QCExperimentsAux.psq_tilt_eq hd tree] at hp
    rw [QCExperimentsAux.norm_ofReal_mul_pow hr0 hω1 k, hr2] at hp
    refine hp.trans ?_
    have h4 : 4 * (1 + 1 / (q : ℝ)) ^ (q + 1) ≤ 4 * 8 :=
      mul_le_mul_of_nonneg_left h8 (by norm_num)
    calc 4 * (1 + 1 / (q : ℝ)) ^ (q + 1) * ε ≤ 4 * 8 * ε := mul_le_mul_of_nonneg_right h4 hε0
      _ = 32 * ε := by norm_num
  have hlin := qc_linear_coeff_le (ι := tree.Path × (Fin 2 × Fin d)) (D := q + 1) (N := q + 2)
    (by omega) (by omega) hω r (QCExperimentsAux.tiltCoef hd tree)
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hS : ∑ i : tree.Path × (Fin 2 × Fin d), ‖QCExperimentsAux.tiltCoef hd tree i 1‖ ^ 2 =
      psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) := by
    rw [QCExperimentsAux.psq_eq_sum_prod]
    exact Finset.sum_congr rfl (fun i _ => by rw [QCExperimentsAux.tiltCoef_one])
  rw [hS] at hlin
  have h1 := le_of_mul_le_mul_left (hlin.trans hsum) (Nat.cast_pos.mpr (by omega))
  have hqr : (q : ℝ) * r ^ 2 = 1 := by rw [hr2, mul_one_div_cancel hq0.ne']
  calc psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1)))
      = (q : ℝ) * (r ^ 2 * psq (fib (tgt0 d) (tree.rv (liftK M (Kb d)) [Lf M d] (eb hd 1)) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1)))) := by
        rw [← mul_assoc, hqr, one_mul]
    _ ≤ (q : ℝ) * (32 * ε) := mul_le_mul_of_nonneg_left h1 hq0.le
    _ = 32 * (q : ℝ) * ε := by ring

end
end Indefinite
