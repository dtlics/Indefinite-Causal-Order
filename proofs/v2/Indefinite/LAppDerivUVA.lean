import Indefinite.LAppDerivUTail
import Indefinite.LAppDerivUBad
import Indefinite.LAppDerivUGaussian

/-!
# `U` and `V` variations, part A: supply runs and `derivU_le` (`LAppDerivUVA`, `[H27](a)`)

First part of the Tier C module `LAppDerivUV` (claim `[H27]`), covering the U variation. `Indefinite.LAppDerivUV` imports and re-exports this file;
`LAppLemma10` imports the combined interface.

**Paper.** Appendix E (`sections/sampling.tex`), subsection `app:reserve` (lines 558–568):
* "We can now bound the derivatives that occur in the comparison of the two orders. First apply
  `eq:deriv` to the entire history for one gate `U_h` at `A` in order `second`. The last `B` sign
  `y_t` still centers. By `eq:gen` and the preceding bound, the product of the two norms exceeds
  `C u³ b` on good samples with probability at most `C e^{-c' u n}`. Here we only take a union
  bound over the two estimates, so they can be dependent. The bounded part costs
  `O(b²) ∑_t ‖J_t(R) ξ(t)‖₂² = O(b³)` squared. Integrating the tails separately at each `t` costs
  `O(m b² e^{-c' n}) = O(b³)`. Negligible sample failures absorb polynomial moments."
* Appendix F (`sections/unequal.tex`, lines 113–134): in the two-list setting, box `A` has
  `m = b N` slots, box `B` has `ℓ = β N` slots with transferred-inverse weights (`θ = λ / β`,
  `∑_t J_t(R)² ⪯ (33 β / λ) I`), giving `‖𝒟_U v_second‖₂ ≤ C b √β`.

**Plan.**
* lower-bound appendix outline:
  * claim `[H27](a)` (Part 1.D) and proof steps (Part 2.D);
  * §5.4 entry `LAppDerivUV` (`derivU_le`), consumed by `LAppDerivG` and `LAppLemma10`.
* Tier C outline: Part 5.8 (row `LAppDerivUV`: imports `LAppReserve`, `LAppOutputNorms`;
  consumer `LAppDerivG`).

## Names (plan or paper → Lean)

| plan or paper | here |
|---|---|
| `LC.wtRefEnvRegs`, `LC.wtOutRegs` mirrors | `uvRefDataLens`, `uvOutDataLens`, `uvRefEnvRegs`, `uvOutRegs` |
| `∂_{U,H} V_A`, `∂_{V,H} V_B`, `∂_{G,L} V_A`, `∂_{G,L} V_B` | `derivDVA_u`, `derivDVB_v`, `derivDVA_g`, `derivDVB_g` |
| `dvU`, `dvV`, `dvG` (mirrors of `LCWeights.WeightData`) | `derivDvU`, `derivDvV`, `derivDvG` |
| `B^U_{H t}`, `B^V_{H t}`, `B^G_{L s}` (mirrors of `LCWeights`) | `derivBU`, `derivBUsum`, `derivBV`, `derivBVsum`, `derivBG`, `derivBGsum` |
| `𝒟_U v_second`, `𝒟_V v_first`, `𝒟_G v_first` | `derivDU`, `derivDV`, `derivDG` |
| supply pair splitting and counter-remaining space | `splitFirstEquiv`, `SupRem`, `supSlotMatrix` |
| Isometry on the supported counter sectors and the supply map | `supSlotMatrix_iso_of_lt`, `exists_supHist_supplyMaps`, `supplyIso_mul_left` |
| Normalization, sign orthogonality and good-sample tail | `supA_mass_sum_of_le`, `sum_normSq_B_orth_eq_sup_of_le`, `supA_bad_mass_le_exp_of_le` |
| `[H27](a)` (`derivU_le`) | `derivU_h_sq_le`, `derivU_sq_le`, `derivU_le` |

## Conventions

* **Exact match with `LCWeights.WeightData`:** `uvRefDataLens`, `uvOutDataLens`, `uvRefEnvRegs`,
  `uvOutRegs`, `derivDVA_u`, `derivDVB_v`, `derivDVA_g`, `derivDVB_g`, `derivDvU`, `derivDvV`,
  `derivDvG`, `derivBU`, `derivBUsum`, `derivBV`, `derivBVsum`, `derivBG`, `derivBGsum`,
  `derivDU`, `derivDV`, `derivDG` match `LCWeights` verbatim (with sampled weights at `A` and
  regime-2 transferred weights `θ_val = cs.lam / HP.β` at `B`).
* **No `LC.L2` import:** `L²` bounds write `Real.sqrt (∫ θ_h, ∑ ω, ‖...‖ ^ 2 ∂(LC.haar2 k))`,
  definitionally equal (`rfl`) to `LC.L2 (LC.haar2 k) ...`.
* **Supply space:** `SupRem k m := Σ c_cnt : Fin (m + 1), TensorPower (TC.Dat k × TC.Dat k)
  (2 * m - c_cnt)` lives in the second factor of `R' = LC.Ref k × SupRem k m`, with reference
  lens `uvRefDataLens k |>.fst`. Immediately before a slot on the consuming side, the
  counter on reachable histories is strictly below `m`, since it is at most the number
  of preceding calls on that side and the total is bounded by `m`.
  At the end it may equal `m`. No isometry on arbitrary saturated inputs is needed.
* **Edge cases:** `hk : 2 ≤ k` matches `LAppOutputNormsA.costtwo_L_trans` and
  `LAppCalibration.sum_J_sq_le_transferred_high`; `cs.lam ≤ 1 / 160` matches
  `LAppOutputNorms` and `LAppSignedF`. All statements hold for `P.L = 0`, `P.countA = 0`,
  `P.countB = 0`, and arbitrary `p ∈ Set.Icc (0 : ℝ) 1`.
* **Constants:** with `C_u = 1 / (2 * cs.lam) + 1`, `C_dr = 2`, `C_r = 48`, `u₀ = reserveU0 =
  1020`, `A ≤ 40 / cs.lam`, bounded + tail + bad terms total `< 10³¹ / cs.lam³ * (HP.β * HP.b²)`
  per `h₀ : Fin 2`, giving `derivU_sq_le ≤ (10 ^ 32 / cs.lam ^ 3) * (HP.β * HP.b ^ 2)` and
  `derivU_le ≤ (10 ^ 16 / cs.lam ^ 2) * (HP.b * √HP.β)`.

## Proof structure

* `derivBUsum_mulVec_final_eq`, `derivBVsum_mulVec_final_eq`: commute `transJRef t r` (resp.
  `transURef t r`) past `A`-slot operators `s < t`, rewrite `2 * 2 = 4`, and identify `ordProj k`
  with `ordPairOp (P.pattern j) 1` on `recFinal` (via `LAppCounts.ordSideOp_mulVec_recFinal_eq`).
* `supSlotMatrix_iso_of_lt`: case split on `P.pattern j = side` and `c < m`. For `c < m`, the
  non-consuming part contributes `1` on path `0`, `1/2` on path `1` (`h + f ≠ h₀`), `1` on `bot`
  and `unused`; the consuming part (`h + f = h₀`, unique `f = h₀ + h`) contributes `1/2` on path
  `1` after summing over `u, w` via `splitFirstEquiv.symm` and unitarity of `gate2 θ.G`; the two
  parts live in distinct counter sectors `c` vs `c + 1`, so cross terms vanish.
* `exists_supHist_supplyMaps`: induct on `t` from `0` to `P.L`, tracking that `supHist` is
  supported on sectors `c ≤ countSideUpTo P side t`. At a `side` slot `j`, since
  `countSideUpTo P side j < countSide P side ≤ m`, `c < m` holds on the support; the non-consuming
  part preserves `c` and the consuming part sends `(c, used, rem)` to `(c + 1, used ++ [uw], rem')`,
  and `supBranchNonCons + ∑_w supplyPair U (u, w) • supBranchCons = branch` gives `supplyHist`.
* `sum_normSq_B_orth_eq_sup_of_le` uses the initial support, the call bound,
  commutation with future slots and nonincrease of the counter under insertion.
* `supA_bad_mass_le_exp_of_le`: mirror `LAppGoodSamples.bad_mass_le_exp` using `HasDesignMarginal` on
  all five lists (`.uA`, `.uB`, `.v`, `.vA`, `.vB`) at fixed `g` with `supplyDensity (2 * HP.m) g
  > 0`.
* `derivU_h_sq_le`:
  1. Split `θ.U = (U₀, U₁)` via Fubini on `LC.haar2 k`, and apply `LAppSupply.eq_deriv_pauli`
     with `m = HP.m`, `L` from `exists_supHist_supplyMaps` (left-multiplied by `LC.postOp`), and
     `Wmap M = derivUMap P des HP.a (cs.lam / HP.β) M` (noting `flowSign h₀` gives `±1`).
  2. Apply `devOut_conjTranspose_sum_mulVec_normSq_le` and `sum_normSq_B_orth_eq_sup_of_le` (`4 *`).
  3. Factor `supplyM g = max 1 ‖supplyM g‖ • normSupplyM g` (`LAppReserve.supplyM_eq_max_smul_normSupplyM`).
  4. Split `r` into `Good 40` and `(Good 40)ᶜ`: on `(Good 40)ᶜ`, bound `‖transJRef * LtRef
     (normSupplyM g)‖ ≤ 8 * 150 * P.L`, apply `supA_bad_mass_le_exp_of_le` and
     `LAppGenerator.integral_sq_supplyM_le`.
  5. On `Good 40`, apply `LAppSignedL.normSq_LtSample_mulVec_le_signedL` (`150² *`), commute
     `transJRef` past `signedLOut`, pull out `8⁻¹ • transJRef` (contraction), push into
     `exists_symExt2_vector`, and split at `A * reserveU0³ * HP.b` with `A = 2 * 10 * (C_u + 1)`,
     `C_u = 1 / (2 * cs.lam) + 1`.
  6. Bounded part: `150² * (A * reserveU0³ * HP.b)² * ∫_g ∑_{r, t} ‖transJRef * o_t *
     recFinal_sup‖²`; integrating over `g` restores `ρ_{2m}` (`integral_supplySqrt_gaussQ`,
     `supply_decomp`) and `sum_J_sq_le_transferred_high` gives `≤ 33 * HP.β / cs.lam`.
  7. Tail part (per `t ∈ B`): build the `Bool`-tagged probability measure `μ_t` with `G = {true}`
     carrying the `Good 40 ∧ r t = none` density and `Gᶜ = {false}` carrying the missing mass so
     `μ_t.map (fun ω => ω.2.1) = supplyMeasure (2 * HP.m)`; build `ReserveDirCoupling` for each
     `z ∈ sphereNet (TC.Dat k)` via `unsigned_budget_of_le` (`C_hit = 1/4`, `on_good_high`),
     `reserve_bias`, `reserve_signed_drift_le` (`C_dr = 2`, splitting `f = f₀` vs `f = 1 - f₀`
     per `h_in ∈ {0, 1}`), `reserve_excess_lintegral_le` (`C_r = 48`), and
     `gaussNu2_mixture_diff_tail`; apply `signed_reserve_norm_b`, `product_reserve_norm_tail`,
     and `integral_sq_product_tail_le`, then sum over `t ∈ B` (`≤ HP.β * 4^k`, using
     `4^k * exp(-5 * 2^k) ≤ 1`).
* `derivU_sq_le`: factor `derivDU` as the sum of the `h₀ = 0` and `h₀ = 1` pieces (`‖x + y‖² ≤
  2 ‖x‖² + 2 ‖y‖²`), integrate over `LC.haar2 k`, and apply `derivU_h_sq_le` twice.
* `derivU_le`: take `Real.sqrt` of `derivU_sq_le` and use `1 / √λ³ ≤ 1 / λ²` (`0 < λ ≤ 1`).

Private helpers go in the namespace `Indefinite.LApp.LAppDerivUVAAux`.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
namespace Indefinite.LApp
noncomputable section
section DerivU
variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
namespace LAppDerivUVAAux
section DerivUHSqLe
variable {k D : ℕ}
open Classical in
set_option maxHeartbeats 4000000 in
/-- Per-`t` decomposition and tail bound for `derivU_h_good_and_tail_le`. -/
private theorem derivU_h_per_t_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (t : Fin P.L) (ht : P.pattern t = true) :
    let w_vec (g : TC.Dat k × TC.Dat k → ℂ) :=
      ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
        (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let rf (g : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let GoodR := Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40)
    let C_u : ℝ := 4⁻¹ * (2 / cs.lam + 1)
    let C_dr : ℝ := 1
    let C_r : ℝ := 24
    let C_mat : ℝ := 2 * (C_dr + 3) * (C_u + 1)
    let A : ℝ := 2 * C_mat
    let C_tail : ℝ := 11 + C_r + 2
    let T : ℝ := A * reserveU0 ^ 3 * HP.b
    (∀ r : SampleSeq P.L des, Continuous fun g => rf g r) →
    (∀ g, ∑ x, ‖w_vec g x‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
    (∀ g, ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g) →
    ∃ (ft : (TC.Dat k × TC.Dat k → ℂ) → ℝ),
      (∀ g, 0 ≤ ft g) ∧
      (∀ g, 4 * (max 1 ‖supplyM g‖) ^ 2 *
          ∑ r ∈ GoodR, (if r t = none then
            ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des (cs.lam / HP.β) t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
            else 0) ≤
        4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * T ^ 2 *
          ∑ r ∈ GoodR, (if r t = none then
            (8 : ℝ)⁻¹ ^ 2 * ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des (cs.lam / HP.β) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
            else 0) +
        4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ft g) ∧
      Integrable ft (cgaussPi (TC.Dat k × TC.Dat k)) ∧
      ∫ g, ft g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
        7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) := by
  classical
  intro w_vec rf rL hrL GoodR C_u C_dr C_r C_mat A C_tail T hrf_cont hnorm_w hrf_mass
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hn_pos : (0 : ℝ) < Fintype.card (TC.Dat k) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_eq : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  have hnb : (Fintype.card (TC.Dat k) : ℝ) ≤ HP.b := by rw [hn_eq]; exact HP.n_le_b
  have hm_eq : (HP.m : ℝ) = HP.b * (Fintype.card (TC.Dat k) : ℝ) ^ 2 := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [HP.hm, hn_eq, h4]; ring
  have hm_sq : Fintype.card (TC.Dat k) ^ 2 ≤ HP.m := by
    have h : ((Fintype.card (TC.Dat k) ^ 2 : ℕ) : ℝ) ≤ (HP.m : ℝ) := by
      rw [Nat.cast_pow, hm_eq]; nlinarith [HP.one_le_b, sq_nonneg (Fintype.card (TC.Dat k) : ℝ)]
    exact_mod_cast h
  have hL : P.L ≤ 2 * HP.m := by have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc HP.a * (P.L : ℝ) ≤ HP.a * (2 * HP.m : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hL) HP.a_pos.le
      _ = HP.a * (2 * (HP.b * 4 ^ k)) := by rw [HP.hm]
      _ = 2 * cs.lam * (2 : ℝ) ^ k := by rw [TC.HighParams.a, TC.HighParams.T₀, h4]; field_simp [HP.b_pos.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
  have hCu1 : 1 ≤ C_u := by
    have : (160 : ℝ) ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    dsimp [C_u]; linarith [show 2 / cs.lam = 2 * (1 / cs.lam) by ring]
  have hA_pos : 0 < A := by dsimp [A, C_mat, C_dr]; linarith
  have hA_le : A ≤ 9 / cs.lam := by
    have h1 : 20 ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    have : A = 8 / cs.lam + 20 := by dsimp [A, C_mat, C_dr, C_u]; ring
    linarith [show 9 / cs.lam = 8 / cs.lam + 1 / cs.lam by ring]
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
    TC.Lens.Lawful.empty hrL.fst
  let mask : Fin P.L → Bool := fun s => !P.pattern s && decide (s < t)
  have hmask : ∀ s, mask s = true → P.pattern s = false := fun s hs => by
    simp only [mask, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
  let S_t := {q : SampleSeq P.L des × (Fin P.L → SignedLRec des) //
    q.1 ∈ Good des P.pattern HP.T₀ 40 ∧ q.1 t = none ∧
    (fun j => (q.2 j).sample) = q.1 ∧
    ∀ s : Fin P.L, mask s = false → ∀ b f, q.2 s ≠ .survive b f}
  let C_t (r : SampleSeq P.L des) : CMatrix (LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k)) :=
    (8⁻¹ : ℂ) • (supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *
      ordSideOp P (LC.Ref k × SupRem k HP.m) k t)
  -- Apply `supA_signedL_pair_to_gaussNu2` to every `s : S_t`.
  choose Zs fZ dZ αs fα ξs dw dt hdw0 hdw_le hdw_cont hdt_cont hdt_eq hpair_bd hdw_int hdt_int hξ_le hcw_le using
    fun s : S_t => supA_signedL_pair_to_gaussNu2 P S des HP hk hc hlam t ht s.1.1 s.1.2 s.2.2.2.2 (rf · s.1.1) (hrf_cont s.1.1)
  letI : ∀ s : S_t, Fintype (Zs s) := fZ
  letI : ∀ s : S_t, DecidableEq (Zs s) := dZ
  letI : ∀ s : S_t, Fintype (αs s) := fα
  -- Note: `ft g` is the tail integral of `max 1 ‖supplyM g‖² * ‖gaussDiff‖² * dt` over `{Y > T}`.
  let μP2 := (cgaussPi (TC.Dat k × TC.Dat k)).prod (cgaussPi (TC.Dat k × TC.Dat k))
  let Yval (g : TC.Dat k × TC.Dat k → ℂ) (p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) : ℝ :=
    max 1 ‖supplyM g‖ * ‖gaussDiff p.1 p.2‖
  let ft (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
    ∑ s : S_t, ∫ p in {p | T < Yval g p}, Yval g p ^ 2 * dt s g p ∂μP2
  have hft_bound := derivU_h_ft_tail_bound P S des HP hk hc hlam hp h₀ θ t ht hnorm_w hrf_mass
    Zs αs ξs dw dt hdw0 hdw_le hdt_cont hdt_eq hdt_int hξ_le hcw_le
  -- Assemble bounded + tail bounds for `ft`!
  refine ⟨ft, fun g => Finset.sum_nonneg fun s _ => setIntegral_nonneg
      (measurableSet_lt measurable_const (measurable_const.mul continuous_gaussDiff_norm.measurable))
      fun p _ => mul_nonneg (sq_nonneg _) ((hdw0 s g p).trans (hdw_le s g p)),
    ?_, ?_, ?_⟩
  · intro g
    have hLHS_le := derivU_h_per_t_LHS_le P S des HP hk hc hlam hp h₀ θ t ht g dw hpair_bd
    have hint_dt_sq : ∀ (s : S_t), Integrable (fun p => Yval g p ^ 2 * dt s g p) μP2 := fun s => by
      have hsum_eq : (fun p => Yval g p ^ 2 * dt s g p) = fun p =>
          max 1 ‖supplyM g‖ ^ 2 * ∑ a : αs s, ∑ z : Zs s,
            ‖gaussDiff p.1 p.2‖ ^ 2 * ‖(res_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card p.1 p.2 *ᵥ ξs s g a) z‖ ^ 2 := by
        funext p; rw [hdt_eq s g p]; dsimp only [Yval]; rw [mul_pow, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      rw [hsum_eq]; refine (integrable_finset_sum _ fun a _ => ?_).const_mul _
      have hi := LAppSignedLAAux.integrable_gaussT2_integrand
        (LAppSignedLAAux.gaussT2Integrable_smul_const
          (gaussTs2Integrable_norm_gaussDiff_sq (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card)
          (1 : Matrix (Zs s) (Zs s) ℂ)) (ξs s g a) (ξs s g a)
      refine (LAppSignedLAAux.integrable_complex_re' hi).congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, LAppSignedLAAux.re_star_dotProduct_self', Finset.mul_sum]; rfl
    have hint_dw_sq : ∀ (s : S_t), Integrable (fun p => Yval g p ^ 2 * dw s g p) μP2 := fun s =>
      (hint_dt_sq s).mono'
        ((((continuous_const.max (continuous_const : Continuous fun _ => ‖supplyM g‖)).mul
          continuous_gaussDiff_norm).pow 2).mul ((hdw_cont s).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hdw0 s g p))]
          exact mul_le_mul_of_nonneg_left (hdw_le s g p) (sq_nonneg _))
    have hint_dw : ∀ (s : S_t), Integrable (fun p => dw s g p) μP2 := fun s =>
      (integrable_finset_sum _ fun a _ =>
        integrable_normSq_gaussBra2 (signedLPosAddrs s.1.2).card (signedLNegAddrs s.1.2).card (ξs s g a)).mono'
        ((hdw_cont s).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (hdw0 s g p)]; exact (hdw_le s g p).trans_eq (hdt_eq s g p))
    have hsplit_p : ∀ s : S_t,
        max 1 ‖supplyM g‖ ^ 2 * ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2 ≤
          T ^ 2 * ∑ ω, ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 +
          ∫ p in {p | T < Yval g p}, Yval g p ^ 2 * dt s g p ∂μP2 := fun s => by
      have hY_eq : ∀ p, max 1 ‖supplyM g‖ ^ 2 * (‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p) = Yval g p ^ 2 * dw s g p :=
        fun p => by dsimp [Yval]; ring
      rw [← integral_const_mul]; simp_rw [hY_eq]
      have hmeas : MeasurableSet {p : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) | T < Yval g p} :=
        measurableSet_lt measurable_const (measurable_const.mul continuous_gaussDiff_norm.measurable)
      have hsplit := integral_add_compl hmeas (hint_dw_sq s)
      rw [← hsplit, add_comm]
      refine add_le_add ?_ ?_
      · calc ∫ p in {p | T < Yval g p}ᶜ, Yval g p ^ 2 * dw s g p ∂μP2
            ≤ ∫ p in {p | T < Yval g p}ᶜ, T ^ 2 * dw s g p ∂μP2 :=
              setIntegral_mono_on (hint_dw_sq s).integrableOn ((hint_dw s).const_mul _).integrableOn hmeas.compl fun p hp =>
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [Yval]; positivity) (not_lt.mp (by simpa using hp)) 2) (hdw0 s g p)
          _ ≤ ∫ p, T ^ 2 * dw s g p ∂μP2 :=
              setIntegral_le_integral ((hint_dw s).const_mul _) (Filter.Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (hdw0 s g p))
          _ = T ^ 2 * ∫ p, dw s g p ∂μP2 := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdw_int s g) (sq_nonneg _)
      · exact setIntegral_mono_on (hint_dw_sq s).integrableOn (hint_dt_sq s).integrableOn hmeas fun p _ =>
          mul_le_mul_of_nonneg_left (hdw_le s g p) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hLHS_le (by positivity)).trans ?_
    calc 4 * (max 1 ‖supplyM g‖) ^ 2 * ((8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ s : S_t, ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2)
        = 4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ s : S_t, max 1 ‖supplyM g‖ ^ 2 * ∫ p, ‖gaussDiff p.1 p.2‖ ^ 2 * dw s g p ∂μP2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (T ^ 2 * ∑ s : S_t, ∑ ω,
            ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 + ft g) := by
          gcongr; rw [Finset.mul_sum, show ft g = ∑ s : S_t, ∫ p in {p | T < Yval g p}, Yval g p ^ 2 * dt s g p ∂μP2 from rfl, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun s _ => hsplit_p s
      _ = 4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * T ^ 2 * ∑ s : S_t, ∑ ω,
            ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ft g := by ring
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hC_sub : ∀ s : S_t, ∑ ω, ‖(C_t s.1.1 *ᵥ (signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2 ≤
              ∑ ω, ‖(signedLOut P (LC.Ref k × SupRem k HP.m) des HP.a (normSupplyM g) mask s.1.2 *ᵥ (C_t s.1.1 *ᵥ rf g s.1.1)) ω‖ ^ 2 := fun s =>
            le_of_eq (Finset.sum_congr rfl fun ω _ => by
              refine congrArg (fun v : LC.OmegaOut P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) → ℂ => ‖v ω‖ ^ 2) ?_
              rw [Matrix.mulVec_mulVec, (commute_Ct_signedLOut_uva P des HP t ht g s.1.1 s.1.2 s.2.2.2.2).eq, ← Matrix.mulVec_mulVec])
          calc ∑ s : S_t, ∑ ω, ‖(C_t s.1.1 *ᵥ (signedLOut P _ des HP.a (normSupplyM g) mask s.1.2 *ᵥ rf g s.1.1)) ω‖ ^ 2
              ≤ ∑ s : S_t, ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask s.1.2 *ᵥ (C_t s.1.1 *ᵥ rf g s.1.1)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun s _ => hC_sub s
            _ ≤ ∑ r ∈ GoodR, if r t = none then ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des => (fun j => (rs j).sample) = r),
                  ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask rs *ᵥ (C_t r *ᵥ rf g r)) ω‖ ^ 2 else 0 := by
                rw [← Finset.sum_filter]
                have hreindex : ∑ s : S_t, ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask s.1.2 *ᵥ (C_t s.1.1 *ᵥ rf g s.1.1)) ω‖ ^ 2 =
                    ∑ r ∈ GoodR.filter (fun r => r t = none),
                      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SignedLRec des =>
                        (fun j => (rs j).sample) = r ∧ ∀ s', mask s' = false → ∀ b f, rs s' ≠ .survive b f),
                        ∑ ω, ‖(signedLOut P _ des HP.a (normSupplyM g) mask rs *ᵥ (C_t r *ᵥ rf g r)) ω‖ ^ 2 := by
                  symm
                  rw [Finset.sum_sigma']
                  refine Finset.sum_bij (fun p hp => ⟨(p.1, p.2),
                      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1).2,
                       (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2,
                       (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1,
                       (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2⟩⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun p₁ _ p₂ _ h => by
                      have h12 : (p₁.1, p₁.2) = (p₂.1, p₂.2) := congrArg Subtype.val h
                      exact Sigma.ext (congrArg Prod.fst h12) (heq_of_eq (congrArg Prod.snd h12)))
                    (fun s _ => ⟨⟨s.1.1, s.1.2⟩, Finset.mem_sigma.2
                      ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2.1⟩, s.2.2.1⟩,
                       Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2.2.2.1, s.2.2.2.2⟩⟩, rfl⟩)
                    (fun _ _ => rfl)
                rw [hreindex]
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (fun rs hrs => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrs).2.1⟩)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = ∑ r ∈ GoodR, if r t = none then ∑ ω, ‖(C_t r *ᵥ rf g r) ω‖ ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun r _ => by
                  split_ifs
                  · exact sum_normSq_signedLOut_fiber _ _ des HP.a HP.a_pos.le cs.lam_pos.le (by linarith) hbd
                      (normSupplyM_isHermitian g) (norm_normSupplyM_le_one g) mask r (C_t r *ᵥ rf g r)
                  · rfl
            _ = ∑ r ∈ GoodR, if r t = none then (8 : ℝ)⁻¹ ^ 2 * ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des (cs.lam / HP.β) t r) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun r _ => by
                  split_ifs
                  · simp only [C_t, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun ω _ => by simp [Pi.smul_apply, norm_mul, mul_pow]
                  · rfl
  · exact hft_bound.1
  · exact hft_bound.2


open Classical in
set_option maxHeartbeats 4000000 in
/-- **Good-event and tail bound for `derivU_h_sq_le`** (`[H27](a)`). -/
private theorem derivU_h_good_and_tail_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k) :
    let w_vec (g : TC.Dat k × TC.Dat k → ℂ) :=
      ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
        (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
    let rf (g : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
      LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r P.L
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let goodPart (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
      4 * (max 1 ‖supplyM g‖) ^ 2 *
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des (cs.lam / HP.β) t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
    Integrable goodPart (cgaussPi (TC.Dat k × TC.Dat k)) ∧
      ∫ g, goodPart g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤ (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
  classical
  intro w_vec rf rL hrL goodPart
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hn_pos : (0 : ℝ) < Fintype.card (TC.Dat k) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_eq : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
  have hnb : (Fintype.card (TC.Dat k) : ℝ) ≤ HP.b := by rw [hn_eq]; exact HP.n_le_b
  have hm_eq : (HP.m : ℝ) = HP.b * (Fintype.card (TC.Dat k) : ℝ) ^ 2 := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [HP.hm, hn_eq, h4]; ring
  have hm_sq : Fintype.card (TC.Dat k) ^ 2 ≤ HP.m := by
    have h : ((Fintype.card (TC.Dat k) ^ 2 : ℕ) : ℝ) ≤ (HP.m : ℝ) := by
      rw [Nat.cast_pow, hm_eq]; nlinarith [HP.one_le_b, sq_nonneg (Fintype.card (TC.Dat k) : ℝ)]
    exact_mod_cast h
  have hL : P.L ≤ 2 * HP.m := by have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc HP.a * (P.L : ℝ) ≤ HP.a * (2 * HP.m : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hL) HP.a_pos.le
      _ = HP.a * (2 * (HP.b * 4 ^ k)) := by rw [HP.hm]
      _ = 2 * cs.lam * (2 : ℝ) ^ k := by rw [TC.HighParams.a, TC.HighParams.T₀, h4]; field_simp [HP.b_pos.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
  have hrf_cont : ∀ r : SampleSeq P.L des, Continuous fun g => rf g r := fun r => by
    have hw_cont : Continuous w_vec := continuous_pi fun x => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_finsetSum _ fun z _ =>
        continuous_const.mul ((continuous_finsetProd _ fun j _ => (continuous_apply j).pow _).div_const _))
    have hhist_cont : ∀ n : ℕ, Continuous fun g =>
        supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r n := fun n => by
      induction n with
      | zero =>
        refine continuous_pi fun ω => ?_
        simp only [supA_recHist, LC.historyWith_zero, LC.initVec]
        split_ifs
        · refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
          dsimp only [supInitVec]; split_ifs
          · exact continuous_const.mul ((continuous_apply _).comp hw_cont)
          · exact continuous_const
        · exact continuous_const
      | succ n ih =>
        by_cases hn : n < P.L
        · simp_rw [supA_recHist, LC.historyWith_succ P _ _ hn]
          exact continuous_pi fun ω => continuous_finsetSum _ fun ω₁ _ =>
            continuous_const.mul (continuous_finsetSum _ fun ω₂ _ =>
              continuous_const.mul ((continuous_apply ω₂).comp ih))
        · simp_rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih
    exact continuous_pi fun ω => continuous_finsetSum _ fun ω' _ =>
      continuous_const.mul ((continuous_apply ω').comp (hhist_cont P.L))
  have hnorm_w : ∀ g, ∑ x, ‖w_vec g x‖ ^ 2 = supplyDensity (c := TC.Dat k) (2 * HP.m) g := fun g => by
    have hdot : ∀ {α : Type} [Fintype α] (v : α → ℂ), (∑ x, ‖v x‖ ^ 2 : ℝ) = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ICO.MHSymmetric.occupationEmbedding_gram, Matrix.one_mulVec, ← hdot]; rfl
  have hrf_mass : ∀ g, ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 =
      supplyDensity (c := TC.Dat k) (2 * HP.m) g := fun g => by
    set d := supplyDensity (c := TC.Dat k) (2 * HP.m) g
    by_cases hd : d = 0
    · have hw0 : w_vec g = 0 := funext fun x => by
        have h := hnorm_w g; rw [show supplyDensity (c := TC.Dat k) (2 * HP.m) g = d from rfl, hd] at h
        have hx : ‖w_vec g x‖ ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (f := fun y => ‖w_vec g y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans_eq h)
          (sq_nonneg _)
        simpa [sq_eq_zero_iff] using hx
      have hrf0 : ∀ r, rf g r = 0 := fun r => by
        have hh0 : ∀ n, supA_recHist P S des p h₀ θ HP.m (0 : (Fin 2 × Fin D) × (LC.Ref k × SupRem k HP.m) → ℂ) r n = 0 := fun n => by
          induction n with
          | zero => funext ω; simp [supA_recHist, LC.historyWith_zero, LC.initVec]
          | succ n ih =>
            by_cases hn : n < P.L
            · rw [supA_recHist, LC.historyWith_succ P _ _ hn, show LC.historyWith P _ 0 n = 0 from ih]; simp
            · rw [supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih
        have hψ0 : supInitVec HP.m (LC.basisInput S true) (w_vec g) = 0 := by funext x; simp [supInitVec, hw0]
        simp [rf, hψ0, hh0 P.L]
      simp [hrf0, hd]
    · have hd_pos : 0 < d := lt_of_le_of_ne (supplyDensity_nonneg _ g) (Ne.symm hd)
      let wn := ((Real.sqrt d)⁻¹ : ℂ) • w_vec g
      have hwn : ∑ x, ‖wn x‖ ^ 2 = 1 := by
        simp_rw [wn, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
        rw [← Finset.mul_sum, hnorm_w g, show supplyDensity (c := TC.Dat k) (2 * HP.m) g = d from rfl,
          inv_mul_cancel₀ hd_pos.ne']
      obtain ⟨hsum_n, _⟩ := supA_bad_mass_le_exp_of_le P S des p h₀ θ hp HP hc wn hwn (by norm_num : (40 : ℝ) ≤ 40)
      have hsc : ∀ r, ∑ ω, ‖LC.finalWith P (fun j =>
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k HP.m) j (regKraus des (r j)) *
              supA_slots P S p h₀ θ HP.m j) (supInitVec HP.m (LC.basisInput S true) wn) ω‖ ^ 2 =
          d⁻¹ * ∑ ω, ‖rf g r ω‖ ^ 2 := fun r => by
        have hinit : supInitVec HP.m (LC.basisInput S true) wn =
            ((Real.sqrt d)⁻¹ : ℂ) • supInitVec HP.m (LC.basisInput S true) (w_vec g) := by
          funext x; dsimp only [supInitVec, wn, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        have hhist_smul : ∀ n, supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) wn) r n =
            ((Real.sqrt d)⁻¹ : ℂ) • supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r n := fun n => by
          induction n with
          | zero =>
            funext ω; simp only [supA_recHist, LC.historyWith_zero, LC.initVec, hinit, Pi.smul_apply, smul_eq_mul]
            split_ifs
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            · simp
          | succ n ih =>
            by_cases hn : n < P.L
            · rw [supA_recHist, supA_recHist, LC.historyWith_succ P _ _ hn, LC.historyWith_succ P _ _ hn,
                show LC.historyWith P _ _ n = _ from ih, Matrix.mulVec_smul, Matrix.mulVec_smul]
            · rw [supA_recHist, supA_recHist, LC.historyWith_succ_of_le P _ _ (not_lt.mp hn),
                LC.historyWith_succ_of_le P _ _ (not_lt.mp hn)]; exact ih
        rw [LC.finalWith_def, show LC.historyWith P _ _ P.L = _ from hhist_smul P.L, Matrix.mulVec_smul]
        simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le, ← Finset.mul_sum]; rfl
      simp_rw [hsc, ← Finset.mul_sum] at hsum_n
      calc ∑ r, ∑ ω, ‖rf g r ω‖ ^ 2
          = d * (d⁻¹ * ∑ r, ∑ ω, ‖rf g r ω‖ ^ 2) := by rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
        _ = d := by rw [hsum_n, mul_one]
  -- Continuity and integrability of `goodPart` (wait: bounded + tail proved below).
  have hgood_cont : Continuous goodPart := by
    have hM_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => 4 * (max (1 : ℝ) ‖supplyM g‖) ^ 2 :=
      continuous_const.mul ((continuous_const.max continuous_supplyM_uva.norm).pow 2)
    refine hM_cont.mul (continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun ω _ => (Continuous.norm ?_).pow 2)
    have hLt_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        supA_liftSupRE (m := HP.m) (X := (Fin 2 × Fin D) × P.Junk) P (transJRef P rL hrL des (cs.lam / HP.β) t r *
          LtRef P rL hrL des HP.a (normSupplyM g) t r) := by
      let ℛ := uvRefEnvRegs P.L k
      have hLt_c : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
          LtRef P rL hrL des HP.a (normSupplyM g) t r := by
        unfold LtRef; dsimp only
        refine continuous_finsetSum _ fun s _ => ?_
        have hU_c : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            Ui des P.pattern HP.a s r (normSupplyM g) :=
          continuous_matrix fun u v => by
            simp only [Ui, calibU, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
            exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
              (continuous_finsetSum _ fun y _ =>
                continuous_const.mul ((continuous_apply_apply y x).comp continuous_normSupplyM_uva)).mul continuous_const)
        have hsm : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp (P.pattern s) 1) *
              (TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (TC.Addr.slotIn s) (Ui des P.pattern HP.a s r (normSupplyM g)) *
              EstSample (TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL) des P.pattern HP.a s t r) := by
          refine continuous_matrix fun p q => ?_
          simp only [Matrix.mul_apply]
          exact continuous_finsetSum _ fun a _ =>
            (continuous_finsetSum _ fun b _ =>
              (continuous_finsetSum _ fun c _ => continuous_const.mul continuous_const).mul
                (by simp only [TC.Regs.op1_apply]
                    cases hlk : ((TC.Regs.refEnv (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens (.slotIn s)).link b a with
                    | none => simp only [Option.elim_none]; exact continuous_const
                    | some xy =>
                      simp only [Option.elim_some]
                      exact (continuous_apply_apply xy.1 xy.2).comp hU_c)).mul continuous_const
        exact hsm.const_smul (2 : ℂ)
      refine continuous_matrix fun ω₁ ω₂ => ?_
      simp only [supA_liftSupRE, Matrix.of_apply]; split_ifs
      · simp only [Matrix.mul_apply]
        exact continuous_finsetSum _ fun q _ => continuous_const.mul ((continuous_apply_apply q _).comp hLt_c)
      · exact continuous_const
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun ω' _ =>
      ((continuous_apply_apply ω ω').comp hLt_cont).mul
        (continuous_finsetSum _ fun ω'' _ => continuous_const.mul ((continuous_apply ω'').comp (hrf_cont r)))
  -- Constants matching `ReserveDirCoupling` / `signed_reserve_norm_b` / `product_reserve_norm_tail`.
  let C_u : ℝ := 4⁻¹ * (2 / cs.lam + 1)
  let C_dr : ℝ := 1
  let C_r : ℝ := 24
  let C_mat : ℝ := 2 * (C_dr + 3) * (C_u + 1)
  let A : ℝ := 2 * C_mat
  let C_tail : ℝ := 11 + C_r + 2
  let T : ℝ := A * reserveU0 ^ 3 * HP.b
  have hCu1 : 1 ≤ C_u := by
    have : (160 : ℝ) ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    dsimp [C_u]; linarith [show 2 / cs.lam = 2 * (1 / cs.lam) by ring]
  have hA_pos : 0 < A := by dsimp [A, C_mat, C_dr]; linarith
  have hA_le : A ≤ 9 / cs.lam := by
    have h1 : 20 ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
    have : A = 8 / cs.lam + 20 := by dsimp [A, C_mat, C_dr, C_u]; ring
    linarith [show 9 / cs.lam = 8 / cs.lam + 1 / cs.lam by ring]
  -- Split `goodPart` at `T` per `t ∈ Bset`.
  let Bset := Finset.univ.filter (fun t : Fin P.L => P.pattern t = true)
  let GoodR := Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40)
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k HP.m))
    TC.Lens.Lawful.empty hrL.fst
  have hper_t : ∀ t ∈ Bset,
      ∃ (ft : (TC.Dat k × TC.Dat k → ℂ) → ℝ),
        (∀ g, 0 ≤ ft g) ∧
        (∀ g, 4 * (max 1 ‖supplyM g‖) ^ 2 *
            ∑ r ∈ GoodR, (if r t = none then
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des (cs.lam / HP.β) t r *
                    LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
              else 0) ≤
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * T ^ 2 *
            ∑ r ∈ GoodR, (if r t = none then
              (8 : ℝ)⁻¹ ^ 2 * ∑ ω, ‖(supA_liftSupRE (m := HP.m) P
                  (transJRef P rL hrL des (cs.lam / HP.β) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
              else 0) +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ft g) ∧
        Integrable ft (cgaussPi (TC.Dat k × TC.Dat k)) ∧
        ∫ g, ft g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
          7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) :=
    fun t htB => derivU_h_per_t_le P S des HP hk hc hlam hp h₀ θ t (Finset.mem_filter.mp htB).2 hrf_cont hnorm_w hrf_mass
  -- Sum `hper_t` over `t ∈ Bset`!
  choose ft hft0 hft_pt hft_ig hft_int using fun t : Bset => hper_t t.1 t.2
  have hgood_le : ∀ g, goodPart g ≤
      4 * (150 : ℝ) ^ 2 * T ^ 2 * (33 * HP.β / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g +
      4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ t : Bset, ft t g := fun g => by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Bset)) fun t _ => hft_pt t g
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hLHS_eq : goodPart g = 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ t : Bset,
        ∑ r ∈ GoodR, (if r t.1 = none then
          ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t.1 r *
              LtRef P rL hrL des HP.a (normSupplyM g) t.1 r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t.1 *ᵥ rf g r)) ω‖ ^ 2
          else 0) := by
      dsimp only [goodPart]
      calc 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ r ∈ GoodR,
            ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
          = 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ r ∈ GoodR, ∑ t : Fin P.L,
              if P.pattern t = true then (if r t = none then
                ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r *
                    LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 else 0) else 0 := by
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => by
              by_cases h1 : P.pattern t = true <;> by_cases h2 : r t = none <;> simp [h1, h2]
        _ = 4 * (max 1 ‖supplyM g‖) ^ 2 * ∑ t ∈ Bset, ∑ r ∈ GoodR,
              if r t = none then
                ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r *
                    LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
                  (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 else 0 := by
            congr 1; rw [Finset.sum_comm, Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => by
              by_cases ht : P.pattern t = true
              · simp [ht]
              · simp [ht]
        _ = _ := by rw [← Finset.sum_coe_sort Bset]
    rw [hLHS_eq]; refine hsum.trans (add_le_add ?_ (le_of_eq (Finset.mul_sum _ _ _).symm))
    have hJ : ∑ t : Bset, ∑ r ∈ GoodR, (if r t.1 = none then
            (8 : ℝ)⁻¹ ^ 2 * ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t.1 r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t.1 *ᵥ rf g r)) ω‖ ^ 2
            else 0) ≤
        (8 : ℝ)⁻¹ ^ 2 * (33 * HP.β / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g := by
      rw [Finset.sum_comm]
      calc ∑ r ∈ GoodR, ∑ t : Bset, _
          = (8 : ℝ)⁻¹ ^ 2 * ∑ r ∈ GoodR, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
              ∑ ω, ‖(supA_liftSupRE (m := HP.m) P (transJRef P rL hrL des (cs.lam / HP.β) t r) *ᵥ
                (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            exact Finset.sum_bij (fun t _ => t.1)
              (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp t.2).2, (Finset.mem_filter.mp ht).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun t ht => ⟨⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩, rfl⟩)
              (fun _ _ => rfl)
        _ ≤ (8 : ℝ)⁻¹ ^ 2 * ∑ r ∈ GoodR, 33 * HP.β / cs.lam * ∑ ω, ‖rf g r ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => sum_transJRef_ordSideOp_sq_le P S des HP hk hc hlam r (rf g r)) (by positivity)
        _ ≤ (8 : ℝ)⁻¹ ^ 2 * (33 * HP.β / cs.lam) * ∑ r : SampleSeq P.L des, ∑ ω, ‖rf g r ω‖ ^ 2 := by
            rw [← Finset.mul_sum, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (by norm_num) HP.β_pos.le) cs.lam_pos.le))
        _ = _ := by rw [hrf_mass g]
    have hcalc := mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ 4 * 8 ^ 2 * 150 ^ 2 * T ^ 2 by positivity)
    refine hcalc.trans_eq ?_; ring
  have hsd_ig : Integrable (supplyDensity (c := TC.Dat k) (2 * HP.m)) (cgaussPi (TC.Dat k × TC.Dat k)) := by
    have h := (supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m))
    have h1 : Integrable (fun _ : TC.Dat k × TC.Dat k → ℂ => (1 : ℝ)) (supplyMeasure (c := TC.Dat k) (2 * HP.m)) := integrable_const 1
    rw [h, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
          fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
        integrable_withDensity_iff_integrable_smul' (continuous_supplyDensity _).measurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [ENNReal.toReal_ofReal (supplyDensity_nonneg _ _)] using h1
  have hdom_ig : Integrable (fun g => 4 * (150 : ℝ) ^ 2 * T ^ 2 * (33 * HP.β / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g +
      4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ t : Bset, ft t g) (cgaussPi (TC.Dat k × TC.Dat k)) :=
    (hsd_ig.const_mul _).add ((integrable_finset_sum _ fun t _ => hft_ig t).const_mul _)
  have hgood_ig : Integrable goodPart (cgaussPi (TC.Dat k × TC.Dat k)) :=
    hdom_ig.mono' hgood_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (by dsimp [goodPart]; positivity)]; exact hgood_le g)
  refine ⟨hgood_ig, ?_⟩
  have hsd_int : ∫ g, supplyDensity (c := TC.Dat k) (2 * HP.m) g ∂cgaussPi (TC.Dat k × TC.Dat k) = 1 := by
    have h := supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m)
    have h1 : ∫ _ : TC.Dat k × TC.Dat k → ℂ, (1 : ℝ) ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) = 1 := by simp
    rw [h, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
          fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
        integral_withDensity_eq_integral_toReal_smul (continuous_supplyDensity _).measurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    simpa [ENNReal.toReal_ofReal (supplyDensity_nonneg _ _)] using h1
  have h4exp : (4 : ℝ) ^ k * Real.exp (-(5 * (2 : ℝ) ^ k)) ≤ 1 := by
    set x : ℝ := (2 : ℝ) ^ k
    have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
    have h4x : (4 : ℝ) ^ k = x ^ 2 := by dsimp [x]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4x, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 5 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hs
    nlinarith
  have hBcard : (Bset.card : ℝ) ≤ HP.β * (4 : ℝ) ^ k := by
    rw [← HP.hℓ]; exact_mod_cast hc.countB_le
  have hsum_ft : ∫ g, ∑ t : Bset, ft t g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
      7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.β * HP.b ^ 2 := by
    rw [integral_finset_sum _ fun t _ => hft_ig t]
    calc ∑ t : Bset, ∫ g, ft t g ∂cgaussPi (TC.Dat k × TC.Dat k)
        ≤ ∑ _t : Bset, 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun t _ => hft_int t
      _ = (Bset.card : ℝ) * (7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (HP.β * (4 : ℝ) ^ k) * (7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.b ^ 2 * Real.exp (-(5 * (2 : ℝ) ^ k))) :=
          mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ = 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.β * HP.b ^ 2 * ((4 : ℝ) ^ k * Real.exp (-(5 * (2 : ℝ) ^ k))) := by ring
      _ ≤ 7 * C_tail * reserveU0 ^ 6 * A ^ 2 * HP.β * HP.b ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h4exp (by
            have := HP.β_pos.le; have := HP.b_pos.le; have := hA_pos.le
            dsimp only [C_tail, C_r, reserveU0]; positivity)
      _ = _ := mul_one _
  calc ∫ g, goodPart g ∂cgaussPi (TC.Dat k × TC.Dat k)
      ≤ ∫ g, (4 * (150 : ℝ) ^ 2 * T ^ 2 * (33 * HP.β / cs.lam) * supplyDensity (c := TC.Dat k) (2 * HP.m) g +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∑ t : Bset, ft t g) ∂cgaussPi (TC.Dat k × TC.Dat k) :=
        integral_mono hgood_ig hdom_ig hgood_le
    _ = 4 * (150 : ℝ) ^ 2 * T ^ 2 * (33 * HP.β / cs.lam) * 1 +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * ∫ g, ∑ t : Bset, ft t g ∂cgaussPi (TC.Dat k × TC.Dat k) := by
        rw [integral_add (hsd_ig.const_mul _) ((integrable_finset_sum _ fun t _ => hft_ig t).const_mul _),
          integral_const_mul, integral_const_mul, hsd_int]
    _ ≤ 4 * (150 : ℝ) ^ 2 * ((9 / cs.lam) * reserveU0 ^ 3 * HP.b) ^ 2 * (33 * HP.β / cs.lam) +
          4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (7 * C_tail * reserveU0 ^ 6 * (9 / cs.lam) ^ 2 * HP.β * HP.b ^ 2) := by
        have hT_le : T ≤ (9 / cs.lam) * reserveU0 ^ 3 * HP.b := by
          dsimp [T]; gcongr
          · exact HP.b_pos.le
          · dsimp only [reserveU0]; positivity
        have hA2 : A ^ 2 ≤ (9 / cs.lam) ^ 2 := pow_le_pow_left₀ hA_pos.le hA_le 2
        refine add_le_add ?_ ?_
        · rw [mul_one]; gcongr
          · exact div_nonneg (mul_nonneg (by norm_num) HP.β_pos.le) cs.lam_pos.le
          · exact mul_nonneg (mul_nonneg hA_pos.le (by dsimp only [reserveU0]; positivity)) HP.b_pos.le
        · exact mul_le_mul_of_nonneg_left (hsum_ft.trans (by
            gcongr; exact HP.β_pos.le)) (by positivity)
    _ ≤ (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
        have hlam1 : 1 ≤ 1 / cs.lam := by rw [le_div_iff₀ cs.lam_pos]; linarith
        have hpos : 0 ≤ HP.β * HP.b ^ 2 / cs.lam ^ 3 :=
          div_nonneg (mul_nonneg HP.β_pos.le (sq_nonneg _)) (pow_nonneg cs.lam_pos.le 3)
        have hlam2 : 1 / cs.lam ^ 2 ≤ 1 / cs.lam ^ 3 := by
          rw [show 1 / cs.lam ^ 3 = (1 / cs.lam) * (1 / cs.lam ^ 2) by ring]
          exact le_mul_of_one_le_left (by positivity) hlam1
        calc 4 * (150 : ℝ) ^ 2 * ((9 / cs.lam) * reserveU0 ^ 3 * HP.b) ^ 2 * (33 * HP.β / cs.lam) +
              4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (7 * C_tail * reserveU0 ^ 6 * (9 / cs.lam) ^ 2 * HP.β * HP.b ^ 2)
            = (4 * 150 ^ 2 * 9 ^ 2 * reserveU0 ^ 6 * 33) * (HP.β * HP.b ^ 2 / cs.lam ^ 3) +
              (4 * 8 ^ 2 * 150 ^ 2 * 7 * C_tail * reserveU0 ^ 6 * 9 ^ 2) * (HP.β * HP.b ^ 2 * (1 / cs.lam ^ 2)) := by ring
          _ ≤ (4 * 150 ^ 2 * 9 ^ 2 * reserveU0 ^ 6 * 33) * (HP.β * HP.b ^ 2 / cs.lam ^ 3) +
              (4 * 8 ^ 2 * 150 ^ 2 * 7 * C_tail * reserveU0 ^ 6 * 9 ^ 2) * (HP.β * HP.b ^ 2 * (1 / cs.lam ^ 3)) := by
              gcongr; exact mul_nonneg HP.β_pos.le (sq_nonneg _)
          _ = (4 * 150 ^ 2 * 9 ^ 2 * reserveU0 ^ 6 * 33 + 4 * 8 ^ 2 * 150 ^ 2 * 7 * C_tail * reserveU0 ^ 6 * 9 ^ 2) *
                (HP.β * HP.b ^ 2 / cs.lam ^ 3) := by ring
          _ ≤ (10 : ℝ) ^ 30 * (HP.β * HP.b ^ 2 / cs.lam ^ 3) :=
              mul_le_mul_of_nonneg_right (by norm_num [reserveU0, C_tail, C_r]) hpos
          _ = (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by ring

end DerivUHSqLe

end LAppDerivUVAAux

set_option maxHeartbeats 1600000 in
private theorem derivU_h_F_cont (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {p : ℝ} (h₀ : Fin 2) :
    Continuous (fun θ : LC.Theta2 k => ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                (LC.insAt P i
                  (LC.slotOp P (LC.Ref k)
                    ((((Complex.I * (LC.flowSign h₀ : ℂ)) •
                        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                          (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
                        (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2) := by
  have hcont : Continuous (fun θ : LC.Theta2 k =>
      ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
              (LC.basisInput S true))) := by
    refine continuous_finsetSum _ fun H _ => continuous_pi fun ω => by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun ω' _ => continuous_const.mul ?_
      have hsum : Continuous fun θ : LC.Theta2 k => ∑ i : Fin P.L,
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k)
              (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
            (LC.basisInput S true) := by
        refine continuous_finsetSum _ fun i _ => ?_
        have hcont_dA : Continuous (LAppDerivUVAAux.derivDVA_u_h S p h₀ H) := by
          have hU : Continuous fun θ : LC.Theta2 k => LC.gate2 θ.U h₀ := by
            fin_cases h₀
            · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
            · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
          have hU_ct : Continuous fun θ : LC.Theta2 k => (LC.gate2 θ.U h₀)ᴴ :=
            continuous_matrix fun a b => by
              simp only [Matrix.conjTranspose_apply]
              exact continuous_star.comp ((continuous_apply_apply b a).comp hU)
          have hprodU : Continuous fun θ : LC.Theta2 k =>
              LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ :=
            continuous_matrix fun a c => continuous_finsetSum _ fun b _ =>
              (continuous_finsetSum _ fun d _ =>
                ((continuous_apply_apply a d).comp hU).mul continuous_const).mul
                ((continuous_apply_apply b c).comp hU_ct)
          have hcore : Continuous fun θ : LC.Theta2 k =>
              (Complex.I * (LC.flowSign h₀ : ℂ)) •
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                  (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ) :=
            continuous_const.smul (continuous_matrix fun a b => by
              rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
              rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩
              · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
                exact continuous_const.mul (continuous_const.mul ((continuous_apply_apply da db).comp hprodU))
              · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]; exact continuous_const
              · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
              · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const)
          exact continuous_matrix fun a c => by
            simp only [LAppDerivUVAAux.derivDVA_u_h, Matrix.mul_apply, Matrix.kroneckerMap_apply]
            exact continuous_finsetSum _ fun b _ =>
              (((continuous_apply_apply a.1 b.1).comp hcore).mul continuous_const).mul
                ((continuous_apply_apply b c).comp (LC.continuous_boxA2 S p 0 0 0))
        have hhist : ∀ t : ℕ, Continuous fun θ =>
            LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i)))
              (LC.basisInput S true) t := fun t => by
          induction t with
          | zero => exact continuous_const
          | succ t ih =>
            by_cases ht : t < P.L
            · simp_rw [LC.historyWith_succ P _ _ ht]
              have hstep : Continuous fun θ =>
                  LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P i (LC.slotOp P (LC.Ref k)
                      (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i)) ⟨t, ht⟩ := by
                by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
                · simp only [LC.insOps, LC.insAt, if_pos hti, Option.getD_some]
                  refine continuous_matrix fun ω₁ ω₂ => by
                    simp only [LC.slotOp_apply]; split_ifs
                    · cases ω₁.2.2 i with
                      | none => exact continuous_const
                      | some l => cases l with
                        | inl a => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                                   · exact (continuous_apply_apply (ω₁.1.1, a) ω₂.1.1).comp hcont_dA
                                   · exact continuous_const
                        | inr b => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp'] <;> exact continuous_const
                    · exact continuous_const
                · simp only [LC.insOps, LC.insAt, if_neg hti, Option.getD_none]
                  refine continuous_matrix fun ω₁ ω₂ => by
                    simp only [LC.slotOp_apply]; split_ifs
                    · cases ω₁.2.2 ⟨t, ht⟩ with
                      | none => exact continuous_const
                      | some l => cases l with
                        | inl a => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                                   · exact (continuous_apply_apply (ω₁.1.1, a) ω₂.1.1).comp (LC.continuous_boxA2 S p 0 0 0)
                                   · exact continuous_const
                        | inr b => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                                   · exact continuous_const
                                   · exact (continuous_apply_apply (ω₁.1.1, b) ω₂.1.1).comp (LC.continuous_boxB2 S)
                    · exact continuous_const
              have hmv : Continuous fun θ =>
                  LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P i (LC.slotOp P (LC.Ref k)
                      (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i)) ⟨t, ht⟩ *ᵥ
                    LC.historyWith P _ (LC.basisInput S true) t :=
                continuous_pi fun ω₁ => continuous_finsetSum _ fun ω₂ _ =>
                  ((continuous_apply_apply ω₁ ω₂).comp hstep).mul ((continuous_apply ω₂).comp ih)
              exact continuous_pi fun ω₁ => continuous_finsetSum _ fun ω₂ _ =>
                continuous_const.mul ((continuous_apply ω₂).comp hmv)
            · simp_rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]; exact ih
        exact continuous_pi fun ω₁ => by
          simp only [LC.runWith_def, Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun ω₂ _ => continuous_const.mul ((continuous_apply ω₂).comp (hhist P.L))
      exact (continuous_apply ω').comp hsum
  exact continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp hcont).norm).pow 2


set_option maxHeartbeats 4000000 in
private theorem derivU_h_per_θ_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) (θ : LC.Theta2 k) :
    ∫ U, ∑ ω,
      ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
              (LC.basisInput S true))) ω‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := LC.Bits k) ≤
      (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩

  classical
  obtain ⟨L₀, _, hL₀_w, hL₀_U⟩ := exists_supHist_supplyMaps P S p false h₀ θ
    (show countSide P false ≤ HP.m from hc.countA_le) (LC.basisInput S true) P.L le_rfl
  have h1 := LAppDerivUVAAux.derivU_h_step1_le P S des HP hc h₀ θ L₀
    (fun U => by simpa only [if_pos rfl] using hL₀_U U)
  refine h1.trans ?_
  let w_vec (g : TC.Dat k × TC.Dat k → ℂ) :=
    ICO.MHSymmetric.occupationEmbedding (a := TC.Dat k × TC.Dat k) (2 * HP.m) *ᵥ
      (supplySqrt (c := TC.Dat k) (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g)
  let rf (g : TC.Dat k × TC.Dat k → ℂ) (r : SampleSeq P.L des) :=
    LC.postOp P (LC.Ref k × SupRem k HP.m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
      LAppDerivUVAAux.supA_recHist P S des p h₀ θ HP.m (supInitVec HP.m (LC.basisInput S true) (w_vec g)) r P.L
  let rL := uvRefDataLens k
  let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
  let badPart (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
    4 * (max 1 ‖supplyM g‖) ^ 2 *
      ((8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 *
        Real.exp (-(1 / 16 : ℝ) * 40 * HP.b) * supplyDensity (c := TC.Dat k) (2 * HP.m) g)
  let goodPart (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
    4 * (max 1 ‖supplyM g‖) ^ 2 *
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40),
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
              (transJRef P rL hrL des (cs.lam / HP.β) t r *
                LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2
  have hpt : ∀ g,
      ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P (derivUMap P des HP.a (cs.lam / HP.β) (supplyM g)) *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec g) y‖ ^ 2 ≤
      badPart g + goodPart g := fun g => by
    have h23 := LAppDerivUVAAux.derivU_h_step23_le P S des HP hc hp h₀ θ L₀ hL₀_w g
    have hsplit : ∑ r : SampleSeq P.L des,
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des (cs.lam / HP.β) t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2 =
        (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∉ Good des P.pattern HP.T₀ 40),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des (cs.lam / HP.β) t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2) +
        (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40),
          ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
            ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
                (transJRef P rL hrL des (cs.lam / HP.β) t r *
                  LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
              (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : SampleSeq P.L des => r ∈ Good des P.pattern HP.T₀ 40)
        (fun r => ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(LAppDerivUVAAux.supA_liftSupRE (m := HP.m) P
            (transJRef P rL hrL des (cs.lam / HP.β) t r *
              LtRef P rL hrL des HP.a (normSupplyM g) t r) *ᵥ
            (ordSideOp P (LC.Ref k × SupRem k HP.m) k t *ᵥ rf g r)) ω‖ ^ 2)).symm.trans (add_comm _ _)
    refine h23.trans ?_
    rw [hsplit, mul_add]
    refine add_le_add ?_ le_rfl
    exact mul_le_mul_of_nonneg_left (LAppDerivUVAAux.derivU_h_bad_le P S des HP hk hc hlam hp h₀ θ g) (by positivity)
  have hbad_int : ∫ g, badPart g ∂cgaussPi (TC.Dat k × TC.Dat k) ≤
      (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
    have hsd2 := supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m)
    have hM_sq : Integrable (fun g => (max 1 ‖supplyM g‖) ^ 2) (supplyMeasure (c := TC.Dat k) (2 * HP.m)) := by
      refine ((integrable_const (1 : ℝ)).add (integrable_norm_supplyM_pow (c := TC.Dat k) (2 * HP.m) 2)).mono'
        ((continuous_const.max continuous_norm_supplyM).pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          by_cases h1 : ‖supplyM g‖ ≤ 1
          · rw [max_eq_left h1]; nlinarith [sq_nonneg ‖supplyM g‖]
          · rw [max_eq_right (le_of_not_ge h1)]; linarith)
    have hM_le : ∫ g, (max 1 ‖supplyM g‖) ^ 2 ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) ≤ 1 + 72000 * HP.b := by
      have hdom := integral_mono hM_sq
        ((integrable_const (1 : ℝ)).add (integrable_norm_supplyM_pow (c := TC.Dat k) (2 * HP.m) 2))
        (fun g => by
          dsimp only [Pi.add_apply]
          by_cases h1 : ‖supplyM g‖ ≤ 1
          · rw [max_eq_left h1]; nlinarith [sq_nonneg ‖supplyM g‖]
          · rw [max_eq_right (le_of_not_ge h1)]; linarith)
      simp_rw [Pi.add_apply] at hdom
      rw [integral_add (integrable_const _) (integrable_norm_supplyM_pow _ 2)] at hdom
      have hm2 : (2 * HP.m : ℝ) = (2 * HP.b) * (Fintype.card (TC.Dat k) : ℝ) ^ 2 := by
        have hcard : (Fintype.card (TC.Dat k) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
          have : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
          rw [this]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hcard]; push_cast; rw [HP.hm]; ring
      have hsq_M := integral_sq_supplyM_le (c := TC.Dat k) (m := HP.m)
        (by have hcard : (Fintype.card (TC.Dat k) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
              have : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
              rw [this]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have : (Fintype.card (TC.Dat k) : ℝ) ^ 2 ≤ (HP.m : ℝ) := by
              rw [hcard, HP.hm]; nlinarith [HP.one_le_b, (show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity)]
            exact_mod_cast this)
      have h1 : ∫ _ : TC.Dat k × TC.Dat k → ℂ, (1 : ℝ) ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) = 1 := by simp
      rw [h1] at hdom
      calc _ ≤ 1 + 72000 * ((HP.m : ℝ) / (Fintype.card (TC.Dat k) : ℝ) ^ 2) := hdom.trans (add_le_add le_rfl hsq_M)
        _ = 1 + 72000 * HP.b := by
            have hcard : (Fintype.card (TC.Dat k) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
              have : Fintype.card (TC.Dat k) = 2 ^ k := by simp [TC.Dat]
              rw [this]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [hcard, HP.hm]; field_simp [(by positivity : (0 : ℝ) < (4 : ℝ) ^ k).ne']
    have heq_int : ∫ g, (max 1 ‖supplyM g‖) ^ 2 * supplyDensity (c := TC.Dat k) (2 * HP.m) g ∂cgaussPi (TC.Dat k × TC.Dat k) =
        ∫ g, (max 1 ‖supplyM g‖) ^ 2 ∂supplyMeasure (c := TC.Dat k) (2 * HP.m) := by
      rw [hsd2, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
            fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
          integral_withDensity_eq_integral_toReal_smul
            (continuous_supplyDensity _).measurable.ennreal_ofReal
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (supplyDensity_nonneg _ g), smul_eq_mul, mul_comm]
    calc ∫ g, badPart g ∂cgaussPi (TC.Dat k × TC.Dat k)
        = (4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) *
            ∫ g, (max 1 ‖supplyM g‖) ^ 2 * supplyDensity (c := TC.Dat k) (2 * HP.m) g ∂cgaussPi (TC.Dat k × TC.Dat k) := by
          rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp [badPart]; ring)
      _ ≤ (4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) *
            (1 + 72000 * HP.b) := by rw [heq_int]; exact mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ ≤ (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) :=
          LAppDerivUVAAux.derivU_h_bad_const_le P HP hk hc hlam
  obtain ⟨hgood_ig, hgood_int⟩ := LAppDerivUVAAux.derivU_h_good_and_tail_le P S des HP hk hc hlam hp h₀ θ
  have hbad_ig : Integrable badPart (cgaussPi (TC.Dat k × TC.Dat k)) := by
    have hsd2 := supplyMeasure_eq_withDensity (c := TC.Dat k) (2 * HP.m)
    have hM_sq : Integrable (fun g => (max 1 ‖supplyM g‖) ^ 2) (supplyMeasure (c := TC.Dat k) (2 * HP.m)) := by
      refine ((integrable_const (1 : ℝ)).add (integrable_norm_supplyM_pow (c := TC.Dat k) (2 * HP.m) 2)).mono'
        ((continuous_const.max continuous_norm_supplyM).pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          by_cases h1 : ‖supplyM g‖ ≤ 1
          · rw [max_eq_left h1]; nlinarith [sq_nonneg ‖supplyM g‖]
          · rw [max_eq_right (le_of_not_ge h1)]; linarith)
    rw [hsd2, show (fun g => ENNReal.ofReal (∑ p, ‖(supplySqrt (2 * HP.m) *ᵥ gaussQ (2 * HP.m) g) p‖ ^ 2)) =
          fun g => ENNReal.ofReal (supplyDensity (c := TC.Dat k) (2 * HP.m) g) from rfl,
        integrable_withDensity_iff_integrable_smul'
          (continuous_supplyDensity _).measurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hM_sq
    have hM_sd : Integrable (fun g => (max 1 ‖supplyM g‖) ^ 2 * supplyDensity (c := TC.Dat k) (2 * HP.m) g)
        (cgaussPi (TC.Dat k × TC.Dat k)) :=
      hM_sq.congr (Filter.Eventually.of_forall fun g => by
        dsimp only
        rw [ENNReal.toReal_ofReal (supplyDensity_nonneg _ g), smul_eq_mul, mul_comm])
    exact (hM_sd.const_mul (4 * (8 : ℝ) ^ 2 * (150 : ℝ) ^ 2 * (P.L : ℝ) ^ 3 * 10 *
      Real.exp (-(1 / 16 : ℝ) * 40 * HP.b))).congr (Filter.Eventually.of_forall fun g => by
        dsimp [badPart]; ring)
  have hL_ig : Integrable (fun g => ∑ y, ‖(supplyIso (fun c_cnt =>
        LC.lift P (derivUMap P des HP.a (cs.lam / HP.β) (supplyM g)) *
          (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec g) y‖ ^ 2)
      (cgaussPi (TC.Dat k × TC.Dat k)) := by
    have hw_cont : Continuous w_vec := continuous_pi fun x => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_finsetSum _ fun z _ =>
        continuous_const.mul ((continuous_finsetProd _ fun j _ => (continuous_apply j).pow _).div_const _))
    have hd_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        derivUMap P des HP.a (cs.lam / HP.β) (supplyM g) :=
      (LinearMap.continuous_of_finiteDimensional (derivUMap P des HP.a (cs.lam / HP.β))).comp
        LAppDerivUVAAux.continuous_supplyM_uva
    have hL_cont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
        ∑ y, ‖(supplyIso (fun c_cnt =>
          LC.lift P (derivUMap P des HP.a (cs.lam / HP.β) (supplyM g)) *
            (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * L₀ c_cnt)) *ᵥ w_vec g) y‖ ^ 2 := by
      refine continuous_finsetSum _ fun y _ => (Continuous.norm ?_).pow 2
      simp only [Matrix.mulVec, dotProduct, supplyIso, supplyIsoSector, Matrix.of_apply]
      refine continuous_finsetSum _ fun w _ => ?_
      split_ifs
      · refine Continuous.mul ?_ ((continuous_apply w).comp hw_cont)
        simp only [Matrix.mul_apply]
        refine continuous_finsetSum _ fun z _ => ?_
        have hlift : Continuous fun g : TC.Dat k × TC.Dat k → ℂ =>
            LC.lift P (derivUMap P des HP.a (cs.lam / HP.β) (supplyM g)) y.2.1 z := by
          simp only [LC.lift_apply]; split_ifs
          · exact (continuous_apply_apply _ _).comp hd_cont
          · exact continuous_const
        exact hlift.mul continuous_const
      · simpa only [zero_mul] using (continuous_const : Continuous fun _ : TC.Dat k × TC.Dat k → ℂ => (0 : ℂ))
    exact (hbad_ig.add hgood_ig).mono' hL_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact hpt g)
  calc ∫ g, _ ∂cgaussPi (TC.Dat k × TC.Dat k)
      ≤ ∫ g, (badPart g + goodPart g) ∂cgaussPi (TC.Dat k × TC.Dat k) := integral_mono hL_ig (hbad_ig.add hgood_ig) hpt
    _ = ∫ g, badPart g ∂cgaussPi (TC.Dat k × TC.Dat k) + ∫ g, goodPart g ∂cgaussPi (TC.Dat k × TC.Dat k) :=
        integral_add hbad_ig hgood_ig
    _ ≤ (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) + (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) :=
        add_le_add hbad_int hgood_int
    _ ≤ (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
        have hpos : 0 ≤ HP.β * HP.b ^ 2 / cs.lam ^ 3 :=
          div_nonneg (mul_nonneg HP.β_pos.le (sq_nonneg _)) (pow_nonneg cs.lam_pos.le 3)
        have hnum : (10 : ℝ) ^ 20 + (10 : ℝ) ^ 30 ≤ (10 : ℝ) ^ 31 := by norm_num
        calc (10 : ℝ) ^ 20 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) + (10 : ℝ) ^ 30 / cs.lam ^ 3 * (HP.β * HP.b ^ 2)
            = ((10 : ℝ) ^ 20 + (10 : ℝ) ^ 30) * (HP.β * HP.b ^ 2 / cs.lam ^ 3) := by ring
          _ ≤ (10 : ℝ) ^ 31 * (HP.β * HP.b ^ 2 / cs.lam ^ 3) := mul_le_mul_of_nonneg_right hnum hpos
          _ = (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by ring

set_option maxHeartbeats 4000000 in
/-- **Single-`h₀` squared bound for `𝒟_U v_second`** (`[H27](a)`): applies `LAppSupply.eq_deriv_pauli`,
`LAppReserve.signed_reserve_norm_b`, `product_reserve_norm_tail`, `integral_sq_product_tail_le`,
`LAppGenerator.integral_sq_supplyM_le`, and `LAppCalibration.sum_J_sq_le_transferred_high`. -/
theorem derivU_h_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h₀ : Fin 2) :
    ∫ θ, ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                (LC.insAt P i
                  (LC.slotOp P (LC.Ref k)
                    ((((Complex.I * (LC.flowSign h₀ : ℂ)) •
                        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
                          (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
                        (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hF_cont := derivU_h_F_cont P S des HP (p := p) h₀
  change ∫ θ, ∑ ω,
      ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
              (LC.basisInput S true))) ω‖ ^ 2 ∂(LC.haar2 k) ≤
    (10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2)
  rw [LAppDerivUVAAux.integral_haar2_setThetaU k h₀
    (fun θ => ∑ ω,
      ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
        LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
          (∑ i : Fin P.L,
            LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
              (LC.insAt P i (LC.slotOp P (LC.Ref k)
                (LAppDerivUVAAux.derivDVA_u_h S p h₀ H θ) 0 i))
              (LC.basisInput S true))) ω‖ ^ 2) hF_cont]
  have hper_θ := fun θ => derivU_h_per_θ_le P S des HP hk hc hlam hp h₀ θ
  have hcont_inner : Continuous (fun θ : LC.Theta2 k =>
      ∫ U, ∑ ω,
        ‖(∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
          LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
            (∑ i : Fin P.L,
              LC.runWith P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)
                (LC.insAt P i (LC.slotOp P (LC.Ref k)
                  (LAppDerivUVAAux.derivDVA_u_h S p h₀ H (setThetaU θ h₀ U)) 0 i))
                (LC.basisInput S true))) ω‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := LC.Bits k)) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
    refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro θ
      refine (hF_cont.comp ?_).aestronglyMeasurable
      change Continuous (fun U : LC.U (LC.Bits k) => ((θ.1.1, if h₀ = 0 then (U, θ.1.2.2) else (θ.1.2.1, U)), θ.2))
      split_ifs
      · exact (continuous_const.prodMk (continuous_id.prodMk continuous_const)).prodMk continuous_const
      · exact (continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk continuous_const
    · intro θ; exact Filter.Eventually.of_forall fun U => hC _ (Set.mem_univ _)
    · exact Filter.Eventually.of_forall fun U => hF_cont.comp (by
        change Continuous (fun θ : LC.Theta2 k => ((θ.1.1, if h₀ = 0 then (U, θ.1.2.2) else (θ.1.2.1, U)), θ.2))
        split_ifs
        · exact ((continuous_fst.comp continuous_fst).prodMk
            (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd
        · exact ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const)).prodMk continuous_snd)
  have h1 := integral_mono
    (hcont_inner.integrable_of_hasCompactSupport (μ := LC.haar2 k) (HasCompactSupport.of_compactSpace _))
    (integrable_const ((10 : ℝ) ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2)))
    hper_θ
  rw [integral_const, probReal_univ, one_smul] at h1
  exact h1

/-- **Squared `L²` bound for `𝒟_U v_second`** (`[H27](a)`):
`‖𝒟_U v_second‖₂² ≤ (10³² / λ³) (β b²)`. -/
theorem derivU_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω, ‖derivDU P S des HP.a (cs.lam / HP.β) p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 32 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by
  let dA_h : Fin 2 → LC.PIdx k → LC.Theta2 k → Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ := fun h₀ H θ =>
    (((Complex.I * (LC.flowSign h₀ : ℂ)) •
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
          (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ)) ⊗ₖ
        (1 : CMatrix (LC.Lab2 k))) * LC.boxA2 S p 0 0 0 θ
  let f : Fin 2 → LC.Theta2 k → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ := fun h₀ θ =>
    ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      LC.lift P (derivBUsum P des HP.a (cs.lam / HP.β) H) *ᵥ
        (∑ i : Fin P.L,
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) (dA_h h₀ H θ) 0 i))
            (LC.basisInput S true))
  have hrun_add : ∀ (θ : LC.Theta2 k) (i : Fin P.L)
      (M₁ M₂ : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
      LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (M₁ + M₂))
        (LC.basisInput S true) =
      LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
        (LC.basisInput S true) +
      LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂)
        (LC.basisInput S true) := by
    intro θ i M₁ M₂
    have hhist : ∀ t : ℕ,
        LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (M₁ + M₂))
          (LC.basisInput S true) t =
        if t ≤ (i : ℕ) then
          LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
            (LC.basisInput S true) t
        else
          LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
            (LC.basisInput S true) t +
          LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂)
            (LC.basisInput S true) t := by
      intro t
      induction t with
      | zero => simp [LC.runHist]
      | succ t ih =>
        by_cases ht : t < P.L
        · simp only [LC.runHist]
          rw [LC.historyWith_succ P _ _ ht]
          rw [show LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (M₁ + M₂)))
                (LC.basisInput S true) t = _ from ih]
          by_cases hle : t + 1 ≤ (i : ℕ)
          · have hlt : t < (i : ℕ) := by omega
            have hne : (⟨t, ht⟩ : Fin P.L) ≠ i := fun h => by
              have : t = (i : ℕ) := congrArg Fin.val h; omega
            rw [if_pos hle, if_pos hlt.le, LC.historyWith_succ P _ _ ht]
            simp only [LC.insOps, LC.insAt, if_neg hne, Option.getD_none, LC.runHist]
          · by_cases heq : t = (i : ℕ)
            · have hi : (⟨t, ht⟩ : Fin P.L) = i := Fin.ext heq
              have hsame : LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁)
                    (LC.basisInput S true) t =
                  LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂)
                    (LC.basisInput S true) t := by
                have hle_t : t ≤ (i : ℕ) := heq.le
                clear ih hle heq hi
                induction t with
                | zero => rfl
                | succ s ihs =>
                  have hs : s < P.L := by omega
                  have hne_s : (⟨s, hs⟩ : Fin P.L) ≠ i := fun h => by
                    have : s = (i : ℕ) := congrArg Fin.val h; omega
                  simp only [LC.runHist]
                  rw [LC.historyWith_succ P _ _ hs, LC.historyWith_succ P _ _ hs]
                  simp only [LC.insOps, LC.insAt, if_neg hne_s, Option.getD_none]
                  rw [show LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁))
                        (LC.basisInput S true) s =
                      LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂))
                        (LC.basisInput S true) s from ihs hs (by omega)]
              rw [if_neg hle, if_pos heq.le, LC.historyWith_succ P _ _ ht,
                LC.historyWith_succ P _ _ ht]
              simp only [LC.insOps, LC.insAt, if_pos hi, Option.getD_some, Matrix.add_mulVec,
                Matrix.mulVec_add, LC.runHist]
              rw [show LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₁))
                    (LC.basisInput S true) t =
                  LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i M₂))
                    (LC.basisInput S true) t from hsame]
            · have hgt : (i : ℕ) < t := by omega
              have hne : (⟨t, ht⟩ : Fin P.L) ≠ i := fun h => by
                have : t = (i : ℕ) := congrArg Fin.val h; omega
              rw [if_neg hle, if_neg (not_le.mpr hgt), LC.historyWith_succ P _ _ ht,
                LC.historyWith_succ P _ _ ht]
              simp only [LC.insOps, LC.insAt, if_neg hne, Option.getD_none, Matrix.mulVec_add,
                LC.runHist]
        · have hge : P.L ≤ t := not_lt.mp ht
          have hgt : ¬ (t ≤ (i : ℕ)) := by have := i.2; omega
          have hgt' : ¬ (t + 1 ≤ (i : ℕ)) := by omega
          simp only [LC.runHist]
          rw [LC.historyWith_succ_of_le P _ _ hge, LC.historyWith_succ_of_le P _ _ hge,
            LC.historyWith_succ_of_le P _ _ hge]
          simpa only [LC.runHist, if_neg hgt, if_neg hgt'] using ih
    rw [LC.runWith_def, LC.runWith_def, LC.runWith_def, hhist P.L,
      if_neg (not_le.mpr i.2), Matrix.mulVec_add]
  have hdecomp : ∀ θ : LC.Theta2 k,
      derivDU P S des HP.a (cs.lam / HP.β) p θ = f 0 θ + f 1 θ := by
    intro θ
    unfold derivDU derivDvU derivDVA_u
    simp only [f]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← Matrix.mulVec_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ((LC.rotGen S .zero (LC.gate2 θ.U) (LC.pauli H) ⊗ₖ (1 : CMatrix (LC.Lab2 k))) *
          LC.boxA2 S p 0 0 0 θ) = dA_h 0 H θ + dA_h 1 H θ := by
      simp only [dA_h, LC.rotGen, Fin.sum_univ_two, Matrix.add_kronecker, Matrix.add_mul]
    rw [hsplit]
    have hslot : LC.slotOp P (LC.Ref k) (dA_h 0 H θ + dA_h 1 H θ)
          (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) i =
        LC.slotOp P (LC.Ref k) (dA_h 0 H θ) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) i +
        LC.slotOp P (LC.Ref k) (dA_h 1 H θ) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) i := by
      ext ω' ω
      simp only [LC.slotOp_apply, Matrix.add_apply]
      split_ifs
      · cases ω'.2.2 i with
        | none => simp
        | some l => cases l with
          | inl a => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
          | inr b => cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
      · simp
    rw [hslot, hrun_add]
  have hcont_f : ∀ h₀ : Fin 2, Continuous (f h₀) := fun h₀ => by
    refine continuous_finsetSum _ fun H _ => ?_
    have hcont_dA : Continuous (dA_h h₀ H) := by
      have hU : Continuous fun θ : LC.Theta2 k => LC.gate2 θ.U h₀ := by
        fin_cases h₀
        · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
        · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
      have hU_ct : Continuous fun θ : LC.Theta2 k => (LC.gate2 θ.U h₀)ᴴ :=
        continuous_matrix fun a b => by
          simp only [Matrix.conjTranspose_apply]
          exact continuous_star.comp ((continuous_apply_apply b a).comp hU)
      have hprodU : Continuous fun θ : LC.Theta2 k =>
          LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ :=
        continuous_matrix fun a c => by
          simp only [Matrix.mul_apply]
          refine continuous_finsetSum _ fun b _ => ?_
          refine (continuous_finsetSum _ fun d _ =>
            ((continuous_apply_apply a d).comp hU).mul continuous_const).mul
            ((continuous_apply_apply b c).comp hU_ct)
      have hcore : Continuous fun θ : LC.Theta2 k =>
          (Complex.I * (LC.flowSign h₀ : ℂ)) •
            S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h₀ h₀ 1)
              (LC.gate2 θ.U h₀ * LC.pauli H * (LC.gate2 θ.U h₀)ᴴ) :=
        continuous_const.smul (continuous_matrix fun a b => by
          rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
          rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩
          · simp only [TC.Sectors.coreOp_apply_lvl_lvl]
            exact continuous_const.mul (continuous_const.mul
              ((continuous_apply_apply da db).comp hprodU))
          · simp only [TC.Sectors.coreOp_apply_unusedLvl_right]; exact continuous_const
          · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const
          · simp only [TC.Sectors.coreOp_apply_unusedLvl_left]; exact continuous_const)
      exact continuous_matrix fun a c => by
        simp only [dA_h, Matrix.mul_apply, Matrix.kroneckerMap_apply]
        exact continuous_finsetSum _ fun b _ =>
          (((continuous_apply_apply a.1 b.1).comp hcore).mul continuous_const).mul
            ((continuous_apply_apply b c).comp (LC.continuous_boxA2 S p 0 0 0))
    have hcont_runWith_insAt : ∀ (i : Fin P.L)
        (E : LC.Theta2 k → CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
        Continuous E →
        Continuous fun θ => LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (E θ)) (LC.basisInput S true) := by
      intro i E hE
      have hhist : ∀ t : ℕ, Continuous fun θ =>
          LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)))
            (LC.basisInput S true) t := by
        intro t
        induction t with
        | zero => exact continuous_const
        | succ t ih =>
          by_cases ht : t < P.L
          · simp_rw [LC.historyWith_succ P _ _ ht]
            have hstep : Continuous fun θ =>
                LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)) ⟨t, ht⟩ := by
              by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
              · simpa only [LC.insOps, LC.insAt, if_pos hti, Option.getD_some] using hE
              · simp only [LC.insOps, LC.insAt, if_neg hti, Option.getD_none]
                refine continuous_matrix fun ω' ω => ?_
                simp only [LC.slotOp_apply]
                split_ifs
                · cases ω'.2.2 ⟨t, ht⟩ with
                  | none => exact continuous_const
                  | some l => cases l with
                    | inl a =>
                      cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                      · exact (continuous_apply_apply (ω'.1.1, a) ω.1.1).comp
                          (LC.continuous_boxA2 S p 0 0 0)
                      · exact continuous_const
                    | inr b =>
                      cases hp' : P.pattern ⟨t, ht⟩ <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                      · exact continuous_const
                      · exact (continuous_apply_apply (ω'.1.1, b) ω.1.1).comp
                          (LC.continuous_boxB2 S)
                · exact continuous_const
            have hmv : Continuous fun θ =>
                LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.insAt P i (E θ)) ⟨t, ht⟩ *ᵥ
                  LC.historyWith P (LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                    (LC.insAt P i (E θ))) (LC.basisInput S true) t :=
              continuous_pi fun ω => by
                simp only [Matrix.mulVec, dotProduct]
                exact continuous_finsetSum _ fun ω' _ =>
                  ((continuous_apply_apply ω ω').comp hstep).mul ((continuous_apply ω').comp ih)
            exact continuous_pi fun ω => by
              simp only [Matrix.mulVec, dotProduct]
              exact continuous_finsetSum _ fun ω' _ =>
                continuous_const.mul ((continuous_apply ω').comp hmv)
          · simp_rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
            exact ih
      exact continuous_pi fun ω => by
        simp only [LC.runWith_def, Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun ω' _ =>
          continuous_const.mul ((continuous_apply ω').comp (hhist P.L))
    have hcont_sum : Continuous fun θ => ∑ i : Fin P.L,
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (LC.slotOp P (LC.Ref k) (dA_h h₀ H θ) 0 i))
          (LC.basisInput S true) :=
      continuous_finsetSum _ fun i _ =>
        hcont_runWith_insAt i _
          (continuous_matrix fun ω' ω => by
            simp only [LC.slotOp_apply]
            split_ifs
            · cases ω'.2.2 i with
              | none => exact continuous_const
              | some l => cases l with
                | inl a =>
                  cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp']
                  · exact (continuous_apply_apply (ω'.1.1, a) ω.1.1).comp hcont_dA
                  · exact continuous_const
                | inr b =>
                  cases hp' : P.pattern i <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hp'] <;>
                    exact continuous_const
            · exact continuous_const)
    exact continuous_pi fun ω => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun ω' _ =>
        continuous_const.mul ((continuous_apply ω').comp hcont_sum)
  have hint_f : ∀ h₀ : Fin 2, Integrable (fun θ => ∑ ω, ‖f h₀ θ ω‖ ^ 2) (LC.haar2 k) := fun h₀ =>
    (continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp (hcont_f h₀)).norm).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : Integrable (fun θ => ∑ ω, ‖derivDU P S des HP.a (cs.lam / HP.β) p θ ω‖ ^ 2)
      (LC.haar2 k) := by
    have hcont : Continuous fun θ => derivDU P S des HP.a (cs.lam / HP.β) p θ := by
      have : derivDU P S des HP.a (cs.lam / HP.β) p = fun θ => f 0 θ + f 1 θ := funext hdecomp
      rw [this]; exact (hcont_f 0).add (hcont_f 1)
    exact (continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp hcont).norm).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ θ : LC.Theta2 k,
      ∑ ω, ‖derivDU P S des HP.a (cs.lam / HP.β) p θ ω‖ ^ 2 ≤
        2 * (∑ ω, ‖f 0 θ ω‖ ^ 2) + 2 * (∑ ω, ‖f 1 θ ω‖ ^ 2) := by
    intro θ
    rw [hdecomp θ]
    calc ∑ ω, ‖(f 0 θ + f 1 θ) ω‖ ^ 2
        ≤ ∑ ω, (2 * ‖f 0 θ ω‖ ^ 2 + 2 * ‖f 1 θ ω‖ ^ 2) := Finset.sum_le_sum fun ω _ => by
          rw [Pi.add_apply]
          have h1 := norm_add_le (f 0 θ ω) (f 1 θ ω)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖f 0 θ ω‖ - ‖f 1 θ ω‖)]
      _ = 2 * (∑ ω, ‖f 0 θ ω‖ ^ 2) + 2 * (∑ ω, ‖f 1 θ ω‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := integral_mono hint (((hint_f 0).const_mul 2).add ((hint_f 1).const_mul 2)) hpt
  dsimp only [Pi.add_apply] at h1
  rw [integral_add ((hint_f 0).const_mul 2) ((hint_f 1).const_mul 2), integral_const_mul,
    integral_const_mul] at h1
  have h0 := derivU_h_sq_le P S des HP hk hc hlam hp 0
  have h2 := derivU_h_sq_le P S des HP hk hc hlam hp 1
  have hpos : 0 ≤ HP.β * HP.b ^ 2 / cs.lam ^ 3 :=
    div_nonneg (mul_nonneg HP.β_pos.le (sq_nonneg HP.b)) (pow_nonneg cs.lam_pos.le 3)
  calc ∫ θ, ∑ ω, ‖derivDU P S des HP.a (cs.lam / HP.β) p θ ω‖ ^ 2 ∂(LC.haar2 k)
      ≤ 2 * (10 ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2)) +
          2 * (10 ^ 31 / cs.lam ^ 3 * (HP.β * HP.b ^ 2)) := by linarith
    _ = (4 * 10 ^ 31) * (HP.β * HP.b ^ 2 / cs.lam ^ 3) := by ring
    _ ≤ 10 ^ 32 * (HP.β * HP.b ^ 2 / cs.lam ^ 3) :=
        mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ = 10 ^ 32 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) := by ring

/-- **`derivU_le`** (plan §5.4, `[H27](a)`):
`‖𝒟_U v_second‖₂ ≤ (10¹⁶ / λ²) (b √β)`. Matches `LC.WeightData.DU` and `LC.L2 (LC.haar2 k)`
definitionally. -/
theorem derivU_le (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (∫ θ, ∑ ω, ‖derivDU P S des HP.a (cs.lam / HP.β) p θ ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (10 : ℝ) ^ 16 / cs.lam ^ 2 * (HP.b * Real.sqrt HP.β) := by
  refine (Real.sqrt_le_sqrt (derivU_sq_le P S des HP hk hc hlam hp)).trans ?_
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hlam1 : cs.lam ≤ 1 := by linarith
  have hβ0 : 0 ≤ HP.β := HP.β_pos.le
  have hb0 : 0 ≤ HP.b := HP.b_pos.le
  have hpow : (10 : ℝ) ^ 32 / cs.lam ^ 3 * (HP.β * HP.b ^ 2) ≤
      ((10 : ℝ) ^ 16 / cs.lam ^ 2 * (HP.b * Real.sqrt HP.β)) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hβ0]
    have h1 : (10 : ℝ) ^ 32 = ((10 : ℝ) ^ 16) ^ 2 := by norm_num
    rw [h1]
    have h2 : 1 / cs.lam ^ 3 ≤ 1 / (cs.lam ^ 2) ^ 2 := by
      have hp3 : 0 < cs.lam ^ 3 := pow_pos hlam0 3
      have hp4 : 0 < (cs.lam ^ 2) ^ 2 := pow_pos (pow_pos hlam0 2) 2
      rw [div_le_div_iff₀ hp3 hp4]
      nlinarith [pow_nonneg hlam0.le 3]
    calc ((10 : ℝ) ^ 16) ^ 2 / cs.lam ^ 3 * (HP.β * HP.b ^ 2)
        = ((10 : ℝ) ^ 16) ^ 2 * (HP.b ^ 2 * HP.β) * (1 / cs.lam ^ 3) := by ring
      _ ≤ ((10 : ℝ) ^ 16) ^ 2 * (HP.b ^ 2 * HP.β) * (1 / (cs.lam ^ 2) ^ 2) := by
          gcongr
      _ = ((10 : ℝ) ^ 16) ^ 2 / (cs.lam ^ 2) ^ 2 * (HP.b ^ 2 * HP.β) := by ring
  exact (Real.sqrt_le_sqrt hpow).trans_eq (Real.sqrt_sq (by positivity))

end DerivU

end

end Indefinite.LApp
