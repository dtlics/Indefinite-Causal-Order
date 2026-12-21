import Indefinite.LAppFixedWeights
import Indefinite.TCLowerProps

/-!
# Fixed-error query-complexity lower bound (`LAppFixedBound`)

Fourth and final module of the fixed-error track (Tier C outline Part 5.9, row
`LAppFixedBound`; lower-bound appendix outline §1.C, §2.C, §5.6, claim `[X4]`, TD-35).  Combines the
fixed-error ordered-mass lower bound `[X2b]` (`fixed_ordered_mass_of_ready`) with the weight upper
bound `[X3]` (`fixed_ordered_mass_le_of_ready`) from `LAppFixedWeights` to prove
`TC.FixedErrorStatement` conditional on `PortBound` and `PortBoundTwoSided`.

**Paper.**
* Appendix B (`sections/force.tex`), subsection `sec:completion` (lines 447–459): for any margin
  `μ ∈ (0, 1/2)` and error `ε ≤ 1/2 - μ`, keep `m = q`, set `p = 1`, omit the output rotations,
  and take hidden blocks from `U(n + ⌈ρ n⌉)`.  The overlap argument forces the backward mass
  bounded below in some order, while the fresh later half and weighted reference test bound it by
  `O(q / n²)` in both orders for `q ≤ c n²`, proving `Ω_μ(n²)`.
* Appendix C (`sections/locations.tex`), subsection `app:fixed` (lines 286–307, `[X4]`): both parts
  of the inverse split yield `O(q / N)` (total `≤ 12 q / N`), contradicting the ordered-mass lower
  bound (`eq:orderedmass`, second setting, lines 274–285) for sufficiently small `c`.

**Plan.**  Tier C outline Part 3.5 (`FixedErrorStatement`), Part 5.9 (row
`LAppFixedBound`: imports `LAppFixedWeights`, `TCLowerProps`), Part 5.12 (`TCFinal` invokes
`LApp.fixedError_of_portBound PBT.portBound PBT.portBoundTwoSided`), R20, R21, P45, TD-35;
lower-bound appendix outline §1.C `[X4]`, §2.C `[X4]`, §5.6, FL25.

## Contents

* **Threshold constant:** `fixedBoundC fp = min (fixedMiddleC fp) (fixedMaxC fp) / 2 > 0`, with
  `fixedBoundC fp ≤ fixedMiddleC fp` (so `[X2]` and `[X3]` apply for `q ≤ fixedBoundC fp · 4^k`)
  and `fixedBoundC fp < fixedMaxC fp = fixedMassC fp / 12` (so `12 · fixedBoundC fp < fixedMassC fp`,
  yielding the strict inequality `c · 4^k < q` in `TC.FixedErrorStatement`).
* **Contraction helper:** `fixed_mass_ops_norm_le` verifies `‖D_op t‖ ≤ 1` and `‖E_op t‖ ≤ 1`
  for the operator pairs `{(D_Y, 1), (D_X, D_Z)}` produced by `fixed_ordered_mass_of_ready`.
* **`[X4]` protocol and tree bounds:** `fixed_protocol_budget_ge_of_ready`,
  `fixed_protocol_budget_gt_of_ready`, `fixed_protocol_budget_gt_of_error`,
  `fixed_protocol_budget_gt`, `fixed_protocol_error_gt_of_ready`, `fixed_tree_budget_gt`.
* **Consumer interface (`TCFinal`, `LCPairs`):**
  `fixedError_of_portBound (hPB : PortBound) (hPB2 : PortBoundTwoSided) : TC.FixedErrorStatement`.

## Proof routes

* `fixed_protocol_budget_ge_of_ready`: argue by contradiction from
  `(q : ℝ) < min (fixedMiddleC fp) (fixedMaxC fp) * (4 : ℝ) ^ k`.  This implies both
  `hq_mid : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k` and
  `hq_max : (q : ℝ) < fixedMaxC fp * (4 : ℝ) ^ k`.  Invoke `fixed_ordered_mass_of_ready` to obtain
  `π, D_op, E_op, hpair, hlow`; extract `hD, hE` by `fixed_mass_ops_norm_le`; invoke
  `fixed_ordered_mass_le_of_ready` to obtain `hup : mass ≤ 12 * (q : ℝ) / (4 : ℝ) ^ k`.  From
  `hlow.trans hup`, `fixedMaxC_eq`, and `fixedMassC`, `4^k > 0` gives
  `fixedMaxC fp * (4 : ℝ) ^ k ≤ (q : ℝ)`, contradicting `hq_max`.  Note that `q = 0` needs no
  separate case.
* `fixed_protocol_budget_gt_of_ready`: compare `fixedBoundC fp < min (fixedMiddleC fp) (fixedMaxC fp)`
  (since the minimum is positive) using `4^k > 0`, and chain with
  `fixed_protocol_budget_ge_of_ready`.
* `fixed_protocol_budget_gt_of_error` and `fixed_protocol_budget_gt`: obtain `n₀ ≥ fp.nScore` and
  `hready` from `exists_fixedMiddle_threshold fp (fixedBeta_pos fp)` and apply
  `fixed_protocol_budget_gt_of_ready` (using `fun _ => hErr _ _ _ _` for `P.ErrLE ε`).
* `fixed_protocol_error_gt_of_ready`: contrapositive of `fixed_protocol_budget_gt_of_ready` at
  `ε = 1 / 2 - fp.μ`.
* `fixed_tree_budget_gt`: take `n₀` from `fixed_protocol_budget_gt`; compile `tree` without padding
  via `fixed_compile_tree tree htree` to obtain `P` with `P.Alternating q` (hence `P.CountLE q q`
  by `TC.Protocol.Alternating.countLE`) and `P.ErrLE (1 / 2 - fp.μ)`, and apply the protocol bound
  to `S := TC.Sectors.std hD`.
* `fixedError_of_portBound`: given `μ` with `0 < μ` and `μ < 1 / 2`, set
  `fp := FixedParams.ofMargin hμ0 hμ1` (with `fp.μ = μ` by `FixedParams.ofMargin_μ`), apply
  `fixed_tree_budget_gt hPB hPB2 fp`, and return `fixedBoundC fp` (`fixedBoundC_pos fp`) and `n₀`.
-/

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp
noncomputable section

/-! ### Fixed-error query-budget constant (`[X4]`) -/

section Constants

/-- Fixed-error query-budget constant `min (fixedMiddleC fp) (fixedMaxC fp) / 2` for `[X4]`:
at most `fixedMiddleC fp` (so `[X2]` and `[X3]` apply whenever `q ≤ fixedBoundC fp · 4^k`) and
strictly below `fixedMaxC fp = Δ² ρ⁶ / (768 h₀⁴)` (giving strict inequality `c · 4^k < q` in
`TC.FixedErrorStatement`). -/
def fixedBoundC (fp : FixedParams) : ℝ :=
  min (fixedMiddleC fp) (fixedMaxC fp) / 2

theorem fixedBoundC_pos (fp : FixedParams) : 0 < fixedBoundC fp := by
  unfold fixedBoundC
  exact div_pos (lt_min (fixedMiddleC_pos fp) (fixedMaxC_pos fp)) two_pos

theorem fixedBoundC_lt_min (fp : FixedParams) :
    fixedBoundC fp < min (fixedMiddleC fp) (fixedMaxC fp) := by
  unfold fixedBoundC
  have h := lt_min (fixedMiddleC_pos fp) (fixedMaxC_pos fp)
  linarith

theorem fixedBoundC_le_fixedMiddleC (fp : FixedParams) : fixedBoundC fp ≤ fixedMiddleC fp :=
  (fixedBoundC_lt_min fp).le.trans (min_le_left _ _)

theorem fixedBoundC_lt_fixedMaxC (fp : FixedParams) : fixedBoundC fp < fixedMaxC fp :=
  (fixedBoundC_lt_min fp).trans_le (min_le_right _ _)

theorem twelve_mul_fixedBoundC_lt_fixedMassC (fp : FixedParams) :
    12 * fixedBoundC fp < fixedMassC fp := by
  have h : fixedBoundC fp < fixedMassC fp / 12 := by
    simpa only [fixedMaxC] using fixedBoundC_lt_fixedMaxC fp
  linarith

/-- Each operator pair `{(D_Y, 1), (D_X, D_Z)}` produced by `fixed_ordered_mass_of_ready` consists
of pointwise L2-operator contractions. -/
theorem fixed_mass_ops_norm_le (fp : FixedParams) {k : ℕ} {π : Bool}
    {D_op E_op : FixedHidden fp k → CMatrix (TC.Dat k)}
    (hpair : (π = true ∧ D_op = (fun t => TC.defect t.2.1) ∧ E_op = fun _ => 1) ∨
      (π = false ∧ D_op = (fun t => TC.defect t.1) ∧ E_op = fun t => TC.defect t.2.2)) :
    (∀ t, ‖D_op t‖ ≤ 1) ∧ (∀ t, ‖E_op t‖ ≤ 1) := by
  rcases hpair with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨fun t => TC.norm_defect_le t.2.1, fun _ => TC.norm_one_le⟩
  · exact ⟨fun t => TC.norm_defect_le t.1, fun t => TC.norm_defect_le t.2.2⟩

end Constants

/-! ### `[X4]` Fixed-error contradiction (`[X3]` against `[X2b]`) -/

section Bound

/-- **`[X4]` ready-size protocol bound**: contradicting `fixed_ordered_mass_of_ready` (`≥ fixedMassC`)
against `fixed_ordered_mass_le_of_ready` (`≤ 12 q / 4^k`) yields
`min (fixedMiddleC fp) (fixedMaxC fp) · 4^k ≤ q`. -/
theorem fixed_protocol_budget_ge_of_ready (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} {ε : ℝ} (hP : P.CountLE q q) (hεm : ε ≤ 1 / 2 - fp.μ)
    (hε : ∀ t : FixedHidden fp k,
      P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
        (TC.krausOf_complete (fixedBoxA_iso fp S t))
        (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) :
    min (fixedMiddleC fp) (fixedMaxC fp) * (4 : ℝ) ^ k ≤ (q : ℝ) := by
  by_contra hlt
  push_neg at hlt
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hq_mid : (q : ℝ) ≤ fixedMiddleC fp * (4 : ℝ) ^ k :=
    hlt.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h4pos.le)
  have hq_max : (q : ℝ) < fixedMaxC fp * (4 : ℝ) ^ k :=
    hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) h4pos.le)
  obtain ⟨π, D_op, E_op, hpair, hlow⟩ :=
    fixed_ordered_mass_of_ready hPB hPB2 fp P S hready hP hq_mid hεm hε
  obtain ⟨hD, hE⟩ := fixed_mass_ops_norm_le fp hpair
  have hup := fixed_ordered_mass_le_of_ready hPB fp P S hready hP hq_mid π D_op E_op hD hE
  have hmass : fixedMassC fp ≤ 12 * (q : ℝ) / (4 : ℝ) ^ k := hlow.trans hup
  have hmass' : fixedMassC fp * (4 : ℝ) ^ k ≤ 12 * (q : ℝ) := (le_div_iff₀ h4pos).mp hmass
  have hge : fixedMaxC fp * (4 : ℝ) ^ k ≤ (q : ℝ) := by
    unfold fixedMaxC
    linarith
  linarith

/-- **`[X4]` strict ready-size protocol bound**: `fixedBoundC fp · 4^k < q`. -/
theorem fixed_protocol_budget_gt_of_ready (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} {ε : ℝ} (hP : P.CountLE q q) (hεm : ε ≤ 1 / 2 - fp.μ)
    (hε : ∀ t : FixedHidden fp k,
      P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
        (TC.krausOf_complete (fixedBoxA_iso fp S t))
        (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) :
    fixedBoundC fp * (4 : ℝ) ^ k < (q : ℝ) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  calc fixedBoundC fp * (4 : ℝ) ^ k
      < min (fixedMiddleC fp) (fixedMaxC fp) * (4 : ℝ) ^ k :=
        mul_lt_mul_of_pos_right (fixedBoundC_lt_min fp) h4pos
    _ ≤ (q : ℝ) := fixed_protocol_budget_ge_of_ready hPB hPB2 fp P S hready hP hεm hε

/-- **`[X4]` protocol bound with family-member error hypothesis (R21)** and existential threshold
`n₀ ≥ fp.nScore`. -/
theorem fixed_protocol_budget_gt_of_error (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
        (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {ε : ℝ}, P.CountLE q q → ε ≤ 1 / 2 - fp.μ →
          (∀ t : FixedHidden fp k,
            P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
              (TC.krausOf_complete (fixedBoxA_iso fp S t))
              (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ ε) →
          fixedBoundC fp * (4 : ℝ) ^ k < (q : ℝ) := by
  obtain ⟨n₀, hn₀, hready⟩ := exists_fixedMiddle_threshold fp (fixedBeta_pos fp)
  refine ⟨n₀, hn₀, ?_⟩
  intro k D _ P S hk q ε hP hεm hε
  exact fixed_protocol_budget_gt_of_ready hPB hPB2 fp P S (hready k hk) hP hεm hε

/-- **`[X4]` protocol bound from `P.ErrLE ε`**: every protocol with `P.CountLE q q` and error at
most `ε ≤ 1 / 2 - fp.μ` satisfies `fixedBoundC fp · 4^k < q` once `n₀ ≤ 2^k`. -/
theorem fixed_protocol_budget_gt (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ {k D : ℕ} [NeZero D] (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
        (S : TC.Sectors k D),
        n₀ ≤ 2 ^ k →
        ∀ {q : ℕ} {ε : ℝ}, P.CountLE q q → P.ErrLE ε → ε ≤ 1 / 2 - fp.μ →
          fixedBoundC fp * (4 : ℝ) ^ k < (q : ℝ) := by
  obtain ⟨n₀, hn₀, h⟩ := fixed_protocol_budget_gt_of_error hPB hPB2 fp
  refine ⟨n₀, hn₀, ?_⟩
  intro k D _ P S hk q ε hP hErr hεm
  exact h P S hk hP hεm fun _ => hErr _ _ _ _

/-- **Contrapositive of `[X4]`**: any protocol with `P.CountLE q q` and
`q ≤ fixedBoundC fp · 4^k` has error strictly exceeding `1 / 2 - fp.μ` on some member of the
fixed-error family. -/
theorem fixed_protocol_error_gt_of_ready (hPB : PortBound) (hPB2 : PortBoundTwoSided)
    (fp : FixedParams) {k D : ℕ} [NeZero D]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (hready : FixedMiddleReady fp (fixedBeta fp) k)
    {q : ℕ} (hP : P.CountLE q q) (hq : (q : ℝ) ≤ fixedBoundC fp * (4 : ℝ) ^ k) :
    ∃ t : FixedHidden fp k,
      1 / 2 - fp.μ <
        P.error (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
          (TC.krausOf_complete (fixedBoxA_iso fp S t))
          (TC.krausOf_complete (fixedBoxB_iso fp S t)) := by
  by_contra h
  push_neg at h
  have hgt := fixed_protocol_budget_gt_of_ready hPB hPB2 fp P S hready hP le_rfl h
  linarith

/-- **`[X4]` adaptive-tree bound for a fixed `fp : FixedParams`**: compiling a budget-`q` tree
without padding (`fixed_compile_tree`) onto `TC.Sectors.std hD` yields `fixedBoundC fp · 4^k < q`
whenever `n₀ ≤ 2^k` and `6 · 2^k ≤ D`. -/
theorem fixed_tree_budget_gt (hPB : PortBound) (hPB2 : PortBoundTwoSided) (fp : FixedParams) :
    ∃ n₀ : ℕ, fp.nScore ≤ n₀ ∧
      ∀ (k D : ℕ) [NeZero D], n₀ ≤ 2 ^ k → 6 * 2 ^ k ≤ D →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (tree : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)),
          (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            TC.simulationError tree A B hA hB ≤ 1 / 2 - fp.μ) →
          fixedBoundC fp * (4 : ℝ) ^ k < (q : ℝ) := by
  obtain ⟨n₀, hn₀, h⟩ := fixed_protocol_budget_gt hPB hPB2 fp
  refine ⟨n₀, hn₀, ?_⟩
  intro k D _ hk hD q M _ _ tree htree
  obtain ⟨P, hA, _, hErr⟩ := fixed_compile_tree tree htree
  exact h P (TC.Sectors.std hD) hk hA.countLE hErr le_rfl

/-- **Main consumer theorem (`[X4]`, `TCFinal`, `LCPairs`)**: `PortBound` and `PortBoundTwoSided`
imply `TC.FixedErrorStatement` (Appendix B `sec:completion`, Appendix C `app:fixed`, TD-35). -/
theorem fixedError_of_portBound (hPB : PortBound) (hPB2 : PortBoundTwoSided) :
    TC.FixedErrorStatement := by
  intro μ hμ0 hμ1
  let fp := FixedParams.ofMargin hμ0 hμ1
  obtain ⟨n₀, _, h⟩ := fixed_tree_budget_gt hPB hPB2 fp
  refine ⟨fixedBoundC fp, n₀, fixedBoundC_pos fp, ?_⟩
  intro k D _ hk hD q M _ _ tree htree
  exact h k D hk hD tree htree

end Bound

end
end Indefinite.LApp
