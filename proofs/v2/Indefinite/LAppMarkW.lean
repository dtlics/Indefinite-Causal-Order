import Indefinite.LAppMarkWA

/-!
# The `W` variation: `BL_prefix_le`, `outputW_le`, and `derivW_le` (`LAppMarkW`, `[H19]`)

Tier C module `LAppMarkW` (claim `[H19]` of the high range, Lemma 10).  It imports and re-exports
its self-contained first part `Indefinite.LAppMarkWA` (`markW_refEnvRegs`, `devOutRefEnv`, `markBW_r`,
`markBW`, `BL`, `BL_prefix_r`, `BL_prefix`, `markSign_cancel_slot`, `pauli_orth_slot_mark`,
`mark_le_ord_slot`, `BL_prefix_le`, `BL_le`, `outputW_le_L2_of_unitary`, `outputW_le`), and adds
the circuit-derivative bound `derivW_le` and combined norm bound `normW_le`.  Consumers
(`LAppLemma10`) import only this file.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:mark` ("Transfer from a mark to
an ordinary call", lines 277–304):
* Lines 277–285: `BL_prefix_le` and `outputW_le` (in `LAppMarkWA`).
* Lines 286–296: "The derivative can act before, after or at the mark `s`.  If it acts later, its
  fresh sign centers the derivative even for `L = I`.  Its generators on the fresh half are
  orthogonal across `L` with squared compression at most `p`.  The squared cost is
  `O(mp · pb / N)`.  If it is earlier, the sign at `s` makes the different choices of `s`
  orthogonal.  Tracing the fresh half separates the Paulis.  Replace the mark as before.  On the
  ordinary call the earlier derivative is the full derivative through `s`, since coincidence would
  require a mark.  Thus `(prefix)` and `(counts)` bound the cost by
  `O((p/N²) b ∑_L ‖∂_L v_first‖₂²)`, again `O(mp · pb / N)`.  Here `mp / N ≤ δ`."
* Lines 298–303: "Finally, if the derivative acts at `s` itself, subtract `i p/(1-p)` times
  `2 J_s(R) χ_s` on the unsampled ordinary outcome.  Their compressions agree, so each difference
  is centered.  The differences cost `O(pb)` squared by the same positive comparison.  The removed
  sum costs `O(p² b²)` by `(sumchi)`."

**Plan.**  Tier C outline Part 5.8 (row `LAppMarkW`: imports `LAppSumChi`,
`LAppMarkScore`, `LCResponse`, `LCHistory`; consumer `LAppLemma10`), Part 4 resolution R16
(`LAppMarkW` keeps only `[H19]`; `eq_phase` is `LCPhase`); lower-bound appendix outline claim `[H19]`
(Part 1.D and Part 2.D steps (1)–(5)) and §5.4 entry `LAppMarkW` (`BL`, `BL_prefix_le`,
`outputW_le`, `derivW_le`).

## Names (plan / paper → Lean)

| plan / paper | here / `LAppMarkWA` |
|---|---|
| `B_L` | `BL` (`LAppMarkWA`) |
| `BL_prefix_le` | `BL_prefix_le` (`LAppMarkWA`) |
| `outputW_le` | `outputW_le`, `outputW_le_L2_of_unitary` (`LAppMarkWA`) |
| `∂_{W, L} V_A`, `∂_{W, L} v_first`, `𝒟_W v_first` | `markDVA_w`, `markDvW`, `markDW` |
| `s < i` / `i < s` / `i = s` split | `markDW_gt`, `markDW_lt`, `markDW_eq`, `markDW_chiSub` |
| `derivW_le` (`[H19]` (5)) | `markDW_gt_sq_le`, `markDW_lt_sq_le`, `markDW_eq_sub_sq_le`, `markDW_chiSub_norm_le`, `derivW_pt_le`, `derivW_le` |
| `‖M_W w_first‖₂ + ‖𝒟_W v_first‖₂` | `normW_le_of_unitary`, `normW_le` |

## Conventions & Consumer Interface

* **Exact match with `LCWeights.WeightData`:** `markDVA_w S p L θ` matches `LC.dVA_w S p L θ`
  verbatim, `markDvW P S p L θ` matches `W.dvW L θ` verbatim (with `dVB = 0`), and
  `markDW P S des a p θ` matches `W.DW θ` verbatim (for the sampled `WeightData` built from `des`
  and `a`).
* **Consumer bridge for `LAppLemma10`:** `normW_le_of_unitary` takes any output-side unitary
  family `U : LC.Theta2 k → CMatrix (Fin 2 × Fin D)` (`∀ θ, (U θ)ᴴ * U θ = 1`), so passing
  `LC.wtCorrOut S false` bounds `W.normW ≤ (2600 / cs.lam) * √(HP.p * HP.b)` directly.
* **Small-`λ` threshold:** `cs.lam ≤ 1 / 768` (matching `LAppSumChi.sum_chi_le_countLE`).  All
  statements hold at edge cases `k = 0`, `P.L = 0`, `D = 0`, `P.countA = 0`.
* **No `eq_phase`:** per Tier C outline R16 and Part 5.8, `[H20]` (`eq_phase`) is owned by
  `LCPhase`.

## Proof routes

* `conjTranspose_markDVA_w_mul_markDVA_w`: expand `LC.boxA2_tau_zero`, `LC.branchA2`,
  `LC.flipWire`, `LC.rotGen`; `markProj k` restricts to `.mark f u v`, `W_{h+f}ᴴ W_{h+f} = 1`,
  `∑_v (L₁ᴴ L₂) v v = (L₁ᴴ L₂).trace = 2^k δ_{L₁, L₂}` (`LC.trace_pauli_mul`), and
  `∑_f (2 * 2^k)⁻¹ * p * 2^k = p`.
* `markDVA_w_centeredIns`: involution `.mark f u v ↦ .mark (f + 1) u v` flips
  `flowSign (h + (f + 1)) = -flowSign (h + f)` (same calculation as `LCPhase.phase_dVA_w_fairSignDeriv`).
* `markDvW_normSq_le`: `i₁ ≠ i₂` cross terms vanish by `LC.insertion_last` (`markDVA_w_centeredIns`);
  each diagonal term cancels after `i` (`LC.cancel_backwards` / `LC.postOp_isometry`,
  `LC.midOp_isometry`) and uses `conjTranspose_markDVA_w_mul_markDVA_w` (`≤ p ‖h_i‖² = p`).
* `markDW_gt_sq_le` (`s < i`): `suppLE_markBW` gives `SuppLT i` for `s < i`, so
  `LC.insertion_last` kills `i₁ ≠ i₂`.  Pull out `𝒲ᴴ` (`markW_devOut_conjTranspose_sum_mulVec_normSq_le`),
  cancel `r_{> i}` (`regKraus_complete`) and slots `> i` (`midOp i`, `slotOp`, `postOp`), note
  `markDVA_w` forces `r i = none`, apply `conjTranspose_markDVA_w_mul_markDVA_w` (exact
  orthogonality in `L` with factor `p`), apply `sum_BL_prefix_r_sq_le` at `t = i`, and sum over
  `i ∈ markSlotsA P` (`≤ HP.m`) and `L` (`4^k`) using `HP.mp_le` and `cs.δ_le_half`
  (`(17000 / λ) * (1 / 2) = 8500 / λ ≤ 11000 / λ`).
* `markDW_lt_sq_le` (`i < s`): `markSign_cancel_slot` kills `s₁ ≠ s₂` after cancelling slots `> s₂`.
  Pull out `𝒲ᴴ`, cancel `r_{> s}` and slots `> s`, note `markSignAt s` forces `r s = none`, apply
  `pauli_orth_slot_mark` (orthogonality across `L`) and `mark_le_ord_slot` (`2p/(1-p) ≤ 4p`).
  Apply `LC.prefix_ineq` at `τ₀ = s + 1` to `z_r t = devOut_{≤ s} r *ᵥ ∑_{j < t} runHist (insAt j ∂S_j) t`
  with test `o_s * Ji s r .ref` (noting `o_s` kills `j = s`), re-insert `devOut_{> s}` via
  `regKraus_complete`, and bound `∑_r ∑_{s, r s = none} ‖J_s(R) o_s (devOut r *ᵥ markDvW L)‖²` using
  `LAppCoherent.coherent_counts_J` at `K = 192`, `q = 1` (writing `markDvW L` as a coherent sum of
  `CoherentSummand.ofPostIns` for `rotGen_W ⊗ 1` composed with `mulPostOp (envRegOp i markProjRegA)`
  and total squared norm `≤ HP.m * HP.p` by `markDvW_normSq_le`).  Sum over `L` (`4^k` terms), use
  `HP.mp_le`, `cs.δ_le_half`, `HP.m_le_b_cube`, and `exp(-6 b) ≤ (64 b^6)⁻¹` to get `≤ (11000 / λ) p b`.
* `markDW_same_slot_centered`: entrywise at slot `s` on `h₁, h₂` blank at `s`: the mark term gives
  `i p ∑_h (-1)^h |0, h⟩⟨0, h| ⊗ J_s(R)(r)` (using `flowSign f * (-1)^{h+f} = (-1)^h`,
  `∑_{v₁, v₂} L v₁ v₂ L v₂ v₁ = Tr(L²) = 2^k`, `∑_f = 2`, `(2 * 2^k)⁻¹ * 2 * 2^k = 1`); the
  ordinary `χ_s` term has `(√2)⁻² * 2 = 1`, `c_ratio * (1 - p) = i p`, `G_{h+f} G_{h+f}† = 1`,
  `∑_v = 2^k`, `∑_f = 2`, giving the exact same expression.
* `markDW_eq_sub_sq_le`: pull out `𝒲ᴴ`, cancel `r_{> s₂}` and slots `> s₂` on cross terms `s₁ < s₂`
  via `markDW_same_slot_centered`, bound each diagonal term by `2 ‖A_{s, r}‖² + 2 ‖B_{s, r}‖²`:
  `A` gives `≤ (17000 / λ) p b` (as in `BL_prefix_le`), and `B` gives
  `≤ (2 p) * 4 * 12 * ∑ ⟨J_s⁺⟩_{o_s v_r} ≤ 96 p * (335 / λ) b = (32160 / λ) p b` by `Ji_sq_le`,
  `c_le`, `LAppSumChi.sum_JPlus_chi_le_rec`, and `LAppCounts.counts_JPlus`;
  `2 * 17000 + 2 * 16080 = 66160 ≤ 67000`.
* `markDW_chiSub_norm_le`: pull out `𝒲ᴴ`, note `|i p / (1 - p)| ≤ 2 p`, apply
  `LAppSumChi.sum_chi_le_countLE` (`≤ (1275 / λ) b`), and use `HP.p * HP.b ≤ cs.δ ≤ 1 / 2 ≤ 1`
  (`HP.pb_le`) so `p b ≤ √(p b)`.

Private helpers go in the namespace `Indefinite.LApp.LAppMarkWAux`.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### The `W`-variation derivative and its `s < i`, `i < s`, `i = s` split -/

section Defs

variable {k D : ℕ}

/-- Derivative of `boxA2 S p 0 0 0 θ` along `wFlow2 L` at `t = 0` (verbatim `LC.dVA_w`). -/
def markDVA_w (S : TC.Sectors k D) (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) :
    Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
  (LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) ⊗ₖ LC.markProj k) * LC.boxA2 S p 0 0 0 θ

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- `∂_{W, L} v_first(θ)` at `τ = 0` (matches `LCWeights.WeightData.dvW L θ` verbatim). -/
def markDvW (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ i : Fin P.L,
    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i))
      (LC.basisInput S false)

/-- **The weighted `W`-derivative `𝒟_W v_first(θ) = ∑_L B_L ∂_{W, L} v_first(θ)`** (matches
`LCWeights.WeightData.DW θ`). -/
def markDW (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ L : LC.PIdx k, LC.lift P (BL P des a L) *ᵥ markDvW P S p L θ

/-- The `s < i` part of `markDW` (derivative strictly after the mark `s`). -/
def markDW_gt (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ i : Fin P.L,
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => (s : ℕ) < i),
      ∑ L : LC.PIdx k,
        LC.lift P (markBW P des a L s) *ᵥ
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i))
            (LC.basisInput S false)

/-- The `i < s` part of `markDW` (derivative strictly before the mark `s`). -/
def markDW_lt (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ s : Fin P.L,
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < s),
      ∑ L : LC.PIdx k,
        LC.lift P (markBW P des a L s) *ᵥ
          LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i))
            (LC.basisInput S false)

/-- The `i = s` part of `markDW` (derivative at the mark `s` itself). -/
def markDW_eq (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ s : Fin P.L,
    ∑ L : LC.PIdx k,
      LC.lift P (markBW P des a L s) *ᵥ
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P s (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s))
          (LC.basisInput S false)

/-- The subtracted `χ_s` term in the `i = s` piece:
`i (p / (1 - p)) 𝒲ᴴ (∑_{s at A, r s = none} 2 J_s(R)(r) o_s χ_s(r))`. -/
def markDW_chiSub (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  (Complex.I * ((p / (1 - p) : ℝ) : ℂ)) •
    ∑ r : SampleSeq P.L des,
      (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          (2 : ℂ) • (Ji (LC.outRegs P S) des P.pattern a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ
              chiSample P (LC.Ref k) S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                (LC.basisInput S false) s r))

/-- Exact partition `𝒟_W v_first = DW_gt + DW_lt + DW_eq`. -/
theorem markDW_eq_add (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) :
    markDW P S des a p θ =
      markDW_gt P S des a p θ + markDW_lt P S des a p θ + markDW_eq P S des a p θ := by
  let f : Fin P.L → Fin P.L → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ := fun s i =>
    ∑ L : LC.PIdx k,
      LC.lift P (markBW P des a L s) *ᵥ
        LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i))
          (LC.basisInput S false)
  have hlift_sum : ∀ (t : Finset (Fin P.L))
      (X : Fin P.L → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ s ∈ t, X s) = ∑ s ∈ t, LC.lift P (X s) := by
    intro t X
    classical
    induction t using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert s t hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, LC.lift_add, ih]
  have hL : markDW P S des a p θ = ∑ s : Fin P.L, ∑ i : Fin P.L, f s i := by
    unfold markDW BL markDvW
    simp_rw [hlift_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Finset.sum_comm
  have hsplit : ∀ s : Fin P.L,
      ∑ i : Fin P.L, f s i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (s : ℕ) < i), f s i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < s), f s i) + f s s := by
    intro s
    have hpt : ∀ i : Fin P.L,
        f s i =
          (if (s : ℕ) < i then f s i else 0) +
          (if (i : ℕ) < s then f s i else 0) +
          (if i = s then f s i else 0) := by
      intro i
      rcases lt_trichotomy (s : ℕ) (i : ℕ) with h | h | h
      · have hne : i ≠ s := fun he => by subst he; omega
        simp [h, not_lt.mpr h.le, hne]
      · have he : i = s := Fin.ext h.symm
        subst he; simp
      · have hne : i ≠ s := fun he => by subst he; omega
        simp [h, not_lt.mpr h.le, hne]
    rw [Finset.sum_congr rfl fun i _ => hpt i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_filter]
      · rw [Finset.sum_filter]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hL]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hgt : markDW_gt P S des a p θ =
      ∑ s : Fin P.L, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (s : ℕ) < i), f s i := by
    unfold markDW_gt
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hgt]
  rfl

end Defs

/-! ### Properties of `markDVA_w` and `markDvW` -/

namespace LAppMarkWAux

variable {k D : ℕ}

theorem flowSign_add (h f : Fin 2) : LC.flowSign (h + f) = LC.flowSign h * LC.flowSign f := by
  fin_cases h <;> fin_cases f <;> simp [LC.flowSign]

theorem star_amp2_mul_amp2 (k : ℕ) : star (LC.amp2 k) * LC.amp2 k = (2 * (2 ^ k : ℂ))⁻¹ := by
  have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
  have hst : star (LC.amp2 k) = LC.amp2 k := by simp [LC.amp2]
  rw [hst, LC.amp2, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast; rfl

theorem star_ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

theorem fin2_add_cancel_right (h h' f : Fin 2) : h + f = h' + f ↔ h = h' := by
  revert h h' f; decide

private theorem lift_zero (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) :
    LC.lift P (0 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
  ext ω₁ ω₂; simp [LC.lift]

private theorem insOps_insAt_self
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (i : Fin P.L)
    (E : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))) :
    LC.insOps P VA VB (LC.insAt P i E) i = E := by
  simp [LC.insOps, LC.insAt]

private theorem insOps_insAt_ne
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {i j : Fin P.L} (h : j ≠ i)
    (E : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))) :
    LC.insOps P VA VB (LC.insAt P i E) j = LC.slotOp P (LC.Ref k) VA VB j := by
  simp [LC.insOps, LC.insAt, h]

private theorem sum_omega (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (f : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, f ω = ∑ x : Fin D, ∑ m : P.Mem, ∑ r : LC.Ref k,
      ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), f ((x, m), r, κ) := by
  rw [Fintype.sum_prod_type (f := f)]
  trans ∑ xm : Fin D × P.Mem, ∑ r : LC.Ref k,
      ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), f (xm, r, κ)
  · exact Finset.sum_congr rfl fun xm _ => Fintype.sum_prod_type (f := fun q => f (xm, q))
  · exact Fintype.sum_prod_type (f := fun xm => ∑ r, ∑ κ, f (xm, r, κ))

theorem sum_single_diag {α : Type*} [Fintype α] [DecidableEq α] :
    ∑ u : α, (Matrix.single u u (1 : ℂ) : CMatrix α) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp [eq_comm]
  · intro u _ hu; rw [if_neg]; rintro ⟨rfl, _⟩; exact hu rfl
  · intro h; exact (h (Finset.mem_univ i)).elim

theorem conjTranspose_mul_eq_sum_krausOf {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    (A B : Matrix (m × l) n ℂ) :
    Aᴴ * B = ∑ c : l, (TC.krausOf A c)ᴴ * TC.krausOf B c := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, TC.krausOf_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem krausOf_boxA2_tau_zero (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    TC.krausOf (LC.boxA2 S p 0 0 0 θ) l = LC.branchA2 S p θ l := by
  rw [LC.boxA2_tau_zero]; rfl

theorem krausOf_markDVA_w (S : TC.Sectors k D) (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k)
    (l : LC.Lab2 k) :
    TC.krausOf (markDVA_w S p L θ) l =
      if l.isMark then LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) * LC.branchA2 S p θ l else 0 := by
  ext x y
  rw [TC.krausOf_apply, markDVA_w, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, LC.markProj, Matrix.diagonal_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single l]
  · by_cases hl : l.isMark
    · simp only [hl, ↓reduceIte, mul_one, ← TC.krausOf_apply (LC.boxA2 S p 0 0 0 θ),
        krausOf_boxA2_tau_zero, Matrix.mul_apply]
    · simp [hl]
  · intro l' _ hl'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hl']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rotGen_mul_branchA2_mark (S : TC.Sectors k D) (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k)
    (f : Fin 2) (u v : TC.Dat k) :
    LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) * LC.branchA2 S p θ (.mark f u v) =
      (LC.amp2 k * (Real.sqrt p : ℂ)) • ∑ h : Fin 2,
        S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
          ((Complex.I * (LC.flowSign (h + f) : ℂ)) •
            (LC.gate2 θ.W (h + f) * LC.pauli L * Matrix.single v u 1)) := by
  simp only [LC.branchA2, smul_smul, Matrix.mul_smul]
  congr 1
  rw [LC.rotGen, LC.flipWire, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h + f)]
  · rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]
    have hmul : (LC.gate2 θ.W (h + f) * LC.pauli L * (LC.gate2 θ.W (h + f))ᴴ) *
        (LC.gate2 θ.W (h + f) * Matrix.single v u 1 * (1 : Fin 2 → CMatrix (TC.Dat k)) h) =
        LC.gate2 θ.W (h + f) * LC.pauli L * Matrix.single v u 1 := by
      simp only [Pi.one_apply, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (LC.gate2 θ.W (h + f))ᴴ, LC.conjTranspose_gate2_mul θ.W (h + f),
        Matrix.one_mul]
    rw [hmul, TC.Sectors.coreOp_smul_right]
  · intro h' _ hh'
    rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ hh', TC.Sectors.coreOp_zero_mid, smul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem branchA2_mark_eq (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (f : Fin 2) (u v : TC.Dat k) :
    LC.branchA2 S p θ (.mark f u v) =
      (LC.amp2 k * (Real.sqrt p : ℂ)) • ∑ h : Fin 2,
        S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
          (LC.gate2 θ.W (h + f) * Matrix.single v u 1) := by
  simp only [LC.branchA2, smul_smul, LC.flipWire, Pi.one_apply, Matrix.mul_one]

theorem sum_mark_coreOp_adj_mul (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (f : Fin 2) (u v u' v' : TC.Dat k) (c₁ c₂ : Fin 2 → ℂ) (K₁ K₂ : CMatrix (TC.Dat k)) :
    (∑ h : Fin 2, S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
        (c₁ (h + f) • (LC.gate2 θ.W (h + f) * K₁ * Matrix.single v u 1)))ᴴ *
      (∑ h : Fin 2, S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
        (c₂ (h + f) • (LC.gate2 θ.W (h + f) * K₂ * Matrix.single v' u' 1))) =
      ∑ h : Fin 2, (star (c₁ (h + f)) * c₂ (h + f) * (K₁ᴴ * K₂) v v') •
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u' 1) := by
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single h]
  · rw [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      star_one, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, mul_one]
    have hdat : (c₁ (h + f) • (LC.gate2 θ.W (h + f) * K₁ * Matrix.single v u 1))ᴴ *
        (c₂ (h + f) • (LC.gate2 θ.W (h + f) * K₂ * Matrix.single v' u' 1)) =
        (star (c₁ (h + f)) * c₂ (h + f) * (K₁ᴴ * K₂) v v') • Matrix.single u u' 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
      have hmid : Matrix.single u v (1 : ℂ) * K₁ᴴ * (LC.gate2 θ.W (h + f))ᴴ *
          (LC.gate2 θ.W (h + f) * K₂ * Matrix.single v' u' (1 : ℂ)) =
          (K₁ᴴ * K₂) v v' • Matrix.single u u' (1 : ℂ) := by
        calc Matrix.single u v (1 : ℂ) * K₁ᴴ * (LC.gate2 θ.W (h + f))ᴴ *
                (LC.gate2 θ.W (h + f) * K₂ * Matrix.single v' u' (1 : ℂ))
            = Matrix.single u v (1 : ℂ) * (K₁ᴴ * ((LC.gate2 θ.W (h + f))ᴴ *
                LC.gate2 θ.W (h + f)) * K₂) * Matrix.single v' u' (1 : ℂ) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.single u v (1 : ℂ) * (K₁ᴴ * K₂) * Matrix.single v' u' (1 : ℂ) := by
                rw [LC.conjTranspose_gate2_mul θ.W (h + f), Matrix.mul_one]
          _ = (K₁ᴴ * K₂) v v' • Matrix.single u u' (1 : ℂ) := by
                ext a b
                simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
                rw [Finset.sum_eq_single v']
                · rw [Finset.sum_eq_single v]
                  · by_cases ha : u = a <;> by_cases hb : u' = b <;> simp [ha, hb]
                  · intro x _ hx; simp [hx.symm]
                  · intro hv; exact (hv (Finset.mem_univ v)).elim
                · intro y _ hy; simp [hy.symm]
                · intro hv'; exact (hv' (Finset.mem_univ v')).elim
      simp only [← Matrix.mul_assoc] at hmid ⊢
      rw [hmid, smul_smul]
    rw [hdat, TC.Sectors.coreOp_smul_right]
  · intro h' _ hh'
    rw [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      star_one, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ (mt (fin2_add_cancel_right h h' f).mp (Ne.symm hh')),
      TC.Sectors.coreOp_zero_mid]
  · intro hh; exact (hh (Finset.mem_univ h)).elim

theorem slotOp_adj_mul_slotOp_of_pattern_false
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA₁ VA₂ : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (VB₁ VB₂ : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    {j : Fin P.L} (hj : P.pattern j = false) :
    (LC.slotOp P (LC.Ref k) VA₁ VB₁ j)ᴴ * LC.slotOp P (LC.Ref k) VA₂ VB₂ j =
      (((VA₁ᴴ * VA₂) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j := by
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  simp only [LC.blankProj, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  rw [Matrix.mul_apply, sum_omega P]
  simp only [Matrix.conjTranspose_apply, LC.slotOp_apply]
  by_cases hrest : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂
  · rcases hrest with ⟨rfl, rfl, rfl⟩
    by_cases hκ : κ₁ j = none
    · simp only [hκ, if_true, and_self, mul_one]
      have hcollapse : ∀ x' : Fin D,
          ∑ m' : P.Mem, ∑ r' : LC.Ref k, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            star (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
                (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA₁) (TC.krausOf VB₁) j l x' x₁
              else 0) *
            (if m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁ then
                (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA₂) (TC.krausOf VB₂) j l x' x₂
              else 0) =
          ∑ l : LC.Lab2 k, star (TC.krausOf VA₁ l x' x₁) * TC.krausOf VA₂ l x' x₂ := by
        intro x'
        rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single r₁]
          · simp only [true_and]
            let emb : Option (LC.Lab2 k ⊕ LC.Lab2 k) → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
              fun c => Function.update κ₁ j c
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun c₁ _ c₂ _ he => by
                have := congrFun he j; simpa [emb] using this)]
              have hterm : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                  star (if Function.update (emb c) j none = κ₁ then
                      (emb c j).elim 0 fun l => P.slotKraus (TC.krausOf VA₁) (TC.krausOf VB₁) j l x' x₁
                    else 0) *
                  (if Function.update (emb c) j none = κ₁ then
                      (emb c j).elim 0 fun l => P.slotKraus (TC.krausOf VA₂) (TC.krausOf VB₂) j l x' x₂
                    else 0) =
                  match c with
                  | some (Sum.inl l) => star (TC.krausOf VA₁ l x' x₁) * TC.krausOf VA₂ l x' x₂
                  | _ => 0 := by
                intro c
                have hupd : Function.update (emb c) j none = κ₁ := by
                  funext i; by_cases hi : i = j
                  · subst hi; simp [hκ]
                  · simp [emb, hi]
                simp only [hupd, if_true, emb, Function.update_self]
                cases c with
                | none => simp
                | some s => cases s with
                  | inl l => simp [TC.Protocol.slotKraus, hj, TC.Protocol.boxKraus_false_inl]
                  | inr l => simp [TC.Protocol.slotKraus, hj, TC.Protocol.boxKraus]
              simp_rw [hterm]
              rw [Fintype.sum_option, Fintype.sum_sum_type]
              simp
            · intro κ' _ hnot
              by_cases hupd : Function.update κ' j none = κ₁
              · exfalso; apply hnot
                refine Finset.mem_image.2 ⟨κ' j, Finset.mem_univ _, ?_⟩
                funext i; by_cases hi : i = j
                · subst hi; simp [emb]
                · simpa [emb, hi] using (congrFun hupd i).symm
              · simp [hupd]
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hm']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [show (VA₁ᴴ * VA₂) x₁ x₂ = ∑ x' : Fin D, ∑ l : LC.Lab2 k,
            star (TC.krausOf VA₁ l x' x₁) * TC.krausOf VA₂ l x' x₂ by
        rw [conjTranspose_mul_eq_sum_krausOf, Matrix.sum_apply]
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact Finset.sum_comm]
      exact Finset.sum_congr rfl fun x' _ => hcollapse x'
    · rw [if_neg hκ, mul_zero]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
      have hne : Function.update κ' j none ≠ κ₁ := fun h => hκ (by rw [← h, Function.update_self])
      simp [hne]
  · have hnot : ¬ (m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂) := hrest
    have hrhs0 : ((VA₁ᴴ * VA₂) x₁ x₂ * (if m₁ = m₂ then (1 : ℂ) else 0) *
        (if r₁ = r₂ ∧ κ₁ = κ₂ then 1 else 0)) * (if κ₂ j = none then 1 else 0) = 0 := by
      by_cases hm : m₁ = m₂
      · rw [if_neg (fun h => hnot ⟨hm, h⟩), mul_zero, zero_mul]
      · rw [if_neg hm, mul_zero, zero_mul, zero_mul]
    rw [hrhs0]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun κ' _ => ?_
    by_cases h1 : m' = m₁ ∧ r' = r₁ ∧ Function.update κ' j none = κ₁
    · have h2 : ¬ (m₁ = m₂ ∧ r₁ = r₂ ∧ κ₁ = κ₂) := hnot
      simp only [h1, h2, if_true, if_false, mul_zero]
    · simp [h1]

theorem slotOp_markDVA_w_of_pattern_true
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) {j : Fin P.L} (hj : P.pattern j = true) :
    LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) (0 : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) j = 0 := by
  ext ω₁ ω₂
  simp only [LC.slotOp_apply, Matrix.zero_apply]
  split_ifs
  · cases ω₁.2.2 j with
    | none => rfl
    | some c => cases c with
      | inl l => simp [TC.Protocol.slotKraus, hj, TC.Protocol.boxKraus]
      | inr l => simp [TC.Protocol.slotKraus, hj, TC.Protocol.boxKraus, TC.krausOf_apply]
  · rfl

theorem markDVA_w_slot_mulVec_apply
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) {s : Fin P.L} (hs : P.pattern s = false)
    (h : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (x : Fin D) (m : P.Mem) (r : LC.Ref k) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
    (f : Fin 2) (u v : TC.Dat k) :
    (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h)
      ((x, m), r, Function.update κ₀ s (some (Sum.inl (.mark f u v)))) =
    LC.amp2 k * (Real.sqrt p : ℂ) *
      ∑ h_in : Fin 2, ∑ d : TC.Dat k,
        (if x = S.lvl .bot (h_in + f) d then
          (Complex.I * (LC.flowSign (h_in + f) : ℂ)) *
            (LC.gate2 θ.W (h_in + f) * LC.pauli L) d v *
            h ((S.lvl .zero h_in u, m), r, Function.update κ₀ s none)
        else 0) := by
  rw [LC.slotOp_mulVec_apply]
  simp only [Function.update_self, Option.elim_some, TC.Protocol.slotKraus, hs,
    TC.Protocol.boxKraus_false_inl, krausOf_markDVA_w, LC.Lab2.isMark, if_true,
    rotGen_mul_branchA2_mark, Function.update_idem, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  simp_rw [mul_assoc (LC.amp2 k * (Real.sqrt p : ℂ)), Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine congrArg (fun t => LC.amp2 k * (Real.sqrt p : ℂ) * t)
    (Finset.sum_congr rfl fun h_in _ => ?_)
  have hterm : ∀ y : Fin D,
      S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h_in + f) h_in 1)
          ((Complex.I * (LC.flowSign (h_in + f) : ℂ)) •
            (LC.gate2 θ.W (h_in + f) * LC.pauli L * Matrix.single v u 1)) x y *
        h ((y, m), r, Function.update κ₀ s none) =
      if y = S.lvl .zero h_in u then
        ∑ d : TC.Dat k, if x = S.lvl .bot (h_in + f) d then
          (Complex.I * (LC.flowSign (h_in + f) : ℂ)) *
            (LC.gate2 θ.W (h_in + f) * LC.pauli L) d v *
            h ((S.lvl .zero h_in u, m), r, Function.update κ₀ s none)
        else 0
      else 0 := by
    intro y
    rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨jy, rfl⟩
    · rcases S.lvl_or_unusedLvl x with ⟨px, hx, dx, rfl⟩ | ⟨jx, rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.smul_apply,
          smul_eq_mul, S.lvl_inj]
        by_cases hpy : py = .zero ∧ hy = h_in ∧ uy = u
        · rcases hpy with ⟨rfl, rfl, rfl⟩
          simp only [and_self, if_true, mul_one, true_and]
          by_cases h1 : px = .bot <;> by_cases h2 : hx = hy + f
          · rcases h1 with rfl; rcases h2 with rfl
            simp only [and_self, if_true, one_mul]
            rw [Matrix.mul_apply, Finset.sum_eq_single v]
            · simp only [Matrix.single_apply, and_self, if_true, mul_one]
              rw [Finset.sum_eq_single dx]
              · simp
              · intro d _ hd; simp [hd.symm]
              · intro hd; exact (hd (Finset.mem_univ dx)).elim
            · intro v' _ hv'; simp [hv'.symm]
            · intro hv; exact (hv (Finset.mem_univ v)).elim
          · simp [h1, h2, Ne.symm h2]
          · simp [h1, Ne.symm h1]
          · simp [h1, Ne.symm h1]
        · have hne : ¬ (py = .zero ∧ hy = h_in ∧ uy = u) := hpy
          rw [if_neg hne]
          by_cases h1 : py = .zero
          · by_cases h2 : hy = h_in
            · have h3 : uy ≠ u := fun h3 => hne ⟨h1, h2, h3⟩
              simp only [h1, h2, h3, and_false, if_false, mul_zero, zero_mul]
              rw [Matrix.mul_apply]
              refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
                (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v' _ => ?_)))) _
              rw [Matrix.single_apply, if_neg (fun h => h3 h.2.symm), mul_zero]
            · simp [h1, h2, Ne.symm h2]
          · simp [h1, Ne.symm h1]
      · simp [TC.Sectors.coreOp_apply_unusedLvl_left, (S.lvl_ne_unusedLvl _ _ _ _).symm]
    · simp [TC.Sectors.coreOp_apply_unusedLvl_right, (S.lvl_ne_unusedLvl _ _ _ _).symm]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (S.lvl .zero h_in u)]
  · simp [Finset.mul_sum]
  · intro y _ hy; simp [hy]
  · intro hy; exact (hy (Finset.mem_univ _)).elim

theorem markDVA_w_slot_mulVec_of_not_mark
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) (s : Fin P.L)
    (h : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
    (hnm : ∀ f u v, ω.2.2 s ≠ some (Sum.inl (.mark f u v))) :
    (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h) ω = 0 := by
  rcases ω with ⟨⟨x, m⟩, r, κ⟩
  rw [LC.slotOp_mulVec_apply]
  cases hs : κ s with
  | none => rfl
  | some c => cases c with
    | inr l =>
      simp only [Option.elim_some, TC.Protocol.slotKraus]
      cases P.pattern s <;> simp [TC.Protocol.boxKraus, TC.krausOf_apply]
    | inl l =>
      simp only [Option.elim_some, TC.Protocol.slotKraus]
      cases P.pattern s with
      | true => simp [TC.Protocol.boxKraus]
      | false =>
        simp only [TC.Protocol.boxKraus_false_inl, krausOf_markDVA_w]
        cases l with
        | mark f u v => exact absurd hs (hnm f u v)
        | _ => simp [LC.Lab2.isMark]

/-- Explicit evaluation of `∑_L markBW_r s L r *ᵥ (∂_{W, L} S_s *ᵥ h)` (shared by
`markDW_same_slot_centered` and `markDW_eq_sub_sq_le`). -/
theorem sum_markBW_r_mul_dVA_w_slot_mulVec_apply
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) {s : Fin P.L}
    (hs : P.pattern s = false) (r : SampleSeq P.L des)
    (h : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (x : Fin D) (m : P.Mem) (r' : LC.Ref k) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
    (f : Fin 2) (u v : TC.Dat k) :
    (∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des a L s r) *ᵥ
        (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h))
      ((x, m), r', Function.update κ₀ s (some (Sum.inl (.mark f u v)))) =
    Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
      ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
        ∑ d : TC.Dat k,
          (if x = S.lvl .bot (h_in + f) d then
            LC.gate2 θ.W (h_in + f) d v *
              ∑ p₂ : LC.Ref k × TC.Dat k,
                LAppMarkWAAux.JRefU des P.pattern a s r (r', u) p₂ *
                  h ((S.lvl .zero h_in p₂.2, m), p₂.1, Function.update κ₀ s none)
          else 0) := by
  let ω := ((x, m), r', Function.update κ₀ s (some (Sum.inl (.mark f u v))))
  let emb : LC.Ref k × TC.Dat k × TC.Dat k → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) :=
    fun q => ((x, m), q.1, Function.update κ₀ s (some (Sum.inl (.mark f q.2.1 q.2.2))))
  have hsingle : ∀ L : LC.PIdx k,
      (LC.liftRun P (markBW_r P des a L s r) *ᵥ
        (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h)) ω =
      (4 ^ k : ℂ)⁻¹ * (LC.flowSign f : ℂ) *
        ∑ r₂ : LC.Ref k, ∑ u₂ : TC.Dat k, ∑ v₂ : TC.Dat k,
          LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) * (LC.pauli L)ᵀ v v₂ *
            (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h) (emb (r₂, u₂, v₂)) := by
    intro L
    rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des a L hs r, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun a _ b _ hab => by
        have hr : a.1 = b.1 := congrArg (fun q => q.2.1) hab
        have hss := congrFun (congrArg (fun q => q.2.2) hab) s
        simp only [emb, Function.update_self, Option.some.injEq, Sum.inl.injEq,
          LC.Lab2.mark.injEq, true_and] at hss
        rcases a with ⟨r₁, u₁, v₁⟩; rcases b with ⟨r₂, u₂, v₂⟩
        dsimp only at hr hss; subst hr; rcases hss with ⟨rfl, rfl⟩; rfl)]
      rw [Fintype.sum_prod_type (f := fun q : LC.Ref k × (TC.Dat k × TC.Dat k) => _)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Fintype.sum_prod_type (f := fun uv : TC.Dat k × TC.Dat k => _)]
      refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
      rw [LAppMarkWAAux.markOp, Matrix.of_apply, if_pos ⟨rfl, fun j hj => by simp [ω, emb, hj]⟩]
      simp only [ω, emb, Function.update_self, if_true]
      ring
    · intro ω' _ hnot
      by_cases hc : ω.1 = ω'.1 ∧ ∀ j : Fin P.L, j ≠ s → ω.2.2 j = ω'.2.2 j
      · cases hω's : ω'.2.2 s with
        | none => simp [LAppMarkWAAux.markOp, hc, ω, hω's]
        | some c => cases c with
          | inr _ => simp [LAppMarkWAAux.markOp, hc, ω, hω's]
          | inl l => cases l with
            | ord _ _ _ | bot | unused => simp [LAppMarkWAAux.markOp, hc, ω, hω's]
            | mark f₂ u₂ v₂ =>
              by_cases hf : f = f₂
              · subst hf
                exfalso; apply hnot
                refine Finset.mem_image.2 ⟨(ω'.2.1, u₂, v₂), Finset.mem_univ _, ?_⟩
                refine Prod.ext hc.1 (Prod.ext rfl (funext fun j => ?_))
                by_cases hj : j = s
                · subst hj; simp [emb, hω's]
                · simpa [emb, ω, hj] using hc.2 j hj
              · simp [LAppMarkWAAux.markOp, hc, ω, hω's, hf]
      · simp [LAppMarkWAAux.markOp, hc]
  rw [Finset.sum_apply]
  refine (Finset.sum_congr rfl fun L _ => hsingle L).trans ?_
  dsimp only [emb]
  simp_rw [markDVA_w_slot_mulVec_apply P S p _ θ hs]
  -- Swap ∑_L inside and contract ∑_{v₂} (W * L) d v₂ * L v₂ v = W d v
  have hcontract : ∀ (L : LC.PIdx k) (h_in : Fin 2) (d : TC.Dat k),
      ∑ v₂ : TC.Dat k, (LC.pauli L)ᵀ v v₂ *
          (LC.gate2 θ.W (h_in + f) * LC.pauli L) d v₂ =
        LC.gate2 θ.W (h_in + f) d v := by
    intro L h_in d
    calc ∑ v₂ : TC.Dat k, (LC.pauli L)ᵀ v v₂ * (LC.gate2 θ.W (h_in + f) * LC.pauli L) d v₂
        = ((LC.gate2 θ.W (h_in + f) * LC.pauli L) * LC.pauli L) d v := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun v₂ _ => by rw [Matrix.transpose_apply, mul_comm]
      _ = LC.gate2 θ.W (h_in + f) d v := by
            rw [Matrix.mul_assoc, LC.pauli_mul_self, Matrix.mul_one]
  calc ∑ L : LC.PIdx k, (4 ^ k : ℂ)⁻¹ * (LC.flowSign f : ℂ) *
          ∑ r₂, ∑ u₂, ∑ v₂,
            LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) * (LC.pauli L)ᵀ v v₂ *
              (LC.amp2 k * (Real.sqrt p : ℂ) *
                ∑ h_in : Fin 2, ∑ d : TC.Dat k,
                  if x = S.lvl .bot (h_in + f) d then
                    Complex.I * (LC.flowSign (h_in + f) : ℂ) *
                      (LC.gate2 θ.W (h_in + f) * LC.pauli L) d v₂ *
                      h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none)
                  else 0)
      = ∑ L : LC.PIdx k, (4 ^ k : ℂ)⁻¹ *
          (Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
            ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
              ∑ d : TC.Dat k,
                if x = S.lvl .bot (h_in + f) d then
                  LC.gate2 θ.W (h_in + f) d v *
                    ∑ p₂ : LC.Ref k × TC.Dat k,
                      LAppMarkWAAux.JRefU des P.pattern a s r (r', u) p₂ *
                        h ((S.lvl .zero h_in p₂.2, m), p₂.1, Function.update κ₀ s none)
                else 0) := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [mul_assoc (4 ^ k : ℂ)⁻¹]
          congr 1
          have hstep : ∀ (r₂ : LC.Ref k) (u₂ : TC.Dat k),
              ∑ v₂ : TC.Dat k,
                LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) * (LC.pauli L)ᵀ v v₂ *
                  (LC.amp2 k * (Real.sqrt p : ℂ) *
                    ∑ h_in : Fin 2, ∑ d : TC.Dat k,
                      if x = S.lvl .bot (h_in + f) d then
                        Complex.I * (LC.flowSign (h_in + f) : ℂ) *
                          (LC.gate2 θ.W (h_in + f) * LC.pauli L) d v₂ *
                          h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none)
                      else 0) =
              Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
                ∑ h_in : Fin 2, (LC.flowSign (h_in + f) : ℂ) *
                  ∑ d : TC.Dat k,
                    if x = S.lvl .bot (h_in + f) d then
                      LC.gate2 θ.W (h_in + f) d v *
                        (LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) *
                          h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none))
                    else 0 := by
            intro r₂ u₂
            simp_rw [Finset.mul_sum, mul_ite, mul_zero]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h_in _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hx : x = S.lvl .bot (h_in + f) d
            · simp only [hx, if_true]
              calc ∑ v₂ : TC.Dat k, _
                  = Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) * (LC.flowSign (h_in + f) : ℂ) *
                      (∑ v₂ : TC.Dat k, (LC.pauli L)ᵀ v v₂ *
                        (LC.gate2 θ.W (h_in + f) * LC.pauli L) d v₂) *
                      (LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) *
                        h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none)) := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun v₂ _ => by ring
                _ = _ := by rw [hcontract L h_in d]; ring
            · simp [hx]
          simp_rw [hstep]
          have hsign_cancel : ∀ h_in : Fin 2,
              (LC.flowSign f : ℂ) * (LC.flowSign (h_in + f) : ℂ) = (LC.flowSign h_in : ℂ) := by
            intro h_in; fin_cases h_in <;> fin_cases f <;> simp [LC.flowSign]
          simp_rw [Finset.mul_sum, mul_ite, mul_zero]
          calc ∑ r₂ : LC.Ref k, ∑ u₂ : TC.Dat k, ∑ h_in : Fin 2, ∑ d : TC.Dat k,
                  (if x = S.lvl .bot (h_in + f) d then
                    (LC.flowSign f : ℂ) * (Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
                      ((LC.flowSign (h_in + f) : ℂ) *
                        (LC.gate2 θ.W (h_in + f) d v *
                          (LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) *
                            h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none)))))
                  else 0)
              = ∑ r₂, ∑ u₂, ∑ h_in : Fin 2, ∑ d : TC.Dat k,
                    (if x = S.lvl .bot (h_in + f) d then
                      Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
                        ((LC.flowSign h_in : ℂ) *
                          (LC.gate2 θ.W (h_in + f) d v *
                            (LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) *
                              h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none))))
                    else 0) := by
                  refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun u₂ _ =>
                    Finset.sum_congr rfl fun h_in _ => Finset.sum_congr rfl fun d _ => ?_
                  by_cases hx' : x = S.lvl .bot (h_in + f) d
                  · simp only [hx', if_true]
                    rw [show (LC.flowSign f : ℂ) * (Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
                          ((LC.flowSign (h_in + f) : ℂ) *
                            (LC.gate2 θ.W (h_in + f) d v *
                              (LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) *
                                h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none))))) =
                        Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
                          (((LC.flowSign f : ℂ) * (LC.flowSign (h_in + f) : ℂ)) *
                            (LC.gate2 θ.W (h_in + f) d v *
                              (LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) *
                                h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none)))) by ring,
                      hsign_cancel h_in]
                  · simp only [hx', if_false]
            _ = ∑ h_in : Fin 2, ∑ d : TC.Dat k, ∑ r₂, ∑ u₂,
                    (if x = S.lvl .bot (h_in + f) d then
                      Complex.I * LC.amp2 k * (Real.sqrt p : ℂ) *
                        ((LC.flowSign h_in : ℂ) *
                          (LC.gate2 θ.W (h_in + f) d v *
                            (LAppMarkWAAux.JRefU des P.pattern a s r (r', u) (r₂, u₂) *
                              h ((S.lvl .zero h_in u₂, m), r₂, Function.update κ₀ s none))))
                    else 0) := by
                  calc _ = ∑ r₂, ∑ h_in : Fin 2, ∑ u₂, ∑ d : TC.Dat k, _ :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ h_in : Fin 2, ∑ r₂, ∑ u₂, ∑ d : TC.Dat k, _ := Finset.sum_comm
                    _ = ∑ h_in : Fin 2, ∑ r₂, ∑ d : TC.Dat k, ∑ u₂, _ :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ h_in : Fin 2, ∑ d : TC.Dat k, ∑ r₂, ∑ u₂, _ :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun h_in _ => Finset.sum_congr rfl fun d _ => ?_
                  by_cases hx : x = S.lvl .bot (h_in + f) d
                  · simp only [hx, if_true, LAppMarkWAAux.sum_prod_pair, Finset.mul_sum]
                  · simp [hx]
    _ = _ := by
          rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            show Fintype.card (LC.PIdx k) = 4 ^ k by simp [← mul_pow],
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          rw [mul_inv_cancel₀ h4, one_mul]

def markProjRegA (k : ℕ) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.diagonal fun c => match c with
    | some (Sum.inl l) => if l.isMark then 1 else 0
    | _ => 0

theorem norm_markProjRegA_le (k : ℕ) : ‖markProjRegA k‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  rw [one_pow, one_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [markProjRegA, Matrix.mulVec_diagonal]
  cases c with
  | none => simp
  | some x => cases x with
    | inr _ => simp
    | inl l => by_cases hl : l.isMark <;> simp [hl]

theorem norm_rotGen_le (S : TC.Sectors k D) (x : TC.Path) (R : Fin 2 → CMatrix (TC.Dat k))
    (hR : ∀ h, R h * (R h)ᴴ = 1) (L : LC.PIdx k) :
    ‖LC.rotGen S x R (LC.pauli L)‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hsq : (LC.rotGen S x R (LC.pauli L))ᴴ * LC.rotGen S x R (LC.pauli L) = S.pathProj x := by
    rw [LC.rotGen, Matrix.conjTranspose_sum, Finset.sum_mul, TC.Sectors.pathProj]
    have hsum : ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) 1 =
        S.coreOp (Matrix.single x x 1) 1 1 := by
      rw [Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [← hsum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single h]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
        star_one, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, mul_one]
      have hsc : star (Complex.I * (LC.flowSign h : ℂ)) * (Complex.I * (LC.flowSign h : ℂ)) = 1 := by
        fin_cases h <;> simp [LC.flowSign]
      have hdat : (R h * LC.pauli L * (R h)ᴴ)ᴴ * (R h * LC.pauli L * (R h)ᴴ) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (LC.pauli_isHermitian L).eq]
        simp only [Matrix.mul_assoc]
        calc R h * (LC.pauli L * ((R h)ᴴ * (R h * (LC.pauli L * (R h)ᴴ))))
            = R h * (LC.pauli L * (((R h)ᴴ * R h) * (LC.pauli L * (R h)ᴴ))) := by
                simp only [Matrix.mul_assoc]
          _ = R h * ((LC.pauli L * LC.pauli L) * (R h)ᴴ) := by
                rw [mul_eq_one_comm.mp (hR h), Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [LC.pauli_mul_self, Matrix.one_mul, hR h]
      rw [hsc, one_smul, hdat]
    · intro h' _ hh'
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
        star_one, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hh'), TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hh; exact (hh (Finset.mem_univ h)).elim
  have hle : S.pathProj x ≤ (1 : CMatrix (Fin D)) := by
    rw [Matrix.le_iff]
    have hsub : (1 - S.pathProj x)ᴴ * (1 - S.pathProj x) = 1 - S.pathProj x := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, S.conjTranspose_pathProj,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        S.pathProj_mul_pathProj_self, sub_self, sub_zero]
    rw [← hsub]; exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [TC.sum_norm_sq_mulVec_eq, hsq]
  simpa using TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v

theorem ordSideOp_mulVec_eq_ordPairOp_of_no_inr
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (s : Fin P.L)
    (hs : P.pattern s = false)
    (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (_hv : ∀ ω l, ω.2.2 s = some (Sum.inr l) → v ω = 0) :
    ordSideOp P (LC.Ref k) k s *ᵥ v =
      envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) s (ordPairOp false 1) *ᵥ v := by
  rw [ordSideOp, hs]

theorem history_no_inr_of_pattern_false
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    {s : Fin P.L} (hs : P.pattern s = false) (τ : ℕ)
    (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) (l : LC.Lab2 k)
    (hω : ω.2.2 s = some (Sum.inr l)) :
    LC.history P VA VB ψ τ ω = 0 := by
  induction τ generalizing ω with
  | zero => exact LC.history_blank P VA VB ψ (j := s) (Nat.zero_le _) (by simp [hω])
  | succ τ ih =>
    by_cases hτL : τ < P.L
    · rw [LC.history_succ P VA VB ψ hτL, LC.midOp_mulVec_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [LC.slotOp_mulVec_apply]
      by_cases hτs : τ = (s : ℕ)
      · have hj : (⟨τ, hτL⟩ : Fin P.L) = s := Fin.ext hτs
        rw [hj, hω]; simp [TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus]
      · have hne : s ≠ ⟨τ, hτL⟩ := fun h => hτs (congrArg Fin.val h).symm
        have hupd : Function.update ω.2.2 ⟨τ, hτL⟩ none s = some (Sum.inr l) := by
          rw [Function.update_of_ne hne, hω]
        cases ω.2.2 ⟨τ, hτL⟩ with
        | none => simp
        | some c =>
          simp only [Option.elim_some]
          rw [Finset.sum_eq_zero fun z _ => by rw [ih _ hupd, mul_zero], mul_zero]
    · rw [LC.history_succ_of_le P VA VB ψ (not_lt.mp hτL)]; exact ih ω hω

theorem runWith_no_inr_of_pattern_false
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ins : Fin P.L → Option (CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))))
    (hins : ∀ j E, ins j = some E → ∀ (s : Fin P.L), P.pattern s = false →
      ∀ (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) ω l,
        ω.2.2 s = some (Sum.inr l) →
        (∀ ω' l', ω'.2.2 s = some (Sum.inr l') → v ω' = 0) →
        (E *ᵥ v) ω = 0)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    {s : Fin P.L} (hs : P.pattern s = false) (r : SampleSeq P.L des)
    (ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) (l : LC.Lab2 k)
    (hω : ω.2.2 s = some (Sum.inr l)) :
    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.runWith P VA VB ins ψ) ω = 0 := by
  have hhist : ∀ τ (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) l',
      ω'.2.2 s = some (Sum.inr l') → LC.runHist P VA VB ins ψ τ ω' = 0 := by
    intro τ
    induction τ with
    | zero => intro ω' l' hω'; exact LC.history_blank P VA VB ψ (j := s) (Nat.zero_le _) (by simp [hω'])
    | succ τ ih =>
      intro ω' l' hω'
      by_cases hτL : τ < P.L
      · rw [LC.runHist_succ P VA VB ins ψ hτL, LC.midOp_mulVec_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        let j : Fin P.L := ⟨τ, hτL⟩
        cases hj : ins j with
        | none =>
          rw [LC.insOps_of_eq_none P VA VB hj, LC.slotOp_mulVec_apply]
          by_cases hjs : j = s
          · rw [hjs, hω']; simp [TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus]
          · have hupd : Function.update ω'.2.2 j none s = some (Sum.inr l') := by
              rw [Function.update_of_ne (Ne.symm hjs), hω']
            cases ω'.2.2 j with
            | none => simp
            | some c =>
              simp only [Option.elim_some]
              rw [Finset.sum_eq_zero fun z _ => by rw [ih _ _ hupd, mul_zero], mul_zero]
        | some E =>
          rw [LC.insOps_of_eq_some P VA VB hj,
            hins j E hj s hs _ (y, ω'.2.1, ω'.2.2) l' hω' (fun q lq hq => ih q lq hq),
            mul_zero]
      · rw [LC.runHist_def, LC.historyWith_succ_of_le P _ ψ (not_lt.mp hτL)]; exact ih ω' l' hω'
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hK : regKraus des (r s) (ω.2.2 s) (q.2.2 s) = 0
  · simp only [devOut, Matrix.of_apply]; split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ s) hK, zero_mul]
    · simp
  · cases hqs : q.2.2 s with
    | none => exact absurd (by rw [hω, hqs]; cases r s <;> simp [regKraus, ordPart]) hK
    | some cq => cases cq with
      | inl lq =>
        refine absurd ?_ hK
        rw [hω, hqs]
        cases hr : r s with
        | none => simp [regKraus]
        | some pq =>
          rcases pq with ⟨ku, kv⟩
          cases l with
          | mark _ _ _ | bot | unused => simp [regKraus, ordPart]
          | ord f' u' v' => cases lq with
            | mark _ _ _ | bot | unused => simp [regKraus, ordPart]
            | ord f'' u'' v'' => simp [regKraus, ordPart]
      | inr lq =>
        have hfin : LC.runWith P VA VB ins ψ q = 0 := by
          rw [LC.runWith, LC.finalWith_def, LC.postOp_mulVec_apply]
          exact Finset.sum_eq_zero fun y _ => by
            rw [show LC.historyWith P (LC.insOps P VA VB ins) ψ P.L = LC.runHist P VA VB ins ψ P.L from rfl,
              hhist P.L (y, q.2.1, q.2.2) lq hqs, mul_zero]
        rw [hfin, mul_zero]

theorem liftRun_devPrefix_mulVec_history
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    (t : ℕ) (r : SampleSeq P.L des) :
    LC.liftRun P (devPrefixRefEnv P.L des t r) *ᵥ LC.history P VA VB ψ t =
      recHistory P des VA VB ψ r t := by
  have aux : ∀ τ : ℕ, τ ≤ t →
      LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun j =>
          if (j : ℕ) < τ then regKraus des (r j) else 1) *ᵥ LC.history P VA VB ψ τ =
        recHistory P des VA VB ψ r τ := by
    intro τ
    induction τ with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, if_false, LAppMarkWAAux.envProdRefEnv_one, LC.liftRun_one,
        Matrix.one_mulVec]
      rfl
    | succ τ ih =>
      intro hτ
      by_cases hτL : τ < P.L
      · let j : Fin P.L := ⟨τ, hτL⟩
        have hfact : LAppMarkWAAux.envProdRefEnv (fun i : Fin P.L =>
              if (i : ℕ) < τ + 1 then regKraus des (r i) else 1) =
            LAppMarkWAAux.envProdRefEnv (fun i : Fin P.L => if i = j then regKraus des (r j) else 1) *
            LAppMarkWAAux.envProdRefEnv (fun i : Fin P.L =>
              if (i : ℕ) < τ then regKraus des (r i) else 1) := by
          rw [LAppMarkWAAux.envProdRefEnv_mul]; congr 1; funext i
          by_cases hi : (i : ℕ) < τ
          · have hne : i ≠ j := fun h => by subst h; dsimp only [j] at hi; omega
            simp [hi, Nat.lt_succ_of_lt hi, hne]
          · by_cases he : i = j
            · subst he; simp [j]
            · have : ¬ (i : ℕ) < τ + 1 := by
                intro h; apply he; exact Fin.ext (by dsimp only [j]; omega)
              simp [hi, he, this]
        have hreg : LC.liftRun P
            (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L => if i = j then regKraus des (r j) else 1) =
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) :=
          (LAppMarkWAAux.liftRun_envProdRefEnv_single P j (regKraus des (r j))).symm
        have hsupp : LC.SuppLT τ (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
            if (i : ℕ) < τ then regKraus des (r i) else 1) :=
          LAppMarkWAAux.suppLT_envProdRefEnv_lt τ _ fun i hi => if_neg (not_lt.mpr hi)
        rw [LC.history_succ P VA VB ψ hτL,
          show recHistory P des VA VB ψ r (τ + 1) =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB j *ᵥ recHistory P des VA VB ψ r τ)) by
            show LC.historyWith P _ ψ (τ + 1) = _
            rw [LC.historyWith_succ P _ ψ hτL]
            simp only [devSlot, sampleDevice, j, Matrix.mulVec_mulVec]; rfl]
        rw [hfact, LC.liftRun_mul, hreg]
        have hcm : envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
              envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) :=
          envRegOp_commute_midOp P (LC.Ref k) j j _
        have hmat :
            envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
              LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                if (i : ℕ) < τ then regKraus des (r i) else 1) *
              LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
              LC.slotOp P (LC.Ref k) VA VB j =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
              envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
              LC.slotOp P (LC.Ref k) VA VB j *
              LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                if (i : ℕ) < τ then regKraus des (r i) else 1) := by
          calc _ = envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
                  (LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                    if (i : ℕ) < τ then regKraus des (r i) else 1) *
                    LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j) *
                  LC.slotOp P (LC.Ref k) VA VB j := by simp only [Matrix.mul_assoc]
            _ = envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
                    LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                      if (i : ℕ) < τ then regKraus des (r i) else 1)) *
                  LC.slotOp P (LC.Ref k) VA VB j := by rw [← LC.midOp_mul_liftRun P j]
            _ = (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j)) *
                  LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j) *
                  (LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                    if (i : ℕ) < τ then regKraus des (r i) else 1) *
                    LC.slotOp P (LC.Ref k) VA VB j) := by simp only [Matrix.mul_assoc]
            _ = (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *
                  envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) j (regKraus des (r j))) *
                  (LC.slotOp P (LC.Ref k) VA VB j *
                    LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i : Fin P.L =>
                      if (i : ℕ) < τ then regKraus des (r i) else 1)) := by
                  rw [hcm, LC.liftRun_mul_slotOp P VA VB hsupp le_rfl]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [← ih (by omega)]
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        rw [hmat]
      · have hge : P.L ≤ τ := not_lt.mp hτL
        have hf : (fun i : Fin P.L => if (i : ℕ) < τ + 1 then regKraus des (r i) else 1) =
            (fun i : Fin P.L => if (i : ℕ) < τ then regKraus des (r i) else 1) := funext fun i => by
          rw [if_pos (lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hge)),
            if_pos (lt_of_lt_of_le i.isLt hge)]
        rw [hf, LC.history_succ_of_le P VA VB ψ hge,
          show recHistory P des VA VB ψ r (τ + 1) = recHistory P des VA VB ψ r τ from
            LC.historyWith_succ_of_le P _ ψ hge]
        exact ih (by omega)
  exact aux t le_rfl

theorem lift_mul_propagate_of_suppLT
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {τ : ℕ}
    {X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : LC.SuppLT τ X)
    (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    LC.lift P X *ᵥ LC.propagate P VA VB τ v = LC.propagate P VA VB τ (LC.liftRun P X *ᵥ v) := by
  have aux : ∀ (d τ' : ℕ), P.L - τ' ≤ d → τ ≤ τ' →
      ∀ w, LC.lift P X *ᵥ LC.propagate P VA VB τ' w =
        LC.propagate P VA VB τ' (LC.liftRun P X *ᵥ w) := by
    intro d
    induction d with
    | zero =>
      intro τ' hd _ w
      have hge : P.L ≤ τ' := by omega
      rw [LC.propagate_of_length_le P VA VB hge, LC.propagate_of_length_le P VA VB hge,
        Matrix.mulVec_mulVec, ← LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec]
    | succ d ih =>
      intro τ' hd hτ w
      by_cases hlt : τ' < P.L
      · let j : Fin P.L := ⟨τ', hlt⟩
        rw [LC.propagate_succ P VA VB hlt w, LC.propagate_succ P VA VB hlt,
          ih (τ' + 1) (by omega) (by omega), Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun,
          ← Matrix.mulVec_mulVec,
          show LC.liftRun P X *ᵥ (LC.slotOp P (LC.Ref k) VA VB j *ᵥ w) =
            LC.slotOp P (LC.Ref k) VA VB j *ᵥ (LC.liftRun P X *ᵥ w) by
            rw [Matrix.mulVec_mulVec, LC.liftRun_mul_slotOp P VA VB hX (j := j) hτ,
              ← Matrix.mulVec_mulVec]]
      · have hge : P.L ≤ τ' := not_lt.mp hlt
        rw [LC.propagate_of_length_le P VA VB hge, LC.propagate_of_length_le P VA VB hge,
          Matrix.mulVec_mulVec, ← LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec]
  exact aux (P.L - τ) τ le_rfl le_rfl v

theorem chiInsOp_mulVec_lvl (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (h : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (h_in : Fin 2) (u : TC.Dat k) (m : P.Mem) (r : LC.Ref k)
    (κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ((chiInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ h)
      ((S.lvl .zero h_in u, m), r, κ) =
    (LC.flowSign h_in : ℂ) * h ((S.lvl .zero h_in u, m), r, κ) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((S.lvl .zero h_in u, m), r, κ)]
  · simp only [chiInsOp, chiDataOp, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
      TC.Sectors.pathProj, TC.Sectors.Zh, S.coreOp_mul_qubitOp, Matrix.mul_one,
      TC.Sectors.coreOp_apply_lvl_lvl]
    fin_cases h_in <;> simp [LC.flowSign]
  · intro q _ hq
    rcases q with ⟨⟨y, m'⟩, r', κ'⟩
    simp only [chiInsOp, chiDataOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
      TC.Sectors.pathProj, TC.Sectors.Zh, S.coreOp_mul_qubitOp, Matrix.mul_one]
    by_cases hrest : m = m' ∧ r = r' ∧ κ = κ'
    · rcases hrest with ⟨rfl, rfl, rfl⟩
      rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨jy, rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.one_apply]
        by_cases hcond : py = .zero ∧ h_in = hy ∧ u = uy
        · rcases hcond with ⟨rfl, rfl, rfl⟩; exact absurd rfl hq
        · by_cases h1 : py = .zero
          · by_cases h2 : u = uy
            · have h3 : h_in ≠ hy := fun h3 => hcond ⟨h1, h3, h2⟩
              fin_cases h_in <;> fin_cases hy <;> simp_all
            · simp [h1, h2]
          · simp [h1, Ne.symm h1]
      · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
    · by_cases hm : m = m'
      · by_cases hr : r = r'
        · have hκ : κ ≠ κ' := fun h => hrest ⟨hm, hr, h⟩; simp [hm, hr, hκ]
        · simp [hm, hr]
      · simp [hm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem envRegOp_commute_midOp_eq
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {i j : Fin P.L} (hij : i ≠ j)
    (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) i A)
      (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j) := by
  exact envRegOp_commute_midOp P (LC.Ref k) i j A

theorem envRegOp_commute_slotOp_of_ne
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {i j : Fin P.L} (hij : i ≠ j)
    (A : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) i A)
      (LC.slotOp P (LC.Ref k) VA VB j) := by
  show _ * _ = _ * _
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  simp only [Matrix.mul_apply, envRegOp_apply, LC.slotOp_apply]
  rw [sum_omega P, sum_omega P]
  have hL :
      ∑ x' : Fin D, ∑ m' : P.Mem, ∑ r' : LC.Ref k, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if (x₁, m₁) = (x', m') ∧ r₁ = r' ∧ Function.update κ₁ i none = Function.update κ' i none
          then A (κ₁ i) (κ' i) else 0) *
        (if m' = m₂ ∧ r' = r₂ ∧ Function.update κ' j none = κ₂
          then (κ' j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x' x₂ else 0) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧ (∀ t : Fin P.L, t ≠ i → t ≠ j → κ₁ t = κ₂ t) then
        A (κ₁ i) (κ₂ i) *
          ((κ₁ j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x₁ x₂)
      else 0 := by
    rw [Finset.sum_eq_single x₁, Finset.sum_eq_single m₁, Finset.sum_eq_single r₁]
    · by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧
          (∀ t : Fin P.L, t ≠ i → t ≠ j → κ₁ t = κ₂ t)
      · rw [if_pos hcond]
        rw [Finset.sum_eq_single (Function.update κ₁ i (κ₂ i))]
        · have h1 : Function.update κ₁ i none =
              Function.update (Function.update κ₁ i (κ₂ i)) i none := by simp
          have h2 : Function.update (Function.update κ₁ i (κ₂ i)) j none = κ₂ := by
            funext t
            by_cases htj : t = j
            · subst htj; simp [hcond.2.2.1]
            · by_cases hti : t = i
              · subst hti; simp [htj]
              · simp [htj, hti, hcond.2.2.2 t hti htj]
          rw [if_pos ⟨rfl, rfl, h1⟩, if_pos ⟨hcond.1, hcond.2.1, h2⟩,
            Function.update_self, Function.update_of_ne hij.symm]
        · intro κ' _ hκ'
          by_cases h1 : Function.update κ₁ i none = Function.update κ' i none
          · by_cases h2 : Function.update κ' j none = κ₂
            · exfalso; apply hκ'; funext t
              by_cases hti : t = i
              · subst hti; have := congrFun h2 t; simpa [hij] using this
              · have := congrFun h1 t; simpa [hti] using this.symm
            · simp [h2]
          · simp [h1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun κ' _ => ?_
        by_cases h1 : Function.update κ₁ i none = Function.update κ' i none
        · by_cases h2 : m₁ = m₂ ∧ r₁ = r₂ ∧ Function.update κ' j none = κ₂
          · exfalso; apply hcond
            refine ⟨h2.1, h2.2.1, by have := congrFun h2.2.2 j; simpa using this.symm,
              fun t hti htj => ?_⟩
            have ha := congrFun h1 t; simp [hti] at ha
            have hb := congrFun h2.2.2 t; simp [htj] at hb
            exact ha.trans hb
          · simp [h2]
        · rw [if_neg fun h => h1 h.2.2, zero_mul]
    · intro r' _ hr'; simp [Ne.symm hr']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro m' _ hm'; refine Finset.sum_eq_zero fun r' _ =>
        Finset.sum_eq_zero fun κ' _ => by simp [Ne.symm hm']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x' _ hx'; refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun r' _ =>
        Finset.sum_eq_zero fun κ' _ => by simp [Ne.symm hx']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR :
      ∑ x' : Fin D, ∑ m' : P.Mem, ∑ r' : LC.Ref k, ∑ κ' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if m₁ = m' ∧ r₁ = r' ∧ Function.update κ₁ j none = κ'
          then (κ₁ j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x₁ x' else 0) *
        (if (x', m') = (x₂, m₂) ∧ r' = r₂ ∧ Function.update κ' i none = Function.update κ₂ i none
          then A (κ' i) (κ₂ i) else 0) =
      if m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧ (∀ t : Fin P.L, t ≠ i → t ≠ j → κ₁ t = κ₂ t) then
        ((κ₁ j).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l x₁ x₂) *
          A (κ₁ i) (κ₂ i)
      else 0 := by
    rw [Finset.sum_eq_single x₂, Finset.sum_eq_single m₂, Finset.sum_eq_single r₂]
    · by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ κ₂ j = none ∧
          (∀ t : Fin P.L, t ≠ i → t ≠ j → κ₁ t = κ₂ t)
      · rw [if_pos hcond]
        rw [Finset.sum_eq_single (Function.update κ₁ j none)]
        · have h2 : Function.update (Function.update κ₁ j none) i none =
              Function.update κ₂ i none := by
            funext t
            by_cases hti : t = i
            · subst hti; simp
            · by_cases htj : t = j
              · subst htj; simp [hti, hcond.2.2.1]
              · simp [hti, htj, hcond.2.2.2 t hti htj]
          rw [if_pos ⟨hcond.1, hcond.2.1, rfl⟩, if_pos ⟨rfl, rfl, h2⟩,
            Function.update_of_ne hij]
        · intro κ' _ hκ'; simp [Ne.symm hκ']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun κ' _ => ?_
        by_cases h1 : m₁ = m₂ ∧ r₁ = r₂ ∧ Function.update κ₁ j none = κ'
        · by_cases h2 : Function.update κ' i none = Function.update κ₂ i none
          · exfalso; apply hcond
            refine ⟨h1.1, h1.2.1, ?_, fun t hti htj => ?_⟩
            · have := congrFun h2 j; rw [← h1.2.2] at this; simpa [hij.symm] using this.symm
            · have := congrFun h2 t; rw [← h1.2.2] at this; simpa [hti, htj] using this
          · rw [if_pos h1, if_neg fun h => h2 h.2.2, mul_zero]
        · simp [h1]
    · intro r' _ hr'; simp [hr']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro m' _ hm'; refine Finset.sum_eq_zero fun r' _ =>
        Finset.sum_eq_zero fun κ' _ => by simp [hm']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x' _ hx'; refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun r' _ =>
        Finset.sum_eq_zero fun κ' _ => by simp [hx']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL, hR]; split_ifs <;> ring

theorem propagate_inner_eq {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    {VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ} (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    {τ : ℕ} (a b : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (ha : LC.BlankFrom P τ a) :
    star (LC.propagate P VA VB τ a) ⬝ᵥ LC.propagate P VA VB τ b = star a ⬝ᵥ b := by
  have hiso : ∀ t : ℕ, τ ≤ t → t ≤ P.L →
      star (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ a t) ⬝ᵥ
        LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ b t = star a ⬝ᵥ b ∧
      LC.BlankFrom P t (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ a t) := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => intro _; rw [LC.runFrom_of_le P _ _ le_rfl, LC.runFrom_of_le P _ _ le_rfl]; exact ⟨rfl, ha⟩
    | succ t ht ih =>
      intro htL; have hLt : t < P.L := Nat.lt_of_succ_le htL
      obtain ⟨hi_eq, hi_bl⟩ := ih (Nat.le_of_lt hLt)
      rw [LC.runFrom_succ P _ _ ht hLt, LC.runFrom_succ P _ _ ht hLt]
      refine ⟨?_, (LC.keepsBlank_slotOp P VA VB ⟨t, hLt⟩ _ hi_bl).midOp_mulVec ⟨t, hLt⟩⟩
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        LC.midOp_isometry, Matrix.one_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, LC.slotOp_adj_mul P VA VB hA hB ⟨t, hLt⟩]
      have hbp_fix : LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hLt⟩ *ᵥ
          LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ a t =
        LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ a t := by
        ext ω; rw [LC.blankProj_mulVec_apply]; split_ifs with h
        · rfl
        · have := congrFun (hi_bl ⟨t, hLt⟩ le_rfl) ω
          rwa [LC.blankProj_mulVec_apply, if_neg h] at this
      have hbp_H : (LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hLt⟩)ᴴ =
          LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hLt⟩ := by
        ext ω₁ ω₂; simp only [Matrix.conjTranspose_apply, LC.blankProj, Matrix.diagonal_apply]
        by_cases h : ω₁ = ω₂
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Matrix.dotProduct_mulVec,
        show star (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ a t) ᵥ*
            LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hLt⟩ =
          star (LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, hLt⟩ *ᵥ
            LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ a t) from by
          rw [Matrix.star_mulVec, hbp_H],
        hbp_fix, hi_eq]
  have h1 : ∀ t : ℕ, τ ≤ t → t ≤ P.L → _ := fun t ht htL => (hiso t ht htL).1
  by_cases hτL : τ ≤ P.L
  · simp only [LC.propagate]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.postOp_isometry, Matrix.one_mulVec]
    exact h1 P.L hτL le_rfl
  · have hge : P.L ≤ τ := le_of_not_ge hτL
    simp only [LC.propagate, LC.runFrom_of_le P _ _ hge]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.postOp_isometry, Matrix.one_mulVec]

theorem devOutRefEnv_eq_tail_mul_prefix (L : ℕ) (des : Design (TC.Dat k)) (τ : ℕ)
    (r : SampleSeq L des) :
    devOutRefEnv L des r =
      LAppMarkWAAux.envProdRefEnv (fun j : Fin L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1) *
        devPrefixRefEnv L des τ r := by
  change LAppMarkWAAux.envProdRefEnv (fun j : Fin L => regKraus des (r j)) =
    LAppMarkWAAux.envProdRefEnv (fun j : Fin L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1) *
      LAppMarkWAAux.envProdRefEnv (fun j : Fin L => if (j : ℕ) < τ then regKraus des (r j) else 1)
  rw [LAppMarkWAAux.envProdRefEnv_mul]
  congr 1; funext j
  by_cases h : (j : ℕ) < τ
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

private theorem sum_fiber_tail_adj_mul_eq_one (L : ℕ) (des : Design (TC.Dat k)) (τ : ℕ)
    (r₀ : SampleSeq L des) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < τ → r j = r₀ j),
        (LAppMarkWAAux.envProdRefEnv fun j : Fin L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1)ᴴ *
        (LAppMarkWAAux.envProdRefEnv fun j : Fin L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1) = 1 := by
  let A : Finset (Fin L) := Finset.univ.filter fun j : Fin L => τ ≤ (j : ℕ)
  let G : Fin L → SampleRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    fun _ x => (regKraus des x)ᴴ * regKraus des x
  let merge : SampleSeq L des → SampleSeq L des := fun r j => if (j : ℕ) < τ then r₀ j else r j
  have hterm : ∀ r : SampleSeq L des,
      (LAppMarkWAAux.envProdRefEnv fun j : Fin L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1)ᴴ *
        (LAppMarkWAAux.envProdRefEnv fun j : Fin L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1) =
      LAppMarkWAAux.envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) := fun r => by
    rw [LAppMarkWAAux.envProdRefEnv_conjTranspose, LAppMarkWAAux.envProdRefEnv_mul]
    congr 1; funext j
    by_cases hj : τ ≤ (j : ℕ)
    · simp [A, G, hj]
    · simp [A, G, hj]
  simp_rw [hterm]
  have hbij :
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, (j : ℕ) < τ → r j = r₀ j),
          LAppMarkWAAux.envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) =
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq L des => ∀ j : Fin L, j ∉ A → r j = none),
          LAppMarkWAAux.envProdRefEnv (fun j => if j ∈ A then G j (r j) else 1) := by
    refine Finset.sum_bij (fun r _ j => if (j : ℕ) < τ then none else r j) ?_ ?_ ?_ ?_
    · intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, not_le]
      intro j hj; exact if_pos hj
    · intro r₁ h₁ r₂ h₂ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      funext j
      by_cases hj : (j : ℕ) < τ
      · exact (h₁ j hj).trans (h₂ j hj).symm
      · have h := congrFun he j; simpa only [if_neg hj] using h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, not_le] at hs
      refine ⟨merge s, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, merge]
        intro j hj; exact if_pos hj, ?_⟩
      funext j
      by_cases hj : (j : ℕ) < τ
      · simp [hj, hs j hj]
      · simp [merge, hj]
    · intro r _
      congr 1; funext j
      by_cases hj : j ∈ A
      · have hge : τ ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
        simp [hj, not_lt.mpr hge]
      · simp [hj]
  rw [hbij, LAppMarkWAAux.sum_filter_envProdRefEnv des A G]
  simp_rw [G, regKraus_complete, ite_self]
  exact LAppMarkWAAux.envProdRefEnv_one

theorem sum_fiber_tail_inner_devOutRefEnv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {τ : ℕ} (r₀ : SampleSeq P.L des)
    {X₁ X₂ : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))}
    (hX₁ : LC.SuppLT τ X₁) (hX₂ : LC.SuppLT τ X₂)
    (v₁ v₂ : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < τ → r j = r₀ j),
        star (LC.lift P X₁ *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₁)) ⬝ᵥ
          (LC.lift P X₂ *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₂)) =
      star (LC.lift P X₁ *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v₁)) ⬝ᵥ
        (LC.lift P X₂ *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v₂)) := by
  let F := Finset.univ.filter fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < τ → r j = r₀ j
  let tail (r : SampleSeq P.L des) : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    LAppMarkWAAux.envProdRefEnv fun j : Fin P.L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1
  have hsum_tail : ∑ r ∈ F, (tail r)ᴴ * tail r = 1 :=
    sum_fiber_tail_adj_mul_eq_one P.L des τ r₀
  have hstep : ∀ r ∈ F,
      star (LC.lift P X₁ *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₁)) ⬝ᵥ
        (LC.lift P X₂ *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₂)) =
      star (LC.lift P X₁ *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v₁)) ⬝ᵥ
        (LC.lift P ((tail r)ᴴ * tail r) *ᵥ
          (LC.lift P X₂ *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v₂))) := by
    intro r hr
    have hpre : devPrefixRefEnv P.L des τ r = devPrefixRefEnv P.L des τ r₀ := by
      dsimp only [devPrefixRefEnv]; congr 1; ext κ₁ κ₂
      simp only [Matrix.of_apply]; refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) < τ
      · rw [if_pos hj, if_pos hj, (Finset.mem_filter.mp hr).2 j hj]
      · rw [if_neg hj, if_neg hj]
    have hcomm1 : Commute (tail r) X₁ :=
      LAppMarkWAAux.commute_envProdRefEnv_ge_of_suppLT hX₁ _ fun j hj => if_neg (not_le.mpr hj)
    have hcomm2 : Commute (tail r) X₂ :=
      LAppMarkWAAux.commute_envProdRefEnv_ge_of_suppLT hX₂ _ fun j hj => if_neg (not_le.mpr hj)
    have hmove : ∀ (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
        (hcomm : Commute (tail r) X)
        (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
        LC.lift P X *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v) =
          LC.lift P (tail r) *ᵥ (LC.lift P X *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v)) := by
      intro X hcomm v
      have hcomm_lift : Commute (LC.lift P (tail r)) (LC.lift P X) := by
        show _ * _ = _ * _; rw [← LC.lift_mul, ← LC.lift_mul, hcomm.eq]
      rw [← lift_devOutRefEnv_eq P des r,
        show devOutRefEnv P.L des r = tail r * devPrefixRefEnv P.L des τ r from
          devOutRefEnv_eq_tail_mul_prefix P.L des τ r,
        hpre, LC.lift_mul,
        Matrix.mulVec_mulVec v (LC.lift P X) (LC.lift P (tail r) * LC.lift P (devPrefixRefEnv P.L des τ r₀)),
        ← Matrix.mul_assoc, hcomm_lift.symm.eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [hmove X₁ hcomm1 v₁, hmove X₂ hcomm2 v₂, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec _ (LC.lift P (tail r))ᴴ, LC.lift_conjTranspose, ← LC.lift_mul]
  rw [Finset.sum_congr rfl hstep, ← dotProduct_sum, ← Matrix.sum_mulVec]
  have hlift_sum : ∀ (u : Finset (SampleSeq P.L des))
      (M : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ r ∈ u, M r) = ∑ r ∈ u, LC.lift P (M r) := by
    intro u M; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert r u hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.lift_add, ih]
  rw [← hlift_sum, hsum_tail, LC.lift_one, Matrix.one_mulVec]

theorem propagate_sum {ι : Type*} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (τ : ℕ) (s : Finset ι)
    (v : ι → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    LC.propagate P VA VB τ (∑ i ∈ s, v i) = ∑ i ∈ s, LC.propagate P VA VB τ (v i) := by
  have hrf : ∀ t : ℕ,
      LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ (∑ i ∈ s, v i) t =
        ∑ i ∈ s, LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) τ (v i) t := by
    intro t
    induction t with
    | zero => simp [LC.runFrom_zero]
    | succ t ih =>
      by_cases hτ : τ ≤ t
      · by_cases ht : t < P.L
        · simp only [LC.runFrom_succ P _ _ hτ ht, ih, Matrix.mulVec_sum]
        · simp only [LC.runFrom_succ_of_le P _ _ (not_lt.mp ht), ih]
      · simp only [LC.runFrom_succ_of_lt P _ _ (not_le.mp hτ), ih]
  simp only [LC.propagate, hrf, Matrix.mulVec_sum]

theorem sum_fiber_tail_conj_devOutRefEnv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {τ : ℕ} (r₀ : SampleSeq P.L des)
    {X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : LC.SuppLT τ X)
    (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < τ → r j = r₀ j),
        ∑ ω, ‖(LC.lift P X *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 =
      ∑ ω, ‖(LC.lift P X *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v)) ω‖ ^ 2 := by
  let F := Finset.univ.filter fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < τ → r j = r₀ j
  let tail (r : SampleSeq P.L des) : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    LAppMarkWAAux.envProdRefEnv fun j : Fin P.L => if τ ≤ (j : ℕ) then regKraus des (r j) else 1
  have hsum_tail : ∑ r ∈ F, (tail r)ᴴ * tail r = 1 :=
    sum_fiber_tail_adj_mul_eq_one P.L des τ r₀
  have hc :
      ((∑ r ∈ F, ∑ ω, ‖(LC.lift P X *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 : ℝ) : ℂ) =
      ((∑ ω, ‖(LC.lift P X *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v)) ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [← LAppMarkWAAux.star_dotProduct_self]
    have hstep : ∀ r ∈ F,
        star (LC.lift P X *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v)) ⬝ᵥ
          (LC.lift P X *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v)) =
        star (LC.lift P X *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v)) ⬝ᵥ
          (LC.lift P ((tail r)ᴴ * tail r) *ᵥ
            (LC.lift P X *ᵥ (LC.lift P (devPrefixRefEnv P.L des τ r₀) *ᵥ v))) := by
      intro r hr
      have hpre : devPrefixRefEnv P.L des τ r = devPrefixRefEnv P.L des τ r₀ := by
        dsimp only [devPrefixRefEnv]; congr 1; ext κ₁ κ₂
        simp only [Matrix.of_apply]; refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < τ
        · rw [if_pos hj, if_pos hj, (Finset.mem_filter.mp hr).2 j hj]
        · rw [if_neg hj, if_neg hj]
      have hcomm : Commute (tail r) X :=
        LAppMarkWAAux.commute_envProdRefEnv_ge_of_suppLT hX _ fun j hj =>
          if_neg (not_le.mpr hj)
      rw [← lift_devOutRefEnv_eq P des r, devOutRefEnv_eq_tail_mul_prefix P.L des τ r, hpre,
        LC.lift_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← LC.lift_mul, hcomm.symm.eq,
        LC.lift_mul, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        show (LC.lift P (tail r))ᴴ *ᵥ (LC.lift P (tail r) *ᵥ _) =
          ((LC.lift P (tail r))ᴴ * LC.lift P (tail r)) *ᵥ _ from Matrix.mulVec_mulVec _ _ _,
        LC.lift_conjTranspose, ← LC.lift_mul]
    rw [Finset.sum_congr rfl hstep, ← dotProduct_sum, ← Matrix.sum_mulVec]
    have hlift_sum : ∀ (u : Finset (SampleSeq P.L des))
        (M : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        LC.lift P (∑ r ∈ u, M r) = ∑ r ∈ u, LC.lift P (M r) := by
      intro u M; classical
      induction u using Finset.induction_on with
      | empty => simp [LC.lift]
      | insert r u hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.lift_add, ih]
    rw [← hlift_sum, hsum_tail, LC.lift_one, Matrix.one_mulVec]
  exact_mod_cast hc

theorem recFinal_normSq_sum_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    ∑ r : SampleSeq P.L des, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  have h1 := sum_fiber_tail_conj_devOutRefEnv P des (τ := 0) (fun _ => none) (X := 1)
    (LC.suppLT_one 0) (LC.final P VA VB ψ)
  have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des =>
      ∀ j : Fin P.L, (j : ℕ) < 0 → r j = none) = Finset.univ := by
    ext r; simp
  have hpref0 : devPrefixRefEnv P.L des 0 (fun _ => none) = 1 := by
    change LAppMarkWAAux.envProdRefEnv _ = 1
    simp only [Nat.not_lt_zero, ite_false]; exact LAppMarkWAAux.envProdRefEnv_one
  have hrec : ∀ r : SampleSeq P.L des,
      recFinal P des VA VB ψ r = devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.final P VA VB ψ :=
    fun r => by
      change devFinal P (sampleDevice P.L des) VA VB ψ r = _
      exact devFinal_eq P (sampleDevice P.L des) VA VB ψ r
  rw [hfilt, hpref0, LC.lift_one, Matrix.one_mulVec] at h1
  simp only [Matrix.one_mulVec] at h1
  simp_rw [hrec]
  rw [h1]
  have hf := LC.final_inner P VA VB hA hB ψ ψ
  rw [LAppMarkWAAux.star_dotProduct_self, LAppMarkWAAux.star_dotProduct_self] at hf
  exact_mod_cast hf

theorem ci_le_three_high {k L : ℕ} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160) (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (i : Fin L) (r : SampleSeq L des) :
    ci des pat HP.a i r ≤ 3 := by
  refine c_le des pat HP.a HP.a_pos.le cs.lam_pos.le (by linarith) ?_ i r
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL' : (L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
    calc (L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
  rw [TC.HighParams.a, TC.HighParams.T₀, h4]
  field_simp [HP.b_pos.ne', h2.ne']

theorem counts_JPlus_A_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768)
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (S : TC.Sectors k D) :
    let ℛ := LC.outRegs P S
    ∑ r : SampleSeq P.L des,
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r))).re ≤
      (163 / cs.lam) * HP.b := by
  intro ℛ
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  have hlam160 : cs.lam ≤ 1 / 160 := hlam.trans (by norm_num)
  let maskA (i : Fin P.L) : Bool := !P.pattern i
  have hnorm_o : ∀ r i,
      ∑ ω, ‖(ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ω‖ ^ 2 ≤
        ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 := fun r i => by
    have hle1 : ordSideOp P (LC.Ref k) k i ≤ 1 := by
      rw [Matrix.le_iff]
      have hH : (1 - ordSideOp P (LC.Ref k) k i)ᴴ = 1 - ordSideOp P (LC.Ref k) k i :=
        (Matrix.isHermitian_one.sub (ordSideOp_isHermitian P (LC.Ref k) k i)).eq
      have hsq : (1 - ordSideOp P (LC.Ref k) k i) * (1 - ordSideOp P (LC.Ref k) k i) =
          1 - ordSideOp P (LC.Ref k) k i := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          ordSideOp_mul_self]; abel
      rw [← hsq]; nth_rw 1 [← hH]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have h1 : ∑ ω, ‖(ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ω‖ ^ 2 =
        (star (recFinal P des VA VB ψ r) ⬝ᵥ (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r)).re := by
      rw [← Complex.ofReal_re (∑ ω, _), ← LAppMarkWAAux.star_dotProduct_self, Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        (ordSideOp_isHermitian P (LC.Ref k) k i).eq, ordSideOp_mul_self]
    rw [h1]
    have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle1) (recFinal P des VA VB ψ r)
    simpa only [one_mul] using hq
  have hpt : ∀ r i, P.pattern i = false →
      (star (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
        (JiPlus ℛ des P.pattern HP.a i r .ref *ᵥ
          (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r))).re ≤
      3 * (star (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
        ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
            ℛ.bellAt .ref (listAddr .uA i) *
            ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
          (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r))).re +
        (12 / (4 : ℝ) ^ k) * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 := by
    intro r i hpi
    have hci3 : ci des P.pattern HP.a i r ≤ 3 := ci_le_three_high HP hL hlam160 des P.pattern i r
    have hcon : effWeight des P.pattern HP.a .uA i r = Cu des P.pattern HP.a i r := by
      rw [effWeight, if_neg (by simp), Cu, uList, hpi]; simp
    have hterm_nn : 0 ≤ (star (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
        ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt .ref (.slotIn i) *
            ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ
          (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r))).re := by
      have hbell_psd : (ℛ.bellAt .ref (.slotIn i)).PosSemidef := by
        have hbp : (LC.bellProj (TC.Dat k)).PosSemidef := by
          have hH := LC.bellProj_isHermitian (ι := TC.Dat k).eq
          have hsq : LC.bellProj (TC.Dat k) * LC.bellProj (TC.Dat k) = LC.bellProj (TC.Dat k) :=
            LC.bellProj_mul_self
          rw [← hsq]; nth_rw 1 [← hH]; exact Matrix.posSemidef_conjTranspose_mul_self _
        exact LAppCountsAAux.lens_op_posSemidef
          ((ℛ.lawful .ref).pair (ℛ.lawful (.slotIn i)) (ℛ.indep .ref (.slotIn i) (by simp))) hbp
      have hCu_h : (ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r))ᴴ =
          ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) :=
        (ℛ.op1_isHermitian (.slotIn i) (Cu_posDef des P.pattern HP.a i r).isHermitian).eq
      have hpsd : (ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) * ℛ.bellAt .ref (.slotIn i) *
          ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)).PosSemidef := by
        nth_rw 1 [← hCu_h]; exact hbell_psd.conjTranspose_mul_mul_same _
      exact (Complex.nonneg_iff.1 (hpsd.dotProduct_mulVec_nonneg _)).1
    have hq' := (Complex.nonneg_iff.1 ((Matrix.le_iff.1
      (JiPlus_le ℛ des P.pattern HP.a i r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn i))).dotProduct_mulVec_nonneg
      (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r))).1
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, Complex.sub_re,
      Complex.add_re, Complex.re_ofReal_mul] at hq'
    rw [LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_re] at hq'
    rw [hcon]
    change _ ≤ 3 * (star _ ⬝ᵥ ((ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r) *
      ℛ.bellAt .ref (.slotIn i) * ℛ.op1 (.slotIn i) (Cu des P.pattern HP.a i r)) *ᵥ _)).re + _
    have h1 := mul_le_mul_of_nonneg_right hci3 hterm_nn
    have h2 : ci des P.pattern HP.a i r *
          ((4 / (4 : ℝ) ^ k) * ∑ ω, ‖(ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ω‖ ^ 2) ≤
        (12 / (4 : ℝ) ^ k) * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 := by
      calc _ ≤ 3 * ((4 / (4 : ℝ) ^ k) * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2) :=
            mul_le_mul hci3 (mul_le_mul_of_nonneg_left (hnorm_o r i) (by positivity))
              (by positivity) (by norm_num)
        _ = _ := by ring
    linarith
  have hwA := counts_weighted_bell P (LC.outDataLens S) (LC.refDataLens k)
    S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des VA VB hA hB ψ hψ HP hL hlam160
    .uA maskA (fun i hi => by simp [maskA, inList] at hi ⊢; exact hi)
    (Y := .ref) (fun _ _ => ⟨by simp, by simp⟩) (fun _ => 1) (fun _ => TC.norm_one_le)
    (fun _ _ _ _ => Commute.one_left _)
  simp only [Matrix.one_mulVec] at hwA
  have hrec_norm : ∑ r : SampleSeq P.L des, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 = 1 :=
    (recFinal_normSq_sum_eq P des VA VB hA hB ψ).trans hψ
  rw [hrec_norm, mul_one] at hwA
  have hconst_le : ∀ r : SampleSeq P.L des,
      ∑ _i ∈ Finset.univ.filter (fun i : Fin P.L => P.pattern i = false ∧ r i = none),
        (12 / (4 : ℝ) ^ k) * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 ≤
      24 * HP.b * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 := fun r => by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i : Fin P.L => P.pattern i = false ∧ r i = none).card : ℝ) ≤
        2 * HP.b * (4 : ℝ) ^ k := by
      have h1 : (Finset.univ.filter fun i : Fin P.L => P.pattern i = false ∧ r i = none).card ≤ 2 * HP.m :=
        (Finset.card_filter_le _ _).trans (by simpa using hL)
      calc _ ≤ (2 * HP.m : ℝ) := by exact_mod_cast h1
        _ = 2 * HP.b * (4 : ℝ) ^ k := by rw [HP.hm]; ring
    calc _ ≤ (2 * HP.b * (4 : ℝ) ^ k) * ((12 / (4 : ℝ) ^ k) * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 24 * HP.b * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 := by
          have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h4]; ring
  have hfilt_eq : ∀ r : SampleSeq P.L des,
      Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none) =
        Finset.univ.filter (fun i : Fin P.L => P.pattern i = false ∧ r i = none) := fun r => by
    ext i; simp [maskA]
  calc ∑ r : SampleSeq P.L des,
          ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => P.pattern i = false ∧ r i = none),
            (star (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
              (JiPlus ℛ des P.pattern HP.a i r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r))).re
      ≤ ∑ r, (3 * ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
            (star (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                  ℛ.bellAt .ref (listAddr .uA i) *
                  ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
                (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r))).re +
          24 * HP.b * ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have h1 := Finset.sum_le_sum
            (s := Finset.univ.filter fun i : Fin P.L => P.pattern i = false ∧ r i = none)
            fun i hi => hpt r i (Finset.mem_filter.mp hi).2.1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
          have h1' := h1.trans (add_le_add le_rfl (hconst_le r))
          conv_rhs at h1' => rw [← hfilt_eq r]
          exact h1'
    _ = 3 * (∑ r : SampleSeq P.L des, ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => maskA i = true ∧ r i = none),
            (star (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
              ((ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r) *
                  ℛ.bellAt .ref (listAddr .uA i) *
                  ℛ.op1 (listAddr .uA i) (effWeight des P.pattern HP.a .uA i r)) *ᵥ
                (ordSideOp P (LC.Ref k) k i *ᵥ recFinal P des VA VB ψ r))).re) +
          24 * HP.b * (∑ r : SampleSeq P.L des, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 3 * ((32 / cs.lam + 16800) * HP.b + 336 * Real.exp (-HP.b)) + 24 * HP.b := by
          rw [hrec_norm, mul_one]; exact add_le_add (mul_le_mul_of_nonneg_left hwA (by norm_num)) le_rfl
    _ ≤ (96 / cs.lam + 51432) * HP.b := by
          have hexp : Real.exp (-HP.b) ≤ HP.b :=
            (Real.exp_le_one_iff.mpr (by linarith [HP.b_pos])).trans HP.one_le_b
          have heq : 3 * ((32 / cs.lam + 16800) * HP.b + 336 * HP.b) + 24 * HP.b =
              (96 / cs.lam + 51432) * HP.b := by ring
          linarith [heq, hexp]
    _ ≤ (163 / cs.lam) * HP.b := by
          have hlam0 := cs.lam_pos
          have hb0 := HP.b_pos
          have hcoef : 96 / cs.lam + 51432 ≤ 163 / cs.lam := by
            rw [show 96 / cs.lam + 51432 = (96 + 51432 * cs.lam) / cs.lam by field_simp [hlam0.ne']]
            exact div_le_div_of_nonneg_right (by linarith) hlam0.le
          exact mul_le_mul_of_nonneg_right hcoef hb0.le

theorem slotOp_markDVA_w_eq_mul_post (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k)
    {i : Fin P.L} (hi : P.pattern i = false) :
    LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i =
      envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) i (markProjRegA k) *
        ((LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i := by
  let Rop := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) i (markProjRegA k)
  let Cop := (LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
    (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
  have hRC : ∀ ω₁ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
      (Rop * Cop) ω₁ ω₂ =
        if ω₁.1.2 = ω₂.1.2 ∧ ω₁.2 = ω₂.2 then
          markProjRegA k (ω₁.2.2 i) (ω₁.2.2 i) * LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) ω₁.1.1 ω₂.1.1
        else 0 := by
    intro ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x₁, m₁), Finset.sum_eq_single (r₁, κ₁)]
    · simp only [Rop, Cop, envRegOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        markProjRegA, Matrix.diagonal_apply, Prod.mk.injEq]
      by_cases hm : m₁ = m₂ <;> by_cases hr : r₁ = r₂ <;> by_cases hκ : κ₁ = κ₂ <;>
        simp [hm, hr, hκ]
    · intro q _ hq; rcases q with ⟨r', κ'⟩
      simp only [Rop, envRegOp_apply, markProjRegA, Matrix.diagonal_apply]
      by_cases h1 : Function.update κ₁ i none = Function.update κ' i none
      · by_cases hr' : r₁ = r'
        · have hκ : κ₁ i ≠ κ' i := fun he => hq <| Prod.ext hr'.symm (funext fun t => by
            by_cases ht : t = i
            · subst ht; exact he.symm
            · have := congrFun h1 t; simpa [ht] using this.symm)
          rw [if_pos ⟨trivial, hr', h1⟩, if_neg hκ, zero_mul]
        · rw [if_neg fun h => hr' h.2.1, zero_mul]
      · rw [if_neg fun h => h1 h.2.2, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro xm' _ hxm'; refine Finset.sum_eq_zero fun q _ => ?_
      simp only [Rop, envRegOp_apply]
      rcases xm' with ⟨x', m'⟩; rcases q with ⟨r', κ'⟩
      by_cases h1 : x₁ = x' ∧ m₁ = m'
      · rcases h1 with ⟨rfl, rfl⟩; exact absurd rfl hxm'
      · rw [if_neg fun h => h1 (Prod.mk.inj h.1), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  ext ⟨⟨x₁, m₁⟩, r₁, κ₁⟩ ⟨⟨x₂, m₂⟩, r₂, κ₂⟩
  change _ = ((Rop * Cop) * LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) _ _
  rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun ω => _)]
  rw [Fintype.sum_prod_type (f := fun xm : Fin D × P.Mem =>
      ∑ q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (Rop * Cop) ((x₁, m₁), r₁, κ₁) (xm, q) *
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i (xm, q) ((x₂, m₂), r₂, κ₂))]
  simp_rw [hRC, LC.slotOp_apply]
  have hcollapse :
      (∑ x' : Fin D, ∑ m' : P.Mem, ∑ q : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if m₁ = m' ∧ (r₁, κ₁) = q then
          markProjRegA k (κ₁ i) (κ₁ i) * LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) x₁ x'
        else 0) *
        (if m' = m₂ ∧ q.1 = r₂ ∧ Function.update q.2 i none = κ₂ then
          (q.2 i).elim 0 fun l =>
            P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) i l x' x₂
        else 0)) =
      ∑ x' : Fin D,
        (markProjRegA k (κ₁ i) (κ₁ i) * LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) x₁ x') *
        (if m₁ = m₂ ∧ r₁ = r₂ ∧ Function.update κ₁ i none = κ₂ then
          (κ₁ i).elim 0 fun l =>
            P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) i l x' x₂
        else 0) :=
    Finset.sum_congr rfl fun x' _ => by
      rw [Finset.sum_eq_single m₁]
      · rw [Finset.sum_eq_single (r₁, κ₁)]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro m' _ hm'; refine Finset.sum_eq_zero fun q _ => by simp [Ne.symm hm']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hcollapse]
  by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ Function.update κ₁ i none = κ₂
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    simp only [and_self, if_true]
    cases hκ : κ₁ i with
    | none => simp [markProjRegA]
    | some c => cases c with
      | inr l =>
        simp [markProjRegA, TC.Protocol.slotKraus, hi, TC.Protocol.boxKraus]
      | inl l => cases l with
        | ord _ _ _ | bot | unused =>
          simp only [markProjRegA, Matrix.diagonal_apply_eq, Option.elim_some,
            TC.Protocol.slotKraus, hi, TC.Protocol.boxKraus_false_inl, LC.Lab2.isMark,
            Bool.false_eq_true, if_false, zero_mul, Finset.sum_const_zero]
          rw [krausOf_markDVA_w]; simp [LC.Lab2.isMark]
        | mark f u v =>
          simp only [markProjRegA, Matrix.diagonal_apply_eq, Option.elim_some,
            TC.Protocol.slotKraus, hi, TC.Protocol.boxKraus_false_inl, LC.Lab2.isMark,
            if_true, one_mul]
          rw [krausOf_markDVA_w, if_pos (by simp [LC.Lab2.isMark]),
            Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [krausOf_boxA2_tau_zero]
  · simp only [hcond, if_false, mul_zero, Finset.sum_const_zero]

theorem devOut_mul_envRegOp_markProjRegA (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (i : Fin P.L) (r : SampleSeq P.L des) :
    devOut P (LC.Ref k) (sampleDevice P.L des) r *
        envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) i (markProjRegA k) =
      (if r i = none then
        envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) i (markProjRegA k)
      else 0) * devOut P (LC.Ref k) (sampleDevice P.L des) r := by
  rw [← lift_devOutRefEnv_eq P des r,
    LAppMarkWAAux.lift_envProdRefEnv_single P i (markProjRegA k)]
  by_cases hr : r i = none
  · rw [if_pos hr, ← LC.lift_mul, ← LC.lift_mul]
    congr 1
    change LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _ =
      LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _
    rw [LAppMarkWAAux.envProdRefEnv_mul, LAppMarkWAAux.envProdRefEnv_mul]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp only [if_true, hr]
      ext c₁ c₂
      simp only [Matrix.mul_apply, regKraus, markProjRegA, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single c₂, Finset.sum_eq_single c₁]
      · by_cases hc : c₁ = c₂
        · subst hc; cases c₁ with
          | none => simp [ordPart]
          | some c => cases c with
            | inr _ => simp [ordPart]
            | inl l => cases l <;> simp [ordPart]
        · simp [hc, Ne.symm hc]
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro c' _ hc'; simp [hc']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp [hj]
  · rw [if_neg hr, Matrix.zero_mul, ← LC.lift_mul]
    have hz : devOutRefEnv P.L des r *
        LAppMarkWAAux.envProdRefEnv (fun j => if j = i then markProjRegA k else 1) = 0 := by
      change LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _ = 0
      rw [LAppMarkWAAux.envProdRefEnv_mul]
      ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
      simp only [LAppMarkWAAux.envProdRefEnv, Matrix.kroneckerMap_apply, Matrix.of_apply,
        Matrix.zero_apply]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      simp only [if_true]
      cases hri : r i with
      | none => exact absurd hri hr
      | some pq =>
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c' _ => ?_
        simp only [regKraus, markProjRegA, Matrix.diagonal_apply]
        by_cases h1 : c' = κ₂ i
        · subst h1
          cases κ₂ i with
          | none => simp [ordPart]
          | some c => cases c with
            | inr _ => simp [ordPart]
            | inl l => cases l <;> simp [ordPart, LC.Lab2.isMark]
        · rw [if_neg h1, mul_zero]
    rw [hz, LAppMarkWAux.lift_zero]

theorem runWith_insAt_markDVA_w_eq_mul_post
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ)
    {i : Fin P.L} (hi : P.pattern i = false) :
    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i)) ψ =
      envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) i (markProjRegA k) *ᵥ
        LC.finalWith P
          (postInsSlotOps P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i
            (LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) ⊗ₖ (1 : CMatrix P.Mem))) ψ := by
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let C := LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) ⊗ₖ (1 : CMatrix P.Mem)
  let P_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) i (markProjRegA k)
  let P_out := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) i (markProjRegA k)
  let P_ref := LAppMarkWAAux.envProdRefEnv fun j : Fin P.L => if j = i then markProjRegA k else 1
  have hhist : ∀ t : ℕ, (i : ℕ) + 1 ≤ t →
      LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i)) ψ t =
        P_run *ᵥ LC.historyWith P (postInsSlotOps P (LC.Ref k) VA VB i C) ψ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have hprev :
          LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i)) ψ i =
            LC.historyWith P (postInsSlotOps P (LC.Ref k) VA VB i C) ψ i := by
        change LC.historyWith P _ ψ i = LC.historyWith P _ ψ i
        exact LC.historyWith_congr P ψ fun j hj => by
          have hne : j ≠ i := fun he => by subst he; exact Nat.lt_irrefl _ hj
          simp [LC.insOps, LC.insAt, postInsSlotOps, hne]
      rw [LC.runHist_succ P VA VB _ ψ i.isLt, LC.historyWith_succ P _ ψ i.isLt,
        LAppMarkWAux.insOps_insAt_self, hprev,
        slotOp_markDVA_w_eq_mul_post P S p L θ hi]
      simp only [postInsSlotOps, if_true, C, P_run, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨i, i.isLt⟩),
        ← Matrix.mul_assoc (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨i, i.isLt⟩),
        show LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨i, i.isLt⟩ =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i from rfl,
        (envRegOp_commute_midOp P (LC.Ref k) i i (markProjRegA k)).symm.eq]
      simp only [Matrix.mul_assoc, C, P_run, VA, VB]
    | succ t ht ih =>
      by_cases hL : t < P.L
      · let j : Fin P.L := ⟨t, hL⟩
        have hne : j ≠ i := fun he => by have := congrArg Fin.val he; dsimp only [j] at this; omega
        rw [LC.runHist_succ P VA VB _ ψ hL, LC.historyWith_succ P _ ψ hL, ih,
          LAppMarkWAux.insOps_insAt_ne P VA VB hne]
        simp only [postInsSlotOps, show (⟨t, hL⟩ : Fin P.L) ≠ i from hne, if_false,
          Matrix.mulVec_mulVec]
        congr 1
        have h1 : Commute P_run (LC.slotOp P (LC.Ref k) VA VB j) :=
          envRegOp_commute_slotOp_of_ne P VA VB hne.symm (markProjRegA k)
        have h2 : Commute P_run (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j) :=
          envRegOp_commute_midOp P (LC.Ref k) i j (markProjRegA k)
        rw [show LC.slotOp P (LC.Ref k) VA VB j * P_run =
            P_run * LC.slotOp P (LC.Ref k) VA VB j from h1.symm.eq,
          ← Matrix.mul_assoc, show LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j * P_run =
            P_run * LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j from h2.symm.eq,
          Matrix.mul_assoc]
      · have hge : P.L ≤ t := not_lt.mp hL
        rw [LC.runHist_succ_of_le P VA VB _ ψ hge, LC.historyWith_succ_of_le P _ ψ hge, ih]
  rw [LC.runWith, LC.finalWith_def, LC.finalWith_def,
    show LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i))) ψ P.L =
      LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i)) ψ P.L from rfl,
    hhist P.L i.isLt, Matrix.mulVec_mulVec]
  have hpost : LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * P_run =
      P_out * LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) := by
    rw [show P_run = LC.liftRun P P_ref from LAppMarkWAAux.liftRun_envProdRefEnv_single P i _,
      show P_out = LC.lift P P_ref from LAppMarkWAAux.lift_envProdRefEnv_single P i _]
    exact LC.postOp_mul_liftRun P P_ref
  rw [hpost, ← Matrix.mulVec_mulVec]

end LAppMarkWAux

section DerivProps

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- **Orthogonality across `L` and squared compression `p` of `∂_{W, L} V_A`**:
`(∂_{W, L₁} V_A)ᴴ (∂_{W, L₂} V_A) = p δ_{L₁, L₂} Π_0` (for `0 ≤ p`). -/
theorem conjTranspose_markDVA_w_mul_markDVA_w {p : ℝ} (hp0 : 0 ≤ p) (L₁ L₂ : LC.PIdx k)
    (θ : LC.Theta2 k) :
    (markDVA_w S p L₁ θ)ᴴ * markDVA_w S p L₂ θ =
      (if L₁ = L₂ then (p : ℂ) else 0) • S.pathProj .zero := by
  rw [LAppMarkWAux.conjTranspose_mul_eq_sum_krausOf]
  simp_rw [LAppMarkWAux.krausOf_markDVA_w]
  rw [LC.Lab2.sum_univ]
  simp only [LC.Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_zero,
    Matrix.zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
      (LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L₁) * LC.branchA2 S p θ (.mark f u v))ᴴ *
        (LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L₂) * LC.branchA2 S p θ (.mark f u v)) =
      (LAppMarkWAux.star_amp2_mul_amp2 k |> fun _ =>
        ((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (p : ℂ) * (LC.pauli L₁ * LC.pauli L₂) v v) •
        ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          (Matrix.single u u 1) := by
    intro f u v
    rw [LAppMarkWAux.rotGen_mul_branchA2_mark, LAppMarkWAux.rotGen_mul_branchA2_mark,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      LAppMarkWAux.sum_mark_coreOp_adj_mul S θ f u v u v
        (fun h => Complex.I * (LC.flowSign h : ℂ)) (fun h => Complex.I * (LC.flowSign h : ℂ))
        (LC.pauli L₁) (LC.pauli L₂)]
    have hsc1 : star (LC.amp2 k * (Real.sqrt p : ℂ)) * (LC.amp2 k * (Real.sqrt p : ℂ)) =
        ((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (p : ℂ) := by
      rw [star_mul', show star (LC.amp2 k) * star (Real.sqrt p : ℂ) *
          (LC.amp2 k * (Real.sqrt p : ℂ)) =
          (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) by ring,
        LAppMarkWAux.star_amp2_mul_amp2, LAppMarkWAux.star_ofReal_sqrt_mul_self hp0]
      push_cast; rfl
    have hsc2 : ∀ h : Fin 2,
        star (Complex.I * (LC.flowSign (h + f) : ℂ)) * (Complex.I * (LC.flowSign (h + f) : ℂ)) = 1 := by
      intro h; fin_cases h <;> fin_cases f <;> simp [LC.flowSign]
    simp_rw [hsc2, one_mul, (LC.pauli_isHermitian L₁).eq, ← Finset.smul_sum, hsc1, smul_smul]
  simp_rw [hterm]
  have hsum_u : ∑ u : TC.Dat k, ∑ h : Fin 2,
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1) =
      S.pathProj .zero := by
    rw [Finset.sum_comm]
    have h1 : ∀ h : Fin 2,
        ∑ u : TC.Dat k, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
          (Matrix.single u u 1) =
        S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := by
      intro h
      have hlin : ∀ (t : Finset (TC.Dat k)),
          ∑ u ∈ t, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            (Matrix.single u u 1) =
          S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
            (∑ u ∈ t, Matrix.single u u 1) := by
        intro t; classical
        induction t using Finset.induction_on with
        | empty => simp [TC.Sectors.coreOp_zero_right]
        | insert u t hu ih =>
          rw [Finset.sum_insert hu, Finset.sum_insert hu, ih, TC.Sectors.coreOp_add_right]
      rw [hlin, LAppMarkWAux.sum_single_diag]
    simp_rw [h1]
    rw [Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid, TC.Sectors.pathProj]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsum_v : ∑ v : TC.Dat k, (LC.pauli L₁ * LC.pauli L₂) v v =
      if L₁ = L₂ then ((2 : ℝ) ^ k : ℂ) else 0 := by
    have htr := LC.trace_pauli_mul L₁ L₂
    rw [Matrix.trace] at htr
    simpa [Matrix.diag_apply, TC.card_dat] using htr
  calc ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
          (((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (p : ℂ) * (LC.pauli L₁ * LC.pauli L₂) v v) •
            ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
              (Matrix.single u u 1)
      = ∑ _f : Fin 2, ∑ u : TC.Dat k,
          (((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (p : ℂ) *
            (if L₁ = L₂ then ((2 : ℝ) ^ k : ℂ) else 0)) •
            ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
              (Matrix.single u u 1) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_smul, ← Finset.mul_sum, hsum_v]
    _ = (2 * (((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (p : ℂ) *
          (if L₁ = L₂ then ((2 : ℝ) ^ k : ℂ) else 0))) • S.pathProj .zero := by
          refine (Finset.sum_congr rfl fun _ _ => (Finset.smul_sum ..).symm).trans ?_
          simp_rw [hsum_u]
          rw [← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat]
    _ = (if L₁ = L₂ then (p : ℂ) else 0) • S.pathProj .zero := by
          congr 1
          have h2ne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := pow_ne_zero k two_ne_zero
          by_cases hL : L₁ = L₂
          · subst hL; simp only [if_true]; push_cast; field_simp [h2ne]
          · simp [hL]

/-- `∂_{W, L} S_i` is centered against `S_i` (by the fresh mark sign `f`, even when `L = 0`). -/
theorem markDVA_w_centeredIns (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) (i : Fin P.L) :
    LC.CenteredIns P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i
      (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i) := by
  by_cases hi : P.pattern i = false
  · change (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i)ᴴ *
      LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i = 0
    rw [LAppMarkWAux.slotOp_adj_mul_slotOp_of_pattern_false P _ _ _ _ hi]
    have hzero : (LC.boxA2 S p 0 0 0 θ)ᴴ * markDVA_w S p L θ = 0 := by
      rw [LAppMarkWAux.conjTranspose_mul_eq_sum_krausOf]
      simp_rw [LAppMarkWAux.krausOf_boxA2_tau_zero, LAppMarkWAux.krausOf_markDVA_w]
      rw [LC.Lab2.sum_univ]
      simp only [LC.Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Matrix.mul_zero,
        Finset.sum_const_zero, zero_add, add_zero]
      have hterm : ∀ (f : Fin 2) (u v : TC.Dat k),
          (LC.branchA2 S p θ (.mark f u v))ᴴ *
            (LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) * LC.branchA2 S p θ (.mark f u v)) =
          (LC.flowSign f : ℂ) •
            ((star (LC.amp2 k * (Real.sqrt p : ℂ)) * (LC.amp2 k * (Real.sqrt p : ℂ))) •
              ∑ h : Fin 2, (Complex.I * (LC.flowSign h : ℂ) * (LC.pauli L) v v) •
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                  (Matrix.single u u 1)) := by
        intro f u v
        rw [LAppMarkWAux.rotGen_mul_branchA2_mark, LAppMarkWAux.branchA2_mark_eq,
          Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hsum := LAppMarkWAux.sum_mark_coreOp_adj_mul S θ f u v u v
          (fun _ => 1) (fun h => Complex.I * (LC.flowSign h : ℂ)) 1 (LC.pauli L)
        simp only [one_smul, Matrix.mul_one, star_one, one_mul, Matrix.conjTranspose_one] at hsum
        rw [hsum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [smul_smul, smul_smul, smul_smul, show (LC.flowSign (h + f) : ℂ) =
          (LC.flowSign h : ℂ) * (LC.flowSign f : ℂ) by fin_cases h <;> fin_cases f <;> simp [LC.flowSign]]
        congr 1; ring
      simp_rw [hterm]
      have hf0 : ∑ f : Fin 2, (LC.flowSign f : ℂ) = 0 := by
        rw [Fin.sum_univ_two]; simp [LC.flowSign]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [← Finset.sum_smul, hf0, zero_smul]
    rw [hzero, Matrix.zero_kronecker, Matrix.zero_kronecker, Matrix.zero_mul]
  · have ht : P.pattern i = true := by cases h : P.pattern i <;> simp_all
    change _ * LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i = 0
    rw [LAppMarkWAux.slotOp_markDVA_w_of_pattern_true P S p L θ ht, Matrix.mul_zero]

/-- `‖∂_{W, L} v_first(θ)‖₂² ≤ P.countA * p` (by orthogonality across `i` and
`conjTranspose_markDVA_w_mul_markDVA_w`). -/
theorem markDvW_normSq_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (L : LC.PIdx k) (θ : LC.Theta2 k) :
    ∑ ω, ‖markDvW P S p L θ ω‖ ^ 2 ≤ (P.countA : ℝ) * p := by
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := LC.basisInput_norm S false
  let E : Fin P.L → CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    fun i => LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 i
  have hEc : ∀ i, LC.CenteredIns P VA VB i (E i) := fun i => markDVA_w_centeredIns P S p L θ i
  have hEl : ∀ i, LC.InsLocal P (LC.insAt P i (E i)) := fun i =>
    LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ 0 i)
  have hexp :
      ∑ ω, ‖markDvW P S p L θ ω‖ ^ 2 =
        ∑ i : Fin P.L, ∑ ω, ‖LC.runWith P VA VB (LC.insAt P i (E i)) ψ ω‖ ^ 2 := by
    have hc :
        ((∑ ω, ‖markDvW P S p L θ ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin P.L, ∑ ω, ‖LC.runWith P VA VB (LC.insAt P i (E i)) ψ ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [← LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_sum]
      simp_rw [← LAppMarkWAAux.star_dotProduct_self]
      unfold markDvW
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single i₁]
      · intro i₂ _ hne
        have horth := LC.orthogonal_last P VA VB hA hB (Ne.symm hne) (hEc i₁) (hEc i₂)
          (LC.suppLT_one _) (by simp [LC.insAt]) (fun j hj => by simp [LC.insAt, Ne.symm (ne_of_lt hj)])
          (hEl i₁) (by simp [LC.insAt]) (fun j hj => by simp [LC.insAt, Ne.symm (ne_of_lt hj)])
          (hEl i₂) ψ ψ
        simpa [LC.lift_one, Matrix.one_mulVec] using horth
      · intro h; exact (h (Finset.mem_univ i₁)).elim
    exact_mod_cast hc
  have hdiag : ∀ i : Fin P.L,
      ∑ ω, ‖LC.runWith P VA VB (LC.insAt P i (E i)) ψ ω‖ ^ 2 ≤
        if P.pattern i = false then p else 0 := by
    intro i
    by_cases hi : P.pattern i = false
    · rw [if_pos hi]
      have hcancel :
          star (LC.runWith P VA VB (LC.insAt P i (E i)) ψ) ⬝ᵥ
            LC.runWith P VA VB (LC.insAt P i (E i)) ψ =
          star (LC.runHist P VA VB (LC.insAt P i (E i)) ψ ((i : ℕ) + 1)) ⬝ᵥ
            LC.runHist P VA VB (LC.insAt P i (E i)) ψ ((i : ℕ) + 1) := by
        have h := LC.cancel_backwards P VA VB hA hB (LC.suppLT_one ((i : ℕ) + 1))
          (fun j hj => by
            have hne : j ≠ i := fun he => by subst he; omega
            show LC.insAt P i (E i) j = none; simp [LC.insAt, hne])
          (fun j hj => by
            have hne : j ≠ i := fun he => by subst he; omega
            show LC.insAt P i (E i) j = none; simp [LC.insAt, hne])
          (hEl i) ψ ψ
        simpa [LC.lift_one, LC.liftRun_one, Matrix.one_mulVec] using h
      have hprev : LC.runHist P VA VB (LC.insAt P i (E i)) ψ i = LC.history P VA VB ψ i := by
        rw [← LC.runHist_none P VA VB ψ]
        exact LC.runHist_congr P VA VB ψ fun j hj => by
          simp [LC.insAt, show j ≠ i from fun he => by subst he; exact Nat.lt_irrefl _ hj]
      have hstep :
          star (LC.runHist P VA VB (LC.insAt P i (E i)) ψ ((i : ℕ) + 1)) ⬝ᵥ
            LC.runHist P VA VB (LC.insAt P i (E i)) ψ ((i : ℕ) + 1) =
          star (LC.history P VA VB ψ i) ⬝ᵥ
            (((E i)ᴴ * E i) *ᵥ LC.history P VA VB ψ i) := by
        rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self,
          hprev, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.midOp_isometry, Matrix.one_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec]
      have hEE : (E i)ᴴ * E i =
          (p : ℂ) • (((S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
              (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
            LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i) := by
        dsimp only [E]
        rw [LAppMarkWAux.slotOp_adj_mul_slotOp_of_pattern_false P _ _ _ _ hi,
          conjTranspose_markDVA_w_mul_markDVA_w S hp.1 L L θ, if_pos rfl,
          Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_mul]
      have hbl : LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
          LC.history P VA VB ψ i = LC.history P VA VB ψ i :=
        LC.history_blankFrom P VA VB ψ i i le_rfl
      have hhist_norm : ∑ ω, ‖LC.history P VA VB ψ i ω‖ ^ 2 = 1 := by
        have hk := LC.history_inner P VA VB hA hB ψ ψ i
        rw [LAppMarkWAAux.star_dotProduct_self, LAppMarkWAAux.star_dotProduct_self, hψ,
          Complex.ofReal_one] at hk
        exact_mod_cast hk
      let P0 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
        (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
      have hProj_le : P0 ≤ 1 := by
        rw [Matrix.le_iff]
        have hP : P0ᴴ = P0 := by
          dsimp only [P0]
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
            S.conjTranspose_pathProj, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
        have hP2 : P0 * P0 = P0 := by
          dsimp only [P0]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            S.pathProj_mul_pathProj_self, Matrix.mul_one, Matrix.mul_one]
        have hsub : (1 - P0)ᴴ * (1 - P0) = 1 - P0 := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, hP2]
          abel
        rw [← hsub]; exact Matrix.posSemidef_conjTranspose_mul_self _
      have heq : ∑ ω, ‖LC.runWith P VA VB (LC.insAt P i (E i)) ψ ω‖ ^ 2 =
          p * (star (LC.history P VA VB ψ i) ⬝ᵥ (P0 *ᵥ LC.history P VA VB ψ i)).re := by
        have hc := congrArg Complex.re (hcancel.trans hstep)
        rw [LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_re, hEE, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, hbl, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hc
        exact hc
      rw [heq]
      have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hProj_le)
        (LC.history P VA VB ψ i)
      rw [hhist_norm, one_mul] at hq
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq hp.1
    · have ht : P.pattern i = true := Bool.eq_true_of_not_eq_false hi
      rw [if_neg hi]
      have hz : LC.runWith P VA VB (LC.insAt P i (E i)) ψ = 0 := by
        have hstep : LC.runHist P VA VB (LC.insAt P i (E i)) ψ ((i : ℕ) + 1) = 0 := by
          rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self]
          dsimp only [E]
          rw [LAppMarkWAux.slotOp_markDVA_w_of_pattern_true P S p L θ ht, Matrix.zero_mulVec,
            Matrix.mulVec_zero]
        have hprop : ∀ t, (i : ℕ) + 1 ≤ t → t ≤ P.L →
            LC.runHist P VA VB (LC.insAt P i (E i)) ψ t = 0 := by
          intro t ht1
          induction t, ht1 using Nat.le_induction with
          | base => intro _; exact hstep
          | succ t ht' ih =>
            intro htL
            rw [LC.runHist_succ P VA VB _ ψ (Nat.lt_of_succ_le htL),
              ih (Nat.le_of_lt (Nat.lt_of_succ_le htL)), Matrix.mulVec_zero, Matrix.mulVec_zero]
        rw [LC.runWith, LC.finalWith_def,
          show LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ P.L =
            LC.runHist P VA VB (LC.insAt P i (E i)) ψ P.L from rfl,
          hprop P.L i.isLt le_rfl, Matrix.mulVec_zero]
      simp [hz]
  rw [hexp]
  calc ∑ i : Fin P.L, ∑ ω, ‖LC.runWith P VA VB (LC.insAt P i (E i)) ψ ω‖ ^ 2
      ≤ ∑ i : Fin P.L, (if P.pattern i = false then p else 0) := Finset.sum_le_sum fun i _ => hdiag i
    _ = (P.countA : ℝ) * p := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

end DerivProps

/-! ### The three derivative regimes (`s < i`, `i < s`, `i = s`) and `derivW_le` (`[H19]` (5)) -/

section DerivBounds

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (des : Design (TC.Dat k))

set_option maxHeartbeats 800000 in
/-- **Regime `s < i`** (derivative strictly after the mark):
`‖DW_gt(θ)‖² ≤ (11000 / cs.lam) * p * b`. -/
theorem markDW_gt_sq_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) :
    ∑ ω, ‖markDW_gt P S des HP.a HP.p θ ω‖ ^ 2 ≤ (11000 / cs.lam) * (HP.p * HP.b) := by
  let VA := LC.boxA2 S HP.p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hp : HP.p ∈ Set.Icc (0 : ℝ) 1 := LC.highP_mem_Icc HP
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  have hlift_sum_s : ∀ (u : Finset (Fin P.L))
      (X : Fin P.L → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ s ∈ u, X s) = ∑ s ∈ u, LC.lift P (X s) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert s u hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, LC.lift_add, ih]
  have hliftRun_sum_L : ∀ (u : Finset (LC.PIdx k))
      (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.liftRun P (∑ L ∈ u, X L) = ∑ L ∈ u, LC.liftRun P (X L) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.liftRun]
    | insert L u hL' ih => rw [Finset.sum_insert hL', Finset.sum_insert hL', LC.liftRun_add, ih]
  let g (i : Fin P.L) : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    ∑ L : LC.PIdx k, LC.lift P (BL_prefix P des HP.a i L) *ᵥ
      LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ
  have hgt_eq : markDW_gt P S des HP.a HP.p θ = ∑ i : Fin P.L, g i := by
    unfold markDW_gt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp only [BL_prefix, hlift_sum_s, Matrix.sum_mulVec, VA, VB, ψ]
  -- Cross terms i₁ ≠ i₂ vanish by LC.orthogonal_last
  have hexp :
      ∑ ω, ‖markDW_gt P S des HP.a HP.p θ ω‖ ^ 2 = ∑ i : Fin P.L, ∑ ω, ‖g i ω‖ ^ 2 := by
    have hc' :
        ((∑ ω, ‖markDW_gt P S des HP.a HP.p θ ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin P.L, ∑ ω, ‖g i ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [← LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_sum]
      simp_rw [← LAppMarkWAAux.star_dotProduct_self]
      rw [hgt_eq, star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single i₁]
      · intro i₂ _ hne
        dsimp only [g]
        rw [star_sum, sum_dotProduct]
        refine Finset.sum_eq_zero fun L₁ _ => ?_
        rw [dotProduct_sum]
        refine Finset.sum_eq_zero fun L₂ _ => ?_
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          LC.lift_conjTranspose, ← LC.lift_mul]
        have hsupp : LC.SuppLT (max (i₁ : ℕ) (i₂ : ℕ))
            ((BL_prefix P des HP.a i₁ L₁)ᴴ * BL_prefix P des HP.a i₂ L₂) := by
          have hs1 : LC.SuppLT (i₁ : ℕ) (BL_prefix P des HP.a i₁ L₁) :=
            LC.SuppLT.sum _ fun s hs => (suppLE_markBW P des HP.a L₁ s).mono (Finset.mem_filter.mp hs).2
          have hs2 : LC.SuppLT (i₂ : ℕ) (BL_prefix P des HP.a i₂ L₂) :=
            LC.SuppLT.sum _ fun s hs => (suppLE_markBW P des HP.a L₂ s).mono (Finset.mem_filter.mp hs).2
          exact (hs1.mono (le_max_left _ _)).conjTranspose.mul (hs2.mono (le_max_right _ _))
        exact LC.orthogonal_last P VA VB hA hB (Ne.symm hne)
          (markDVA_w_centeredIns P S HP.p L₁ θ i₁) (markDVA_w_centeredIns P S HP.p L₂ θ i₂) hsupp
          (by simp [LC.insAt]) (fun j hj => by simp [LC.insAt, Ne.symm (ne_of_lt hj)])
          (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ 0 i₁))
          (by simp [LC.insAt]) (fun j hj => by simp [LC.insAt, Ne.symm (ne_of_lt hj)])
          (LC.insLocal_insAt P (LC.keepsBlank_slotOp P _ 0 i₂)) ψ ψ
      · intro h; exact (h (Finset.mem_univ i₁)).elim
    exact_mod_cast hc'
  -- Bound each diagonal term i ∈ Fin P.L
  have hdiag : ∀ i : Fin P.L,
      ∑ ω, ‖g i ω‖ ^ 2 ≤
        if P.pattern i = false then
          (17000 / cs.lam) * (HP.p / (4 : ℝ) ^ k) * (HP.p * HP.b)
        else 0 := by
    intro i
    by_cases hi : P.pattern i = false
    · rw [if_pos hi]
      have hgi : ∑ ω, ‖g i ω‖ ^ 2 =
          ∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
            (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
              LC.history P VA VB ψ i)) ω‖ ^ 2 := by
        have h1 : g i = LC.propagate P VA VB ((i : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
              ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                  LC.history P VA VB ψ i)) := by
          dsimp only [g]
          rw [Matrix.mulVec_sum, LAppMarkWAux.propagate_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          have hsupp : LC.SuppLT (i : ℕ) (BL_prefix P des HP.a i L) :=
            LC.SuppLT.sum _ fun s hs => (suppLE_markBW P des HP.a L s).mono (Finset.mem_filter.mp hs).2
          rw [LC.runWith_eq_propagate P VA VB (τ := (i : ℕ) + 1) (fun j hj => by
                simp [LC.insAt, show j ≠ i from fun he => by subst he; omega]),
            LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB (hsupp.mono (Nat.le_succ _)),
            LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self,
            show LC.runHist P VA VB
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ i =
                LC.history P VA VB ψ i by
              rw [← LC.runHist_none P VA VB ψ]
              exact LC.runHist_congr P VA VB ψ fun j hj => by
                simp [LC.insAt, show j ≠ i from fun he => by subst he; exact Nat.lt_irrefl _ hj],
            Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun P i, ← Matrix.mulVec_mulVec]
        rw [h1]
        have hbl : LC.BlankFrom P ((i : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
              ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                  LC.history P VA VB ψ i)) := by
          refine (LC.BlankFrom.sum _ fun L _ => ?_).midOp_mulVec i
          have hsupp : LC.SuppLT (i : ℕ) (BL_prefix P des HP.a i L) :=
            LC.SuppLT.sum _ fun s hs => (suppLE_markBW P des HP.a L s).mono (Finset.mem_filter.mp hs).2
          exact (LC.keepsBlank_slotOp P (markDVA_w S HP.p L θ) 0 i _
            (LC.history_blankFrom P VA VB ψ i)).liftRun_mulVec (hsupp.mono (Nat.le_succ _))
        have hiso : star (LC.propagate P VA VB ((i : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                    LC.history P VA VB ψ i))) ⬝ᵥ
              LC.propagate P VA VB ((i : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                    LC.history P VA VB ψ i)) =
            star (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                    LC.history P VA VB ψ i)) ⬝ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                    LC.history P VA VB ψ i)) := by
          simpa [LC.lift_one, LC.liftRun_one, Matrix.one_mulVec] using
            LC.suffix_cancel P VA VB hA hB (LC.suppLT_one ((i : ℕ) + 1))
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                    LC.history P VA VB ψ i)) hbl
        have hmid : star (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                    LC.history P VA VB ψ i)) ⬝ᵥ
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                    LC.history P VA VB ψ i)) =
            star (∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
              (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                LC.history P VA VB ψ i)) ⬝ᵥ
            (∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
              (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                LC.history P VA VB ψ i)) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            LC.midOp_isometry, Matrix.one_mulVec]
        have := hiso.trans hmid
        rw [LAppMarkWAAux.star_dotProduct_self, LAppMarkWAAux.star_dotProduct_self] at this
        exact_mod_cast this
      rw [hgi]
      have hrew : ∑ L : LC.PIdx k, LC.liftRun P (BL_prefix P des HP.a i L) *ᵥ
            (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ LC.history P VA VB ψ i) =
          ∑ r ∈ prefixSeqs P.L des i, (LC.liftRun P (devPrefixRefEnv P.L des i r))ᴴ *ᵥ
            (∑ L : LC.PIdx k, LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ
              (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                recHistory P des VA VB ψ r i)) := by
        have hliftRun_sum_r : ∀ (u : Finset (SampleSeq P.L des))
            (X : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
            LC.liftRun P (∑ r ∈ u, X r) = ∑ r ∈ u, LC.liftRun P (X r) := by
          intro u X; classical
          induction u using Finset.induction_on with
          | empty => simp [LC.liftRun]
          | insert r u hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.liftRun_add, ih]
        simp_rw [BL_prefix_eq_sum_prefix, hliftRun_sum_r, Matrix.sum_mulVec]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun L _ => ?_
        have hsupp : LC.SuppLT (i : ℕ) (devPrefixRefEnv P.L des i r) :=
          LAppMarkWAAux.suppLT_envProdRefEnv_lt i _ fun j hj => if_neg (not_lt.mpr hj)
        rw [LC.liftRun_mul, LC.liftRun_mul, LC.liftRun_conjTranspose,
          ← Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des i r)ᴴ *
            LC.liftRun P (BL_prefix_r P des HP.a i L r)),
          ← Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des i r)ᴴ),
          Matrix.mulVec_mulVec (LC.history P VA VB ψ i)
            (LC.liftRun P (devPrefixRefEnv P.L des i r))
            (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i),
          LC.liftRun_mul_slotOp P _ 0 hsupp le_rfl,
          ← Matrix.mulVec_mulVec, LAppMarkWAux.liftRun_devPrefix_mulVec_history]
      rw [hrew]
      simp_rw [LC.liftRun_conjTranspose]
      refine (devPrefix_conjTranspose_sum_mulVec_normSq_le P des i _).trans ?_
      have horth_r : ∀ r ∈ prefixSeqs P.L des i,
          ∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ
              (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                recHistory P des VA VB ψ r i)) ω‖ ^ 2 ≤
          HP.p * ∑ L : LC.PIdx k, ∑ ω,
            ‖(LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ recHistory P des VA VB ψ r i) ω‖ ^ 2 := by
        intro r _
        let P0 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
          (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
            (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
        have hc :
            ((∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ
                (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i *ᵥ
                  recHistory P des VA VB ψ r i)) ω‖ ^ 2 : ℝ) : ℂ) =
            ∑ L : LC.PIdx k, (HP.p : ℂ) *
              (star (LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ recHistory P des VA VB ψ r i) ⬝ᵥ
                (P0 *ᵥ
                  (LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ recHistory P des VA VB ψ r i))) := by
          rw [← LAppMarkWAAux.star_dotProduct_self, star_sum, sum_dotProduct]
          refine Finset.sum_congr rfl fun L₁ _ => ?_
          rw [dotProduct_sum, Finset.sum_eq_single L₁]
          · have hsupp₁ : LC.SuppLT (i : ℕ) (BL_prefix_r P des HP.a i L₁ r) :=
              LC.SuppLT.sum _ fun s hs => (suppLE_markBW_r P des HP.a L₁ s r).mono (Finset.mem_filter.mp hs).2
            have hP_comm : Commute P0 (LC.liftRun P (BL_prefix_r P des HP.a i L₁ r)) := by
              show _ * _ = _ * _
              ext ⟨⟨x₁, m₁⟩, q₁⟩ ⟨⟨x₂, m₂⟩, q₂⟩
              rw [Matrix.mul_apply, Matrix.mul_apply,
                Finset.sum_eq_single ((x₂, m₁), q₁), Finset.sum_eq_single ((x₁, m₂), q₂)]
              · simp [P0, Matrix.kroneckerMap_apply, Matrix.one_apply, LC.liftRun_apply, mul_comm]
              · intro ⟨⟨x', m'⟩, q'⟩ _ hne
                simp only [P0, Matrix.kroneckerMap_apply, Matrix.one_apply, LC.liftRun_apply]
                by_cases h1 : (x₁, m₁) = (x', m')
                · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
                  by_cases h2 : m₁ = m₂ ∧ q' = q₂
                  · rcases h2 with ⟨rfl, rfl⟩; exact (hne rfl).elim
                  · simp only [if_true]
                    by_cases hm : m₁ = m₂
                    · subst hm; simp [show q' ≠ q₂ from fun hq => h2 ⟨rfl, hq⟩]
                    · simp [hm]
                · simp [h1]
              · intro h; exact (h (Finset.mem_univ _)).elim
              · intro ⟨⟨x', m'⟩, q'⟩ _ hne
                simp only [P0, Matrix.kroneckerMap_apply, Matrix.one_apply, LC.liftRun_apply]
                by_cases h2 : (x', m') = (x₂, m₂)
                · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                  by_cases h1 : m₁ = m' ∧ q₁ = q'
                  · rcases h1 with ⟨rfl, rfl⟩; exact (hne rfl).elim
                  · simp only [if_true]
                    by_cases hm : m₁ = m'
                    · subst hm; simp [show q₁ ≠ q' from fun hq => h1 ⟨rfl, hq⟩]
                    · simp [hm]
                · simp [h2]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hbl : LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                recHistory P des VA VB ψ r i = recHistory P des VA VB ψ r i := by
              ext ω; rw [LC.blankProj_mulVec_apply]; split_ifs with h
              · rfl
              · exact (recHistory_blank P des VA VB ψ r i ω h).symm
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec _ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 i)ᴴ,
              LC.liftRun_conjTranspose,
              LC.slotOp_conjTranspose_mul_liftRun P _ 0 hsupp₁.conjTranspose le_rfl,
              ← Matrix.mulVec_mulVec _ (LC.liftRun P (BL_prefix_r P des HP.a i L₁ r)ᴴ),
              Matrix.mulVec_mulVec _ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 i)ᴴ,
              LC.slotOp_conjTranspose_mul_liftRun P _ 0 hsupp₁ le_rfl,
              ← Matrix.mulVec_mulVec _ (LC.liftRun P (BL_prefix_r P des HP.a i L₁ r)),
              Matrix.mulVec_mulVec _ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 i)ᴴ,
              LAppMarkWAux.slotOp_adj_mul_slotOp_of_pattern_false P _ _ _ _ hi,
              conjTranspose_markDVA_w_mul_markDVA_w S hp.1 L₁ L₁ θ, if_pos rfl,
              Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mulVec,
              Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
            congr 1
            rw [← Matrix.mulVec_mulVec _ P0 (LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i), hbl,
              Matrix.mulVec_mulVec _ (LC.liftRun P (BL_prefix_r P des HP.a i L₁ r)) P0,
              ← hP_comm.eq,
              ← Matrix.mulVec_mulVec _ P0 (LC.liftRun P (BL_prefix_r P des HP.a i L₁ r)),
              ← LC.liftRun_conjTranspose, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          · intro L₂ _ hne
            have hsupp₁ : LC.SuppLT (i : ℕ) (BL_prefix_r P des HP.a i L₁ r) :=
              LC.SuppLT.sum _ fun s hs => (suppLE_markBW_r P des HP.a L₁ s r).mono (Finset.mem_filter.mp hs).2
            have hsupp₂ : LC.SuppLT (i : ℕ) (BL_prefix_r P des HP.a i L₂ r) :=
              LC.SuppLT.sum _ fun s hs => (suppLE_markBW_r P des HP.a L₂ s r).mono (Finset.mem_filter.mp hs).2
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec _ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 i)ᴴ,
              LC.liftRun_conjTranspose,
              LC.slotOp_conjTranspose_mul_liftRun P _ 0 hsupp₁.conjTranspose le_rfl,
              ← Matrix.mulVec_mulVec _ (LC.liftRun P (BL_prefix_r P des HP.a i L₁ r)ᴴ),
              Matrix.mulVec_mulVec _ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 i)ᴴ,
              LC.slotOp_conjTranspose_mul_liftRun P _ 0 hsupp₂ le_rfl,
              ← Matrix.mulVec_mulVec _ (LC.liftRun P (BL_prefix_r P des HP.a i L₂ r)),
              Matrix.mulVec_mulVec _ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 i)ᴴ,
              LAppMarkWAux.slotOp_adj_mul_slotOp_of_pattern_false P _ _ _ _ hi,
              conjTranspose_markDVA_w_mul_markDVA_w S hp.1 L₁ L₂ θ, if_neg (Ne.symm hne),
              zero_smul, Matrix.zero_kronecker, Matrix.zero_kronecker, Matrix.zero_mul,
              Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hre := congrArg Complex.re hc
        simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] at hre
        rw [hre, Finset.mul_sum]
        refine Finset.sum_le_sum fun L _ => ?_
        have hProj_le : P0 ≤ 1 := by
          rw [Matrix.le_iff]
          have hP : P0ᴴ = P0 := by
            dsimp only [P0]
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
              S.conjTranspose_pathProj, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
          have hP2 : P0 * P0 = P0 := by
            dsimp only [P0]
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              S.pathProj_mul_pathProj_self, Matrix.mul_one, Matrix.mul_one]
          have hsub : (1 - P0)ᴴ * (1 - P0) = 1 - P0 := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.one_mul, hP2]
            abel
          rw [← hsub]; exact Matrix.posSemidef_conjTranspose_mul_self _
        have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hProj_le)
          (LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ recHistory P des VA VB ψ r i)
        rw [one_mul] at hq
        exact mul_le_mul_of_nonneg_left hq hp.1
      calc ∑ r ∈ prefixSeqs P.L des i, _
          ≤ ∑ r ∈ prefixSeqs P.L des i, HP.p * ∑ L : LC.PIdx k, ∑ ω,
              ‖(LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ recHistory P des VA VB ψ r i) ω‖ ^ 2 :=
            Finset.sum_le_sum horth_r
        _ = HP.p * ∑ L : LC.PIdx k, ∑ r ∈ prefixSeqs P.L des i, ∑ ω,
              ‖(LC.liftRun P (BL_prefix_r P des HP.a i L r) *ᵥ recHistory P des VA VB ψ r i) ω‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ HP.p * ∑ _L : LC.PIdx k, (17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun L _ => sum_BL_prefix_r_sq_le P S des HP hL hlam θ i L) hp.1
        _ = (17000 / cs.lam) * (HP.p / (4 : ℝ) ^ k) * (HP.p * HP.b) := by
            rw [Finset.sum_const, Finset.card_univ, show Fintype.card (LC.PIdx k) = 4 ^ k by simp [← mul_pow],
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h4]
    · have ht : P.pattern i = true := Bool.eq_true_of_not_eq_false hi
      rw [if_neg hi]
      have hz : g i = 0 := by
        refine Finset.sum_eq_zero fun L _ => ?_
        have hr0 : LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ = 0 := by
          have hstep : LC.runHist P VA VB
              (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ ((i : ℕ) + 1) = 0 := by
            rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self,
              LAppMarkWAux.slotOp_markDVA_w_of_pattern_true P S HP.p L θ ht,
              Matrix.zero_mulVec, Matrix.mulVec_zero]
          have hprop : ∀ t, (i : ℕ) + 1 ≤ t → t ≤ P.L →
              LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ t = 0 := by
            intro t ht1
            induction t, ht1 using Nat.le_induction with
            | base => intro _; exact hstep
            | succ t ht' ih =>
              intro htL
              rw [LC.runHist_succ P VA VB _ ψ (Nat.lt_of_succ_le htL),
                ih (Nat.le_of_lt (Nat.lt_of_succ_le htL)), Matrix.mulVec_zero, Matrix.mulVec_zero]
          rw [LC.runWith]; change LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ P.L = 0
          rw [hprop P.L i.isLt le_rfl, Matrix.mulVec_zero]
        rw [hr0, Matrix.mulVec_zero]
      simp [hz]
  rw [hexp]
  calc ∑ i : Fin P.L, ∑ ω, ‖g i ω‖ ^ 2
      ≤ ∑ i : Fin P.L, (if P.pattern i = false then
          (17000 / cs.lam) * (HP.p / (4 : ℝ) ^ k) * (HP.p * HP.b) else 0) :=
        Finset.sum_le_sum fun i _ => hdiag i
    _ = (P.countA : ℝ) * ((17000 / cs.lam) * (HP.p / (4 : ℝ) ^ k) * (HP.p * HP.b)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    _ = (17000 / cs.lam) * ((P.countA : ℝ) * HP.p / (4 : ℝ) ^ k) * (HP.p * HP.b) := by ring
    _ ≤ (17000 / cs.lam) * ((HP.m : ℝ) * HP.p / (4 : ℝ) ^ k) * (HP.p * HP.b) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity [cs.lam_pos]))
          (by positivity [HP.p_pos, HP.b_pos])
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ HP.p_pos.le) (by positivity)
        exact_mod_cast hc.countA_le
    _ ≤ (17000 / cs.lam) * (1 / 2) * (HP.p * HP.b) := by
        have hmp : (HP.m : ℝ) * HP.p / (4 : ℝ) ^ k ≤ 1 / 2 := by
          have hδ0 : 0 ≤ cs.δ := by
            have h1 : 0 ≤ (HP.m : ℝ) * HP.p := by positivity [HP.p_pos]
            have h2 : 0 < min HP.b ((4 : ℝ) ^ k) := lt_min HP.b_pos (by positivity)
            nlinarith [HP.mp_le]
          rw [div_le_iff₀ (by positivity)]
          calc (HP.m : ℝ) * HP.p ≤ cs.δ * min HP.b (4 ^ k) := HP.mp_le
            _ ≤ cs.δ * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left (min_le_right _ _) hδ0
            _ ≤ (1 / 2) * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right cs.δ_le_half (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmp (by positivity [cs.lam_pos]))
          (by positivity [HP.p_pos, HP.b_pos])
    _ ≤ (11000 / cs.lam) * (HP.p * HP.b) := by
        have : 0 ≤ (HP.p * HP.b) / cs.lam := by positivity [HP.p_pos, HP.b_pos, cs.lam_pos]
        have : (11000 / cs.lam) * (HP.p * HP.b) - (17000 / cs.lam) * (1 / 2) * (HP.p * HP.b) =
            2500 * ((HP.p * HP.b) / cs.lam) := by ring
        linarith

set_option maxHeartbeats 800000 in
/-- **Regime `i < s`** (derivative strictly before the mark, using `LC.prefix_ineq` and
`LAppCoherent.coherent_counts_J` at `K = 192`, `q = 1`):
`‖DW_lt(θ)‖² ≤ (11000 / cs.lam) * p * b`. -/
theorem markDW_lt_sq_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) :
    ∑ ω, ‖markDW_lt P S des HP.a HP.p θ ω‖ ^ 2 ≤ (11000 / cs.lam) * (HP.p * HP.b) := by
  let VA := LC.boxA2 S HP.p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hp : HP.p ∈ Set.Icc (0 : ℝ) 1 := LC.highP_mem_Icc HP
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := LC.basisInput_norm S false
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  let ℛ_ref := markW_refEnvRegs P.L k
  let ℛ_run := LAppMarkWAAux.runRegs (k := k) P
  let ℛ_out := LC.outRegs P S
  let T_A : Finset (Fin P.L) := Finset.univ.filter fun s : Fin P.L => P.pattern s = false
  let w_lt (L : LC.PIdx k) (s : Fin P.L) : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < (s : ℕ)),
      LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ s
  have hlt_tail :
      ∑ ω, ‖markDW_lt P S des HP.a HP.p θ ω‖ ^ 2 ≤
        ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖(∑ L : LC.PIdx k, LC.lift P (markBW_r P des HP.a L s r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              LC.propagate P VA VB ((s : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)))) ω‖ ^ 2 := by
    let u_r (r : SampleSeq P.L des) (s : Fin P.L) :
        LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
      ∑ L : LC.PIdx k, LC.lift P (markBW_r P des HP.a L s r) *ᵥ
        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
          LC.propagate P VA VB ((s : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)))
    have hrew_lt : markDW_lt P S des HP.a HP.p θ =
        ∑ r : SampleSeq P.L des, (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
          ∑ s ∈ T_A.filter (fun s => r s = none), u_r r s := by
      have hlift_sum_r : ∀ (u : Finset (SampleSeq P.L des))
          (X : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
          LC.lift P (∑ r ∈ u, X r) = ∑ r ∈ u, LC.lift P (X r) := by
        intro u X; classical
        induction u using Finset.induction_on with
        | empty => simp [LC.lift]
        | insert r u hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.lift_add, ih]
      have hkill_full : ∀ (s : Fin P.L) (L : LC.PIdx k) (r : SampleSeq P.L des),
          r s ≠ none →
          (devOutRefEnv P.L des r)ᴴ * markBW_r P des HP.a L s r * devOutRefEnv P.L des r = 0 := by
        intro s L r hr
        have hz : markBW_r P des HP.a L s r * devOutRefEnv P.L des r = 0 := by
          cases hsr : r s with
          | none => exact absurd hsr hr
          | some pq =>
            ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
            rw [Matrix.mul_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun ⟨r', κ'⟩ _ => ?_
            by_cases hm : ∃ f u v, κ' s = some (Sum.inl (.mark f u v))
            · rcases hm with ⟨f, u, v, hκ'⟩
              have h0 : devOutRefEnv P.L des r (r', κ') (r₂, κ₂) = 0 := by
                simp only [devOutRefEnv, LAppMarkWAAux.envProdRefEnv, Matrix.kroneckerMap_apply,
                  Matrix.of_apply]
                refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) ?_)
                simp [hsr, hκ', regKraus, ordPart]
              rw [h0, mul_zero]
            · push Not at hm
              have hbw0 : markBW_r P des HP.a L s r (r₁, κ₁) (r', κ') = 0 := by
                have hsign0 : (markBW_r P des HP.a L s r)ᴴ (r', κ') (r₁, κ₁) = 0 := by
                  rw [(markBW_r_isHermitian P des HP.a L s r).eq]
                  unfold markBW_r; split_ifs
                  · rw [Matrix.smul_apply, smul_eq_mul]
                    refine mul_eq_zero_of_right _ ?_
                    rw [Matrix.mul_assoc, LC.markSignAt, Matrix.diagonal_mul]
                    refine mul_eq_zero_of_left ?_ _
                    cases h : κ' s with
                    | none => simp [h]
                    | some c => cases c with
                      | inr _ => simp [h]
                      | inl l => cases l with
                        | mark f u v => exact absurd h (hm f u v)
                        | ord _ _ _ | bot | unused => simp [h]
                  · rfl
                simpa [Matrix.conjTranspose_apply] using congrArg star hsign0
              rw [hbw0, zero_mul]
        rw [Matrix.mul_assoc, hz, Matrix.mul_zero]
      have hrun_s : ∀ (s i : Fin P.L) (L : LC.PIdx k), (i : ℕ) < (s : ℕ) →
          LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ =
            LC.propagate P VA VB ((s : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                  LC.runHist P VA VB
                    (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ s)) :=
        fun s i L his => by
          rw [LC.runWith_eq_propagate P VA VB (τ := (s : ℕ) + 1) (fun j hj => by
              simp [LC.insAt, show j ≠ i from fun he => by subst he; omega]),
            LC.runHist_succ P VA VB _ ψ s.isLt,
            LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, show s ≠ i from fun he => by subst he; omega])]
      unfold markDW_lt
      have hterm : ∀ s : Fin P.L,
          ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < (s : ℕ)),
            ∑ L : LC.PIdx k, LC.lift P (markBW P des HP.a L s) *ᵥ
              LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ =
          if P.pattern s = false then
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ u_r r s
          else 0 := by
        intro s
        by_cases hsA : P.pattern s = false
        · rw [if_pos hsA]
          calc _ = ∑ L : LC.PIdx k,
                  ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < (s : ℕ)),
                    LC.lift P (markBW P des HP.a L s) *ᵥ
                      LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ :=
                Finset.sum_comm
            _ = ∑ L : LC.PIdx k, LC.lift P (markBW P des HP.a L s) *ᵥ
                  LC.propagate P VA VB ((s : ℕ) + 1)
                    (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)) := by
                refine Finset.sum_congr rfl fun L _ => ?_
                rw [Finset.sum_congr rfl fun i hi => by rw [hrun_s s i L (Finset.mem_filter.mp hi).2]]
                dsimp only [w_lt]
                rw [Matrix.mulVec_sum, Matrix.mulVec_sum, LAppMarkWAux.propagate_sum, Matrix.mulVec_sum]
            _ = ∑ L : LC.PIdx k, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
                    (LC.lift P (markBW_r P des HP.a L s r) *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                        LC.propagate P VA VB ((s : ℕ) + 1)
                          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                            (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)))) := by
                refine Finset.sum_congr rfl fun L _ => ?_
                rw [markBW, if_pos hsA, hlift_sum_r, Matrix.sum_mulVec]
                rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r : SampleSeq P.L des => r s = none))]
                · refine Finset.sum_congr rfl fun r _ => ?_
                  rw [LC.lift_mul, LC.lift_mul, ← LC.lift_conjTranspose, lift_devOutRefEnv_eq,
                    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                · intro r _ hr
                  have hrne : r s ≠ none := fun hn => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                  rw [hkill_full s L r hrne, LAppMarkWAux.lift_zero, Matrix.zero_mulVec]
            _ = _ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => (Matrix.mulVec_sum _ _ _).symm
        · rw [if_neg hsA]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun L _ => by
            rw [markBW, if_neg hsA, LAppMarkWAux.lift_zero, Matrix.zero_mulVec]
      have hfilt_swap :
          ∑ s : Fin P.L, (if P.pattern s = false then
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ u_r r s
          else 0) =
          ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ u_r r s := by
        dsimp only [T_A]; rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl fun s _ => hterm s, hfilt_swap]
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ => by
        by_cases hs : s ∈ T_A <;> by_cases hr : r s = none <;> simp [hs, hr]
    have hcross_lt : ∀ s₁ ∈ T_A, ∀ s₂ ∈ T_A, (s₁ : ℕ) < (s₂ : ℕ) →
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
          star (u_r r s₁) ⬝ᵥ u_r r s₂ = 0 := by
      intro s₁ _ s₂ hs₂ hlt
      have hs₂A : P.pattern s₂ = false := (Finset.mem_filter.mp hs₂).2
      let pref (r : SampleSeq P.L des) : SampleSeq P.L des :=
        fun j => if (j : ℕ) < (s₂ : ℕ) + 1 then r j else none
      have hfib_part : ∀ (G : SampleSeq P.L des → ℂ),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none), G r =
          ∑ r₀ ∈ (prefixSeqs P.L des ((s₂ : ℕ) + 1)).filter (fun r₀ => r₀ s₁ = none ∧ r₀ s₂ = none),
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j), G r := fun G => by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hr₁, hr₂⟩
            exact ⟨pref r, ⟨fun j hj => if_neg (not_lt.mpr hj),
              by simp [pref, show (s₁ : ℕ) < (s₂ : ℕ) + 1 by omega, hr₁],
              by simp [pref, Nat.lt_succ_self, hr₂]⟩,
              fun j hj => (if_pos hj).symm⟩
          · rintro ⟨r₀, ⟨_, hr₀₁, hr₀₂⟩, hr⟩
            exact ⟨by rw [hr s₁ (by omega), hr₀₁], by rw [hr s₂ (Nat.lt_succ_self _), hr₀₂]⟩
        · intro r₁ hr₁ r₂ hr₂ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro r h₁ h₂; apply hne
          have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
          have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2
          have h₁' := (Finset.mem_filter.mp h₁).2
          have h₂' := (Finset.mem_filter.mp h₂).2
          funext j; by_cases hj : (j : ℕ) < (s₂ : ℕ) + 1
          · exact (h₁' j hj).symm.trans (h₂' j hj)
          · exact (hp₁ j (not_lt.mp hj)).trans (hp₂ j (not_lt.mp hj)).symm
      rw [hfib_part]
      refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
      have hr₀₂ : r₀ s₂ = none := (Finset.mem_filter.mp hr₀).2.2
      let F := Finset.univ.filter fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j
      let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s₂ (regKraus des none)
      have hK0_H : K0ᴴ = K0 := by
        rw [show K0ᴴ = envRegOp s₂ (regKraus des none)ᴴ from envRegOp_conjTranspose _ _]
        congr 1; ext c₁ c₂; simp only [Matrix.conjTranspose_apply, regKraus, Matrix.diagonal_apply]
        by_cases h : c₁ = c₂
        · subst h; cases ordPart c₁ <;> simp
        · simp [h, Ne.symm h]
      have hK0_eq_s2 : devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀ =
          LAppMarkWAAux.envProdRefEnv (fun j => if j = s₂ then regKraus des none else 1) *
            devPrefixRefEnv P.L des (s₂ : ℕ) r₀ := by
        change LAppMarkWAAux.envProdRefEnv _ = LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _
        rw [LAppMarkWAAux.envProdRefEnv_mul]; congr 1; funext j
        by_cases h1 : j = s₂
        · subst h1; simp [hr₀₂, Nat.lt_succ_self, Nat.lt_irrefl]
        · have hne : (j : ℕ) ≠ (s₂ : ℕ) := fun h => h1 (Fin.ext h)
          by_cases h2 : (j : ℕ) < (s₂ : ℕ)
          · simp [h1, h2, Nat.lt_succ_of_lt h2]
          · simp [h1, h2, show ¬ (j : ℕ) < (s₂ : ℕ) + 1 by omega]
      have hK0_fix_right : ∀ L₂ : LC.PIdx k,
          LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀) * K0 =
            LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀) := fun L₂ => by
        rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des HP.a L₂ hs₂A r₀, Matrix.smul_mul]
        congr 1; ext ω₁ ω₂
        rw [Matrix.mul_apply, Finset.sum_eq_single ω₂]
        · simp only [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply,
            LAppMarkWAAux.markOp, Matrix.of_apply]
          by_cases h1 : ω₁.1 = ω₂.1 ∧ ∀ j : Fin P.L, j ≠ s₂ → ω₁.2.2 j = ω₂.2.2 j
          · rw [if_pos h1, if_true]
            cases ω₁.2.2 s₂ with
            | none => simp
            | some c₁ => cases c₁ with
              | inr _ => simp
              | inl l₁ => cases l₁ with
                | mark _ _ _ =>
                  cases ω₂.2.2 s₂ with
                  | none => simp
                  | some c₂ => cases c₂ with
                    | inr _ => simp
                    | inl l₂ => cases l₂ with
                      | mark _ _ _ => simp [ordPart]
                      | _ => simp
                | _ => simp
          · rw [if_neg h1, zero_mul]
        · intro ω' _ hω'
          have : K0 ω' ω₂ = 0 := by
            simp only [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply]
            by_cases h1 : ω'.1 = ω₂.1 ∧ ω'.2.1 = ω₂.2.1 ∧
                Function.update ω'.2.2 s₂ none = Function.update ω₂.2.2 s₂ none
            · rw [if_pos h1]
              have hne : ω'.2.2 s₂ ≠ ω₂.2.2 s₂ := fun he => hω' <|
                Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun j => by
                  by_cases hj : j = s₂
                  · subst hj; exact he
                  · have := congrFun h1.2.2 j; simpa [hj] using this))
              rw [if_neg hne]
            · rw [if_neg h1]
          rw [this, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hK0_fix_left : ∀ L₂ : LC.PIdx k,
          K0 * LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀) =
            LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀) := fun L₂ => by
        have h := congrArg Matrix.conjTranspose (hK0_fix_right L₂)
        rw [Matrix.conjTranspose_mul, hK0_H, LC.liftRun_conjTranspose,
          (markBW_r_isHermitian P des HP.a L₂ s₂ r₀).eq] at h
        exact h
      have hK0_comm_bw1 : ∀ L₁ : LC.PIdx k,
          Commute (LC.liftRun P (markBW_r P des HP.a L₁ s₁ r₀)) K0 := fun L₁ => by
        rw [show K0 = LC.liftRun P (LAppMarkWAAux.envProdRefEnv
            (fun j : Fin P.L => if j = s₂ then regKraus des none else 1)) from
          LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none)]
        have hc_ref : Commute
            (LAppMarkWAAux.envProdRefEnv (fun j : Fin P.L => if j = s₂ then regKraus des none else 1))
            (markBW_r P des HP.a L₁ s₁ r₀) :=
          LAppMarkWAAux.commute_envProdRefEnv_ge_of_suppLT
            ((suppLE_markBW_r P des HP.a L₁ s₁ r₀).mono (Nat.succ_le_of_lt hlt)) _
            fun j hj => if_neg (fun he => by subst he; omega)
        show _ * _ = _ * _
        rw [← LC.liftRun_mul, ← LC.liftRun_mul, hc_ref.symm.eq]
      have hblank_w : ∀ (s : Fin P.L) (L : LC.PIdx k), LC.BlankFrom P (s : ℕ) (w_lt L s) := fun s L =>
        LC.BlankFrom.sum _ fun i hi => by
          have his : (i : ℕ) < (s : ℕ) := (Finset.mem_filter.mp hi).2
          have aux : ∀ t : ℕ, (i : ℕ) + 1 ≤ t →
              LC.BlankFrom P t (LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ t) := by
            intro t ht; induction t, ht using Nat.le_induction with
            | base =>
              rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self]
              refine (LC.keepsBlank_slotOp P _ 0 i _ ?_).midOp_mulVec i
              have : LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ i =
                  LC.history P VA VB ψ i := by
                rw [← LC.runHist_none P VA VB ψ]
                exact LC.runHist_congr P VA VB ψ fun j hj => by
                  simp [LC.insAt, show j ≠ i from fun he => by subst he; exact Nat.lt_irrefl _ hj]
              rw [this]; exact LC.history_blankFrom P VA VB ψ i
            | succ t ht ih =>
              by_cases hL' : t < P.L
              · rw [LC.runHist_succ P VA VB _ ψ hL',
                  LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, show (⟨t, hL'⟩ : Fin P.L) ≠ i from fun he => by
                    have := congrArg Fin.val he; dsimp at this; omega])]
                exact (LC.keepsBlank_slotOp P VA VB ⟨t, hL'⟩ _ ih).midOp_mulVec ⟨t, hL'⟩
              · rw [LC.runHist_succ_of_le P VA VB _ ψ (not_lt.mp hL')]; exact ih.mono (Nat.le_succ _)
          exact aux s his
      have hbw1_eq : ∀ r ∈ F, ∀ L₁ : LC.PIdx k, markBW_r P des HP.a L₁ s₁ r = markBW_r P des HP.a L₁ s₁ r₀ :=
        fun r hr L₁ => markBW_r_dependsBefore P des HP.a L₁ s₁ r r₀ fun j hj =>
          (Finset.mem_filter.mp hr).2 j (by omega)
      have hbw2_eq : ∀ r ∈ F, ∀ L₂ : LC.PIdx k, markBW_r P des HP.a L₂ s₂ r = markBW_r P des HP.a L₂ s₂ r₀ :=
        fun r hr L₂ => markBW_r_dependsBefore P des HP.a L₂ s₂ r r₀ fun j hj =>
          (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
      have hpref_supp : LC.SuppLT ((s₂ : ℕ) + 1) (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) :=
        LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s₂ : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)
      have hsp2 : LC.SuppLT (s₂ : ℕ) (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) :=
        LAppMarkWAAux.suppLT_envProdRefEnv_lt (s₂ : ℕ) _ fun j hj => if_neg (not_lt.mpr hj)
      let y₁ (L₁ : LC.PIdx k) := LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₁ *ᵥ
        (LC.slotOp P (LC.Ref k) VA VB s₁ *ᵥ w_lt L₁ s₁)
      let u₁ := ∑ L₁ : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L₁ s₁ r₀) *ᵥ
        (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ
          LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) (y₁ L₁) s₂)
      let u₂ := ∑ L₂ : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
        (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ
          (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ w_lt L₂ s₂))
      have hrf_bl : ∀ (L₁ : LC.PIdx k), LC.BlankFrom P (s₂ : ℕ)
          (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) (y₁ L₁) s₂) := fun L₁ => by
        have h0 : LC.BlankFrom P ((s₁ : ℕ) + 1) (y₁ L₁) :=
          (LC.keepsBlank_slotOp P VA VB s₁ _ (hblank_w s₁ L₁)).midOp_mulVec s₁
        have aux : ∀ t : ℕ, (s₁ : ℕ) + 1 ≤ t →
            LC.BlankFrom P t (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) (y₁ L₁) t) := by
          intro t ht; induction t, ht using Nat.le_induction with
          | base => rw [LC.runFrom_of_le P _ _ le_rfl]; exact h0
          | succ t ht ih =>
            by_cases hLt : t < P.L
            · rw [LC.runFrom_succ P _ _ ht hLt]
              exact (LC.keepsBlank_slotOp P VA VB ⟨t, hLt⟩ _ ih).midOp_mulVec ⟨t, hLt⟩
            · rw [LC.runFrom_succ_of_le P _ _ (not_lt.mp hLt)]; exact ih.mono (Nat.le_succ _)
        exact aux s₂ (by omega)
      have hv1_eq : ∀ L₁ : LC.PIdx k,
          LC.lift P (markBW_r P des HP.a L₁ s₁ r₀) *ᵥ
            (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
              LC.propagate P VA VB ((s₁ : ℕ) + 1) (y₁ L₁)) =
          LC.propagate P VA VB ((s₂ : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
              (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ
                (LC.liftRun P (markBW_r P des HP.a L₁ s₁ r₀) *ᵥ
                  (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ
                    LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) (y₁ L₁) s₂))))) := by
        intro L₁
        have hsupp1 : LC.SuppLT ((s₂ : ℕ) + 1) (markBW_r P des HP.a L₁ s₁ r₀) :=
          (suppLE_markBW_r P des HP.a L₁ s₁ r₀).mono (by omega)
        have hsupp1' : LC.SuppLT (s₂ : ℕ) (markBW_r P des HP.a L₁ s₁ r₀) :=
          (suppLE_markBW_r P des HP.a L₁ s₁ r₀).mono (by omega)
        have hrf_split : LC.propagate P VA VB ((s₁ : ℕ) + 1) (y₁ L₁) =
            LC.propagate P VA VB ((s₂ : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ
                  LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) (y₁ L₁) s₂)) := by
          have heq : ∀ t : ℕ, (s₂ : ℕ) + 1 ≤ t →
              LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) (y₁ L₁) t =
                LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₂ : ℕ) + 1)
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ
                      LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) (y₁ L₁) s₂)) t := by
            intro t ht; induction t, ht using Nat.le_induction with
            | base => rw [LC.runFrom_succ P _ _ (by omega) s₂.isLt, LC.runFrom_of_le P _ _ le_rfl]
            | succ t ht ih =>
              by_cases hLt : t < P.L
              · rw [LC.runFrom_succ P _ _ (by omega) hLt, LC.runFrom_succ P _ _ ht hLt, ih]
              · rw [LC.runFrom_succ_of_le P _ _ (not_lt.mp hLt),
                  LC.runFrom_succ_of_le P _ _ (not_lt.mp hLt), ih]
          simp only [LC.propagate, heq P.L s₂.isLt]
        rw [hrf_split, LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref_supp,
          LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hsupp1,
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀)),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L₁ s₁ r₀)),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec]
        congr 1; congr 1
        rw [hK0_eq_s2, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
          ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none),
          Matrix.mulVec_mulVec, (hK0_comm_bw1 L₁).eq, ← Matrix.mulVec_mulVec]
        congr 1
        rw [Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)),
          LC.liftRun_mul_slotOp P VA VB hsp2 le_rfl, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L₁ s₁ r₀)),
          LC.liftRun_mul_slotOp P VA VB hsupp1' le_rfl, ← Matrix.mulVec_mulVec]
      have hv2_eq : ∀ L₂ : LC.PIdx k,
          LC.lift P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
            (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
              LC.propagate P VA VB ((s₂ : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ w_lt L₂ s₂))) =
          LC.propagate P VA VB ((s₂ : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
              (LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ
                  (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ w_lt L₂ s₂)))) := by
        intro L₂
        rw [LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref_supp,
          LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB (suppLE_markBW_r P des HP.a L₂ s₂ r₀),
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀)),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀)),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec]
        congr 1; congr 1
        rw [hK0_eq_s2, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
          ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none),
          Matrix.mulVec_mulVec, hK0_fix_right L₂,
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)),
          LC.liftRun_mul_slotOp P VA VB hsp2 le_rfl,
          ← Matrix.mulVec_mulVec]
      have hbl1 : LC.BlankFrom P ((s₂ : ℕ) + 1)
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
            (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ u₁))) := by
        have hK0_supp : LC.SuppLT ((s₂ : ℕ) + 1)
            (LAppMarkWAAux.envProdRefEnv fun j : Fin P.L => if j = s₂ then regKraus des none else 1) :=
          LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s₂ : ℕ) + 1) _ fun j hj =>
            if_neg (fun he => by subst he; omega)
        refine LC.BlankFrom.midOp_mulVec ?_ s₂
        rw [show K0 = LC.liftRun P (LAppMarkWAAux.envProdRefEnv
            (fun j : Fin P.L => if j = s₂ then regKraus des none else 1)) from
          LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none)]
        exact (LC.keepsBlank_slotOp P VA VB s₂ _ (LC.BlankFrom.sum _ fun L₁ _ =>
          ((hrf_bl L₁).liftRun_mulVec hsp2).liftRun_mulVec
            ((suppLE_markBW_r P des HP.a L₁ s₁ r₀).mono (by omega)))).liftRun_mulVec hK0_supp
      dsimp only [u_r]
      simp_rw [star_sum, sum_dotProduct, dotProduct_sum]
      rw [Finset.sum_comm]
      have hinner :
          ∑ L₁ : LC.PIdx k, ∑ r ∈ F, ∑ L₂ : LC.PIdx k,
            star (LC.lift P (markBW_r P des HP.a L₁ s₁ r) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.propagate P VA VB ((s₁ : ℕ) + 1) (y₁ L₁))) ⬝ᵥ
              (LC.lift P (markBW_r P des HP.a L₂ s₂ r) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.propagate P VA VB ((s₂ : ℕ) + 1)
                    (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ w_lt L₂ s₂)))) =
            star (LC.propagate P VA VB ((s₂ : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                  (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ u₁)))) ⬝ᵥ
              LC.propagate P VA VB ((s₂ : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ u₂) := by
        have hswapL : ∑ L₁ : LC.PIdx k, ∑ r ∈ F, ∑ L₂ : LC.PIdx k,
            star (LC.lift P (markBW_r P des HP.a L₁ s₁ r) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.propagate P VA VB ((s₁ : ℕ) + 1) (y₁ L₁))) ⬝ᵥ
              (LC.lift P (markBW_r P des HP.a L₂ s₂ r) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.propagate P VA VB ((s₂ : ℕ) + 1)
                    (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                      (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ w_lt L₂ s₂)))) =
            ∑ L₁ : LC.PIdx k, ∑ L₂ : LC.PIdx k,
              star (LC.lift P (markBW_r P des HP.a L₁ s₁ r₀) *ᵥ
                (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
                  LC.propagate P VA VB ((s₁ : ℕ) + 1) (y₁ L₁))) ⬝ᵥ
                (LC.lift P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
                  (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
                    LC.propagate P VA VB ((s₂ : ℕ) + 1)
                      (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                        (LC.slotOp P (LC.Ref k) VA VB s₂ *ᵥ w_lt L₂ s₂)))) := by
          refine Finset.sum_congr rfl fun L₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L₂ _ => ?_
          rw [Finset.sum_congr rfl fun r hr => by rw [hbw1_eq r hr L₁, hbw2_eq r hr L₂]]
          exact LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des r₀
            ((suppLE_markBW_r P des HP.a L₁ s₁ r₀).mono (by omega))
            (suppLE_markBW_r P des HP.a L₂ s₂ r₀) _ _
        rw [hswapL]
        simp_rw [hv1_eq, hv2_eq]
        dsimp only [u₁, u₂]
        simp_rw [Matrix.mulVec_sum, LAppMarkWAux.propagate_sum, star_sum, sum_dotProduct, dotProduct_sum]
      rw [hinner, LAppMarkWAux.propagate_inner_eq hA hB _ _ hbl1,
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂)ᴴ,
        LC.midOp_isometry, Matrix.one_mulVec,
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hK0_H]
      have hK0_u2 : K0 *ᵥ u₂ = u₂ := by
        dsimp only [u₂]; rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun L₂ _ => by
          rw [Matrix.mulVec_mulVec, hK0_fix_left L₂]
      rw [hK0_u2]; dsimp only [u₂]; rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun L₂ _ =>
        markSign_cancel_slot P S des HP.a HP.p θ L₂ hs₂A r₀ ?_ ?_
      · intro ω hω
        dsimp only [u₁]; rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun L₁ _ => ?_
        have hb := congrFun (((hrf_bl L₁).liftRun_mulVec hsp2).liftRun_mulVec
          ((suppLE_markBW_r P des HP.a L₁ s₁ r₀).mono (by omega)) s₂ le_rfl) ω
        rw [LC.blankProj_mulVec_apply, if_neg hω] at hb; exact hb.symm
      · intro ω hω
        have hb := congrFun ((hblank_w s₂ L₂).liftRun_mulVec hsp2 s₂ le_rfl) ω
        rw [LC.blankProj_mulVec_apply, if_neg hω] at hb; exact hb.symm
    rw [hrew_lt]
    refine (markW_devOut_conjTranspose_sum_mulVec_normSq_le P des _).trans ?_
    have hEq_c :
        ((∑ r : SampleSeq P.L des,
            ∑ ω, ‖(∑ s ∈ T_A.filter (fun s => r s = none), u_r r s) ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            ∑ ω, ‖u_r r s ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [← LAppMarkWAAux.star_dotProduct_self, star_sum, sum_dotProduct, dotProduct_sum]
      have hlhs :
          ∑ r : SampleSeq P.L des, ∑ s₁ ∈ T_A.filter (fun s => r s = none),
            ∑ s₂ ∈ T_A.filter (fun s => r s = none), star (u_r r s₁) ⬝ᵥ u_r r s₂ =
          ∑ s₁ ∈ T_A, ∑ s₂ ∈ T_A,
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
              star (u_r r s₁) ⬝ᵥ u_r r s₂ := by
        have hrw : ∀ r : SampleSeq P.L des,
            ∑ s₁ ∈ T_A.filter (fun s => r s = none),
              ∑ s₂ ∈ T_A.filter (fun s => r s = none), star (u_r r s₁) ⬝ᵥ u_r r s₂ =
            ∑ s₁ ∈ T_A, ∑ s₂ ∈ T_A,
              if r s₁ = none ∧ r s₂ = none then star (u_r r s₁) ⬝ᵥ u_r r s₂ else 0 := fun r => by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_filter]
          by_cases h1 : r s₁ = none <;> simp [h1]
        simp_rw [hrw]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₂ _ => by rw [Finset.sum_filter]
      rw [hlhs]
      refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
      rw [Finset.sum_eq_single s₁]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr (by ext r; simp) fun r _ => LAppMarkWAAux.star_dotProduct_self _
      · intro s₂ hs₂ hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hsw := hcross_lt s₂ hs₂ s₁ hs₁ hlt
          have hst := congrArg star hsw
          rw [star_zero, star_sum] at hst
          rw [show Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none) =
              Finset.univ.filter (fun r : SampleSeq P.L des => r s₂ = none ∧ r s₁ = none) from by
            ext r; simp [and_comm]]
          exact (Finset.sum_congr rfl fun r _ => by rw [star_dotProduct, star_star]).symm.trans hst
        · exact hcross_lt s₁ hs₁ s₂ hs₂ hgt
      · intro hm; exact (hm hs₁).elim
    exact le_of_eq (by exact_mod_cast hEq_c)
  have hbound_s_tail : ∀ s ∈ T_A,
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖(∑ L : LC.PIdx k, LC.lift P (markBW_r P des HP.a L s r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              LC.propagate P VA VB ((s : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)))) ω‖ ^ 2 ≤
        4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ∑ L : LC.PIdx k,
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  markDvW P S HP.p L θ))) ω‖ ^ 2 := by
    intro s hs
    have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
    let pref (r : SampleSeq P.L des) : SampleSeq P.L des :=
      fun j => if (j : ℕ) < (s : ℕ) + 1 then r j else none
    have hfib_part : ∀ (G : SampleSeq P.L des → ℝ),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), G r =
        ∑ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => r₀ s = none),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j), G r := fun G => by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and]
        constructor
        · intro hr; exact ⟨pref r, ⟨fun j hj => if_neg (not_lt.mpr hj), by simp [pref, hr]⟩,
            fun j hj => (if_pos hj).symm⟩
        · rintro ⟨r₀, ⟨_, hr₀⟩, hr⟩; rw [hr s (Nat.lt_succ_self _), hr₀]
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro r h₁ h₂; apply hne
        have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
        have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2
        have h₁' := (Finset.mem_filter.mp h₁).2
        have h₂' := (Finset.mem_filter.mp h₂).2
        funext j; by_cases hj : (j : ℕ) < (s : ℕ) + 1
        · exact (h₁' j hj).symm.trans (h₂' j hj)
        · exact (hp₁ j (not_lt.mp hj)).trans (hp₂ j (not_lt.mp hj)).symm
    rw [hfib_part]
    conv_rhs =>
      arg 2
      rw [Finset.sum_congr rfl fun L _ => hfib_part _]
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r₀ hr₀ => ?_
    have hr₀n : r₀ s = none := (Finset.mem_filter.mp hr₀).2
    let F := Finset.univ.filter fun r : SampleSeq P.L des => ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j
    -- Step 1: cancel tail_{> s} on LHS via sum_fiber_tail_inner_devOutRefEnv!
    let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none)
    let h_pre (L : LC.PIdx k) := LC.liftRun P (devPrefixRefEnv P.L des (s : ℕ) r₀) *ᵥ w_lt L s
    have hLHS_eq :
        ∑ r ∈ F, ∑ ω, ‖(∑ L : LC.PIdx k, LC.lift P (markBW_r P des HP.a L s r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              LC.propagate P VA VB ((s : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)))) ω‖ ^ 2 =
        ∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
            (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L)) ω‖ ^ 2 := by
      have hbw_eq : ∀ r ∈ F, ∀ L : LC.PIdx k, markBW_r P des HP.a L s r = markBW_r P des HP.a L s r₀ :=
        fun r hr L => markBW_r_dependsBefore P des HP.a L s r r₀ fun j hj =>
          (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
      have hc :
          ((∑ r ∈ F, ∑ ω, ‖(∑ L : LC.PIdx k, LC.lift P (markBW_r P des HP.a L s r) *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                LC.propagate P VA VB ((s : ℕ) + 1)
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)))) ω‖ ^ 2 : ℝ) : ℂ) =
          ((∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L)) ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        simp_rw [← LAppMarkWAAux.star_dotProduct_self, star_sum, sum_dotProduct, dotProduct_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext L₁; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L₁ _ => Finset.sum_congr rfl fun L₂ _ => ?_
        rw [Finset.sum_congr rfl fun r hr => by rw [hbw_eq r hr L₁, hbw_eq r hr L₂]]
        have hs1 := suppLE_markBW_r P des HP.a L₁ s r₀
        have hs2 := suppLE_markBW_r P des HP.a L₂ s r₀
        rw [LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des r₀ hs1 hs2]
        have hpref_supp : LC.SuppLT ((s : ℕ) + 1) (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) :=
          LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)
        have hprop_L : ∀ L : LC.PIdx k,
            LC.lift P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.lift P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ
                LC.propagate P VA VB ((s : ℕ) + 1)
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s))) =
            LC.propagate P VA VB ((s : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                (LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))) := fun L => by
          rw [LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref_supp,
            LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB (suppLE_markBW_r P des HP.a L s r₀),
            Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀)),
            ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L s r₀)),
            ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec]
          refine congrArg (LC.propagate P VA VB ((s : ℕ) + 1) ·)
            (congrArg (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ ·) ?_)
          have hK0_eq : devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀ =
              LAppMarkWAAux.envProdRefEnv (fun j => if j = s then regKraus des none else 1) *
                devPrefixRefEnv P.L des (s : ℕ) r₀ := by
            change LAppMarkWAAux.envProdRefEnv _ = LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _
            rw [LAppMarkWAAux.envProdRefEnv_mul]; congr 1; funext j
            by_cases h1 : j = s
            · subst h1; simp [hr₀n, Nat.lt_succ_self, Nat.lt_irrefl]
            · have hne : (j : ℕ) ≠ (s : ℕ) := fun h => h1 (Fin.ext h)
              by_cases h2 : (j : ℕ) < (s : ℕ)
              · simp [h1, h2, Nat.lt_succ_of_lt h2]
              · simp [h1, h2, show ¬ (j : ℕ) < (s : ℕ) + 1 by omega]
          have hsp : LC.SuppLT (s : ℕ) (devPrefixRefEnv P.L des (s : ℕ) r₀) :=
            LAppMarkWAAux.suppLT_envProdRefEnv_lt (s : ℕ) _ fun j hj => if_neg (not_lt.mpr hj)
          rw [hK0_eq, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
            ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s (regKraus des none),
            Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s : ℕ) r₀)),
            LC.liftRun_mul_slotOp P VA VB hsp le_rfl, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L s r₀))]
          -- markBW_r * K0 = markBW_r!
          rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des HP.a L hsA r₀, Matrix.smul_mul,
            show LAppMarkWAAux.markOp P s (fun f => (LC.flowSign f : ℂ))
                (LAppMarkWAAux.JRefU des P.pattern HP.a s r₀) (LC.pauli L)ᵀ * K0 =
              LAppMarkWAAux.markOp P s (fun f => (LC.flowSign f : ℂ))
                (LAppMarkWAAux.JRefU des P.pattern HP.a s r₀) (LC.pauli L)ᵀ from by
              ext ω₁ ω₂; rw [Matrix.mul_apply, Finset.sum_eq_single ω₂]
              · have hKv : K0 ω₂ ω₂ = if (ordPart (ω₂.2.2 s)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1 := by
                  simp [K0, envRegOp_apply, regKraus]
                rw [hKv]; simp only [LAppMarkWAAux.markOp, Matrix.of_apply]
                by_cases hm : ω₁.1 = ω₂.1 ∧ ∀ j, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
                · rw [if_pos hm]
                  cases ω₁.2.2 s with
                  | none => simp
                  | some c₁ => cases c₁ with
                    | inr _ => simp
                    | inl l₁ => cases l₁ with
                      | mark _ _ _ => cases ω₂.2.2 s with
                        | none => simp
                        | some c₂ => cases c₂ with
                          | inr _ => simp
                          | inl l₂ => cases l₂ with
                            | mark _ _ _ => simp [ordPart]
                            | _ => simp
                      | _ => simp
                · rw [if_neg hm, zero_mul]
              · intro ω' _ hω'
                have : K0 ω' ω₂ = 0 := by
                  by_cases h1 : ω'.1 = ω₂.1 ∧ ω'.2.1 = ω₂.2.1 ∧
                      Function.update ω'.2.2 s none = Function.update ω₂.2.2 s none
                  · by_cases h2 : ω'.2.2 s = ω₂.2.2 s
                    · exfalso; exact hω' (Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun j => by
                        by_cases hj : j = s
                        · subst hj; exact h2
                        · simpa [hj] using congrFun h1.2.2 j)))
                    · simp [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply, h1, h2]
                  · simp [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply, h1]
                rw [this, mul_zero]
              · intro hm; exact (hm (Finset.mem_univ _)).elim]
        have hblank_L : ∀ L : LC.PIdx k, LC.BlankFrom P ((s : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
              (LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
                (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))) := fun L => by
          have hbw : LC.BlankFrom P (s : ℕ) (w_lt L s) := LC.BlankFrom.sum _ fun i hi => by
            have his : (i : ℕ) < (s : ℕ) := (Finset.mem_filter.mp hi).2
            have aux : ∀ t : ℕ, (i : ℕ) + 1 ≤ t →
                LC.BlankFrom P t (LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ t) := by
              intro t ht; induction t, ht using Nat.le_induction with
              | base =>
                rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self]
                refine (LC.keepsBlank_slotOp P _ 0 i _ ?_).midOp_mulVec i
                have : LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ i =
                    LC.history P VA VB ψ i := by
                  rw [← LC.runHist_none P VA VB ψ]
                  exact LC.runHist_congr P VA VB ψ fun j hj => by
                    simp [LC.insAt, show j ≠ i from fun he => by subst he; exact Nat.lt_irrefl _ hj]
                rw [this]; exact LC.history_blankFrom P VA VB ψ i
              | succ t ht ih =>
                by_cases hL' : t < P.L
                · rw [LC.runHist_succ P VA VB _ ψ hL',
                    LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, show (⟨t, hL'⟩ : Fin P.L) ≠ i from fun he => by
                      have := congrArg Fin.val he; dsimp at this; omega])]
                  exact (LC.keepsBlank_slotOp P VA VB ⟨t, hL'⟩ _ ih).midOp_mulVec ⟨t, hL'⟩
                · rw [LC.runHist_succ_of_le P VA VB _ ψ (not_lt.mp hL')]; exact ih.mono (Nat.le_succ _)
            exact aux s his
          have hsp : LC.SuppLT (s : ℕ) (devPrefixRefEnv P.L des (s : ℕ) r₀) :=
            LAppMarkWAAux.suppLT_envProdRefEnv_lt (s : ℕ) _ fun j hj => if_neg (not_lt.mpr hj)
          exact ((LC.keepsBlank_slotOp P VA VB s _ (hbw.liftRun_mulVec hsp)).liftRun_mulVec
            (suppLE_markBW_r P des HP.a L s r₀)).midOp_mulVec s
        rw [hprop_L L₁, hprop_L L₂, LAppMarkWAux.propagate_inner_eq hA hB _ _ (hblank_L L₁),
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ,
          LC.midOp_isometry, Matrix.one_mulVec]
      exact_mod_cast hc
    rw [hLHS_eq]
    have hblank_pre : ∀ L ω, ω.2.2 s ≠ none → h_pre L ω = 0 := fun L ω hω => by
      have hbw : LC.BlankFrom P (s : ℕ) (w_lt L s) := LC.BlankFrom.sum _ fun i hi => by
        have his : (i : ℕ) < (s : ℕ) := (Finset.mem_filter.mp hi).2
        have aux : ∀ t : ℕ, (i : ℕ) + 1 ≤ t →
            LC.BlankFrom P t (LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ t) := by
          intro t ht; induction t, ht using Nat.le_induction with
          | base =>
            rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self]
            refine (LC.keepsBlank_slotOp P _ 0 i _ ?_).midOp_mulVec i
            have : LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ i =
                LC.history P VA VB ψ i := by
              rw [← LC.runHist_none P VA VB ψ]
              exact LC.runHist_congr P VA VB ψ fun j hj => by
                simp [LC.insAt, show j ≠ i from fun he => by subst he; exact Nat.lt_irrefl _ hj]
            rw [this]; exact LC.history_blankFrom P VA VB ψ i
          | succ t ht ih =>
            by_cases hL' : t < P.L
            · rw [LC.runHist_succ P VA VB _ ψ hL',
                LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, show (⟨t, hL'⟩ : Fin P.L) ≠ i from fun he => by
                  have := congrArg Fin.val he; dsimp at this; omega])]
              exact (LC.keepsBlank_slotOp P VA VB ⟨t, hL'⟩ _ ih).midOp_mulVec ⟨t, hL'⟩
            · rw [LC.runHist_succ_of_le P VA VB _ ψ (not_lt.mp hL')]; exact ih.mono (Nat.le_succ _)
        exact aux s his
      have hsp : LC.SuppLT (s : ℕ) (devPrefixRefEnv P.L des (s : ℕ) r₀) :=
        LAppMarkWAAux.suppLT_envProdRefEnv_lt (s : ℕ) _ fun j hj => if_neg (not_lt.mpr hj)
      have hb := congrFun (hbw.liftRun_mulVec hsp s le_rfl) ω
      rw [LC.blankProj_mulVec_apply, if_neg hω] at hb
      exact hb.symm
    -- Step 2: pauli_orth_slot_mark + mark_le_ord_slot (2p/(1-p) ≤ 4p)
    rw [pauli_orth_slot_mark P S des HP.a HP.p θ hsA r₀ h_pre hblank_pre]
    have hrat : 2 * HP.p / (1 - HP.p) ≤ 4 * HP.p := by
      rw [div_le_iff₀ (by linarith [HP.half_le_one_sub_p])]; nlinarith [HP.p_pos, HP.half_le_one_sub_p]
    have hstep_L : ∀ L : LC.PIdx k,
        (star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L) ⬝ᵥ
            ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2) *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))).re ≤
          4 * HP.p *
            ∑ r ∈ F, ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                markDvW P S HP.p L θ))) ω‖ ^ 2 := by
      intro L
      have hm := mark_le_ord_slot P S des HP.a hp.1 (lt_of_le_of_lt HP.p_le_half (by norm_num))
        θ hsA r₀ (hblank_pre L)
      let o_reg : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) := ordPairOp false 1
      let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s o_reg
      let o_ref : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
        LAppMarkWAAux.envProdRefEnv fun j => if j = s then o_reg else 1
      let J_ref := Ji ℛ_ref des P.pattern HP.a s r₀ .ref
      have hnn : 0 ≤ (star (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))) ⬝ᵥ
            (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ
              (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))))).re := by
        let w₀ := o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))
        let J₀ := Ji ℛ_run des P.pattern HP.a s r₀ .ref
        change 0 ≤ (star w₀ ⬝ᵥ ((J₀ ^ 2) *ᵥ w₀)).re
        have heq : (star w₀ ⬝ᵥ ((J₀ ^ 2) *ᵥ w₀)).re = ∑ ω, ‖(J₀ *ᵥ w₀) ω‖ ^ 2 := by
          have hJH : J₀ᴴ = J₀ := by
            dsimp only [J₀]; unfold Ji
            exact sampleJ_isHermitian ℛ_run (by simp) (Cu_posDef des P.pattern HP.a s r₀).posSemidef.isHermitian
          rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← hJH, ← Matrix.star_mulVec, hJH, LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_re]
        rw [heq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpref_ineq :
          (star (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))) ⬝ᵥ
            (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ
              (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))))).re ≤
          ∑ r ∈ F, ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              markDvW P S HP.p L θ))) ω‖ ^ 2 := by
        let z (τ : ℕ) : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
          LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ
            ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < τ),
              LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ τ
        let w (t : Fin P.L) : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
          LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ
            (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 t *ᵥ LC.history P VA VB ψ t)
        have hJ_supp : LC.SuppLT ((s : ℕ) + 1) J_ref := by
          dsimp only [J_ref]
          rw [Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r₀ (by simp)]
          refine (LC.SuppLT.sum _ fun H _ => ?_).smul _
          refine LC.SuppLT.mul ?_ ?_
          · intro r₁ r₂ κ₁ κ₂
            simp only [ℛ_ref, markW_refEnvRegs, TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply,
              Matrix.one_apply]
            by_cases h : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
            · rw [if_pos h]
              have heq : κ₁ = κ₂ ↔ LC.cutEnv ((s : ℕ) + 1) κ₁ = LC.cutEnv ((s : ℕ) + 1) κ₂ := by
                constructor
                · rintro rfl; rfl
                · intro hc; funext j; by_cases hj : (j : ℕ) < (s : ℕ) + 1
                  · simpa [LC.cutEnv_apply, hj] using congrFun hc j
                  · exact h j (not_lt.mp hj)
              simp only [heq]
            · rw [if_neg h, if_neg]
              · simp
              · intro hk; exact h fun j _ => congrFun hk j
          · intro r₁ r₂ κ₁ κ₂
            simp only [ℛ_ref, markW_refEnvRegs, TC.Regs.refEnv_op1_slotIn,
              Matrix.kroneckerMap_apply, Matrix.one_apply, LAppMarkWAAux.slotInLens_op_apply]
            have hself₁ : LC.cutEnv ((s : ℕ) + 1) κ₁ s = κ₁ s := by simp [LC.cutEnv_apply]
            have hself₂ : LC.cutEnv ((s : ℕ) + 1) κ₂ s = κ₂ s := by simp [LC.cutEnv_apply]
            by_cases hr : r₁ = r₂
            · subst hr; simp only [if_true, one_mul]
              by_cases hge : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
              · rw [if_pos hge]
                have hupd : (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) ↔
                    (∀ j : Fin P.L, j ≠ s →
                      LC.cutEnv ((s : ℕ) + 1) κ₁ j = LC.cutEnv ((s : ℕ) + 1) κ₂ j) := by
                  constructor
                  · intro h j hj; simp only [LC.cutEnv_apply]; split_ifs
                    · exact h j hj
                    · rfl
                  · intro h j hj; by_cases hlt : (j : ℕ) < (s : ℕ) + 1
                    · simpa [LC.cutEnv_apply, hlt] using h j hj
                    · exact hge j (not_lt.mp hlt)
                rw [if_congr hupd rfl rfl, hself₁, hself₂]
              · rw [if_neg hge]
                have hne : ¬ (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) := fun hall =>
                  hge fun j hj => hall j fun he => by subst he; omega
                rw [if_neg hne]
            · simp [hr]
        have ho_supp : LC.SuppLT ((s : ℕ) + 1) o_ref :=
          LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj =>
            if_neg (fun he => by subst he; omega)
        have hY_supp : LC.SuppLT ((s : ℕ) + 1) (J_ref * o_ref) := hJ_supp.mul ho_supp
        have hpi := LC.prefix_ineq P VA VB hA hB hY_supp z w ?_ ?_ ?_ s.isLt
        · have hJ_lift_run : LC.liftRun P J_ref = Ji ℛ_run des P.pattern HP.a s r₀ .ref := by
            dsimp only [J_ref]
            rw [Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r₀ (by simp),
              Ji_eq_pauli_sum ℛ_run des P.pattern HP.a s r₀ (by simp), LC.liftRun_smul]
            congr 1
            have hsum : ∀ (u : Finset (LC.PIdx k))
                (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                LC.liftRun P (∑ H ∈ u, X H) = ∑ H ∈ u, LC.liftRun P (X H) := by
              intro u X; classical
              induction u using Finset.induction_on with
              | empty => simp [LC.liftRun]
              | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LC.liftRun_add, ih]
            rw [hsum]
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [LC.liftRun_mul]; congr 1
            · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .ref) (by simp) _).symm
            · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .slotIn s) (by simp) _).symm
          have ho_lift_run : LC.liftRun P o_ref = o_run :=
            (LAppMarkWAAux.liftRun_envProdRefEnv_single P s o_reg).symm
          have hLHS_pi :
              ∑ ω, ‖(LC.liftRun P (J_ref * o_ref) *ᵥ z ((s : ℕ) + 1)) ω‖ ^ 2 =
                (star (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))) ⬝ᵥ
                  (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ
                    (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L))))).re := by
            have hz_s1 : z ((s : ℕ) + 1) =
                LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ
                    (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s +
                      LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ LC.history P VA VB ψ s)) := by
              have hfilt_s : Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < (s : ℕ) + 1) =
                  insert s (Finset.univ.filter fun i : Fin P.L => (i : ℕ) < (s : ℕ)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
                constructor
                · intro h; by_cases he : i = s
                  · exact Or.inl he
                  · exact Or.inr (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun hv => he (Fin.ext hv))
                · rintro (rfl | h)
                  · exact Nat.lt_succ_self _
                  · exact Nat.lt_succ_of_lt h
              dsimp only [z, w_lt]
              rw [hfilt_s, Finset.sum_insert (by simp),
                LC.runHist_succ P VA VB _ ψ s.isLt, LAppMarkWAux.insOps_insAt_self,
                show LC.runHist P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s)) ψ s =
                    LC.history P VA VB ψ s by
                  rw [← LC.runHist_none P VA VB ψ]
                  exact LC.runHist_congr P VA VB ψ fun j hj => by
                    simp [LC.insAt, show j ≠ s from fun he => by subst he; exact Nat.lt_irrefl _ hj],
                Finset.sum_congr rfl fun i hi => by
                  rw [LC.runHist_succ P VA VB _ ψ s.isLt,
                    LC.insOps_of_eq_none P VA VB (by
                      have := (Finset.mem_filter.mp hi).2
                      simp [LC.insAt, show s ≠ i from fun he => by subst he; omega])],
                ← Matrix.mulVec_sum, ← Matrix.mulVec_sum, ← Matrix.mulVec_add,
                Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec]
              conv_lhs => arg 2; arg 2; rw [add_comm]
            have ho_kill_mark : o_run *ᵥ (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ
                (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ LC.history P VA VB ψ s)) = 0 := by
              ext ω; rw [Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun ω' _ => ?_
              by_cases hord : ∃ f u v, ω'.2.2 s = some (Sum.inl (.ord f u v))
              · rcases hord with ⟨f, u, v, hω's⟩
                have h0 : (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ
                    (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ LC.history P VA VB ψ s)) ω' = 0 := by
                  rw [LC.liftRun_mulVec_apply]
                  refine Finset.sum_eq_zero fun q' _ => ?_
                  by_cases hm : ∃ f' u' v', q'.2 s = some (Sum.inl (.mark f' u' v'))
                  · rcases hm with ⟨f', u', v', hq's⟩
                    have hd0 : devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀ (ω'.2.1, ω'.2.2) q' = 0 := by
                      simp only [devPrefixRefEnv, LAppMarkWAAux.envProdRefEnv,
                        Matrix.kroneckerMap_apply, Matrix.of_apply]
                      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) ?_)
                      simp [Nat.lt_succ_self, hr₀n, hω's, hq's, regKraus]
                    rw [hd0, zero_mul]
                  · push Not at hm
                    rw [LAppMarkWAux.markDVA_w_slot_mulVec_of_not_mark P S HP.p L θ s _ _ hm, mul_zero]
                rw [h0, mul_zero]
              · push Not at hord
                have ho0 : o_run ω ω' = 0 := by
                  simp only [o_run, o_reg, envRegOp_apply, ordPairOp_apply]
                  split_ifs
                  · cases h : ω'.2.2 s with
                    | none => simp [ordPart]
                    | some c => cases c with
                      | inr l =>
                        cases hωs : ordPart (ω.2.2 s) with
                        | none => simp [ordPart]
                        | some q => rcases q with ⟨b, f', u', v'⟩; cases l <;> simp [ordPart]
                      | inl l => cases l with
                        | ord f u v => exact absurd h (hord f u v)
                        | mark _ _ _ | bot | unused => simp [ordPart]
                  · rfl
                rw [ho0, zero_mul]
            have hK0_eq : devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀ =
                LAppMarkWAAux.envProdRefEnv (fun j => if j = s then regKraus des none else 1) *
                  devPrefixRefEnv P.L des (s : ℕ) r₀ := by
              change LAppMarkWAAux.envProdRefEnv _ = LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _
              rw [LAppMarkWAAux.envProdRefEnv_mul]; congr 1; funext j
              by_cases h1 : j = s
              · subst h1; simp [hr₀n, Nat.lt_succ_self, Nat.lt_irrefl]
              · by_cases h2 : (j : ℕ) < (s : ℕ)
                · simp [h1, h2, Nat.lt_succ_of_lt h2]
                · simp [h1, h2, show ¬ (j : ℕ) < (s : ℕ) + 1 by omega]
            have hsp : LC.SuppLT (s : ℕ) (devPrefixRefEnv P.L des (s : ℕ) r₀) :=
              LAppMarkWAAux.suppLT_envProdRefEnv_lt (s : ℕ) _ fun j hj => if_neg (not_lt.mpr hj)
            have hvec : LC.liftRun P (J_ref * o_ref) *ᵥ z ((s : ℕ) + 1) =
                LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (Ji ℛ_run des P.pattern HP.a s r₀ .ref *ᵥ
                    (o_run *ᵥ (K0 *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ h_pre L)))) := by
              rw [hz_s1, LC.liftRun_mul, hJ_lift_run, ho_lift_run,
                ← Matrix.mulVec_mulVec _ (Ji ℛ_run des P.pattern HP.a s r₀ .ref) o_run,
                ← hJ_lift_run, ← ho_lift_run,
                Matrix.mulVec_mulVec _ (LC.liftRun P o_ref), ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec _ (LC.liftRun P J_ref), ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec,
                hJ_lift_run, ho_lift_run]
              refine congrArg (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ ·)
                (congrArg (Ji ℛ_run des P.pattern HP.a s r₀ .ref *ᵥ ·) ?_)
              rw [Matrix.mulVec_add (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀)),
                Matrix.mulVec_add o_run, ho_kill_mark, add_zero,
                hK0_eq, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
                ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s (regKraus des none),
                Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s : ℕ) r₀)),
                LC.liftRun_mul_slotOp P VA VB hsp le_rfl,
                ← Matrix.mulVec_mulVec]
            have hJH_run : (Ji ℛ_run des P.pattern HP.a s r₀ .ref)ᴴ = Ji ℛ_run des P.pattern HP.a s r₀ .ref := by
              unfold Ji; exact (sampleJ_isHermitian ℛ_run (by simp) (Cu_posDef des P.pattern HP.a s r₀).posSemidef.isHermitian).eq
            rw [hvec,
              LAppMarkWAAux.sum_normSq_mulVec_of_isometry (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)
                (LC.midOp_isometry P s),
              ← Complex.ofReal_re (∑ ω, _), ← LAppMarkWAAux.star_dotProduct_self,
              Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec _ (Ji ℛ_run des P.pattern HP.a s r₀ .ref)ᴴ (Ji ℛ_run des P.pattern HP.a s r₀ .ref),
              hJH_run, ← sq]
          have hRHS_pi :
              ∑ ω, ‖(LC.lift P (J_ref * o_ref) *ᵥ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ z P.L)) ω‖ ^ 2 =
                ∑ r ∈ F, ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                  (ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                    markDvW P S HP.p L θ))) ω‖ ^ 2 := by
            have hz_L : LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ z P.L =
                LC.lift P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ markDvW P S HP.p L θ := by
              dsimp only [z]
              rw [Matrix.mulVec_mulVec, LC.postOp_mul_liftRun, ← Matrix.mulVec_mulVec,
                Matrix.mulVec_sum]
              congr 1; unfold markDvW
              refine Finset.sum_congr ?_ fun i _ => rfl
              ext i; simp [i.isLt]
            rw [hz_L, ← LAppMarkWAux.sum_fiber_tail_conj_devOutRefEnv P des r₀ hY_supp]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hJ_lift_out : LC.lift P J_ref = Ji ℛ_out des P.pattern HP.a s r .ref := by
              have hdep : Ji ℛ_out des P.pattern HP.a s r .ref = Ji ℛ_out des P.pattern HP.a s r₀ .ref :=
                Ji_dependsBefore ℛ_out des P.pattern HP.a s .ref r r₀ fun j hj =>
                  (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
              rw [hdep]; dsimp only [J_ref]
              rw [Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r₀ (by simp),
                Ji_eq_pauli_sum ℛ_out des P.pattern HP.a s r₀ (by simp), LC.lift_smul]
              congr 1
              have hsum : ∀ (u : Finset (LC.PIdx k))
                  (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                  LC.lift P (∑ H ∈ u, X H) = ∑ H ∈ u, LC.lift P (X H) := by
                intro u X; classical
                induction u using Finset.induction_on with
                | empty => simp [LC.lift]
                | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LC.lift_add, ih]
              rw [hsum]
              refine Finset.sum_congr rfl fun H _ => ?_
              rw [LC.lift_mul]; congr 1
              · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .ref) (by simp) _).symm
              · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .slotIn s) (by simp) _).symm
            have hno_inr : ∀ ω l, ω.2.2 s = some (Sum.inr l) →
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ markDvW P S HP.p L θ) ω = 0 := by
              intro ω l hω
              unfold markDvW
              rw [Matrix.mulVec_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero fun i _ => ?_
              refine LAppMarkWAux.runWith_no_inr_of_pattern_false P des VA VB
                (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ?_ ψ hsA r ω l hω
              intro j E hE s' hs' v ω' l' hω' hv
              simp only [LC.insAt] at hE
              split_ifs at hE with hj
              · subst hj; injection hE with hEq; subst hEq
                by_cases his : j = s'
                · subst his
                  exact LAppMarkWAux.markDVA_w_slot_mulVec_of_not_mark P S HP.p L θ j v ω'
                    fun f u v' h => by rw [hω'] at h; cases h
                · rcases ω' with ⟨⟨x, m⟩, r', κ⟩
                  rw [LC.slotOp_mulVec_apply]
                  cases κ j with
                  | none => simp
                  | some c =>
                    simp only [Option.elim_some]
                    refine Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_
                    exact hv _ l' (by
                      change Function.update κ j none s' = some (Sum.inr l')
                      rw [Function.update_of_ne (Ne.symm his)]
                      exact hω')
            have ho_eq : LC.lift P o_ref *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  markDvW P S HP.p L θ) =
                ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  markDvW P S HP.p L θ) := by
              dsimp only [o_ref]
              rw [← LAppMarkWAAux.lift_envProdRefEnv_single P s o_reg]
              exact (LAppMarkWAux.ordSideOp_mulVec_eq_ordPairOp_of_no_inr P s hsA _ hno_inr).symm
            rw [LC.lift_mul, hJ_lift_out, ← Matrix.mulVec_mulVec, ho_eq]
          rw [← hLHS_pi, ← hRHS_pi]; exact hpi
        · -- hz: z (t+1) = midOp t *ᵥ (slotOp t *ᵥ z t + w t) for t ≥ s+1
          intro t ht
          have hsupp : LC.SuppLT (t : ℕ) (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) :=
            (LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)).mono ht
          have hfilt_t : Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < (t : ℕ) + 1) =
              insert t (Finset.univ.filter fun i : Fin P.L => (i : ℕ) < (t : ℕ)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
            constructor
            · intro h; by_cases he : i = t
              · exact Or.inl he
              · exact Or.inr (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun hv => he (Fin.ext hv))
            · rintro (rfl | h)
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt h
          dsimp only [z, w]
          rw [hfilt_t, Finset.sum_insert (by simp),
            LC.runHist_succ P VA VB _ ψ t.isLt, LAppMarkWAux.insOps_insAt_self,
            show LC.runHist P VA VB (LC.insAt P t (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 t)) ψ t =
                LC.history P VA VB ψ t by
              rw [← LC.runHist_none P VA VB ψ]
              exact LC.runHist_congr P VA VB ψ fun j hj => by
                simp [LC.insAt, show j ≠ t from fun he => by subst he; exact Nat.lt_irrefl _ hj],
            Finset.sum_congr rfl fun i hi => by
              rw [LC.runHist_succ P VA VB _ ψ t.isLt,
                LC.insOps_of_eq_none P VA VB (by
                  have := (Finset.mem_filter.mp hi).2
                  simp [LC.insAt, show t ≠ i from fun he => by subst he; omega])],
            ← Matrix.mulVec_sum, ← Matrix.mulVec_sum, ← Matrix.mulVec_add,
            Matrix.mulVec_mulVec, ← LC.midOp_mul_liftRun P t, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_add,
            Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀))
              (LC.slotOp P (LC.Ref k) VA VB ⟨t, t.isLt⟩),
            LC.liftRun_mul_slotOp P VA VB hsupp le_rfl,
            ← Matrix.mulVec_mulVec, add_comm]
        · -- hw: (slotOp t)ᴴ *ᵥ w t = 0 by markDVA_w_centeredIns
          intro t ht
          have hsupp : LC.SuppLT (t : ℕ) (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) :=
            (LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)).mono ht
          dsimp only [w]
          rw [Matrix.mulVec_mulVec, LC.slotOp_conjTranspose_mul_liftRun P VA VB hsupp le_rfl,
            ← Matrix.mulVec_mulVec,
            show (LC.slotOp P (LC.Ref k) VA VB t)ᴴ *ᵥ
                (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 t *ᵥ LC.history P VA VB ψ t) = 0 from
              by rw [Matrix.mulVec_mulVec, markDVA_w_centeredIns P S HP.p L θ t, Matrix.zero_mulVec],
            Matrix.mulVec_zero]
        · -- hzb: blankProj t *ᵥ z t = z t
          intro t ht
          have hsupp : LC.SuppLT (t : ℕ) (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) :=
            (LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)).mono ht
          have hbl : LC.BlankFrom P (t : ℕ) (z t) :=
            (LC.BlankFrom.sum _ fun i hi => by
              have hit : (i : ℕ) < (t : ℕ) := (Finset.mem_filter.mp hi).2
              have aux : ∀ τ' : ℕ, (i : ℕ) + 1 ≤ τ' →
                  LC.BlankFrom P τ' (LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ τ') := by
                intro τ' hτ'; induction τ', hτ' using Nat.le_induction with
                | base =>
                  rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self]
                  refine (LC.keepsBlank_slotOp P _ 0 i _ ?_).midOp_mulVec i
                  have : LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ i =
                      LC.history P VA VB ψ i := by
                    rw [← LC.runHist_none P VA VB ψ]
                    exact LC.runHist_congr P VA VB ψ fun j hj => by
                      simp [LC.insAt, show j ≠ i from fun he => by subst he; exact Nat.lt_irrefl _ hj]
                  rw [this]; exact LC.history_blankFrom P VA VB ψ i
                | succ τ' hτ' ih =>
                  by_cases hL' : τ' < P.L
                  · rw [LC.runHist_succ P VA VB _ ψ hL',
                      LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, show (⟨τ', hL'⟩ : Fin P.L) ≠ i from fun he => by
                        have := congrArg Fin.val he; dsimp at this; omega])]
                    exact (LC.keepsBlank_slotOp P VA VB ⟨τ', hL'⟩ _ ih).midOp_mulVec ⟨τ', hL'⟩
                  · rw [LC.runHist_succ_of_le P VA VB _ ψ (not_lt.mp hL')]; exact ih.mono (Nat.le_succ _)
              exact aux t hit).liftRun_mulVec hsupp
          ext ω; rw [LC.blankProj_mulVec_apply]; split_ifs with h
          · rfl
          · have hb := congrFun (hbl t le_rfl) ω
            rw [LC.blankProj_mulVec_apply, if_neg h] at hb
            exact hb
      exact (hm.trans (mul_le_mul_of_nonneg_right hrat hnn)).trans
        (mul_le_mul_of_nonneg_left hpref_ineq (by positivity [HP.p_pos]))
    calc ((4 : ℝ) ^ k)⁻¹ ^ 2 * _
        ≤ ((4 : ℝ) ^ k)⁻¹ ^ 2 * ∑ L : LC.PIdx k, 4 * HP.p * _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ => hstep_L L) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring
  -- Now finish with coherent_counts_J_countLE at K = 192, q = 1!
  have hcoherent_bound : ∀ L : LC.PIdx k,
      ∑ r : SampleSeq P.L des, ∑ s ∈ T_A.filter (fun s => r s = none),
          ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              markDvW P S HP.p L θ))) ω‖ ^ 2 ≤
      (5312 / cs.lam) * HP.b * (HP.m * HP.p) + 70272 * HP.b ^ 6 * Real.exp (-(6 * HP.b)) := by
    intro L
    let C := LC.rotGen S .bot (LC.gate2 θ.W) (LC.pauli L) ⊗ₖ (1 : CMatrix P.Mem)
    have hC : ‖C‖ ≤ 1 := (TC.norm_kronecker_one_le _).trans
      (LAppMarkWAux.norm_rotGen_le S .bot (LC.gate2 θ.W) (LC.gate2_mul_conjTranspose θ.W) L)
    let B (i : Fin P.L) (r : SampleSeq P.L des) : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      if r i = none then envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) i (LAppMarkWAux.markProjRegA k) else 0
    have hB_norm : ∀ i r, ‖B i r‖ ≤ 1 := fun i r => by
      dsimp only [B]; split_ifs
      · refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
        rw [one_pow, one_mul]; refine Finset.sum_le_sum fun ω _ => ?_
        have happ : (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) i (LAppMarkWAux.markProjRegA k) *ᵥ v) ω =
            LAppMarkWAux.markProjRegA k (ω.2.2 i) (ω.2.2 i) * v ω := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
          · simp [envRegOp_apply]
          · intro ω' _ hω'
            simp only [envRegOp_apply, LAppMarkWAux.markProjRegA, Matrix.diagonal_apply]
            split_ifs with h1 h2
            · exfalso; exact hω' (Prod.ext h1.1.symm (Prod.ext h1.2.1.symm (funext fun t => by
                by_cases ht : t = i
                · subst ht; exact h2.symm
                · simpa [ht] using (congrFun h1.2.2 t).symm)))
            · simp
            · simp
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [happ, norm_mul, mul_pow]
        have hle1 : ‖LAppMarkWAux.markProjRegA k (ω.2.2 i) (ω.2.2 i)‖ ≤ 1 := by
          simp only [LAppMarkWAux.markProjRegA, Matrix.diagonal_apply_eq]
          cases ω.2.2 i with
          | none => simp
          | some c => cases c with
            | inr _ => simp
            | inl l => by_cases hm : l.isMark = true <;> simp [hm]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          nlinarith [norm_nonneg (LAppMarkWAux.markProjRegA k (ω.2.2 i) (ω.2.2 i))])
      · rw [norm_zero]; exact zero_le_one
    have hB_comm : ∀ i r j, j ∉ ({i} : Finset (Fin P.L)) →
        ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
          Commute (B i r) (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j M) := by
      intro i r j hj M
      have hne : i ≠ j := fun he => hj (Finset.mem_singleton.mpr he.symm)
      dsimp only [B]; split_ifs
      · show envRegOp i _ * envRegOp j _ = envRegOp j _ * envRegOp i _
        rw [show envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) i (LAppMarkWAux.markProjRegA k) =
            LC.lift P (LAppMarkWAAux.envProdRefEnv fun t => if t = i then LAppMarkWAux.markProjRegA k else 1) from
            LAppMarkWAAux.lift_envProdRefEnv_single P i _,
          show envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j M =
            LC.lift P (LAppMarkWAAux.envProdRefEnv fun t => if t = j then M else 1) from
            LAppMarkWAAux.lift_envProdRefEnv_single P j _,
          ← LC.lift_mul, ← LC.lift_mul]
        congr 1
        rw [LAppMarkWAAux.envProdRefEnv_mul, LAppMarkWAAux.envProdRefEnv_mul]
        congr 1; funext t
        by_cases h1 : t = i <;> by_cases h2 : t = j
        · exfalso; exact hne (h1.symm.trans h2)
        · simp [h1, hne]
        · simp [h2, hne.symm]
        · simp [h1, h2]
      · exact Commute.zero_left _
    let ξ (i : Fin P.L) : CoherentSummand P (LC.Ref k) des :=
      (CoherentSummand.ofPostIns P (LC.Ref k) des VA VB hA hB ψ hψ i C hC).mulPostOp
        (B i) 1 zero_le_one (hB_norm i) {i} (hB_comm i)
    have hq : ∀ i ∈ T_A, (ξ i).badSlots.card ≤ 1 := fun i _ => by
      simp [ξ, CoherentSummand.mulPostOp, CoherentSummand.ofPostIns]
    have hw_eq : ∀ r : SampleSeq P.L des,
        devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ markDvW P S HP.p L θ =
          ∑ i ∈ T_A, (ξ i).vec r := by
      intro r
      unfold markDvW
      rw [Matrix.mulVec_sum]
      rw [← Finset.sum_subset (Finset.subset_univ T_A)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hiA : P.pattern i = false := (Finset.mem_filter.mp hi).2
        rw [CoherentSummand.mulPostOp_vec, CoherentSummand.ofPostIns_vec,
          LAppMarkWAux.runWith_insAt_markDVA_w_eq_mul_post P S HP.p L θ ψ hiA,
          Matrix.mulVec_mulVec, LAppMarkWAux.devOut_mul_envRegOp_markProjRegA P des i r,
          ← Matrix.mulVec_mulVec]
      · intro i _ hi
        have ht : P.pattern i = true := by
          cases h : P.pattern i
          · exfalso; apply hi; simp [T_A, h]
          · rfl
        have hr0 : LC.runWith P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ = 0 := by
          have hstep : LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ ((i : ℕ) + 1) = 0 := by
            rw [LC.runHist_succ P VA VB _ ψ i.isLt, LAppMarkWAux.insOps_insAt_self,
              LAppMarkWAux.slotOp_markDVA_w_of_pattern_true P S HP.p L θ ht,
              Matrix.zero_mulVec, Matrix.mulVec_zero]
          have hprop : ∀ t, (i : ℕ) + 1 ≤ t → t ≤ P.L →
              LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ t = 0 := by
            intro t ht1; induction t, ht1 using Nat.le_induction with
            | base => intro _; exact hstep
            | succ t ht' ih =>
              intro htL; rw [LC.runHist_succ P VA VB _ ψ (Nat.lt_of_succ_le htL),
                ih (Nat.le_of_lt (Nat.lt_of_succ_le htL)), Matrix.mulVec_zero, Matrix.mulVec_zero]
          rw [LC.runWith]; change LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              LC.runHist P VA VB (LC.insAt P i (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 i)) ψ P.L = 0
          rw [hprop P.L i.isLt le_rfl, Matrix.mulVec_zero]
        rw [hr0, Matrix.mulVec_zero]
    have hKlam : (192 : ℝ) * cs.lam ≤ 1 / 4 := by linarith
    have hcc := coherent_counts_J_countLE P (LC.outDataLens S) (LC.refDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hc
      (K := 192) (by norm_num) hKlam (fun s => !P.pattern s) (Y := .ref)
      (fun _ _ => ⟨by simp, by simp⟩) T_A ξ hq
    dsimp only at hcc
    have hw_norm : ∑ r : SampleSeq P.L des, ∑ ω, ‖(∑ i ∈ T_A, (ξ i).vec r) ω‖ ^ 2 ≤ HP.m * HP.p := by
      simp_rw [← hw_eq]
      have h1 := LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des (τ := 0) (fun _ => none)
        (X₁ := 1) (X₂ := 1) (LC.suppLT_one 0) (LC.suppLT_one 0)
        (markDvW P S HP.p L θ) (markDvW P S HP.p L θ)
      have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < 0 → r j = none) = Finset.univ := by ext r; simp
      have hpref0 : devPrefixRefEnv P.L des 0 (fun _ => none) = 1 := by
        change LAppMarkWAAux.envProdRefEnv _ = 1
        simp only [Nat.not_lt_zero, ite_false]; exact LAppMarkWAAux.envProdRefEnv_one
      rw [hfilt, hpref0] at h1
      simp only [LC.lift_one, Matrix.one_mulVec] at h1
      have heq_r : ∑ r : SampleSeq P.L des, ∑ ω,
            ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ markDvW P S HP.p L θ) ω‖ ^ 2 =
          ∑ ω, ‖markDvW P S HP.p L θ ω‖ ^ 2 := by
        have hc' : ((∑ r : SampleSeq P.L des, ∑ ω,
              ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ markDvW P S HP.p L θ) ω‖ ^ 2 : ℝ) : ℂ) =
            ((∑ ω, ‖markDvW P S HP.p L θ ω‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; simp_rw [← LAppMarkWAAux.star_dotProduct_self]; exact h1
        exact_mod_cast hc'
      rw [heq_r]
      exact (markDvW_normSq_le P S hp L θ).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.countA_le) hp.1)
    have hW_le : (T_A.card : ℝ) * ∑ i ∈ T_A, (ξ i).normBound ^ 2 ≤ HP.b ^ 6 := by
      have hnb : ∀ i ∈ T_A, (ξ i).normBound = 1 := fun i _ => by
        simp [ξ, CoherentSummand.mulPostOp, CoherentSummand.ofPostIns]
      rw [Finset.sum_congr rfl fun i hi => by rw [hnb i hi, one_pow], Finset.sum_const, nsmul_eq_mul,
        mul_one, ← sq]
      have hcard : (T_A.card : ℝ) ≤ HP.b ^ 3 :=
        (by exact_mod_cast hc.countA_le : (T_A.card : ℝ) ≤ HP.m).trans HP.m_le_b_cube
      calc (T_A.card : ℝ) ^ 2 ≤ (HP.b ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hcard 2
        _ = HP.b ^ 6 := by ring
    have hcoef : 2304 / cs.lam + 7488 * 192 + 870048 + 2304 * (1 : ℝ) ≤ 5312 / cs.lam := by
      have hlam0 := cs.lam_pos
      have : (2304 : ℝ) / cs.lam + 7488 * 192 + 870048 + 2304 * 1 =
          (2304 + 2310048 * cs.lam) / cs.lam := by field_simp [hlam0.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hlam0.le
    have hfilt_eq : ∀ r : SampleSeq P.L des,
        Finset.univ.filter (fun i : Fin P.L => (!P.pattern i) = true ∧ r i = none) =
          T_A.filter (fun s => r s = none) := fun r => by ext s; simp [T_A]
    simp_rw [hfilt_eq, ← hw_eq] at hcc
    calc _ ≤ (2304 / cs.lam + 7488 * 192 + 870048 + 2304 * (1 : ℝ)) * HP.b *
              (∑ r, ∑ ω, ‖(∑ i ∈ T_A, (ξ i).vec r) ω‖ ^ 2) +
            70272 * ((T_A.card : ℝ) * ∑ i ∈ T_A, (ξ i).normBound ^ 2) *
              Real.exp (-(192 / 32) * HP.b) := by
          rw [show (∑ r : SampleSeq P.L des, ∑ ω, ‖(∑ i ∈ T_A, (ξ i).vec r) ω‖ ^ 2) =
              ∑ r : SampleSeq P.L des, ∑ ω,
                ‖(devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ markDvW P S HP.p L θ) ω‖ ^ 2 from
              Finset.sum_congr rfl fun r _ => by rw [hw_eq r]]
          exact hcc.trans_eq (by simp [ℛ_out, LC.outRegs])
      _ ≤ (5312 / cs.lam) * HP.b * (HP.m * HP.p) + 70272 * HP.b ^ 6 * Real.exp (-(6 * HP.b)) := by
          rw [show -(192 / 32 : ℝ) * HP.b = -(6 * HP.b) by norm_num]
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef HP.b_pos.le) hw_norm
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity [cs.lam_pos, HP.b_pos])
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le (by norm_num))
              (Real.exp_pos _).le
  have hexp6 : Real.exp (-(6 * HP.b)) ≤ (64 * HP.b ^ 6)⁻¹ := by
    have hb0 := HP.b_pos
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 6 * HP.b by positivity) 7
    have hterm : (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) ≤
        ∑ i ∈ Finset.range 7, (6 * HP.b) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (6 * HP.b) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
    have h64 : 64 * HP.b ^ 6 ≤ (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) := by
      have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [this]; nlinarith [pow_nonneg hb0.le 6]
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (h64.trans (hterm.trans hsum))
  have hfinal_arith :
      4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
        ∑ L : LC.PIdx k, ((5312 / cs.lam) * HP.b * (HP.m * HP.p) +
          70272 * HP.b ^ 6 * Real.exp (-(6 * HP.b))) ≤
      (11000 / cs.lam) * (HP.p * HP.b) := by
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (LC.PIdx k) = 4 ^ k by
        simp [← mul_pow], nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hmp : (HP.m : ℝ) * HP.p / (4 : ℝ) ^ k ≤ 1 / 2 := by
      have hδ0 : 0 ≤ cs.δ := by
        have h1 : 0 ≤ (HP.m : ℝ) * HP.p := by positivity [HP.p_pos]
        have h2 : 0 < min HP.b ((4 : ℝ) ^ k) := lt_min HP.b_pos (by positivity)
        nlinarith [HP.mp_le]
      rw [div_le_iff₀ (by positivity)]
      calc (HP.m : ℝ) * HP.p ≤ cs.δ * min HP.b (4 ^ k) := HP.mp_le
        _ ≤ cs.δ * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left (min_le_right _ _) hδ0
        _ ≤ (1 / 2) * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right cs.δ_le_half (by positivity)
    have hlam0 := cs.lam_pos
    have hb0 := HP.b_pos
    have hp0 := HP.p_pos
    have h1 : 4 * (HP.m * HP.p / (4 : ℝ) ^ k) * (5312 / cs.lam) * (HP.p * HP.b) ≤
        (10624 / cs.lam) * (HP.p * HP.b) := by
      calc _ ≤ 4 * (1 / 2) * (5312 / cs.lam) * (HP.p * HP.b) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            linarith
        _ = _ := by ring
    have h2 : 4 * (HP.p / (4 : ℝ) ^ k) * (70272 * HP.b ^ 6 * Real.exp (-(6 * HP.b))) ≤
        (6 / cs.lam) * (HP.p * HP.b) := by
      have hdiv : HP.p / (4 : ℝ) ^ k ≤ HP.p := div_le_self HP.p_pos.le h4ge
      have hpb : HP.p ≤ HP.p * HP.b := le_mul_of_one_le_right HP.p_pos.le HP.one_le_b
      have h4392 : (4392 : ℝ) ≤ 6 / cs.lam := by rw [le_div_iff₀ hlam0]; linarith
      calc _ ≤ 4 * HP.p * (70272 * HP.b ^ 6 * (64 * HP.b ^ 6)⁻¹) := by
            refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hexp6 (by positivity))
              (by positivity) (by positivity)
        _ = 4392 * HP.p := by field_simp [hb0.ne']; ring
        _ ≤ (6 / cs.lam) * (HP.p * HP.b) :=
            mul_le_mul h4392 hpb HP.p_pos.le (by positivity)
    calc 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 * ((4 : ℝ) ^ k *
            ((5312 / cs.lam) * HP.b * (HP.m * HP.p) + 70272 * HP.b ^ 6 * Real.exp (-(6 * HP.b))))
        = 4 * (HP.m * HP.p / (4 : ℝ) ^ k) * (5312 / cs.lam) * (HP.p * HP.b) +
            4 * (HP.p / (4 : ℝ) ^ k) * (70272 * HP.b ^ 6 * Real.exp (-(6 * HP.b))) := by
          field_simp [h4]
      _ ≤ (10624 / cs.lam) * (HP.p * HP.b) + (6 / cs.lam) * (HP.p * HP.b) := add_le_add h1 h2
      _ ≤ (11000 / cs.lam) * (HP.p * HP.b) := by
          have : 0 ≤ (HP.p * HP.b) / cs.lam := by positivity
          have : (11000 / cs.lam) * (HP.p * HP.b) -
              ((10624 / cs.lam) * (HP.p * HP.b) + (6 / cs.lam) * (HP.p * HP.b)) =
              370 * ((HP.p * HP.b) / cs.lam) := by ring
          linarith
  calc ∑ ω, ‖markDW_lt P S des HP.a HP.p θ ω‖ ^ 2
      ≤ ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖(∑ L : LC.PIdx k, LC.lift P (markBW_r P des HP.a L s r) *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              LC.propagate P VA VB ((s : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (LC.slotOp P (LC.Ref k) VA VB s *ᵥ w_lt L s)))) ω‖ ^ 2 := hlt_tail
    _ ≤ ∑ s ∈ T_A, 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ∑ L : LC.PIdx k, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                markDvW P S HP.p L θ))) ω‖ ^ 2 :=
        Finset.sum_le_sum hbound_s_tail
    _ = 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ∑ L : LC.PIdx k, ∑ r : SampleSeq P.L des, ∑ s ∈ T_A.filter (fun s => r s = none),
            ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                markDvW P S HP.p L θ))) ω‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
    _ ≤ 4 * HP.p / ((4 : ℝ) ^ k) ^ 2 *
          ∑ _L : LC.PIdx k, ((5312 / cs.lam) * HP.b * (HP.m * HP.p) +
            70272 * HP.b ^ 6 * Real.exp (-(6 * HP.b))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ => hcoherent_bound L) (by positivity [HP.p_pos])
    _ ≤ (11000 / cs.lam) * (HP.p * HP.b) := hfinal_arith

set_option maxHeartbeats 800000 in
/-- **Exact same-slot centering at `i = s`** (`sampling.tex` lines 298–300): on vectors `h₁, h₂`
blank at an `A`-slot `s`, `∑_L markBW_r s L r * ∂_{W, L} S_s` and
`i (p / (1 - p)) * 2 J_s(R)(r) o_s S_s (Π_0 Z_h)` have the exact same compression against
`regKraus des none * S_s`. -/
theorem markDW_same_slot_centered (a : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (θ : LC.Theta2 k) {s : Fin P.L} (hs : P.pattern s = false) (r : SampleSeq P.L des)
    {h₁ h₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh₁ : ∀ ω, ω.2.2 s ≠ none → h₁ ω = 0)
    (hh₂ : ∀ ω, ω.2.2 s ≠ none → h₂ ω = 0) :
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let S_s := LC.slotOp P (LC.Ref k) VA VB s
    let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none)
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp false 1)
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty (LC.refDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
    let Q := chiInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    ∑ L : LC.PIdx k,
        star (K0 *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ
          (LC.liftRun P (markBW_r P des a L s r) *ᵥ
            (K0 *ᵥ (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h₂))) =
      (Complex.I * ((p / (1 - p) : ℝ) : ℂ)) * (2 : ℂ) *
        (star (K0 *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ
          (Ji ℛ_run des P.pattern a s r .ref *ᵥ
            (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ (Q *ᵥ h₂)))))) := by
  intro VA VB S_s K0 o_run ℛ_run Q
  let J := LAppMarkWAAux.JRefU des P.pattern a s r
  let blankEnv := Finset.univ.filter fun κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => κ s = none
  let target : ℂ := Complex.I * (p : ℂ) *
    ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
      ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
        star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * J p₁ p₂ *
          h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)
  have hamp : star (LC.amp2 k) * LC.amp2 k = ((2 * (2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ := by
    rw [LAppMarkWAux.star_amp2_mul_amp2]; push_cast; rfl
  have hK0_H : K0ᴴ = K0 := by
    rw [show K0ᴴ = envRegOp s (regKraus des none)ᴴ from envRegOp_conjTranspose _ _]
    congr 1; ext c₁ c₂
    simp only [regKraus, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : c₁ = c₂
    · subst h; simp; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hK0_eq : ∀ ω ω', K0 ω ω' =
      if ω = ω' then (if (ordPart (ω.2.2 s)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) else 0 := by
    intro ω ω'
    simp only [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply]
    by_cases h : ω = ω'
    · subst h; simp
    · rw [if_neg h]
      by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
          Function.update ω.2.2 s none = Function.update ω'.2.2 s none
      · rw [if_pos h1]
        have hne : ω.2.2 s ≠ ω'.2.2 s := fun h2 => h <|
          Prod.ext (Prod.ext (congrArg Prod.fst h1.1) (congrArg Prod.snd h1.1))
            (Prod.ext h1.2.1 (funext fun j => by
              by_cases hj : j = s
              · subst hj; exact h2
              · simpa [hj] using congrFun h1.2.2 j))
        exact if_neg hne
      · exact if_neg h1
  have hK0_mark : ∀ (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) ω,
      (∃ f u v', ω.2.2 s = some (Sum.inl (.mark f u v'))) → (K0 *ᵥ v) ω = v ω := by
    rintro v ω ⟨f, u, v', h⟩
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
    · rw [hK0_eq ω ω, if_pos rfl]; simp [h, ordPart]
    · intro ω' _ hω'; simp [hK0_eq ω ω', Ne.symm hω']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hcomm_K0 : ∀ L : LC.PIdx k, Commute (LC.liftRun P (markBW_r P des a L s r)) K0 := by
    intro L
    rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des a L hs r]
    refine (?_ : Commute _ _).smul_left _
    show _ * _ = _ * _
    ext ω₁ ω₂
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ω₂, Finset.sum_eq_single ω₁]
    · rw [hK0_eq ω₁ ω₁, hK0_eq ω₂ ω₂, if_pos rfl, if_pos rfl]
      simp only [LAppMarkWAAux.markOp, Matrix.of_apply]
      by_cases hc : ω₁.1 = ω₂.1 ∧ ∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
      · rw [if_pos hc]
        cases h1 : ω₁.2.2 s with
        | none => simp
        | some c₁ => cases c₁ with
          | inr _ => simp
          | inl l₁ => cases l₁ with
            | mark f₁ u₁ v₁ =>
              cases h2 : ω₂.2.2 s with
              | none => simp
              | some c₂ => cases c₂ with
                | inr _ => simp
                | inl l₂ => cases l₂ with
                  | mark f₂ u₂ v₂ => simp [h1, h2, ordPart]
                  | _ => simp
            | _ => simp
      · simp [hc]
    · intro ω' _ hω'; rw [hK0_eq ω₁ ω', if_neg (Ne.symm hω'), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro ω' _ hω'; rw [hK0_eq ω' ω₂, if_neg hω', mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- LHS = target
  have hLHS : ∑ L : LC.PIdx k,
        star (K0 *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ
          (LC.liftRun P (markBW_r P des a L s r) *ᵥ
            (K0 *ᵥ (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h₂))) = target := by
    have hdropK0 : ∀ L : LC.PIdx k,
        star (K0 *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ
          (LC.liftRun P (markBW_r P des a L s r) *ᵥ
            (K0 *ᵥ (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h₂))) =
        star (S_s *ᵥ h₁) ⬝ᵥ
          (LC.liftRun P (markBW_r P des a L s r) *ᵥ
            (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h₂)) := by
      intro L
      have hK0_fix : ∀ v, (∀ ω, (∀ f u v', ω.2.2 s ≠ some (Sum.inl (.mark f u v'))) → v ω = 0) →
          K0 *ᵥ (K0 *ᵥ v) = v := fun v hv => by
        ext ω
        by_cases hm : ∃ f u v', ω.2.2 s = some (Sum.inl (.mark f u v'))
        · rw [hK0_mark _ ω hm, hK0_mark _ ω hm]
        · push Not at hm
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
          · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
            · simp [hv ω hm]
            · intro ω' _ hω'; simp [hK0_eq ω ω', Ne.symm hω']
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
          · intro ω' _ hω'; simp [hK0_eq ω ω', Ne.symm hω']
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hK0_H,
        Matrix.mulVec_mulVec _ K0 (LC.liftRun P (markBW_r P des a L s r)),
        ← (hcomm_K0 L).eq, ← Matrix.mulVec_mulVec]
      congr 1; congr 1; apply hK0_fix
      intro ω hnm
      exact LAppMarkWAux.markDVA_w_slot_mulVec_of_not_mark P S p L θ s h₂ ω hnm
    simp_rw [hdropK0, ← dotProduct_sum]
    let A := ∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des a L s r) *ᵥ
      (LC.slotOp P (LC.Ref k) (markDVA_w S p L θ) 0 s *ᵥ h₂)
    change star (S_s *ᵥ h₁) ⬝ᵥ A = target
    -- Expand on mark sector using mark_slot_mulVec_apply and sum_markBW_r_mul_dVA_w_slot_mulVec_apply
    have hA_zero : ∀ ω, (∀ f u v, ω.2.2 s ≠ some (Sum.inl (.mark f u v))) → A ω = 0 := by
      intro ω hnm
      dsimp only [A]; rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun L _ => ?_
      rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des a L hs r, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ω' _ => ?_)
      simp only [LAppMarkWAAux.markOp, Matrix.of_apply]
      split_ifs
      · cases h : ω.2.2 s with
        | none => simp
        | some c => cases c with
          | inr _ => simp
          | inl l => cases l with
            | mark f u v => exact absurd h (hnm f u v)
            | _ => simp
      · simp
    let dom := ((((((Finset.univ : Finset P.Mem) ×ˢ blankEnv) ×ˢ
        (Finset.univ : Finset (Fin 2))) ×ˢ (Finset.univ : Finset (TC.Dat k))) ×ˢ
        (Finset.univ : Finset (LC.Ref k))) ×ˢ (Finset.univ : Finset (TC.Dat k))) ×ˢ
        (Finset.univ : Finset (Fin D))
    have hsum_dom : star (S_s *ᵥ h₁) ⬝ᵥ A =
        ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v : TC.Dat k,
          ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ x : Fin D,
            star ((S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v))))) *
              A ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v)))) := by
      rw [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
        ∃ f u v, ω.2.2 s = some (Sum.inl (.mark f u v))))]
      · symm
        calc _ = ∑ q ∈ dom,
                  star ((S_s *ᵥ h₁) ((q.2, q.1.1.1.1.1.1), q.1.1.2,
                    Function.update q.1.1.1.1.1.2 s (some (Sum.inl (.mark q.1.1.1.1.2 q.1.2 q.1.1.1.2))))) *
                  A ((q.2, q.1.1.1.1.1.1), q.1.1.2,
                    Function.update q.1.1.1.1.1.2 s (some (Sum.inl (.mark q.1.1.1.1.2 q.1.2 q.1.1.1.2)))) := by
                simp only [dom, Finset.sum_product]
          _ = _ := by
                refine Finset.sum_bij
                  (fun q _ => ((q.2, q.1.1.1.1.1.1), q.1.1.2,
                    Function.update q.1.1.1.1.1.2 s (some (Sum.inl (.mark q.1.1.1.1.2 q.1.2 q.1.1.1.2)))))
                  ?_ ?_ ?_ ?_
                · intro _ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
                  exact ⟨_, _, _, rfl⟩
                · intro q₁ hq₁ q₂ hq₂ he
                  have hb₁ : q₁.1.1.1.1.1.2 s = none := by
                    simp only [dom, Finset.mem_product, blankEnv, Finset.mem_filter,
                      Finset.mem_univ, true_and, and_true] at hq₁; exact hq₁
                  have hb₂ : q₂.1.1.1.1.1.2 s = none := by
                    simp only [dom, Finset.mem_product, blankEnv, Finset.mem_filter,
                      Finset.mem_univ, true_and, and_true] at hq₂; exact hq₂
                  have hss := congrFun (congrArg (fun ω => ω.2.2) he) s
                  simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq,
                    LC.Lab2.mark.injEq] at hss
                  have hκ : q₁.1.1.1.1.1.2 = q₂.1.1.1.1.1.2 := funext fun j => by
                    by_cases hj : j = s
                    · subst hj; rw [hb₁, hb₂]
                    · simpa [hj] using congrFun (congrArg (fun ω => ω.2.2) he) j
                  have hx := congrArg (fun ω => ω.1.1) he
                  have hm := congrArg (fun ω => ω.1.2) he
                  have hr := congrArg (fun ω => ω.2.1) he
                  rcases q₁ with ⟨⟨⟨⟨⟨⟨m₁, κ₁⟩, f₁⟩, v₁⟩, r₁⟩, u₁⟩, x₁⟩
                  rcases q₂ with ⟨⟨⟨⟨⟨⟨m₂, κ₂⟩, f₂⟩, v₂⟩, r₂⟩, u₂⟩, x₂⟩
                  dsimp only at hx hm hr hss hκ
                  subst hx; subst hm; subst hr; subst hκ
                  rcases hss with ⟨rfl, rfl, rfl⟩; rfl
                · intro ω hω
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
                  rcases hω with ⟨f, u₁, v, hωs⟩
                  refine ⟨((((((ω.1.2, Function.update ω.2.2 s none), f), v), ω.2.1), u₁), ω.1.1),
                    by simp [dom, blankEnv], ?_⟩
                  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
                  by_cases hj : j = s
                  · subst hj; simp [hωs]
                  · simp [hj]
                · intro _ _; rfl
      · intro ω _ hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        push Not at hω; rw [hA_zero ω hω, mul_zero]
    rw [hsum_dom]
    have hcontract_x : ∀ (m : P.Mem) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
        (f : Fin 2) (v : TC.Dat k) (r₁ : LC.Ref k) (u₁ : TC.Dat k),
        κ₀ s = none →
        ∑ x : Fin D,
            star ((S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v))))) *
              A ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v)))) =
          Complex.I * (star (LC.amp2 k) * LC.amp2 k) * (p : ℂ) *
            ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
              (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) := by
      intro m κ₀ f v r₁ u₁ hκ₀
      have hupd : Function.update κ₀ s none = κ₀ := funext fun j => by
        by_cases hj : j = s
        · subst hj; simp [hκ₀]
        · simp [hj]
      have hterm : ∀ x : Fin D,
          star ((S_s *ᵥ h₁) ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v))))) *
            A ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v)))) =
          Complex.I * (star (LC.amp2 k) * LC.amp2 k) *
            (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
            ∑ h₁' : Fin 2, ∑ d₁ : TC.Dat k, ∑ h₂' : Fin 2, ∑ d₂ : TC.Dat k,
              (if x = S.lvl .bot (h₁' + f) d₁ ∧ x = S.lvl .bot (h₂' + f) d₂ then
                (LC.flowSign h₂' : ℂ) *
                  (star (LC.gate2 θ.W (h₁' + f) d₁ v) * LC.gate2 θ.W (h₂' + f) d₂ v) *
                  (star (h₁ ((S.lvl .zero h₁' u₁, m), r₁, κ₀)) *
                    ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h₂ ((S.lvl .zero h₂' p₂.2, m), p₂.1, κ₀))
              else 0) := by
        intro x
        rw [LAppMarkWAAux.mark_slot_mulVec_apply P S p θ hs hh₁,
          show A _ = _ from
            LAppMarkWAux.sum_markBW_r_mul_dVA_w_slot_mulVec_apply P S des a p θ hs r h₂ x m r₁ κ₀ f u₁ v,
          hupd, star_mul', star_mul', star_sum]
        simp_rw [star_sum, apply_ite (star : ℂ → ℂ), star_mul', star_zero]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁' _ => Finset.sum_congr rfl fun d₁ _ =>
          Finset.sum_congr rfl fun h₂' _ => Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1 : x = S.lvl .bot (h₁' + f) d₁ <;> by_cases h2 : x = S.lvl .bot (h₂' + f) d₂
        · rcases h1 with rfl
          simp only [true_and, if_true]
          have hinj : S.lvl .bot (h₁' + f) d₁ = S.lvl .bot (h₂' + f) d₂ ↔ h₁' = h₂' ∧ d₁ = d₂ := by
            constructor
            · intro he; have := S.lvl_inj.mp he
              exact ⟨(LAppMarkWAux.fin2_add_cancel_right h₁' h₂' f).mp this.2.1, this.2.2⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases h : h₁' = h₂' ∧ d₁ = d₂
          · rcases h with ⟨rfl, rfl⟩
            simp only [and_self, if_true]; dsimp only [J]
            simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p₂ _ => by ring
          · have h' : ¬ (h₂' = h₁' ∧ d₂ = d₁) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
            simp [hinj.not.mpr h, h, h']
        · have hne : ¬ (h₁' = h₂' ∧ d₁ = d₂) := by rintro ⟨rfl, rfl⟩; exact h2 h1
          have hne' : ¬ (h₂' = h₁' ∧ d₂ = d₁) := fun ⟨a, b⟩ => hne ⟨a.symm, b.symm⟩
          simp [h1, h2, hne, hne']
        · have hne : ¬ (h₁' = h₂' ∧ d₁ = d₂) := by rintro ⟨rfl, rfl⟩; exact h1 h2
          have hne' : ¬ (h₂' = h₁' ∧ d₂ = d₁) := fun ⟨a, b⟩ => hne ⟨a.symm, b.symm⟩
          simp [h1, h2, hne, hne']
        · simp [h1, h2]
      simp_rw [hterm]
      rw [← Finset.mul_sum, LAppMarkWAux.star_ofReal_sqrt_mul_self hp0]
      congr 1
      calc ∑ x : Fin D, ∑ h₁' : Fin 2, ∑ d₁ : TC.Dat k, ∑ h₂' : Fin 2, ∑ d₂ : TC.Dat k, _
          = ∑ h₁' : Fin 2, ∑ d₁ : TC.Dat k, ∑ h₂' : Fin 2, ∑ d₂ : TC.Dat k, ∑ x : Fin D, _ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₁' : Fin 2, ∑ d₁ : TC.Dat k,
              (LC.flowSign h₁' : ℂ) *
                (star (LC.gate2 θ.W (h₁' + f) d₁ v) * LC.gate2 θ.W (h₁' + f) d₁ v) *
                (star (h₁ ((S.lvl .zero h₁' u₁, m), r₁, κ₀)) *
                  ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h₂ ((S.lvl .zero h₁' p₂.2, m), p₂.1, κ₀)) := by
              refine Finset.sum_congr rfl fun h₁' _ => Finset.sum_congr rfl fun d₁ _ => ?_
              rw [Finset.sum_eq_single h₁']
              · rw [Finset.sum_eq_single d₁]
                · rw [Finset.sum_eq_single (S.lvl .bot (h₁' + f) d₁)]
                  · simp
                  · intro x _ hx; simp [hx]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro d₂ _ hd₂; refine Finset.sum_eq_zero fun x _ => ?_
                  rw [if_neg]; rintro ⟨h1, h2⟩
                  exact hd₂ ((S.lvl_inj.mp (h1.symm.trans h2)).2.2.symm)
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro h₂' _ hh₂'; refine Finset.sum_eq_zero fun d₂ _ => Finset.sum_eq_zero fun x _ => ?_
                rw [if_neg]; rintro ⟨h1, h2⟩
                have := (S.lvl_inj.mp (h1.symm.trans h2)).2.1
                exact hh₂' ((LAppMarkWAux.fin2_add_cancel_right h₁' h₂' f).mp this).symm
              · intro hm; exact (hm (Finset.mem_univ _)).elim
        _ = _ := by
              refine Finset.sum_congr rfl fun h₁' _ => ?_
              have hW : ∑ d₁ : TC.Dat k,
                  star (LC.gate2 θ.W (h₁' + f) d₁ v) * LC.gate2 θ.W (h₁' + f) d₁ v = 1 := by
                have := congrFun (congrFun (LC.conjTranspose_gate2_mul θ.W (h₁' + f)) v) v
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
              calc _ = (LC.flowSign h₁' : ℂ) *
                      (∑ d₁ : TC.Dat k, star (LC.gate2 θ.W (h₁' + f) d₁ v) * LC.gate2 θ.W (h₁' + f) d₁ v) *
                      (star (h₁ ((S.lvl .zero h₁' u₁, m), r₁, κ₀)) *
                        ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h₂ ((S.lvl .zero h₁' p₂.2, m), p₂.1, κ₀)) := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
                _ = _ := by rw [hW, mul_one]
    calc _ = ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v : TC.Dat k,
            ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k,
              Complex.I * (star (LC.amp2 k) * LC.amp2 k) * (p : ℂ) *
                ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
                  (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                    ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ hκ₀ =>
            Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun u₁ _ =>
                hcontract_x m κ₀ f v r₁ u₁ (Finset.mem_filter.mp hκ₀).2
      _ = target := by
          dsimp only [target]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ₀ _ => ?_
          calc ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k,
                  Complex.I * (star (LC.amp2 k) * LC.amp2 k) * (p : ℂ) *
                    ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
                      (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                        ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                          h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀))
              = (2 : ℂ) * ((2 : ℂ) ^ k) * (Complex.I * (star (LC.amp2 k) * LC.amp2 k) * (p : ℂ)) *
                  ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
                    (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                      ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                        h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, TC.card_dat,
                    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
                  ring
            _ = Complex.I * (p : ℂ) *
                  ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
                    ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
                      star (h₁ ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * J p₁ p₂ *
                        h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀) := by
                  have hcancel : (2 : ℂ) * (2 : ℂ) ^ k * (star (LC.amp2 k) * LC.amp2 k) = 1 := by
                    rw [LAppMarkWAux.star_amp2_mul_amp2]
                    have h2 : (2 : ℂ) * (2 : ℂ) ^ k ≠ 0 :=
                      mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num))
                    exact mul_inv_cancel₀ h2
                  rw [show (2 : ℂ) * (2 : ℂ) ^ k * (Complex.I * (star (LC.amp2 k) * LC.amp2 k) * (p : ℂ)) =
                      Complex.I * (p : ℂ) * ((2 : ℂ) * (2 : ℂ) ^ k * (star (LC.amp2 k) * LC.amp2 k)) by ring,
                    hcancel, mul_one]
                  congr 1
                  calc ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ h_in : Fin 2, _
                      = ∑ r₁ : LC.Ref k, ∑ h_in : Fin 2, ∑ u₁ : TC.Dat k, _ :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ h_in : Fin 2, ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, _ := Finset.sum_comm
                    _ = _ := by
                          refine Finset.sum_congr rfl fun h_in _ => ?_
                          rw [Fintype.sum_prod_type (f := fun p₁ : LC.Ref k × TC.Dat k => _), Finset.mul_sum]
                          refine Finset.sum_congr rfl fun r₁ _ => ?_
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun u₁ _ => ?_
                          simp_rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun p₂ _ => by ring
  -- RHS = target (exact symmetric computation with ordA_out_slot_mulVec_apply)
  have hRHS : (Complex.I * ((p / (1 - p) : ℝ) : ℂ)) * (2 : ℂ) *
        (star (K0 *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ
          (Ji ℛ_run des P.pattern a s r .ref *ᵥ
            (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ (Q *ᵥ h₂)))))) = target := by
    have hK0o : K0 * o_run = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • o_run := by
      have hoH : o_runᴴ = o_run := by
        rw [show o_runᴴ = envRegOp s (ordPairOp false 1)ᴴ from envRegOp_conjTranspose _ _]
        congr 1; ext c₁ c₂
        simp only [Matrix.conjTranspose_apply, ordPairOp_apply]
        by_cases h : c₁ = c₂
        · subst h; cases ordPart c₁ <;> simp
        · rcases ordPart c₁ with _ | ⟨b₁, f₁, u₁, v₁⟩ <;> rcases ordPart c₂ with _ | ⟨b₂, f₂, u₂, v₂⟩ <;> simp
          by_cases hcond : b₁ = false ∧ b₂ = false ∧ f₁ = f₂
          · rcases hcond with ⟨rfl, rfl, rfl⟩
            simp [Matrix.one_apply, eq_comm]
          · have hcond' : ¬ (b₂ = false ∧ b₁ = false ∧ f₂ = f₁) :=
              fun ⟨hb2, hb1, hf⟩ => hcond ⟨hb1, hb2, hf.symm⟩
            simp [hcond, hcond']
      have hoK : o_run * K0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • o_run := by
        rw [show o_run * K0 = envRegOp s (ordPairOp false 1 * regKraus des none) from
          (envRegOp_mul s _ _).symm, ordPairOp_mul_regKraus_none, envRegOp_smul]
      have := congrArg Matrix.conjTranspose hoK
      rw [Matrix.conjTranspose_mul, hK0_H, hoH, Matrix.conjTranspose_smul, hoH] at this
      simpa using this
    have hcomm_oJ : Commute o_run (Ji ℛ_run des P.pattern a s r .ref) := by
      rw [Ji_eq_pauli_sum ℛ_run des P.pattern a s r (by simp)]
      refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
      have h1 : Commute o_run (ℛ_run.op1 .ref (LC.pauli H)) := by
        show _ * _ = _ * _
        rw [show o_run = LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun i => if i = s then ordPairOp false 1 else 1) from
          LAppMarkWAAux.liftRun_envProdRefEnv_single P s _,
          show ℛ_run.op1 .ref (LC.pauli H) = LC.liftRun P ((markW_refEnvRegs P.L k).op1 .ref (LC.pauli H)) from
            TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .ref) (by simp) _,
          ← LC.liftRun_mul, ← LC.liftRun_mul]
        congr 1
        simp only [LAppMarkWAAux.envProdRefEnv, markW_refEnvRegs, TC.Regs.refEnv_op1_ref,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have h2 : Commute o_run (ℛ_run.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)) := by
        show _ * _ = _ * _
        rw [show o_run = envRegOp s (ordPairOp false 1) from rfl,
          show ℛ_run.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) =
            envRegOp s ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op
              (Ui des P.pattern a s r (LC.pauli H)ᵀ)) from by
            rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .slotIn s) (by simp) _]
            change LC.liftRun P _ = _
            conv_rhs => rw [LAppMarkWAAux.liftRun_envProdRefEnv_single P s _]
            congr 1; ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
            simp only [TC.Regs.refEnv_op1_slotIn, LAppMarkWAAux.envProdRefEnv,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
              LAppMarkWAAux.slotInLens_op_apply]
            by_cases hr : r₁ = r₂
            · subst hr; simp only [if_true, one_mul]
              by_cases he : ∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j
              · rw [if_pos he, Finset.prod_eq_single s]
                · simp
                · intro j _ hj; rw [if_neg hj, he j hj, Matrix.one_apply_eq]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · rw [if_neg he]; push Not at he; rcases he with ⟨j, hjs, hne⟩
                symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjs, hne])
            · simp [hr]]
        rw [← envRegOp_mul, ← envRegOp_mul]; congr 1
        ext c₁ c₂; rw [Matrix.mul_apply, Matrix.mul_apply]
        have hord_inr_l : ∀ l c, ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) (some (Sum.inr l)) c = 0 :=
          fun l c => by
            rw [ordPairOp_apply]
            cases l <;> rcases h : ordPart c with _ | ⟨b, f', u', v'⟩ <;> simp [ordPart]
        have hord_inr_r : ∀ l c, ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) c (some (Sum.inr l)) = 0 :=
          fun l c => by
            rw [ordPairOp_apply]
            cases l <;> rcases h : ordPart c with _ | ⟨b, f', u', v'⟩ <;> simp [ordPart]
        have hord_none_l : ∀ c₁ c₂, ordPart c₁ = none →
            ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) c₁ c₂ = 0 :=
          fun c₁ c₂ h => by simp [ordPairOp_apply, h]
        have hord_none_r : ∀ c₁ c₂, ordPart c₂ = none →
            ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) c₁ c₂ = 0 :=
          fun c₁ c₂ h => by simp [ordPairOp_apply, h]
        have hinF_ord_nonord : ∀ f u v c, (∀ f' u' v', c ≠ some (Sum.inl (.ord f' u' v'))) →
            (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op
              (Ui des P.pattern a s r (LC.pauli H)ᵀ) (some (Sum.inl (.ord f u v))) c = 0 := by
          intro f u v c hc
          rw [LAppMarkWAAux.lab2_inField_option_op_apply]
          cases c with
          | none => rfl
          | some x => cases x with
            | inr l => cases l <;> rfl
            | inl l => cases l with
              | ord f' u' v' => exact absurd rfl (hc f' u' v')
              | mark _ _ _ | bot | unused => rfl
        have hinF_nonord_ord : ∀ c f u v, (∀ f' u' v', c ≠ some (Sum.inl (.ord f' u' v'))) →
            (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op
              (Ui des P.pattern a s r (LC.pauli H)ᵀ) c (some (Sum.inl (.ord f u v))) = 0 := by
          intro c f u v hc
          rw [LAppMarkWAAux.lab2_inField_option_op_apply]
          cases c with
          | none => rfl
          | some x => cases x with
            | inr l => cases l <;> rfl
            | inl l => cases l with
              | ord f' u' v' => exact absurd rfl (hc f' u' v')
              | mark _ _ _ | bot | unused => rfl
        have hLHS_ord : ∀ f₁ u₁ v₁ c, (∀ f' u' v', c ≠ some (Sum.inl (.ord f' u' v'))) →
            ∑ c', ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) (some (Sum.inl (.ord f₁ u₁ v₁))) c' *
              (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op
                (Ui des P.pattern a s r (LC.pauli H)ᵀ) c' c = 0 := fun f₁ u₁ v₁ c hc =>
          Finset.sum_eq_zero fun c' _ => by
            by_cases h : ∃ f' u' v', c' = some (Sum.inl (.ord f' u' v'))
            · rcases h with ⟨f', u', v', rfl⟩; rw [hinF_ord_nonord f' u' v' c hc, mul_zero]
            · push Not at h
              by_cases hinr : ∃ l, c' = some (Sum.inr l)
              · rcases hinr with ⟨l, rfl⟩; rw [hord_inr_r, zero_mul]
              · push Not at hinr
                rw [hord_none_r _ c' (by
                  cases c' with
                  | none => rfl
                  | some x => cases x with
                    | inr l => exact absurd rfl (hinr l)
                    | inl l => cases l with
                      | ord f' u' v' => exact absurd rfl (h f' u' v')
                      | mark _ _ _ | bot | unused => rfl), zero_mul]
        have hRHS_nonord : ∀ c c₂, (∀ f' u' v', c ≠ some (Sum.inl (.ord f' u' v'))) →
            ∑ c', (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op
                (Ui des P.pattern a s r (LC.pauli H)ᵀ) c c' *
              ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) c' c₂ = 0 := fun c c₂ hc =>
          Finset.sum_eq_zero fun c' _ => by
            by_cases h : ∃ f' u' v', c' = some (Sum.inl (.ord f' u' v'))
            · rcases h with ⟨f', u', v', rfl⟩; rw [hinF_nonord_ord c f' u' v' hc, zero_mul]
            · push Not at h
              by_cases hinr : ∃ l, c' = some (Sum.inr l)
              · rcases hinr with ⟨l, rfl⟩; rw [hord_inr_l, mul_zero]
              · push Not at hinr
                rw [hord_none_l c' c₂ (by
                  cases c' with
                  | none => rfl
                  | some x => cases x with
                    | inr l => exact absurd rfl (hinr l)
                    | inl l => cases l with
                      | ord f' u' v' => exact absurd rfl (h f' u' v')
                      | mark _ _ _ | bot | unused => rfl), mul_zero]
        have hLHS_nonord : ∀ c₁ c₂, (∀ f' u' v', c₁ ≠ some (Sum.inl (.ord f' u' v'))) →
            ∑ c', ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) c₁ c' *
              (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op
                (Ui des P.pattern a s r (LC.pauli H)ᵀ) c' c₂ = 0 := fun c₁ c₂ hc =>
          Finset.sum_eq_zero fun c' _ => by
            by_cases hinr : ∃ l, c₁ = some (Sum.inr l)
            · rcases hinr with ⟨l, rfl⟩; rw [hord_inr_l, zero_mul]
            · push Not at hinr
              rw [hord_none_l c₁ c' (by
                cases c₁ with
                | none => rfl
                | some x => cases x with
                  | inr l => exact absurd rfl (hinr l)
                  | inl l => cases l with
                    | ord f' u' v' => exact absurd rfl (hc f' u' v')
                    | mark _ _ _ | bot | unused => rfl), zero_mul]
        have hRHS_ord : ∀ c₁ f₂ u₂ v₂, (∀ f' u' v', c₁ ≠ some (Sum.inl (.ord f' u' v'))) →
            ∑ c', (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op
                (Ui des P.pattern a s r (LC.pauli H)ᵀ) c₁ c' *
              ordPairOp false (1 : CMatrix (TC.Dat k × TC.Dat k)) c' (some (Sum.inl (.ord f₂ u₂ v₂))) = 0 :=
          fun c₁ f₂ u₂ v₂ hc => hRHS_nonord c₁ _ hc
        by_cases h1 : ∃ f₁ u₁ v₁, c₁ = some (Sum.inl (.ord f₁ u₁ v₁))
        · rcases h1 with ⟨f₁, u₁, v₁, rfl⟩
          by_cases h2 : ∃ f₂ u₂ v₂, c₂ = some (Sum.inl (.ord f₂ u₂ v₂))
          · rcases h2 with ⟨f₂, u₂, v₂, rfl⟩
            rw [Finset.sum_eq_single (some (Sum.inl (.ord f₁ u₁ v₁))),
              Finset.sum_eq_single (some (Sum.inl (.ord f₂ u₂ v₂)))]
            · simp [ordPairOp_apply, ordPart, LAppMarkWAAux.lab2_inField_option_op_apply]
            · intro c' _ hc'
              cases c' with
              | none => simp [ordPairOp_apply, ordPart]
              | some x' => cases x' with
                | inr _ => rw [hord_inr_l, mul_zero]
                | inl l' => cases l' with
                  | mark _ _ _ | bot | unused => simp [ordPairOp_apply, ordPart]
                  | ord f' u' v' =>
                    simp only [ordPairOp_apply, ordPart, Matrix.one_apply, Prod.mk.injEq]
                    by_cases hf : f' = f₂
                    · subst hf
                      have huv : ¬ (u' = u₂ ∧ v' = v₂) := fun ⟨hu, hv⟩ =>
                        hc' (by subst hu; subst hv; rfl)
                      simp [huv]
                    · simp [hf]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro c' _ hc'
              cases c' with
              | none => simp [ordPairOp_apply, ordPart]
              | some x' => cases x' with
                | inr _ => rw [hord_inr_r, zero_mul]
                | inl l' => cases l' with
                  | mark _ _ _ | bot | unused => simp [ordPairOp_apply, ordPart]
                  | ord f' u' v' =>
                    simp only [ordPairOp_apply, ordPart, Matrix.one_apply, Prod.mk.injEq]
                    by_cases hf : f₁ = f'
                    · subst hf
                      have huv : ¬ (u₁ = u' ∧ v₁ = v') := fun ⟨hu, hv⟩ =>
                        hc' (by subst hu; subst hv; rfl)
                      simp [huv]
                    · simp [hf]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · push Not at h2
            rw [hLHS_ord f₁ u₁ v₁ c₂ h2, Finset.sum_eq_zero fun c' _ => by
              by_cases hinr : ∃ l, c₂ = some (Sum.inr l)
              · rcases hinr with ⟨l, rfl⟩; rw [hord_inr_r, mul_zero]
              · push Not at hinr
                rw [hord_none_r c' c₂ (by
                  cases c₂ with
                  | none => rfl
                  | some x => cases x with
                    | inr l => exact absurd rfl (hinr l)
                    | inl l => cases l with
                      | ord f' u' v' => exact absurd rfl (h2 f' u' v')
                      | mark _ _ _ | bot | unused => rfl), mul_zero]]
        · push Not at h1
          rw [hLHS_nonord c₁ c₂ h1, hRHS_nonord c₁ c₂ h1]
      exact h1.mul_right h2
    -- Collapse K0 * o_run * K0 = (2 : ℂ)⁻¹ • o_run, leaving (I * p) * ⟨o_run S_s h₁, J_s o_run S_s (Q h₂)⟩
    have hoH : o_runᴴ = o_run := by
      rw [show o_runᴴ = envRegOp s (ordPairOp false 1)ᴴ from envRegOp_conjTranspose _ _]
      congr 1; ext c₁ c₂; simp only [Matrix.conjTranspose_apply, ordPairOp_apply]
      by_cases h : c₁ = c₂
      · subst h; cases ordPart c₁ <;> simp
      · cases h1 : ordPart c₁ with
        | none => simp [h1]
        | some p₁ => cases h2 : ordPart c₂ with
          | none => simp [h1, h2]
          | some p₂ =>
            rcases p₁ with ⟨b₁, f₁, u₁, v₁⟩; rcases p₂ with ⟨b₂, f₂, u₂, v₂⟩
            simp only [Matrix.one_apply, Prod.mk.injEq]
            by_cases hcond : b₁ = false ∧ b₂ = false ∧ f₁ = f₂ ∧ u₁ = u₂ ∧ v₁ = v₂
            · rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exfalso; apply h
              cases c₁ with
              | none => simp [ordPart] at h1
              | some x₁ => cases x₁ with
                | inr l₁ => cases l₁ <;> simp [ordPart] at h1
                | inl l₁ => cases l₁ with
                  | mark _ _ _ | bot | unused => simp [ordPart] at h1
                  | ord fa ua va =>
                    cases c₂ with
                    | none => simp [ordPart] at h2
                    | some x₂ => cases x₂ with
                      | inr l₂ => cases l₂ <;> simp [ordPart] at h2
                      | inl l₂ => cases l₂ with
                        | mark _ _ _ | bot | unused => simp [ordPart] at h2
                        | ord fb ub vb =>
                          simp [ordPart] at h1 h2; rcases h1 with ⟨rfl, rfl, rfl⟩
                          rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
            · by_cases hf1 : b₁ = false ∧ b₂ = false ∧ f₁ = f₂
              · rcases hf1 with ⟨rfl, rfl, rfl⟩
                have huv : ¬ (u₁ = u₂ ∧ v₁ = v₂) := fun ⟨hu, hv⟩ => hcond ⟨rfl, rfl, rfl, hu, hv⟩
                have huv' : ¬ (u₂ = u₁ ∧ v₂ = v₁) := fun ⟨hu, hv⟩ => huv ⟨hu.symm, hv.symm⟩
                simp [huv, huv']
              · have hf2 : ¬ (b₂ = false ∧ b₁ = false ∧ f₂ = f₁) :=
                  fun ⟨hb2, hb1, hf⟩ => hf1 ⟨hb1, hb2, hf.symm⟩
                simp [hf1, hf2]
    have hpull :
        star (K0 *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ (Ji ℛ_run des P.pattern a s r .ref *ᵥ
            (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ (Q *ᵥ h₂))))) =
          (2 : ℂ)⁻¹ * (star (o_run *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ
            (Ji ℛ_run des P.pattern a s r .ref *ᵥ (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h₂))))) := by
      have ho2 : o_run * o_run = o_run := by
        rw [show o_run * o_run = envRegOp s (ordPairOp false 1 * ordPairOp false 1) from
          (envRegOp_mul s _ _).symm]
        congr 1; ext c₁ c₂; rw [Matrix.mul_apply]
        cases h1 : ordPart c₁ with
        | none => simp [ordPairOp_apply, h1]
        | some p₁ =>
          rcases p₁ with ⟨b₁, f₁, u₁, v₁⟩
          rw [Finset.sum_eq_single c₁]
          · cases b₁ <;> cases h2 : ordPart c₂ with
            | none => simp [ordPairOp_apply, h1, h2]
            | some p₂ => rcases p₂ with ⟨b₂, f₂, u₂, v₂⟩; simp [ordPairOp_apply, h1, h2]
          · intro c' _ hc'
            cases h' : ordPart c' with
            | none => simp [ordPairOp_apply, h1, h']
            | some p' =>
              rcases p' with ⟨b', f', u', v'⟩
              simp only [ordPairOp_apply, h1, h', Matrix.one_apply, Prod.mk.injEq]
              by_cases hf : b₁ = false ∧ b' = false ∧ f₁ = f'
              · rcases hf with ⟨rfl, rfl, rfl⟩
                have huv : ¬ (u₁ = u' ∧ v₁ = v') := by
                  rintro ⟨rfl, rfl⟩; apply hc'
                  cases c₁ with
                  | none => simp [ordPart] at h1
                  | some x₁ => cases x₁ with
                    | inr l₁ => cases l₁ <;> simp [ordPart] at h1
                    | inl l₁ => cases l₁ with
                      | mark _ _ _ | bot | unused => simp [ordPart] at h1
                      | ord fa ua va =>
                        cases c' with
                        | none => simp [ordPart] at h'
                        | some x' => cases x' with
                          | inr l' => cases l' <;> simp [ordPart] at h'
                          | inl l' => cases l' with
                            | mark _ _ _ | bot | unused => simp [ordPart] at h'
                            | ord fb ub vb =>
                              simp [ordPart] at h1 h'; rcases h1 with ⟨rfl, rfl, rfl⟩
                              rcases h' with ⟨rfl, rfl, rfl⟩; rfl
                simp [huv]
              · simp [hf]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hoK : o_run * K0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • o_run := by
        rw [show o_run * K0 = envRegOp s (ordPairOp false 1 * regKraus des none) from
          (envRegOp_mul s _ _).symm, ordPairOp_mul_regKraus_none, envRegOp_smul]
      let J_op := Ji ℛ_run des P.pattern a s r .ref
      have hcomm' : Commute o_run J_op := hcomm_oJ
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hK0_H,
        Matrix.mulVec_mulVec _ K0, Matrix.mulVec_mulVec _ (K0 * J_op),
        Matrix.mulVec_mulVec _ (K0 * J_op * o_run)]
      have hmat : K0 * J_op * o_run * K0 = (K0 * o_run) * J_op * (o_run * K0) := by
        calc K0 * J_op * o_run * K0
            = K0 * (J_op * o_run) * K0 := by simp only [Matrix.mul_assoc]
          _ = K0 * (o_run * J_op) * K0 := by rw [← hcomm'.eq]
          _ = K0 * (o_run * o_run * J_op) * K0 := by rw [ho2]
          _ = K0 * (o_run * (o_run * J_op)) * K0 := by simp only [Matrix.mul_assoc]
          _ = K0 * (o_run * (J_op * o_run)) * K0 := by rw [hcomm'.eq]
          _ = (K0 * o_run) * J_op * (o_run * K0) := by simp only [Matrix.mul_assoc]
      calc star (S_s *ᵥ h₁) ⬝ᵥ ((K0 * J_op * o_run * K0) *ᵥ (S_s *ᵥ (Q *ᵥ h₂)))
          = star (S_s *ᵥ h₁) ⬝ᵥ (((K0 * o_run) * J_op * (o_run * K0)) *ᵥ (S_s *ᵥ (Q *ᵥ h₂))) := by rw [hmat]
        _ = star (S_s *ᵥ h₁) ⬝ᵥ (((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • o_run) *
              J_op * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • o_run)) *ᵥ
              (S_s *ᵥ (Q *ᵥ h₂))) := by rw [hK0o, hoK]
        _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (star (S_s *ᵥ h₁) ⬝ᵥ ((o_run * J_op * o_run) *ᵥ
                (S_s *ᵥ (Q *ᵥ h₂)))) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mulVec,
                dotProduct_smul, smul_eq_mul]
        _ = _ := by
              have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
                rw [← mul_inv]; congr 1
                exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
              rw [hsq]; congr 1
              conv_rhs =>
                rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hoH,
                  Matrix.mulVec_mulVec _ o_run J_op, Matrix.mulVec_mulVec _ (o_run * J_op) o_run]
    rw [hpull]
    have hcoeff : (Complex.I * ((p / (1 - p) : ℝ) : ℂ)) * (2 : ℂ) * (2 : ℂ)⁻¹ =
        Complex.I * ((p / (1 - p) : ℝ) : ℂ) := by ring
    rw [← mul_assoc, hcoeff]
    -- Now expand `⟨o_run S_s h₁, J_s o_run S_s (Q h₂)⟩` on the ordA output sector (path `.one`)
    -- using ordA_out_slot_mulVec_apply, Ji_run_apply_ordA, chiInsOp_mulVec_lvl, gate2_mul_conjTranspose!
    have h1p : (1 - p : ℂ) ≠ 0 := by
      have : (1 - p : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    have hhQ : ∀ ω, ω.2.2 s ≠ none → (Q *ᵥ h₂) ω = 0 := fun ω hω => by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h : ω.2 = ω'.2
      · rw [hh₂ ω' (by rwa [← congrArg Prod.snd h]), mul_zero]
      · simp [h]
    let I := Finset.univ.filter fun ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
      (∃ h_out d_out, ω.1.1 = S.lvl .one h_out d_out) ∧
      (∃ f u v, ω.2.2 s = some (Sum.inl (.ord f u v)))
    have hdom_eq : star (o_run *ᵥ (S_s *ᵥ h₁)) ⬝ᵥ
          (Ji ℛ_run des P.pattern a s r .ref *ᵥ (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h₂)))) =
        ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v : TC.Dat k,
          ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ h_out : Fin 2, ∑ d_out : TC.Dat k,
            star ((S_s *ᵥ h₁) ((S.lvl .one h_out d_out, m), r₁,
              Function.update κ₀ s (some (Sum.inl (.ord f u₁ v))))) *
            ((LC.amp2 k * (Real.sqrt (1 - p) : ℂ)) * (LC.gate2 θ.G h_out)ᴴ d_out v *
              ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                (Q *ᵥ h₂) ((S.lvl .zero (h_out - f) p₂.2, m), p₂.1, κ₀)) := by
      have ho_val : ∀ (g : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) ω,
          (o_run *ᵥ g) ω = if ∃ f u v, ω.2.2 s = some (Sum.inl (.ord f u v)) then g ω else 0 := by
        intro g ω
        rw [Matrix.mulVec, dotProduct]
        by_cases hord : ∃ f u v, ω.2.2 s = some (Sum.inl (.ord f u v))
        · rw [if_pos hord]; rcases hord with ⟨f, u, v, hωs⟩
          rw [Finset.sum_eq_single ω]
          · simp [o_run, envRegOp_apply, ordPairOp_apply, hωs, ordPart]
          · intro q _ hq
            simp only [o_run, envRegOp_apply, ordPairOp_apply, hωs, ordPart]
            split_ifs with h1
            · cases hqs : q.2.2 s with
              | none => simp [ordPart]
              | some c => cases c with
                | inr l => cases l <;> simp [ordPart]
                | inl l => cases l with
                  | mark _ _ _ | bot | unused => simp [ordPart]
                  | ord f' u' v' =>
                    simp only [ordPart, Matrix.one_apply, Prod.mk.injEq]
                    by_cases he : f = f' ∧ u = u' ∧ v = v'
                    · rcases he with ⟨rfl, rfl, rfl⟩
                      exfalso; apply hq
                      refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm (funext fun j => ?_))
                      by_cases hj : j = s
                      · subst hj; rw [hωs, hqs]
                      · have := congrFun h1.2.2 j; simpa [hj] using this.symm
                    · by_cases hff : f = f'
                      · subst hff
                        have huv : ¬ (u = u' ∧ v = v') := fun ⟨hu, hv⟩ => he ⟨rfl, hu, hv⟩
                        simp [huv]
                      · simp [hff]
            · simp
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [if_neg hord]; push Not at hord
          refine Finset.sum_eq_zero fun q _ => ?_
          simp only [o_run, envRegOp_apply, ordPairOp_apply]
          split_ifs
          · cases h : ω.2.2 s with
            | none => simp [ordPart]
            | some c => cases c with
              | inr l =>
                cases l <;> rcases ordPart (q.2.2 s) with _ | ⟨b, f', u', v'⟩ <;> simp [ordPart]
              | inl l => cases l with
                | ord f u v => exact absurd h (hord f u v)
                | _ => simp [ordPart]
          · simp
      have hQ_zero_not_one : ∀ ω, (∀ h_in u, ω.1.1 ≠ S.lvl .zero h_in u) → (Q *ᵥ h₂) ω = 0 := by
        intro ω hω; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
        · simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
            chiInsOp, chiDataOp, TC.Sectors.pathProj, TC.Sectors.Zh, S.coreOp_mul_qubitOp, Matrix.one_mul]
          have h0 : S.coreOp (Matrix.single .zero .zero 1) !![1, 0; 0, -1] 1
              ω.1.1 ω.1.1 = 0 := by
            rcases S.lvl_or_unusedLvl ω.1.1 with ⟨px, hx, dx, hpx⟩ | ⟨jx, hjx⟩
            · rw [hpx, TC.Sectors.coreOp_apply_lvl_lvl]
              have : px ≠ .zero := fun hp => hω hx dx (by rw [hpx, hp])
              simp [Matrix.single_apply, this, Ne.symm this]
            · rw [hjx, TC.Sectors.coreOp_apply_unusedLvl_left]
          rw [h0, zero_mul]
        · intro ω' _ hω'
          simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply, chiInsOp, chiDataOp,
            TC.Sectors.pathProj, TC.Sectors.Zh, S.coreOp_mul_qubitOp, Matrix.one_mul]
          by_cases h2 : ω.2 = ω'.2
          · by_cases hm : ω.1.2 = ω'.1.2
            · rcases S.lvl_or_unusedLvl ω.1.1 with ⟨px, hx, dx, hpx⟩ | ⟨jx, hjx⟩
              · rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨py, hy, dy, hpy⟩ | ⟨jy, hjy⟩
                · rw [hpx, hpy, TC.Sectors.coreOp_apply_lvl_lvl]
                  have : px ≠ .zero := fun hp => hω hx dx (by rw [hpx, hp])
                  simp [Matrix.single_apply, this, Ne.symm this]
                · rw [hjy, TC.Sectors.coreOp_apply_unusedLvl_right]; simp
              · rw [hjx, TC.Sectors.coreOp_apply_unusedLvl_left]; simp
            · simp [hm]
          · simp [h2]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hS_not_one : ∀ ω, (∀ h_out d_out, ω.1.1 ≠ S.lvl .one h_out d_out) →
          (∃ f u v, ω.2.2 s = some (Sum.inl (.ord f u v))) →
          (S_s *ᵥ (Q *ᵥ h₂)) ω = 0 := by
        intro ⟨⟨x, m⟩, r', κ⟩ hx ⟨f, u, v, hκs⟩
        dsimp only at hκs
        rw [LC.slotOp_mulVec_apply]
        simp only [hκs, Option.elim_some, TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus_false_inl,
          VA, LC.boxA2_tau_zero, TC.krausOf_stine, LC.branchA2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun y _ => ?_
        have h1 : LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u x y = 0 := by
          unfold LC.flipWire; simp only [Matrix.sum_apply]
          refine Finset.sum_eq_zero fun h_in _ => ?_
          rcases S.lvl_or_unusedLvl x with ⟨px, hpx, dx, rfl⟩ | ⟨jx, rfl⟩
          · rcases S.lvl_or_unusedLvl y with ⟨py, hpy, dy, rfl⟩ | ⟨jy, rfl⟩
            · rw [TC.Sectors.coreOp_apply_lvl_lvl]
              have : px ≠ .one := fun hp => hx hpx dx (by rw [hp])
              simp [Matrix.single_apply, this, Ne.symm this]
            · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
          · simp [TC.Sectors.coreOp_apply_unusedLvl_left]
        have h2 : LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 u v x y *
            (Q *ᵥ h₂) ((y, m), r', Function.update κ s none) = 0 := by
          unfold LC.flipWire; simp only [Matrix.sum_apply, Finset.sum_mul]
          refine Finset.sum_eq_zero fun h_in _ => ?_
          rcases S.lvl_or_unusedLvl y with ⟨py, hpy, dy, rfl⟩ | ⟨jy, rfl⟩
          · by_cases hp : py = .one
            · subst hp
              rw [hQ_zero_not_one _ fun _ _ h => TC.Path.noConfusion (S.lvl_inj.mp h).1, mul_zero]
            · rcases S.lvl_or_unusedLvl x with ⟨px, hpx, dx, rfl⟩ | ⟨jx, rfl⟩
              · simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hp, Ne.symm hp]
              · simp [TC.Sectors.coreOp_apply_unusedLvl_left]
          · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
        rw [h1, mul_zero, zero_add, mul_assoc, h2, mul_zero]
      have hterm_zero : ∀ ω, ω ∉ I →
          star ((o_run *ᵥ (S_s *ᵥ h₁)) ω) *
            (Ji ℛ_run des P.pattern a s r .ref *ᵥ (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h₂)))) ω = 0 := by
        intro ω hω
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        by_cases hord : ∃ f u v, ω.2.2 s = some (Sum.inl (.ord f u v))
        · have hx : ∀ h_out d_out, ω.1.1 ≠ S.lvl .one h_out d_out := fun h d hEq =>
            hω ⟨⟨h, d, hEq⟩, hord⟩
          rcases hord with ⟨f, u, v, hωs⟩
          have hJ0 : (Ji ℛ_run des P.pattern a s r .ref *ᵥ (o_run *ᵥ (S_s *ᵥ (Q *ᵥ h₂)))) ω = 0 := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun ω' _ => ?_
            rw [LAppMarkWAAux.Ji_run_apply_ordA P des a s r ω ω' f u v hωs]
            by_cases hc : ω.1 = ω'.1 ∧ ∀ j, j ≠ s → ω.2.2 j = ω'.2.2 j
            · rw [if_pos hc]
              cases hω's : ω'.2.2 s with
              | none => simp
              | some c => cases c with
                | inr _ => simp
                | inl l => cases l with
                  | mark _ _ _ | bot | unused => simp
                  | ord f' u' v' =>
                    rw [ho_val, if_pos ⟨f', u', v', hω's⟩,
                      hS_not_one ω' (fun h d hEq => hx h d (by rw [congrArg Prod.fst hc.1, hEq]))
                        ⟨f', u', v', hω's⟩, mul_zero]
            · simp [hc]
          rw [hJ0, mul_zero]
        · rw [ho_val, if_neg hord, star_zero, zero_mul]
      rw [dotProduct]; simp_rw [Pi.star_apply]
      rw [← Finset.sum_subset (Finset.subset_univ I) fun ω _ hω => hterm_zero ω hω]
      let domO := (((((((Finset.univ : Finset P.Mem) ×ˢ blankEnv) ×ˢ
          (Finset.univ : Finset (Fin 2))) ×ˢ (Finset.univ : Finset (TC.Dat k))) ×ˢ
          (Finset.univ : Finset (LC.Ref k))) ×ˢ (Finset.univ : Finset (TC.Dat k))) ×ˢ
          (Finset.univ : Finset (Fin 2))) ×ˢ (Finset.univ : Finset (TC.Dat k))
      symm
      calc _ = ∑ q ∈ domO,
                star ((S_s *ᵥ h₁) ((S.lvl .one q.1.2 q.2, q.1.1.1.1.1.1.1), q.1.1.1.2,
                  Function.update q.1.1.1.1.1.1.2 s (some (Sum.inl (.ord q.1.1.1.1.1.2 q.1.1.2 q.1.1.1.1.2))))) *
                ((LC.amp2 k * (Real.sqrt (1 - p) : ℂ)) * (LC.gate2 θ.G q.1.2)ᴴ q.2 q.1.1.1.1.2 *
                  ∑ p₂ : LC.Ref k × TC.Dat k, J (q.1.1.1.2, q.1.1.2) p₂ *
                    (Q *ᵥ h₂) ((S.lvl .zero (q.1.2 - q.1.1.1.1.1.2) p₂.2, q.1.1.1.1.1.1.1), p₂.1, q.1.1.1.1.1.1.2)) := by
              simp only [domO, Finset.sum_product]
        _ = _ := by
              refine Finset.sum_bij
                (fun q _ => ((S.lvl .one q.1.2 q.2, q.1.1.1.1.1.1.1), q.1.1.1.2,
                  Function.update q.1.1.1.1.1.1.2 s (some (Sum.inl (.ord q.1.1.1.1.1.2 q.1.1.2 q.1.1.1.1.2)))))
                ?_ ?_ ?_ ?_
              · intro _ _; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
                exact ⟨⟨_, _, rfl⟩, ⟨_, _, _, rfl⟩⟩
              · intro q₁ hq₁ q₂ hq₂ he
                have hx := S.lvl_inj.mp (congrArg (fun ω => ω.1.1) he)
                have hm := congrArg (fun ω => ω.1.2) he
                have hr := congrArg (fun ω => ω.2.1) he
                have hss := congrFun (congrArg (fun ω => ω.2.2) he) s
                simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq,
                  LC.Lab2.ord.injEq] at hss
                have hb₁ : q₁.1.1.1.1.1.1.2 s = none := by
                  simp only [domO, Finset.mem_product, blankEnv, Finset.mem_filter,
                    Finset.mem_univ, true_and, and_true] at hq₁; exact hq₁
                have hb₂ : q₂.1.1.1.1.1.1.2 s = none := by
                  simp only [domO, Finset.mem_product, blankEnv, Finset.mem_filter,
                    Finset.mem_univ, true_and, and_true] at hq₂; exact hq₂
                have hκ : q₁.1.1.1.1.1.1.2 = q₂.1.1.1.1.1.1.2 := funext fun j => by
                  by_cases hj : j = s
                  · subst hj; rw [hb₁, hb₂]
                  · simpa [hj] using congrFun (congrArg (fun ω => ω.2.2) he) j
                rcases q₁ with ⟨⟨⟨⟨⟨⟨⟨m₁, κ₁⟩, f₁⟩, v₁⟩, r₁⟩, u₁⟩, ho₁⟩, do₁⟩
                rcases q₂ with ⟨⟨⟨⟨⟨⟨⟨m₂, κ₂⟩, f₂⟩, v₂⟩, r₂⟩, u₂⟩, ho₂⟩, do₂⟩
                dsimp only at hx hm hr hss hκ
                subst hm; subst hr; subst hκ
                rcases hx with ⟨_, rfl, rfl⟩; rcases hss with ⟨rfl, rfl, rfl⟩; rfl
              · intro ω hω
                simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hω
                rcases hω with ⟨⟨h_out, d_out, hωx⟩, ⟨f, u₁, v, hωs⟩⟩
                refine ⟨(((((((ω.1.2, Function.update ω.2.2 s none), f), v), ω.2.1), u₁), h_out), d_out),
                  by simp [domO, blankEnv], ?_⟩
                refine Prod.ext (Prod.ext hωx.symm rfl) (Prod.ext rfl (funext fun j => ?_))
                by_cases hj : j = s
                · subst hj; simp [hωs]
                · simp [hj]
              · intro q hq
                have hκ₀ : q.1.1.1.1.1.1.2 s = none := by
                  simp only [domO, Finset.mem_product, blankEnv, Finset.mem_filter,
                    Finset.mem_univ, true_and, and_true] at hq; exact hq
                rcases q with ⟨⟨⟨⟨⟨⟨⟨m, κ₀⟩, f⟩, v⟩, r₁⟩, u₁⟩, h_out⟩, d_out⟩
                dsimp only
                let ω := ((S.lvl .one h_out d_out, m), r₁, Function.update κ₀ s (some (Sum.inl (.ord f u₁ v))))
                rw [ho_val, if_pos ⟨f, u₁, v, by simp [ω]⟩]
                congr 1
                let emb : LC.Ref k × TC.Dat k → LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) :=
                  fun p₂ => ((S.lvl .one h_out d_out, m), p₂.1, Function.update κ₀ s (some (Sum.inl (.ord f p₂.2 v))))
                rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
                · rw [Finset.sum_image (fun a _ b _ hab => by
                    have hr : a.1 = b.1 := congrArg (fun z => z.2.1) hab
                    have hs' := congrFun (congrArg (fun z => z.2.2) hab) s
                    simp only [emb, Function.update_self, Option.some.injEq, Sum.inl.injEq,
                      LC.Lab2.ord.injEq, true_and, and_true] at hs'
                    exact Prod.ext hr hs')]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p₂ _ => ?_
                  rw [LAppMarkWAAux.Ji_run_apply_ordA P des a s r ω (emb p₂) f u₁ v (by simp [ω])]
                  simp only [ω, emb, if_true, Function.update_self, and_self]
                  rw [if_pos ⟨trivial, fun j hj => by simp [hj]⟩, ho_val, if_pos ⟨f, p₂.2, v, by simp⟩,
                    LAppMarkWAAux.ordA_out_slot_mulVec_apply P S p θ hs hhQ,
                    show Function.update κ₀ s none = κ₀ from funext fun j => by
                      by_cases hj : j = s
                      · subst hj; rw [Function.update_self]; exact hκ₀.symm
                      · simp [hj]]
                  dsimp only [J]; ring
                · intro q' _ hq'
                  rw [LAppMarkWAAux.Ji_run_apply_ordA P des a s r ω q' f u₁ v (by simp [ω])]
                  by_cases h1 : ω.1 = q'.1 ∧ ∀ j, j ≠ s → ω.2.2 j = q'.2.2 j
                  · cases hqs : q'.2.2 s with
                    | none => simp [h1]
                    | some c => cases c with
                      | inr _ => simp [h1]
                      | inl l => cases l with
                        | mark _ _ _ | bot | unused => simp [h1]
                        | ord f₂ u₂ v₂ =>
                          by_cases hfv : f = f₂ ∧ v = v₂
                          · rcases hfv with ⟨rfl, rfl⟩
                            exfalso; apply hq'
                            refine Finset.mem_image.2 ⟨(q'.2.1, u₂), Finset.mem_univ _, ?_⟩
                            refine Prod.ext h1.1 (Prod.ext rfl (funext fun j => ?_))
                            by_cases hj : j = s
                            · subst hj; simp [emb, hqs]
                            · simpa [emb, ω, hj] using h1.2 j hj
                          · simp [h1, hfv]
                  · simp [h1]
    rw [hdom_eq]
    have hcontract_G : ∀ (m : P.Mem) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
        (f : Fin 2) (v : TC.Dat k) (r₁ : LC.Ref k) (u₁ : TC.Dat k), κ₀ s = none →
        ∑ h_out : Fin 2, ∑ d_out : TC.Dat k,
          star ((S_s *ᵥ h₁) ((S.lvl .one h_out d_out, m), r₁,
            Function.update κ₀ s (some (Sum.inl (.ord f u₁ v))))) *
          ((LC.amp2 k * (Real.sqrt (1 - p) : ℂ)) * (LC.gate2 θ.G h_out)ᴴ d_out v *
            ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
              (Q *ᵥ h₂) ((S.lvl .zero (h_out - f) p₂.2, m), p₂.1, κ₀)) =
        (star (LC.amp2 k) * LC.amp2 k) * ((1 - p : ℝ) : ℂ) *
          ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
            (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
              ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) := by
      intro m κ₀ f v r₁ u₁ hκ₀
      have hupd : Function.update κ₀ s none = κ₀ := funext fun j => by
        by_cases hj : j = s
        · subst hj; simp [hκ₀]
        · simp [hj]
      dsimp only [S_s, Q, VA, VB]
      simp_rw [LAppMarkWAAux.ordA_out_slot_mulVec_apply P S p θ hs hh₁, hupd]
      simp_rw [LAppMarkWAux.chiInsOp_mulVec_lvl P S h₂]
      calc _ = ∑ h_out : Fin 2, (star (LC.amp2 k) * LC.amp2 k) *
                (star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
                (∑ d_out : TC.Dat k, star ((LC.gate2 θ.G h_out)ᴴ d_out v) *
                  (LC.gate2 θ.G h_out)ᴴ d_out v) *
                ((LC.flowSign (h_out - f) : ℂ) *
                  (star (h₁ ((S.lvl .zero (h_out - f) u₁, m), r₁, κ₀)) *
                    ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                      h₂ ((S.lvl .zero (h_out - f) p₂.2, m), p₂.1, κ₀))) := by
              refine Finset.sum_congr rfl fun h_out _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d_out _ => ?_
              rw [show ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                    ((LC.flowSign (h_out - f) : ℂ) * h₂ ((S.lvl .zero (h_out - f) p₂.2, m), p₂.1, κ₀)) =
                  (LC.flowSign (h_out - f) : ℂ) * ∑ p₂ : LC.Ref k × TC.Dat k,
                    J (r₁, u₁) p₂ * h₂ ((S.lvl .zero (h_out - f) p₂.2, m), p₂.1, κ₀) by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
              simp only [star_mul']; ring
        _ = (star (LC.amp2 k) * LC.amp2 k) * ((1 - p : ℝ) : ℂ) *
              ∑ h_out : Fin 2, (LC.flowSign (h_out - f) : ℂ) *
                (star (h₁ ((S.lvl .zero (h_out - f) u₁, m), r₁, κ₀)) *
                  ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                    h₂ ((S.lvl .zero (h_out - f) p₂.2, m), p₂.1, κ₀)) := by
              rw [LAppMarkWAux.star_ofReal_sqrt_mul_self (by linarith), Finset.mul_sum]
              refine Finset.sum_congr rfl fun h_out _ => ?_
              have hG : ∑ d_out : TC.Dat k,
                  star ((LC.gate2 θ.G h_out)ᴴ d_out v) * (LC.gate2 θ.G h_out)ᴴ d_out v = 1 := by
                have := congrFun (congrFun (LC.gate2_mul_conjTranspose θ.G h_out) v) v
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using this
              rw [hG, mul_one, mul_assoc]
        _ = _ := by
              congr 1
              exact Equiv.sum_comp (Equiv.subRight f) fun h_in =>
                (LC.flowSign h_in : ℂ) * (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                  ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                    h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀))
    calc Complex.I * ((p / (1 - p) : ℝ) : ℂ) *
            ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v : TC.Dat k,
              ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, _
        = Complex.I * ((p / (1 - p) : ℝ) : ℂ) *
            ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v : TC.Dat k,
              ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k,
                (star (LC.amp2 k) * LC.amp2 k) * ((1 - p : ℝ) : ℂ) *
                  ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
                    (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                      ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                        h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) := by
            refine congrArg (Complex.I * ((p / (1 - p) : ℝ) : ℂ) * ·)
              (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ hκ₀ =>
                Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun v _ =>
                  Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun u₁ _ =>
                    hcontract_G m κ₀ f v r₁ u₁ (Finset.mem_filter.mp hκ₀).2)
      _ = target := by
            have hcancel : (2 : ℂ) * (2 : ℂ) ^ k * (star (LC.amp2 k) * LC.amp2 k) = 1 := by
              rw [LAppMarkWAux.star_amp2_mul_amp2]
              exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num)))
            have hpr : ((p / (1 - p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) = (p : ℂ) := by
              push_cast; field_simp [h1p]
            dsimp only [target]
            rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun κ₀ _ => ?_
            calc Complex.I * ((p / (1 - p) : ℝ) : ℂ) *
                    ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, _
                = Complex.I * (((p / (1 - p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ)) *
                    ((2 : ℂ) * (2 : ℂ) ^ k * (star (LC.amp2 k) * LC.amp2 k)) *
                    ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ h_in : Fin 2, (LC.flowSign h_in : ℂ) *
                      (star (h₁ ((S.lvl .zero h_in u₁, m), r₁, κ₀)) *
                        ∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ *
                          h₂ ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)) := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, TC.card_dat,
                      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
                    ring
              _ = _ := by
                    rw [hpr, hcancel, mul_one]
                    congr 1
                    calc ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ h_in : Fin 2, _
                        = ∑ r₁ : LC.Ref k, ∑ h_in : Fin 2, ∑ u₁ : TC.Dat k, _ :=
                            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = ∑ h_in : Fin 2, ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, _ := Finset.sum_comm
                      _ = _ := by
                            refine Finset.sum_congr rfl fun h_in _ => ?_
                            rw [Fintype.sum_prod_type (f := fun p₁ : LC.Ref k × TC.Dat k => _), Finset.mul_sum]
                            refine Finset.sum_congr rfl fun r₁ _ => ?_
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun u₁ _ => ?_
                            simp_rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun p₂ _ => by ring
  rw [hLHS, hRHS]

set_option maxHeartbeats 1600000 in
/-- **Regime `i = s`, centered difference**:
`‖DW_eq(θ) - markDW_chiSub(θ)‖² ≤ (67000 / cs.lam) * p * b`. -/
theorem markDW_eq_sub_sq_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) :
    ∑ ω, ‖(markDW_eq P S des HP.a HP.p θ - markDW_chiSub P S des HP.a HP.p θ) ω‖ ^ 2 ≤
      (67000 / cs.lam) * (HP.p * HP.b) := by
  let VA := LC.boxA2 S HP.p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hp : HP.p ∈ Set.Icc (0 : ℝ) 1 := LC.highP_mem_Icc HP
  have hp1 : HP.p < 1 := lt_of_le_of_lt HP.p_le_half (by norm_num)
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := LC.basisInput_norm S false
  let ℛ_ref := markW_refEnvRegs P.L k
  let ℛ_run := LAppMarkWAAux.runRegs (k := k) P
  let ℛ_out := LC.outRegs P S
  let T_A : Finset (Fin P.L) := Finset.univ.filter fun s : Fin P.L => P.pattern s = false
  let cRat : ℂ := Complex.I * ((HP.p / (1 - HP.p) : ℝ) : ℂ)
  let o_reg : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) := ordPairOp false 1
  let Q := chiInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
  let A_s (s : Fin P.L) (r : SampleSeq P.L des) :
      LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    ∑ L : LC.PIdx k, LC.lift P (markBW_r P des HP.a L s r) *ᵥ
      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
        LC.runWith P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s)) ψ)
  let B_s (s : Fin P.L) (r : SampleSeq P.L des) :
      LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    cRat • ((2 : ℂ) • (Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
      (ordSideOp P (LC.Ref k) k s *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r)))
  have hlift_sum_r : ∀ (u : Finset (SampleSeq P.L des))
      (X : SampleSeq P.L des → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ r ∈ u, X r) = ∑ r ∈ u, LC.lift P (X r) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert r u hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, LC.lift_add, ih]
  have hkill_r : ∀ (s : Fin P.L) (L : LC.PIdx k) (r : SampleSeq P.L des),
      r s ≠ none →
      (devOutRefEnv P.L des r)ᴴ * markBW_r P des HP.a L s r * devOutRefEnv P.L des r = 0 := by
    intro s L r hr
    have hz : markBW_r P des HP.a L s r * devOutRefEnv P.L des r = 0 := by
      cases hsr : r s with
      | none => exact absurd hsr hr
      | some pq =>
        ext ⟨r₁, κ₁⟩ ⟨r₂, κ₂⟩
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun ⟨r', κ'⟩ _ => ?_
        by_cases hm : ∃ f u v, κ' s = some (Sum.inl (.mark f u v))
        · rcases hm with ⟨f, u, v, hκ'⟩
          have h0 : devOutRefEnv P.L des r (r', κ') (r₂, κ₂) = 0 := by
            simp only [devOutRefEnv, LAppMarkWAAux.envProdRefEnv, Matrix.kroneckerMap_apply,
              Matrix.of_apply]
            refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) ?_)
            simp [hsr, hκ', regKraus, ordPart]
          rw [h0, mul_zero]
        · push Not at hm
          have hbw0 : markBW_r P des HP.a L s r (r₁, κ₁) (r', κ') = 0 := by
            have hsign0 : (markBW_r P des HP.a L s r)ᴴ (r', κ') (r₁, κ₁) = 0 := by
              rw [(markBW_r_isHermitian P des HP.a L s r).eq]
              unfold markBW_r; split_ifs
              · rw [Matrix.smul_apply, smul_eq_mul]
                refine mul_eq_zero_of_right _ ?_
                rw [Matrix.mul_assoc, LC.markSignAt, Matrix.diagonal_mul]
                refine mul_eq_zero_of_left ?_ _
                cases h : κ' s with
                | none => simp [h]
                | some c => cases c with
                  | inr _ => simp [h]
                  | inl l => cases l with
                    | mark f u v => exact absurd h (hm f u v)
                    | ord _ _ _ | bot | unused => simp [h]
              · rfl
            simpa [Matrix.conjTranspose_apply] using congrArg star hsign0
          rw [hbw0, zero_mul]
    rw [Matrix.mul_assoc, hz, Matrix.mul_zero]
  have hdiff_eq : markDW_eq P S des HP.a HP.p θ - markDW_chiSub P S des HP.a HP.p θ =
      ∑ r : SampleSeq P.L des, (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
        ∑ s ∈ T_A.filter (fun s => r s = none), (A_s s r - B_s s r) := by
    have hEq : markDW_eq P S des HP.a HP.p θ =
        ∑ r : SampleSeq P.L des, (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
          ∑ s ∈ T_A.filter (fun s => r s = none), A_s s r := by
      unfold markDW_eq
      have hterm : ∀ s : Fin P.L,
          ∑ L : LC.PIdx k, LC.lift P (markBW P des HP.a L s) *ᵥ
              LC.runWith P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s)) ψ =
          if P.pattern s = false then
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ A_s s r
          else 0 := by
        intro s
        by_cases hsA : P.pattern s = false
        · rw [if_pos hsA]
          calc ∑ L : LC.PIdx k, LC.lift P (markBW P des HP.a L s) *ᵥ _
              = ∑ L : LC.PIdx k, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
                    (LC.lift P (markBW_r P des HP.a L s r) *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ _)) := by
                  refine Finset.sum_congr rfl fun L _ => ?_
                  rw [markBW, if_pos hsA, hlift_sum_r, Matrix.sum_mulVec]
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r : SampleSeq P.L des => r s = none))]
                  · refine Finset.sum_congr rfl fun r _ => ?_
                    rw [LC.lift_mul, LC.lift_mul, ← LC.lift_conjTranspose, lift_devOutRefEnv_eq,
                      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                  · intro r _ hr
                    have hrne : r s ≠ none := fun hn => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
                    rw [hkill_r s L r hrne, LAppMarkWAux.lift_zero, Matrix.zero_mulVec]
            _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => (Matrix.mulVec_sum _ _ _).symm
        · rw [if_neg hsA]
          refine Finset.sum_eq_zero fun L _ => by rw [markBW, if_neg hsA, LAppMarkWAux.lift_zero, Matrix.zero_mulVec]
      have hfilt_swap :
          ∑ s : Fin P.L, (if P.pattern s = false then
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ A_s s r
          else 0) =
          ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ A_s s r := by
        dsimp only [T_A]; rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl fun s _ => hterm s, hfilt_swap]
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ => by by_cases hs : s ∈ T_A <;> by_cases hr : r s = none <;> simp [hs, hr]
    have hChi : markDW_chiSub P S des HP.a HP.p θ =
        ∑ r : SampleSeq P.L des, (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
          ∑ s ∈ T_A.filter (fun s => r s = none), B_s s r := by
      unfold markDW_chiSub
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show cRat • ((devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ _) =
          (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ (cRat • _) from
        (Matrix.mulVec_smul _ _ _).symm, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr (by ext s; simp [T_A]) fun s _ => rfl)
    rw [hEq, hChi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [← Matrix.mulVec_sub, ← Finset.sum_sub_distrib]
  have hJ_supp : ∀ (s : Fin P.L) (r₀ : SampleSeq P.L des),
      LC.SuppLT ((s : ℕ) + 1) (Ji ℛ_ref des P.pattern HP.a s r₀ .ref) := by
    intro s r₀
    rw [Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r₀ (by simp)]
    refine (LC.SuppLT.sum _ fun H _ => ?_).smul _
    refine LC.SuppLT.mul ?_ ?_
    · intro r₁ r₂ κ₁ κ₂
      simp only [ℛ_ref, markW_refEnvRegs, TC.Regs.refEnv_op1_ref, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases h : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
      · rw [if_pos h]
        have heq : κ₁ = κ₂ ↔ LC.cutEnv ((s : ℕ) + 1) κ₁ = LC.cutEnv ((s : ℕ) + 1) κ₂ := by
          constructor
          · rintro rfl; rfl
          · intro hc; funext j; by_cases hj : (j : ℕ) < (s : ℕ) + 1
            · simpa [LC.cutEnv_apply, hj] using congrFun hc j
            · exact h j (not_lt.mp hj)
        simp only [heq]
      · rw [if_neg h, if_neg]
        · simp
        · intro hk; exact h fun j _ => congrFun hk j
    · intro r₁ r₂ κ₁ κ₂
      simp only [ℛ_ref, markW_refEnvRegs, TC.Regs.refEnv_op1_slotIn,
        Matrix.kroneckerMap_apply, Matrix.one_apply, LAppMarkWAAux.slotInLens_op_apply]
      have hself₁ : LC.cutEnv ((s : ℕ) + 1) κ₁ s = κ₁ s := by simp [LC.cutEnv_apply]
      have hself₂ : LC.cutEnv ((s : ℕ) + 1) κ₂ s = κ₂ s := by simp [LC.cutEnv_apply]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [if_true, one_mul]
        by_cases hge : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → κ₁ j = κ₂ j
        · rw [if_pos hge]
          have hupd : (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) ↔
              (∀ j : Fin P.L, j ≠ s →
                LC.cutEnv ((s : ℕ) + 1) κ₁ j = LC.cutEnv ((s : ℕ) + 1) κ₂ j) := by
            constructor
            · intro h j hj; simp only [LC.cutEnv_apply]; split_ifs
              · exact h j hj
              · rfl
            · intro h j hj; by_cases hlt : (j : ℕ) < (s : ℕ) + 1
              · simpa [LC.cutEnv_apply, hlt] using h j hj
              · exact hge j (not_lt.mp hlt)
          rw [if_congr hupd rfl rfl, hself₁, hself₂]
        · rw [if_neg hge]
          have hne : ¬ (∀ j : Fin P.L, j ≠ s → κ₁ j = κ₂ j) := fun hall =>
            hge fun j hj => hall j fun he => by subst he; omega
          rw [if_neg hne]
      · simp [hr]
  have hlift_sum_p : ∀ (u : Finset (LC.PIdx k))
      (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ H ∈ u, X H) = ∑ H ∈ u, LC.lift P (X H) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LC.lift_add, ih]
  have hliftRun_sum_p : ∀ (u : Finset (LC.PIdx k))
      (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.liftRun P (∑ H ∈ u, X H) = ∑ H ∈ u, LC.liftRun P (X H) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.liftRun]
    | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LC.liftRun_add, ih]
  have hJ_lift_out : ∀ (s : Fin P.L) (r : SampleSeq P.L des),
      LC.lift P (Ji ℛ_ref des P.pattern HP.a s r .ref) = Ji ℛ_out des P.pattern HP.a s r .ref := by
    intro s r
    rw [Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r (by simp),
      Ji_eq_pauli_sum ℛ_out des P.pattern HP.a s r (by simp), LC.lift_smul, hlift_sum_p]
    congr 1; refine Finset.sum_congr rfl fun H _ => ?_
    rw [LC.lift_mul]; congr 1
    · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .ref) (by simp) _).symm
    · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .slotIn s) (by simp) _).symm
  have hJ_lift_run : ∀ (s : Fin P.L) (r : SampleSeq P.L des),
      LC.liftRun P (Ji ℛ_ref des P.pattern HP.a s r .ref) = Ji ℛ_run des P.pattern HP.a s r .ref := by
    intro s r
    rw [Ji_eq_pauli_sum ℛ_ref des P.pattern HP.a s r (by simp),
      Ji_eq_pauli_sum ℛ_run des P.pattern HP.a s r (by simp), LC.liftRun_smul, hliftRun_sum_p]
    congr 1; refine Finset.sum_congr rfl fun H _ => ?_
    rw [LC.liftRun_mul]; congr 1
    · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .ref) (by simp) _).symm
    · exact (TC.Regs.cfg_op1_of_ne_out _ _ _ _ (a := .slotIn s) (by simp) _).symm
  have hB_lift : ∀ s ∈ T_A, ∀ r : SampleSeq P.L des,
      B_s s r = cRat • ((2 : ℂ) •
        (LC.lift P (Ji ℛ_ref des P.pattern HP.a s r .ref *
          LAppMarkWAAux.envProdRefEnv fun j => if j = s then o_reg else 1) *ᵥ
          (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
            LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s (chiInsOp P S)) ψ))) := by
    intro s hs r
    have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
    have hno_inr : ∀ ω l, ω.2.2 s = some (Sum.inr l) → chiSample P (LC.Ref k) S des VA VB ψ s r ω = 0 := by
      intro ω l hω
      rw [chiSample, show LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s (chiInsOp P S)) ψ =
          LC.runWith P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) VA VB s * Q)) ψ by
        rw [LC.runWith]; congr 1; funext j
        by_cases hj : j = s <;> simp [preInsSlotOps, LC.insOps, LC.insAt, Q, hj]]
      refine LAppMarkWAux.runWith_no_inr_of_pattern_false P des VA VB
        (LC.insAt P s (LC.slotOp P (LC.Ref k) VA VB s * Q)) ?_ ψ hsA r ω l hω
      intro j E hE s' hs' v ω' l' hω' hv
      dsimp only [LC.insAt] at hE
      split_ifs at hE with hj
      · subst hj; injection hE with hEq; subst hEq
        rw [← Matrix.mulVec_mulVec]
        rcases ω' with ⟨⟨x, m⟩, r', κ⟩
        rw [LC.slotOp_mulVec_apply]
        by_cases hss' : j = s'
        · subst hss'; dsimp only at hω' ⊢; rw [hω']; simp [TC.Protocol.slotKraus, hs', TC.Protocol.boxKraus]
        · cases κ j with
          | none => simp [Option.elim_none]
          | some c =>
            simp only [Option.elim_some]
            refine Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun q' _ => ?_
            simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply]
            split_ifs with h2
            · rw [hv q' l' (by
                rw [← congrFun (congrArg Prod.snd h2) s']
                change Function.update κ j none s' = some (Sum.inr l')
                rw [Function.update_of_ne (Ne.symm hss')]; exact hω'), mul_zero]
            · simp
    dsimp only [B_s]
    rw [LC.lift_mul, hJ_lift_out, ← Matrix.mulVec_mulVec,
      show ordSideOp P (LC.Ref k) k s *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r =
          envRegOp s o_reg *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r from
        LAppMarkWAux.ordSideOp_mulVec_eq_ordPairOp_of_no_inr P s hsA _ hno_inr,
      ← LAppMarkWAAux.lift_envProdRefEnv_single P s o_reg]
    rfl
  have hQ_comm_liftRun : ∀ (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (LC.liftRun P X) Q := fun X => by
    show _ * _ = _ * _
    ext ⟨⟨x₁, m₁⟩, q₁⟩ ⟨⟨x₂, m₂⟩, q₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single ((x₁, m₁), q₂), Finset.sum_eq_single ((x₂, m₂), q₁)]
    · simp [Q, Matrix.kroneckerMap_apply, Matrix.one_apply, LC.liftRun_apply, mul_comm]
    · intro ⟨⟨x', m'⟩, q'⟩ _ hne
      simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply, LC.liftRun_apply]
      by_cases h2 : (x', m') = (x₂, m₂)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        by_cases h1 : q₁ = q'
        · subst h1; exact (hne rfl).elim
        · simp [h1]
      · simp [h2]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro ⟨⟨x', m'⟩, q'⟩ _ hne
      simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply, LC.liftRun_apply]
      by_cases h1 : (x₁, m₁) = (x', m')
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        by_cases h2 : q' = q₂
        · subst h2; exact (hne rfl).elim
        · simp [h2]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcross_eq : ∀ s₁ ∈ T_A, ∀ s₂ ∈ T_A, (s₁ : ℕ) < (s₂ : ℕ) →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
        star (A_s s₁ r - B_s s₁ r) ⬝ᵥ (A_s s₂ r - B_s s₂ r) = 0 := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hs₂A : P.pattern s₂ = false := (Finset.mem_filter.mp hs₂).2
    let pref (r : SampleSeq P.L des) : SampleSeq P.L des :=
      fun j => if (j : ℕ) < (s₂ : ℕ) + 1 then r j else none
    have hfib_part : ∀ (G : SampleSeq P.L des → ℂ),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none), G r =
        ∑ r₀ ∈ (prefixSeqs P.L des ((s₂ : ℕ) + 1)).filter (fun r₀ => r₀ s₁ = none ∧ r₀ s₂ = none),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j), G r := fun G => by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hr₁, hr₂⟩
          exact ⟨pref r, ⟨fun j hj => if_neg (not_lt.mpr hj),
            by simp [pref, show (s₁ : ℕ) < (s₂ : ℕ) + 1 by omega, hr₁],
            by simp [pref, Nat.lt_succ_self, hr₂]⟩,
            fun j hj => (if_pos hj).symm⟩
        · rintro ⟨r₀, ⟨_, hr₀₁, hr₀₂⟩, hr⟩
          exact ⟨by rw [hr s₁ (by omega), hr₀₁], by rw [hr s₂ (Nat.lt_succ_self _), hr₀₂]⟩
      · intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro r h₁ h₂; apply hne
        have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
        have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2
        have h₁' := (Finset.mem_filter.mp h₁).2
        have h₂' := (Finset.mem_filter.mp h₂).2
        funext j; by_cases hj : (j : ℕ) < (s₂ : ℕ) + 1
        · exact (h₁' j hj).symm.trans (h₂' j hj)
        · exact (hp₁ j (not_lt.mp hj)).trans (hp₂ j (not_lt.mp hj)).symm
    rw [hfib_part]
    refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
    have hr₀₂ : r₀ s₂ = none := (Finset.mem_filter.mp hr₀).2.2
    let F := Finset.univ.filter fun r : SampleSeq P.L des =>
      ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j
    let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s₂ (regKraus des none)
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s₂ o_reg
    let S₂ := LC.slotOp P (LC.Ref k) VA VB s₂
    let o_ref₁ := LAppMarkWAAux.envProdRefEnv fun j : Fin P.L => if j = s₁ then o_reg else 1
    let o_ref₂ := LAppMarkWAAux.envProdRefEnv fun j : Fin P.L => if j = s₂ then o_reg else 1
    let Y₁B := Ji ℛ_ref des P.pattern HP.a s₁ r₀ .ref * o_ref₁
    let Y₂B := Ji ℛ_ref des P.pattern HP.a s₂ r₀ .ref * o_ref₂
    have ho1_s : LC.SuppLT (s₂ : ℕ) o_ref₁ :=
      LAppMarkWAAux.suppLT_envProdRefEnv_lt (s₂ : ℕ) _ fun j hj => if_neg (fun he => by subst he; omega)
    have ho2_s : LC.SuppLT ((s₂ : ℕ) + 1) o_ref₂ :=
      LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s₂ : ℕ) + 1) _ fun j hj => if_neg (fun he => by subst he; omega)
    have hY₁B_s : LC.SuppLT (s₂ : ℕ) Y₁B :=
      ((hJ_supp s₁ r₀).mono (by omega)).mul ho1_s
    have hY₂B_s : LC.SuppLT ((s₂ : ℕ) + 1) Y₂B := (hJ_supp s₂ r₀).mul ho2_s
    have hK0_H : K0ᴴ = K0 := by
      rw [show K0ᴴ = envRegOp s₂ (regKraus des none)ᴴ from envRegOp_conjTranspose _ _]
      congr 1; ext c₁ c₂; simp only [Matrix.conjTranspose_apply, regKraus, Matrix.diagonal_apply]
      by_cases h : c₁ = c₂
      · subst h; cases ordPart c₁ <;> simp
      · simp [h, Ne.symm h]
    have hK0_eq_pref : devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀ =
        LAppMarkWAAux.envProdRefEnv (fun j => if j = s₂ then regKraus des none else 1) *
          devPrefixRefEnv P.L des (s₂ : ℕ) r₀ := by
      change LAppMarkWAAux.envProdRefEnv _ = LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _
      rw [LAppMarkWAAux.envProdRefEnv_mul]; congr 1; funext j
      by_cases h1 : j = s₂
      · subst h1; simp [hr₀₂, Nat.lt_succ_self, Nat.lt_irrefl]
      · by_cases h2 : (j : ℕ) < (s₂ : ℕ)
        · simp [h1, h2, Nat.lt_succ_of_lt h2]
        · simp [h1, h2, show ¬ (j : ℕ) < (s₂ : ℕ) + 1 by omega]
    have hpref2 : LC.SuppLT ((s₂ : ℕ) + 1) (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) :=
      LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s₂ : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)
    have hpref2' : LC.SuppLT (s₂ : ℕ) (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) :=
      LAppMarkWAAux.suppLT_envProdRefEnv_lt (s₂ : ℕ) _ fun j hj => if_neg (not_lt.mpr hj)
    have hrf_split : ∀ x,
        LC.propagate P VA VB ((s₁ : ℕ) + 1) x =
          LC.propagate P VA VB ((s₂ : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
              (S₂ *ᵥ LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) x s₂)) := by
      intro x
      have heq : ∀ t : ℕ, (s₂ : ℕ) + 1 ≤ t →
          LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) x t =
            LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₂ : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
                (S₂ *ᵥ LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) x s₂)) t := by
        intro t ht; induction t, ht using Nat.le_induction with
        | base => rw [LC.runFrom_succ P _ _ (by omega) s₂.isLt, LC.runFrom_of_le P _ _ le_rfl]
        | succ t ht ih =>
          by_cases hLt : t < P.L
          · rw [LC.runFrom_succ P _ _ (by omega) hLt, LC.runFrom_succ P _ _ ht hLt, ih]
          · rw [LC.runFrom_succ_of_le P _ _ (not_lt.mp hLt),
              LC.runFrom_succ_of_le P _ _ (not_lt.mp hLt), ih]
      simp only [LC.propagate, heq P.L s₂.isLt]
    have hK0_supp : LC.SuppLT ((s₂ : ℕ) + 1)
        (LAppMarkWAAux.envProdRefEnv fun j => if j = s₂ then regKraus des none else 1) :=
      LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s₂ : ℕ) + 1) _ fun j hj =>
        if_neg (fun he => by subst he; omega)
    let h_pre₂ := LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ LC.history P VA VB ψ s₂
    have hbl_h₂ : ∀ ω, ω.2.2 s₂ ≠ none → h_pre₂ ω = 0 := fun ω hω => by
      have hb := congrFun ((LC.history_blankFrom P VA VB ψ s₂).liftRun_mulVec hpref2' s₂ le_rfl) ω
      rw [LC.blankProj_mulVec_apply, if_neg hω] at hb
      exact hb.symm
    have hbl_rf : ∀ (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
        LC.BlankFrom P ((s₁ : ℕ) + 1) w₀ →
        LC.BlankFrom P (s₂ : ℕ) (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) w₀ s₂) := by
      intro w₀ hw₀
      have hrf : ∀ t : ℕ, (s₁ : ℕ) + 1 ≤ t →
          LC.BlankFrom P t (LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) w₀ t) := by
        intro t ht; induction t, ht using Nat.le_induction with
        | base => rw [LC.runFrom_of_le P _ _ le_rfl]; exact hw₀
        | succ t ht ih =>
          by_cases hLt : t < P.L
          · rw [LC.runFrom_succ P _ _ ht hLt]
            exact (LC.keepsBlank_slotOp P VA VB ⟨t, hLt⟩ _ ih).midOp_mulVec ⟨t, hLt⟩
          · rw [LC.runFrom_succ_of_le P _ _ (not_lt.mp hLt)]; exact ih.mono (Nat.le_succ _)
      exact hrf s₂ (by omega)
    have hbl_Q : LC.BlankFrom P (s₁ : ℕ) (Q *ᵥ LC.history P VA VB ψ s₁) := fun j hj => by
      ext ω
      rw [LC.blankProj_mulVec_apply]
      split_ifs with hω
      · rfl
      · symm; rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun ω' _ => ?_
        simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply]
        split_ifs with h2
        · have hb := congrFun (LC.history_blankFrom P VA VB ψ s₁ j hj) ω'
          rw [LC.blankProj_mulVec_apply, if_neg (by rwa [← congrArg Prod.snd h2])] at hb
          rw [← hb, mul_zero]
        · simp
    have hpull_left : ∀ (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
        (hX : LC.SuppLT (s₂ : ℕ) X) (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
        LC.lift P X *ᵥ (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
            LC.propagate P VA VB ((s₁ : ℕ) + 1) w₀) =
          LC.propagate P VA VB ((s₂ : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
              (K0 *ᵥ (S₂ *ᵥ (LC.liftRun P X *ᵥ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ
                LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) w₀ s₂))))) := by
      intro X hX w₀
      have hcomm_KX : Commute K0 (LC.liftRun P X) := by
        rw [show K0 = LC.liftRun P (LAppMarkWAAux.envProdRefEnv
            (fun j => if j = s₂ then regKraus des none else 1)) from
          LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none)]
        change _ * _ = _ * _; rw [← LC.liftRun_mul, ← LC.liftRun_mul]
        exact congrArg (LC.liftRun P)
          (LAppMarkWAAux.commute_envProdRefEnv_ge_of_suppLT hX _ fun j hj =>
            if_neg (fun he => by subst he; omega)).eq
      rw [hrf_split, LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref2,
        LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB (hX.mono (by omega)),
        Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀)),
        ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec _ (LC.liftRun P X),
        ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec]
      congr 1; congr 1
      rw [hK0_eq_pref, LC.liftRun_mul,
        ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none),
        ← Matrix.mulVec_mulVec _ (envRegOp s₂ (regKraus des none)),
        Matrix.mulVec_mulVec _ (LC.liftRun P X) (envRegOp s₂ (regKraus des none)),
        show envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s₂ (regKraus des none) = K0 from rfl,
        hcomm_KX.symm.eq, ← Matrix.mulVec_mulVec _ K0,
        Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)),
        LC.liftRun_mul_slotOp P VA VB hpref2' le_rfl, ← Matrix.mulVec_mulVec _ S₂,
        Matrix.mulVec_mulVec _ (LC.liftRun P X),
        LC.liftRun_mul_slotOp P VA VB hX le_rfl, ← Matrix.mulVec_mulVec _ S₂]
    have hrun_ins : ∀ (s : Fin P.L) (E : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
        LC.runWith P VA VB (LC.insAt P s E) ψ =
          LC.propagate P VA VB ((s : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ (E *ᵥ LC.history P VA VB ψ s)) := by
      intro s E
      rw [LC.runWith_eq_propagate P VA VB (τ := (s : ℕ) + 1) (fun j hj => by
          simp [LC.insAt, show j ≠ s from fun he => by subst he; omega]),
        LC.runHist_succ P VA VB _ ψ s.isLt, LAppMarkWAux.insOps_insAt_self,
        show LC.runHist P VA VB (LC.insAt P s E) ψ s = LC.history P VA VB ψ s by
          rw [← LC.runHist_none P VA VB ψ]
          exact LC.runHist_congr P VA VB ψ fun j hj => by
            simp [LC.insAt, show j ≠ s from fun he => by subst he; exact Nat.lt_irrefl _ hj]]
    have hpre_eq : ∀ (s : Fin P.L),
        LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s (chiInsOp P S)) ψ =
          LC.propagate P VA VB ((s : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ (Q *ᵥ LC.history P VA VB ψ s))) := by
      intro s
      have heq_f : LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s (chiInsOp P S)) ψ =
          LC.runWith P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) VA VB s * Q)) ψ := by
        rw [LC.runWith]; congr 1; funext j
        by_cases hj : j = s <;> simp [preInsSlotOps, LC.insOps, LC.insAt, Q, hj]
      rw [heq_f, hrun_ins, ← Matrix.mulVec_mulVec]
    have hfiber_pair :
        ∀ (X₁ : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) (hX₁ : LC.SuppLT (s₂ : ℕ) X₁)
          (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
          (hbl_w : LC.BlankFrom P (s₂ : ℕ)
            (LC.liftRun P X₁ *ᵥ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ
              LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) w₀ s₂))),
        (∑ L₂ : LC.PIdx k,
            star (LC.lift P X₁ *ᵥ (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
              LC.propagate P VA VB ((s₁ : ℕ) + 1) w₀)) ⬝ᵥ
            (LC.lift P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
              (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
                LC.runWith P VA VB (LC.insAt P s₂ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₂ θ) 0 s₂)) ψ))) -
          cRat * (2 : ℂ) *
            (star (LC.lift P X₁ *ᵥ (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
              LC.propagate P VA VB ((s₁ : ℕ) + 1) w₀)) ⬝ᵥ
            (LC.lift P Y₂B *ᵥ (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
              LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₂ (chiInsOp P S)) ψ))) = 0 := by
      intro X₁ hX₁ w₀ hbl_w
      let g₁ := LC.liftRun P X₁ *ᵥ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀) *ᵥ
        LC.runFrom P (LC.slotOp P (LC.Ref k) VA VB) ((s₁ : ℕ) + 1) w₀ s₂)
      have hbl_lhs : LC.BlankFrom P ((s₂ : ℕ) + 1)
          (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ (K0 *ᵥ (S₂ *ᵥ g₁))) := by
        refine LC.BlankFrom.midOp_mulVec ?_ s₂
        rw [show K0 = LC.liftRun P (LAppMarkWAAux.envProdRefEnv
            (fun j => if j = s₂ then regKraus des none else 1)) from
          LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none)]
        exact (LC.keepsBlank_slotOp P VA VB s₂ _ hbl_w).liftRun_mulVec hK0_supp
      have hA_term : ∀ L₂ : LC.PIdx k,
          LC.lift P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
            (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
              LC.runWith P VA VB (LC.insAt P s₂ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₂ θ) 0 s₂)) ψ) =
          LC.propagate P VA VB ((s₂ : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
              (LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
                (K0 *ᵥ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₂ θ) 0 s₂ *ᵥ h_pre₂)))) := fun L₂ => by
        rw [hrun_ins, LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref2,
          LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB (suppLE_markBW_r P des HP.a L₂ s₂ r₀),
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀)),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L₂ s₂ r₀)),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec]
        refine congrArg (LC.propagate P VA VB ((s₂ : ℕ) + 1) ·)
          (congrArg (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ ·) ?_)
        rw [hK0_eq_pref, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
          ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none),
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)),
          LC.liftRun_mul_slotOp P (markDVA_w S HP.p L₂ θ) 0 hpref2' le_rfl,
          ← Matrix.mulVec_mulVec]
      have hB_term :
          LC.lift P Y₂B *ᵥ (LC.lift P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀) *ᵥ
            LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₂ (chiInsOp P S)) ψ) =
          LC.propagate P VA VB ((s₂ : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
              (Ji ℛ_run des P.pattern HP.a s₂ r₀ .ref *ᵥ
                (o_run *ᵥ (K0 *ᵥ (S₂ *ᵥ (Q *ᵥ h_pre₂)))))) := by
        rw [hpre_eq, LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref2,
          LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hY₂B_s,
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s₂ : ℕ) + 1) r₀)),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ (LC.liftRun P Y₂B),
          ← LC.midOp_mul_liftRun P s₂, ← Matrix.mulVec_mulVec]
        refine congrArg (LC.propagate P VA VB ((s₂ : ℕ) + 1) ·)
          (congrArg (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ ·) ?_)
        dsimp only [Y₂B, o_ref₂]
        rw [LC.liftRun_mul, hJ_lift_run,
          ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ o_reg,
          ← Matrix.mulVec_mulVec _ (Ji ℛ_run des P.pattern HP.a s₂ r₀ .ref),
          hK0_eq_pref, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
          ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s₂ (regKraus des none),
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)),
          LC.liftRun_mul_slotOp P VA VB hpref2' le_rfl,
          ← Matrix.mulVec_mulVec _ (LC.slotOp P (LC.Ref k) VA VB s₂)
            (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)),
          Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)) Q,
          (hQ_comm_liftRun (devPrefixRefEnv P.L des (s₂ : ℕ) r₀)).eq,
          ← Matrix.mulVec_mulVec]
      have hinner_eq : ∀ v,
          star (LC.propagate P VA VB ((s₂ : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ (K0 *ᵥ (S₂ *ᵥ g₁)))) ⬝ᵥ
            LC.propagate P VA VB ((s₂ : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ v) =
          star (K0 *ᵥ (S₂ *ᵥ g₁)) ⬝ᵥ v := fun v => by
        rw [LAppMarkWAux.propagate_inner_eq hA hB _ _ hbl_lhs,
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s₂)ᴴ,
          LC.midOp_isometry, Matrix.one_mulVec]
      rw [hpull_left X₁ hX₁ w₀, hB_term, hinner_eq]
      rw [Finset.sum_congr rfl fun L₂ _ => by rw [hA_term L₂, hinner_eq]]
      exact sub_eq_zero.mpr (markDW_same_slot_centered P S des HP.a hp.1 hp1 θ hs₂A r₀
        (fun ω hω => by
          have hb := congrFun (hbl_w s₂ le_rfl) ω
          rw [LC.blankProj_mulVec_apply, if_neg hω] at hb; exact hb.symm) hbl_h₂)
    have hbw1 : ∀ r ∈ F, ∀ L₁ : LC.PIdx k, markBW_r P des HP.a L₁ s₁ r = markBW_r P des HP.a L₁ s₁ r₀ :=
      fun r hr L₁ => markBW_r_dependsBefore P des HP.a L₁ s₁ r r₀ fun j hj =>
        (Finset.mem_filter.mp hr).2 j (by omega)
    have hbw2 : ∀ r ∈ F, ∀ L₂ : LC.PIdx k, markBW_r P des HP.a L₂ s₂ r = markBW_r P des HP.a L₂ s₂ r₀ :=
      fun r hr L₂ => markBW_r_dependsBefore P des HP.a L₂ s₂ r r₀ fun j hj =>
        (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
    have hY1_eq : ∀ r ∈ F, Ji ℛ_ref des P.pattern HP.a s₁ r .ref * o_ref₁ = Y₁B := fun r hr => by
      dsimp only [Y₁B]; congr 1
      exact Ji_dependsBefore ℛ_ref des P.pattern HP.a s₁ .ref r r₀ fun j hj =>
        (Finset.mem_filter.mp hr).2 j (by omega)
    have hY2_eq : ∀ r ∈ F, Ji ℛ_ref des P.pattern HP.a s₂ r .ref * o_ref₂ = Y₂B := fun r hr => by
      dsimp only [Y₂B]; congr 1
      exact Ji_dependsBefore ℛ_ref des P.pattern HP.a s₂ .ref r r₀ fun j hj =>
        (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
    have hsplit_AB : ∀ r ∈ F,
        star (A_s s₁ r - B_s s₁ r) ⬝ᵥ (A_s s₂ r - B_s s₂ r) =
          (∑ L₁ : LC.PIdx k,
            ((∑ L₂ : LC.PIdx k, star (LC.lift P (markBW_r P des HP.a L₁ s₁ r₀) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.runWith P VA VB (LC.insAt P s₁ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 s₁)) ψ)) ⬝ᵥ
              (LC.lift P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.runWith P VA VB (LC.insAt P s₂ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₂ θ) 0 s₂)) ψ))) -
            cRat * (2 : ℂ) * (star (LC.lift P (markBW_r P des HP.a L₁ s₁ r₀) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.runWith P VA VB (LC.insAt P s₁ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 s₁)) ψ)) ⬝ᵥ
              (LC.lift P Y₂B *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₂ (chiInsOp P S)) ψ))))) -
          star cRat * (2 : ℂ) *
            ((∑ L₂ : LC.PIdx k, star (LC.lift P Y₁B *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₁ (chiInsOp P S)) ψ)) ⬝ᵥ
              (LC.lift P (markBW_r P des HP.a L₂ s₂ r₀) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.runWith P VA VB (LC.insAt P s₂ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₂ θ) 0 s₂)) ψ))) -
            cRat * (2 : ℂ) * (star (LC.lift P Y₁B *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                  LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₁ (chiInsOp P S)) ψ)) ⬝ᵥ
              (LC.lift P Y₂B *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₂ (chiInsOp P S)) ψ)))) := by
      intro r hr
      dsimp only [A_s]
      rw [hB_lift s₁ hs₁ r, hB_lift s₂ hs₂ r, hY1_eq r hr, hY2_eq r hr]
      simp_rw [hbw1 r hr, hbw2 r hr]
      simp only [star_sub, sub_dotProduct, dotProduct_sub, star_sum, sum_dotProduct, dotProduct_sum,
        star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_ofNat]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      conv_rhs => arg 1; arg 1; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hsplit_AB, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsub_zero : ∀ {a b : ℂ}, a = 0 → b = 0 → a - star cRat * (2 : ℂ) * b = 0 :=
      fun ha hb => by rw [ha, hb]; ring
    refine hsub_zero ?_ ?_
    · rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun L₁ _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum]
      have hs1' : LC.SuppLT (s₂ : ℕ) (markBW_r P des HP.a L₁ s₁ r₀) :=
        (suppLE_markBW_r P des HP.a L₁ s₁ r₀).mono (by omega)
      have h1 := fun L₂ : LC.PIdx k =>
        LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des r₀ (hs1'.mono (by omega))
          (suppLE_markBW_r P des HP.a L₂ s₂ r₀)
          (LC.runWith P VA VB (LC.insAt P s₁ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 s₁)) ψ)
          (LC.runWith P VA VB (LC.insAt P s₂ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₂ θ) 0 s₂)) ψ)
      have h2 :=
        LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des r₀ (hs1'.mono (by omega)) hY₂B_s
          (LC.runWith P VA VB (LC.insAt P s₁ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 s₁)) ψ)
          (LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₂ (chiInsOp P S)) ψ)
      rw [Finset.sum_congr rfl fun L₂ _ => h1 L₂, h2]
      simpa only [← hrun_ins s₁] using hfiber_pair _ hs1' _
        (((hbl_rf _ ((LC.keepsBlank_slotOp P _ 0 s₁ _ (LC.history_blankFrom P VA VB ψ s₁)).midOp_mulVec s₁)).liftRun_mulVec hpref2').liftRun_mulVec hs1')
    · rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum]
      have h1 := fun L₂ : LC.PIdx k =>
        LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des r₀ (hY₁B_s.mono (by omega))
          (suppLE_markBW_r P des HP.a L₂ s₂ r₀)
          (LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₁ (chiInsOp P S)) ψ)
          (LC.runWith P VA VB (LC.insAt P s₂ (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₂ θ) 0 s₂)) ψ)
      have h2 :=
        LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des r₀ (hY₁B_s.mono (by omega)) hY₂B_s
          (LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₁ (chiInsOp P S)) ψ)
          (LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s₂ (chiInsOp P S)) ψ)
      rw [Finset.sum_congr rfl fun L₂ _ => h1 L₂, h2]
      simpa only [← hpre_eq s₁] using hfiber_pair Y₁B hY₁B_s _
        (((hbl_rf _ ((LC.keepsBlank_slotOp P VA VB s₁ _ hbl_Q).midOp_mulVec s₁)).liftRun_mulVec hpref2').liftRun_mulVec hY₁B_s)
  have hsum_A_le :
      ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖A_s s r ω‖ ^ 2 ≤ (7824 / cs.lam) * (HP.p * HP.b) := by
    have hper_s : ∀ s ∈ T_A,
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            ∑ ω, ‖A_s s r ω‖ ^ 2 ≤
          4 * HP.p * 12 *
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              (star (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ
                  (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r))).re := by
      intro s hs
      have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
      let pref (r : SampleSeq P.L des) : SampleSeq P.L des :=
        fun j => if (j : ℕ) < (s : ℕ) + 1 then r j else none
      have hfib_part : ∀ (G : SampleSeq P.L des → ℝ),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), G r =
          ∑ r₀ ∈ (prefixSeqs P.L des ((s : ℕ) + 1)).filter (fun r₀ => r₀ s = none),
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j), G r := fun G => by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, prefixSeqs, Finset.mem_univ, true_and]
          constructor
          · intro hr; exact ⟨pref r, ⟨fun j hj => if_neg (not_lt.mpr hj), by simp [pref, hr]⟩,
              fun j hj => (if_pos hj).symm⟩
          · rintro ⟨r₀, ⟨_, hr₀⟩, hr⟩; rw [hr s (Nat.lt_succ_self _), hr₀]
        · intro r₁ hr₁ r₂ hr₂ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro r h₁ h₂; apply hne
          have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
          have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).2
          have h₁' := (Finset.mem_filter.mp h₁).2
          have h₂' := (Finset.mem_filter.mp h₂).2
          funext j; by_cases hj : (j : ℕ) < (s : ℕ) + 1
          · exact (h₁' j hj).symm.trans (h₂' j hj)
          · exact (hp₁ j (not_lt.mp hj)).trans (hp₂ j (not_lt.mp hj)).symm
      rw [hfib_part, hfib_part, Finset.mul_sum]
      refine Finset.sum_le_sum fun r₀ hr₀ => ?_
      have hr₀n : r₀ s = none := (Finset.mem_filter.mp hr₀).2
      let F := Finset.univ.filter fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j
      let K0 := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none)
      let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s o_reg
      let o_ref := LAppMarkWAAux.envProdRefEnv fun j : Fin P.L => if j = s then o_reg else 1
      let S_s := LC.slotOp P (LC.Ref k) VA VB s
      let h_pre := LC.liftRun P (devPrefixRefEnv P.L des (s : ℕ) r₀) *ᵥ LC.history P VA VB ψ s
      have hpref_s : LC.SuppLT ((s : ℕ) + 1) (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) :=
        LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (not_lt.mpr hj)
      have hpref_s' : LC.SuppLT (s : ℕ) (devPrefixRefEnv P.L des (s : ℕ) r₀) :=
        LAppMarkWAAux.suppLT_envProdRefEnv_lt (s : ℕ) _ fun j hj => if_neg (not_lt.mpr hj)
      have hK0_eq : devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀ =
          LAppMarkWAAux.envProdRefEnv (fun j => if j = s then regKraus des none else 1) *
            devPrefixRefEnv P.L des (s : ℕ) r₀ := by
        change LAppMarkWAAux.envProdRefEnv _ = LAppMarkWAAux.envProdRefEnv _ * LAppMarkWAAux.envProdRefEnv _
        rw [LAppMarkWAAux.envProdRefEnv_mul]; congr 1; funext j
        by_cases h1 : j = s
        · subst h1; simp [hr₀n, Nat.lt_succ_self, Nat.lt_irrefl]
        · by_cases h2 : (j : ℕ) < (s : ℕ)
          · simp [h1, h2, Nat.lt_succ_of_lt h2]
          · simp [h1, h2, show ¬ (j : ℕ) < (s : ℕ) + 1 by omega]
      have hbl_pre : ∀ ω, ω.2.2 s ≠ none → h_pre ω = 0 := fun ω hω => by
        have hb := congrFun ((LC.history_blankFrom P VA VB ψ s).liftRun_mulVec hpref_s' s le_rfl) ω
        rw [LC.blankProj_mulVec_apply, if_neg hω] at hb
        exact hb.symm
      have hLHS_eq :
          ∑ r ∈ F, ∑ ω, ‖A_s s r ω‖ ^ 2 =
            ∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ h_pre)) ω‖ ^ 2 := by
        have hc : ((∑ r ∈ F, ∑ ω, ‖A_s s r ω‖ ^ 2 : ℝ) : ℂ) =
            ((∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
              (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ h_pre)) ω‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          simp_rw [← LAppMarkWAAux.star_dotProduct_self]
          dsimp only [A_s]; simp_rw [star_sum, sum_dotProduct, dotProduct_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L₂ _ => ?_
          have hbw_eq : ∀ r ∈ F, ∀ L : LC.PIdx k, markBW_r P des HP.a L s r = markBW_r P des HP.a L s r₀ :=
            fun r hr L => markBW_r_dependsBefore P des HP.a L s r r₀ fun j hj =>
              (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
          rw [Finset.sum_congr rfl fun r hr => by rw [hbw_eq r hr L₁, hbw_eq r hr L₂],
            LAppMarkWAux.sum_fiber_tail_inner_devOutRefEnv P des r₀
              (suppLE_markBW_r P des HP.a L₁ s r₀) (suppLE_markBW_r P des HP.a L₂ s r₀)]
          have hprop : ∀ L : LC.PIdx k,
              LC.lift P (markBW_r P des HP.a L s r₀) *ᵥ
                (LC.lift P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ
                  LC.runWith P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s)) ψ) =
              LC.propagate P VA VB ((s : ℕ) + 1)
                (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                  (LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
                    (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ h_pre))) := fun L => by
            have hrun : LC.runWith P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s)) ψ =
                LC.propagate P VA VB ((s : ℕ) + 1)
                  (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                    (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ LC.history P VA VB ψ s)) := by
              rw [LC.runWith_eq_propagate P VA VB (τ := (s : ℕ) + 1) (fun j hj => by
                  simp [LC.insAt, show j ≠ s from fun he => by subst he; omega]),
                LC.runHist_succ P VA VB _ ψ s.isLt, LAppMarkWAux.insOps_insAt_self,
                show LC.runHist P VA VB (LC.insAt P s (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s)) ψ s =
                    LC.history P VA VB ψ s by
                  rw [← LC.runHist_none P VA VB ψ]
                  exact LC.runHist_congr P VA VB ψ fun j hj => by
                    simp [LC.insAt, show j ≠ s from fun he => by subst he; exact Nat.lt_irrefl _ hj]]
            rw [hrun, LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref_s,
              LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB (suppLE_markBW_r P des HP.a L s r₀),
              Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀)),
              ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L s r₀)),
              ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec]
            congr 1; congr 1
            rw [hK0_eq, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
              ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s (regKraus des none),
              Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s : ℕ) r₀)),
              LC.liftRun_mul_slotOp P _ 0 hpref_s' le_rfl, ← Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec _ (LC.liftRun P (markBW_r P des HP.a L s r₀))]
            have hbw_K0 : LC.liftRun P (markBW_r P des HP.a L s r₀) * K0 =
                LC.liftRun P (markBW_r P des HP.a L s r₀) := by
              rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des HP.a L hsA r₀, Matrix.smul_mul]
              congr 1; ext ω₁ ω₂; rw [Matrix.mul_apply, Finset.sum_eq_single ω₂]
              · simp only [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply,
                  LAppMarkWAAux.markOp, Matrix.of_apply]
                by_cases h1 : ω₁.1 = ω₂.1 ∧ ∀ j : Fin P.L, j ≠ s → ω₁.2.2 j = ω₂.2.2 j
                · rw [if_pos h1, if_true]
                  cases ω₁.2.2 s with
                  | none => simp
                  | some c₁ => cases c₁ with
                    | inr _ => simp
                    | inl l₁ => cases l₁ with
                      | mark _ _ _ =>
                        cases ω₂.2.2 s with
                        | none => simp
                        | some c₂ => cases c₂ with
                          | inr _ => simp
                          | inl l₂ => cases l₂ <;> simp [ordPart]
                      | _ => simp
                · rw [if_neg h1, zero_mul]
              · intro ω' _ hω'
                have : K0 ω' ω₂ = 0 := by
                  simp only [K0, envRegOp_apply, regKraus, Matrix.diagonal_apply]
                  by_cases h1 : ω'.1 = ω₂.1 ∧ ω'.2.1 = ω₂.2.1 ∧
                      Function.update ω'.2.2 s none = Function.update ω₂.2.2 s none
                  · rw [if_pos h1]
                    have hne : ω'.2.2 s ≠ ω₂.2.2 s := fun he => hω' <|
                      Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun j => by
                        by_cases hj : j = s
                        · subst hj; exact he
                        · have := congrFun h1.2.2 j; simpa [hj] using this))
                    rw [if_neg hne]
                  · rw [if_neg h1]
                rw [this, mul_zero]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            exact congrArg (fun M => M *ᵥ _) hbw_K0
          have hbl_L1 : LC.BlankFrom P ((s : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                (LC.liftRun P (markBW_r P des HP.a L₁ s r₀) *ᵥ
                  (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L₁ θ) 0 s *ᵥ h_pre))) :=
            ((LC.keepsBlank_slotOp P _ 0 s _ ((LC.history_blankFrom P VA VB ψ s).liftRun_mulVec hpref_s')).liftRun_mulVec
              (suppLE_markBW_r P des HP.a L₁ s r₀)).midOp_mulVec s
          rw [hprop L₁, hprop L₂, LAppMarkWAux.propagate_inner_eq hA hB _ _ hbl_L1,
            Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ,
            LC.midOp_isometry, Matrix.one_mulVec]
        exact_mod_cast hc
      rw [hLHS_eq]
      let J := LAppMarkWAAux.JRefU des P.pattern HP.a s r₀
      have hJH : Jᴴ = J := (LAppMarkWAAux.JRefU_isHermitian des P.pattern HP.a s r₀).eq
      let blankEnv := Finset.univ.filter fun κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => κ s = none
      let Qval : ℝ := ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ h_in : Fin 2,
        ∑ p₂ : LC.Ref k × TC.Dat k,
          ‖∑ p₁ : LC.Ref k × TC.Dat k, J p₂ p₁ * h_pre ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)‖ ^ 2
      have hval_eq_pQ :
          ∑ ω, ‖(∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
            (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ h_pre)) ω‖ ^ 2 = HP.p * Qval := by
        let v := ∑ L : LC.PIdx k, LC.liftRun P (markBW_r P des HP.a L s r₀) *ᵥ
          (LC.slotOp P (LC.Ref k) (markDVA_w S HP.p L θ) 0 s *ᵥ h_pre)
        let dom := ((((((Finset.univ : Finset P.Mem) ×ˢ blankEnv) ×ˢ
            (Finset.univ : Finset (Fin 2))) ×ˢ (Finset.univ : Finset (TC.Dat k))) ×ˢ
            (Finset.univ : Finset (LC.Ref k))) ×ˢ (Finset.univ : Finset (TC.Dat k))) ×ˢ
            (Finset.univ : Finset (Fin D))
        have hzero : ∀ ω, (∀ f u v', ω.2.2 s ≠ some (Sum.inl (.mark f u v'))) → v ω = 0 := by
          intro ω hnm; dsimp only [v]; rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun L _ => ?_
          rw [LAppMarkWAAux.liftRun_markBW_r_eq_markOp P des HP.a L hsA r₀, Matrix.smul_mulVec,
            Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ω' _ => ?_)
          simp only [LAppMarkWAAux.markOp, Matrix.of_apply]; split_ifs
          · cases h : ω.2.2 s with
            | none => simp
            | some c => cases c with
              | inr _ => simp
              | inl l => cases l with
                | mark f u v' => exact absurd h (hnm f u v')
                | _ => simp
          · simp
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
          ∃ f u v', ω.2.2 s = some (Sum.inl (.mark f u v'))))
          fun ω _ hω => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω; push Not at hω
            dsimp only [v] at hzero
            rw [hzero ω hω]; norm_num]
        have hbij : ∑ ω ∈ Finset.univ.filter (fun ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
              ∃ f u v', ω.2.2 s = some (Sum.inl (.mark f u v'))), ‖v ω‖ ^ 2 =
            ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v' : TC.Dat k,
              ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ x : Fin D,
                ‖v ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v'))))‖ ^ 2 := by
          symm
          calc _ = ∑ q ∈ dom, ‖v ((q.2, q.1.1.1.1.1.1), q.1.1.2,
                    Function.update q.1.1.1.1.1.2 s (some (Sum.inl (.mark q.1.1.1.1.2 q.1.2 q.1.1.1.2))))‖ ^ 2 := by
                  simp only [dom, Finset.sum_product]
            _ = _ := by
                  refine Finset.sum_bij
                    (fun q _ => ((q.2, q.1.1.1.1.1.1), q.1.1.2,
                      Function.update q.1.1.1.1.1.2 s (some (Sum.inl (.mark q.1.1.1.1.2 q.1.2 q.1.1.1.2)))))
                    ?_ ?_ ?_ ?_
                  · intro _ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
                    exact ⟨_, _, _, rfl⟩
                  · intro q₁ hq₁ q₂ hq₂ he
                    have hb₁ : q₁.1.1.1.1.1.2 s = none := by
                      simp only [dom, Finset.mem_product, blankEnv, Finset.mem_filter,
                        Finset.mem_univ, true_and, and_true] at hq₁; exact hq₁
                    have hb₂ : q₂.1.1.1.1.1.2 s = none := by
                      simp only [dom, Finset.mem_product, blankEnv, Finset.mem_filter,
                        Finset.mem_univ, true_and, and_true] at hq₂; exact hq₂
                    have hss := congrFun (congrArg (fun ω => ω.2.2) he) s
                    simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq,
                      LC.Lab2.mark.injEq] at hss
                    have hκ : q₁.1.1.1.1.1.2 = q₂.1.1.1.1.1.2 := funext fun j => by
                      by_cases hj : j = s; · subst hj; rw [hb₁, hb₂]
                      · simpa [hj] using congrFun (congrArg (fun ω => ω.2.2) he) j
                    have hx := congrArg (fun ω => ω.1.1) he
                    have hm := congrArg (fun ω => ω.1.2) he
                    have hr := congrArg (fun ω => ω.2.1) he
                    rcases q₁ with ⟨⟨⟨⟨⟨⟨m₁, κ₁⟩, f₁⟩, v₁⟩, r₁⟩, u₁⟩, x₁⟩
                    rcases q₂ with ⟨⟨⟨⟨⟨⟨m₂, κ₂⟩, f₂⟩, v₂⟩, r₂⟩, u₂⟩, x₂⟩
                    dsimp only at hx hm hr hss hκ
                    subst hx; subst hm; subst hr; subst hκ; rcases hss with ⟨rfl, rfl, rfl⟩; rfl
                  · intro ω hω
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
                    rcases hω with ⟨f, u₁, v', hωs⟩
                    refine ⟨((((((ω.1.2, Function.update ω.2.2 s none), f), v'), ω.2.1), u₁), ω.1.1),
                      by simp [dom, blankEnv], ?_⟩
                    refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
                    by_cases hj : j = s
                    · subst hj; simp [hωs]
                    · simp [hj]
                  · intro _ _; rfl
        rw [hbij]
        have hsum_x : ∀ (m : P.Mem) (κ₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
            (f : Fin 2) (v' : TC.Dat k) (r₁ : LC.Ref k) (u₁ : TC.Dat k), κ₀ s = none →
            ∑ x : Fin D, ‖v ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v'))))‖ ^ 2 =
              HP.p / (2 * (2 : ℝ) ^ k) * ∑ h_in : Fin 2,
                ‖∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h_pre ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)‖ ^ 2 := by
          intro m κ₀ f v' r₁ u₁ hκ₀
          have hupd : Function.update κ₀ s none = κ₀ := funext fun j => by
            by_cases hj : j = s
            · subst hj; simp [hκ₀]
            · simp [hj]
          have hnorm_c : ‖Complex.I * LC.amp2 k * (Real.sqrt HP.p : ℂ)‖ ^ 2 = HP.p / (2 * (2 : ℝ) ^ k) := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul,
              show ‖LC.amp2 k‖ = (Real.sqrt (2 * 2 ^ k))⁻¹ by
                simp [LC.amp2, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)],
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.1]
            ring
          have hval : ∀ x : Fin D,
              ‖v ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v'))))‖ ^ 2 =
                HP.p / (2 * (2 : ℝ) ^ k) *
                  ∑ h_in : Fin 2, ∑ d : TC.Dat k,
                    if x = S.lvl .bot (h_in + f) d then
                      ‖LC.gate2 θ.W (h_in + f) d v'‖ ^ 2 *
                        ‖∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h_pre ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)‖ ^ 2
                    else 0 := by
            intro x
            rw [show v ((x, m), r₁, Function.update κ₀ s (some (Sum.inl (.mark f u₁ v')))) = _ from
                  LAppMarkWAux.sum_markBW_r_mul_dVA_w_slot_mulVec_apply P S des HP.a HP.p θ hsA r₀ h_pre x m r₁ κ₀ f u₁ v',
              hupd, norm_mul, mul_pow, hnorm_c]
            congr 1
            by_cases hx : ∃ h_in : Fin 2, ∃ d : TC.Dat k, x = S.lvl .bot (h_in + f) d
            · rcases hx with ⟨h_in₀, d₀, rfl⟩
              rw [Finset.sum_eq_single h_in₀, Finset.sum_eq_single d₀,
                Finset.sum_eq_single h_in₀, Finset.sum_eq_single d₀]
              · rw [if_pos rfl, if_pos rfl, norm_mul, mul_pow,
                  show ‖(LC.flowSign h_in₀ : ℂ)‖ = 1 by
                    have : LC.flowSign h_in₀ = 1 ∨ LC.flowSign h_in₀ = -1 := by
                      fin_cases h_in₀ <;> simp [LC.flowSign]
                    rcases this with h | h <;> simp [h], one_pow, one_mul, norm_mul, mul_pow]
              · intro d _ hd; rw [if_neg]; intro he; exact hd (S.lvl_inj.mp he).2.2.symm
              · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro h_in _ hh; refine Finset.sum_eq_zero fun d _ => ?_
                rw [if_neg]; intro he
                exact hh ((LAppMarkWAux.fin2_add_cancel_right h_in₀ h_in f).mp (S.lvl_inj.mp he).2.1).symm
              · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro d _ hd; rw [if_neg]; intro he; exact hd (S.lvl_inj.mp he).2.2.symm
              · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro h_in _ hh; rw [Finset.sum_eq_zero fun d _ => by
                    rw [if_neg]; intro he
                    exact hh ((LAppMarkWAux.fin2_add_cancel_right h_in₀ h_in f).mp (S.lvl_inj.mp he).2.1).symm,
                  mul_zero]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · push Not at hx
              rw [Finset.sum_eq_zero fun h_in _ => by
                    rw [Finset.sum_eq_zero fun d _ => if_neg (hx h_in d), mul_zero],
                  Finset.sum_eq_zero fun h_in _ => Finset.sum_eq_zero fun d _ => if_neg (hx h_in d)]
              simp
          simp_rw [hval, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h_in _ => ?_
          rw [Finset.sum_comm]
          have hW : ∑ d : TC.Dat k, ‖LC.gate2 θ.W (h_in + f) d v'‖ ^ 2 = 1 := by
            have := congrArg Complex.re (congrFun (congrFun (LC.conjTranspose_gate2_mul θ.W (h_in + f)) v') v')
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
              Complex.re_sum, Complex.star_def] at this
            simpa only [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq] using this
          calc ∑ d : TC.Dat k, ∑ x : Fin D, _
              = ∑ d : TC.Dat k, ‖LC.gate2 θ.W (h_in + f) d v'‖ ^ 2 *
                  ‖∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h_pre ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)‖ ^ 2 :=
                Finset.sum_congr rfl fun d _ => by simp
            _ = _ := by rw [← Finset.sum_mul, hW, one_mul]
        calc _ = ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ f : Fin 2, ∑ v' : TC.Dat k,
                  ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k,
                    HP.p / (2 * (2 : ℝ) ^ k) * ∑ h_in : Fin 2,
                      ‖∑ p₂ : LC.Ref k × TC.Dat k, J (r₁, u₁) p₂ * h_pre ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀)‖ ^ 2 :=
                Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ hκ₀ =>
                  Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun v' _ =>
                    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun u₁ _ =>
                      hsum_x m κ₀ f v' r₁ u₁ (Finset.mem_filter.mp hκ₀).2
          _ = HP.p * Qval := by
                have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
                simp only [Qval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, TC.card_dat,
                  nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
                rw [← mul_assoc (2 : ℝ) ((2 : ℝ) ^ k), ← mul_assoc ((2 : ℝ) * (2 : ℝ) ^ k),
                  show (2 : ℝ) * (2 : ℝ) ^ k * (HP.p / (2 * (2 : ℝ) ^ k)) = HP.p by
                    field_simp [h2ne]]
                refine congrArg (HP.p * ·) (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ _ => ?_)
                calc ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, ∑ h_in : Fin 2, _
                    = ∑ r₁ : LC.Ref k, ∑ h_in : Fin 2, ∑ u₁ : TC.Dat k, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ h_in : Fin 2, ∑ r₁ : LC.Ref k, ∑ u₁ : TC.Dat k, _ := Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun _ _ =>
                        (Fintype.sum_prod_type (f := fun p₂ : LC.Ref k × TC.Dat k =>
                          ‖∑ p₁ : LC.Ref k × TC.Dat k, J p₂ p₁ * h_pre ((S.lvl .zero _ p₁.2, m), p₁.1, κ₀)‖ ^ 2)).symm
      rw [hval_eq_pQ]
      have hQ_eq : (Qval : ℂ) = ∑ m : P.Mem, ∑ κ₀ ∈ blankEnv, ∑ h_in : Fin 2,
          ∑ p₁ : LC.Ref k × TC.Dat k, ∑ p₂ : LC.Ref k × TC.Dat k,
            star (h_pre ((S.lvl .zero h_in p₁.2, m), p₁.1, κ₀)) * (J * J) p₁ p₂ *
              h_pre ((S.lvl .zero h_in p₂.2, m), p₂.1, κ₀) := by
        simp only [Qval, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun κ₀ _ =>
          Finset.sum_congr rfl fun h_in _ => ?_
        let vec (q : LC.Ref k × TC.Dat k) := h_pre ((S.lvl .zero h_in q.2, m), q.1, κ₀)
        have hvec : ((∑ p₂, ‖(J *ᵥ vec) p₂‖ ^ 2 : ℝ) : ℂ) =
            ∑ p₁, ∑ p₂, star (vec p₁) * (J * J) p₁ p₂ * vec p₂ := by
          rw [← LAppMarkWAAux.star_dotProduct_self (J *ᵥ vec), Matrix.star_mulVec,
            ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJH]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
        simpa only [Matrix.mulVec, dotProduct, Complex.ofReal_sum] using hvec
      have hpQ_inner : HP.p * Qval =
          (star (S_s *ᵥ h_pre) ⬝ᵥ
            ((LC.liftRun P (LC.markProjAt (LC.Ref k) P.L k s) *
                Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2) *ᵥ (S_s *ᵥ h_pre))).re := by
        have h1 := LAppMarkWAAux.mark_slot_out_inner_eq P S HP.p θ hsA (fun _ => 1) (J * J) 1 hbl_pre hbl_pre
        rw [← LAppMarkWAAux.markOp_eq_markProj_JiSq P des HP.a s r₀] at h1
        have hre := congrArg Complex.re h1
        rw [LAppMarkWAux.star_amp2_mul_amp2, LAppMarkWAux.star_ofReal_sqrt_mul_self hp.1,
          show (∑ _f : Fin 2, (1 : ℂ)) = 2 by simp,
          show (1 : CMatrix (TC.Dat k)).trace = ((2 : ℝ) ^ k : ℂ) by simp [Matrix.trace],
          ← hQ_eq] at hre
        have hfac : (2 * (2 ^ k : ℂ))⁻¹ * (HP.p : ℂ) * 2 * ((2 : ℝ) ^ k : ℂ) * (Qval : ℂ) =
            ((HP.p * Qval : ℝ) : ℂ) := by
          have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          push_cast; field_simp [h2ne]
        rw [hfac] at hre; simpa using hre.symm
      rw [hpQ_inner]
      have hm := mark_le_ord_slot P S des HP.a hp.1 hp1 θ hsA r₀ hbl_pre
      have hrat : 2 * HP.p / (1 - HP.p) ≤ 4 * HP.p := by
        rw [div_le_iff₀ (by linarith [HP.half_le_one_sub_p])]; nlinarith [HP.p_pos, HP.half_le_one_sub_p]
      have hnn : 0 ≤ (star (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))) ⬝ᵥ
            (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))))).re := by
        have hJH_run : (Ji ℛ_run des P.pattern HP.a s r₀ .ref)ᴴ = Ji ℛ_run des P.pattern HP.a s r₀ .ref := by
          unfold Ji; exact sampleJ_isHermitian ℛ_run (by simp) (Cu_posDef des P.pattern HP.a s r₀).posSemidef.isHermitian
        rw [show (star (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))) ⬝ᵥ
              (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))))).re =
            ∑ ω, ‖(Ji ℛ_run des P.pattern HP.a s r₀ .ref *ᵥ
              (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre)))) ω‖ ^ 2 by
            conv_rhs =>
              rw [← Complex.ofReal_re (∑ ω, _), ← LAppMarkWAAux.star_dotProduct_self,
                Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
                Matrix.mulVec_mulVec _ (Ji ℛ_run des P.pattern HP.a s r₀ .ref)ᴴ (Ji ℛ_run des P.pattern HP.a s r₀ .ref),
                hJH_run, ← sq]]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hord_fib :
          (star (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))) ⬝ᵥ
            (Ji ℛ_run des P.pattern HP.a s r₀ .ref ^ 2 *ᵥ (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))))).re =
          ∑ r ∈ F, ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
        let J_ref := Ji ℛ_ref des P.pattern HP.a s r₀ .ref
        have ho_supp : LC.SuppLT ((s : ℕ) + 1) o_ref :=
          LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (fun he => by subst he; omega)
        have hY_supp : LC.SuppLT ((s : ℕ) + 1) (J_ref * o_ref) := (hJ_supp s r₀).mul ho_supp
        have hfin_eq : LC.final P VA VB ψ =
            LC.propagate P VA VB ((s : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ (S_s *ᵥ LC.history P VA VB ψ s)) := by
          rw [← LC.runWith_none P VA VB ψ,
            LC.runWith_eq_propagate P VA VB (τ := (s : ℕ) + 1) (fun _ _ => rfl),
            LC.runHist_succ P VA VB _ ψ s.isLt, LC.insOps_of_eq_none P VA VB rfl,
            LC.runHist_none P VA VB ψ]
        have hrec_eq : ∀ r ∈ F,
            Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r) =
              LC.lift P (J_ref * o_ref) *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.final P VA VB ψ) := by
          intro r hr
          have hdep : Ji ℛ_out des P.pattern HP.a s r .ref = Ji ℛ_out des P.pattern HP.a s r₀ .ref :=
            Ji_dependsBefore ℛ_out des P.pattern HP.a s .ref r r₀ fun j hj =>
              (Finset.mem_filter.mp hr).2 j (Nat.lt_succ_of_lt hj)
          have hno_inr : ∀ ω l, ω.2.2 s = some (Sum.inr l) → recFinal P des VA VB ψ r ω = 0 := fun ω l hω => by
            change (devFinal P (sampleDevice P.L des) VA VB ψ r) ω = 0
            rw [devFinal_eq]
            exact LAppMarkWAux.runWith_no_inr_of_pattern_false P des VA VB (fun _ => none)
              (fun _ _ h => by cases h) ψ hsA r ω l hω
          rw [LC.lift_mul, hJ_lift_out, hdep, ← Matrix.mulVec_mulVec]
          dsimp only [o_ref]
          rw [← LAppMarkWAAux.lift_envProdRefEnv_single P s o_reg,
            LAppMarkWAux.ordSideOp_mulVec_eq_ordPairOp_of_no_inr P s hsA _ hno_inr]
          rw [recFinal, devFinal_eq]
        have hbl_rhs : LC.BlankFrom P ((s : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
              (Ji ℛ_run des P.pattern HP.a s r₀ .ref *ᵥ (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))))) := by
          refine LC.BlankFrom.midOp_mulVec ?_ s
          rw [← hJ_lift_run,
            show o_run = LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun j => if j = s then o_reg else 1) from
              LAppMarkWAAux.liftRun_envProdRefEnv_single P s o_reg,
            show K0 = LC.liftRun P (LAppMarkWAAux.envProdRefEnv fun j => if j = s then regKraus des none else 1) from
              LAppMarkWAAux.liftRun_envProdRefEnv_single P s (regKraus des none)]
          have hK0_supp : LC.SuppLT ((s : ℕ) + 1)
              (LAppMarkWAAux.envProdRefEnv fun j => if j = s then regKraus des none else 1) :=
            LAppMarkWAAux.suppLT_envProdRefEnv_lt ((s : ℕ) + 1) _ fun j hj => if_neg (fun he => by subst he; omega)
          exact (((LC.keepsBlank_slotOp P VA VB s _
            ((LC.history_blankFrom P VA VB ψ s).liftRun_mulVec hpref_s')).liftRun_mulVec hK0_supp).liftRun_mulVec
            ho_supp).liftRun_mulVec (hJ_supp s r₀)
        have hvec_eq : LC.lift P (J_ref * o_ref) *ᵥ
              (LC.lift P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀) *ᵥ LC.final P VA VB ψ) =
            LC.propagate P VA VB ((s : ℕ) + 1)
              (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
                (Ji ℛ_run des P.pattern HP.a s r₀ .ref *ᵥ (o_run *ᵥ (K0 *ᵥ (S_s *ᵥ h_pre))))) := by
          rw [hfin_eq, LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hpref_s,
            LAppMarkWAux.lift_mul_propagate_of_suppLT P VA VB hY_supp,
            Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des ((s : ℕ) + 1) r₀)),
            ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec _ (LC.liftRun P (J_ref * o_ref)),
            ← LC.midOp_mul_liftRun P s, ← Matrix.mulVec_mulVec]
          refine congrArg (LC.propagate P VA VB ((s : ℕ) + 1) ·)
            (congrArg (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ ·) ?_)
          rw [LC.liftRun_mul, ← Matrix.mulVec_mulVec, hJ_lift_run,
            ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s o_reg,
            hK0_eq, LC.liftRun_mul, ← Matrix.mulVec_mulVec,
            ← LAppMarkWAAux.liftRun_envProdRefEnv_single P s (regKraus des none),
            Matrix.mulVec_mulVec _ (LC.liftRun P (devPrefixRefEnv P.L des (s : ℕ) r₀)),
            LC.liftRun_mul_slotOp P VA VB hpref_s' le_rfl, ← Matrix.mulVec_mulVec]
        have hJH_run : (Ji ℛ_run des P.pattern HP.a s r₀ .ref)ᴴ = Ji ℛ_run des P.pattern HP.a s r₀ .ref := by
          unfold Ji; exact sampleJ_isHermitian ℛ_run (by simp) (Cu_posDef des P.pattern HP.a s r₀).posSemidef.isHermitian
        rw [Finset.sum_congr rfl fun r hr => by rw [hrec_eq r hr],
          LAppMarkWAux.sum_fiber_tail_conj_devOutRefEnv P des r₀ hY_supp, hvec_eq,
          ← Complex.ofReal_re (∑ ω, _), ← LAppMarkWAAux.star_dotProduct_self,
          LAppMarkWAux.propagate_inner_eq hA hB _ _ hbl_rhs]
        conv_rhs =>
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec _ (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ,
            LC.midOp_isometry, Matrix.one_mulVec,
            Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec _ (Ji ℛ_run des P.pattern HP.a s r₀ .ref)ᴴ (Ji ℛ_run des P.pattern HP.a s r₀ .ref),
            hJH_run, ← sq]
      have hJsq : ∀ r ∈ F,
          ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 ≤
          12 * (star (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
            (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r))).re := fun r _ => by
        have hL : P.L ≤ 2 * HP.m := by
          have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
        have hci : ci des P.pattern HP.a s r ≤ 3 :=
          LAppMarkWAux.ci_le_three_high HP hL (hlam.trans (by norm_num)) des P.pattern s r
        let v := ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r
        have hJH_out : (Ji ℛ_out des P.pattern HP.a s r .ref)ᴴ = Ji ℛ_out des P.pattern HP.a s r .ref := by
          unfold Ji; exact sampleJ_isHermitian ℛ_out (by simp) (Cu_posDef des P.pattern HP.a s r).posSemidef.isHermitian
        have hsq_eq : ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ v) ω‖ ^ 2 =
            (star v ⬝ᵥ (Ji ℛ_out des P.pattern HP.a s r .ref ^ 2 *ᵥ v)).re := by
          rw [← Complex.ofReal_re (∑ ω, _), ← LAppMarkWAAux.star_dotProduct_self,
            Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            hJH_out, ← sq]
        have hq := (Complex.nonneg_iff.1 ((Matrix.le_iff.1
          (Ji_sq_le ℛ_out des P.pattern HP.a s r (D := .ref) (by simp))).dotProduct_mulVec_nonneg v)).1
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hq
        have hJp_nn : 0 ≤ (star v ⬝ᵥ (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ v)).re := by
          unfold JiPlus
          exact (Complex.nonneg_iff.1 ((sampleJPlus_posSemidef ℛ_out (by simp)
            (Cu_posDef des P.pattern HP.a s r).posSemidef).dotProduct_mulVec_nonneg v)).1
        rw [hsq_eq]; nlinarith
      calc _ ≤ 4 * HP.p * ∑ r ∈ F, ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r)) ω‖ ^ 2 := by
              rw [← hord_fib]; exact hm.trans (mul_le_mul_of_nonneg_right hrat hnn)
        _ ≤ 4 * HP.p * ∑ r ∈ F, 12 * (star (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ
                  (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r))).re :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hJsq) (by positivity [HP.p_pos])
        _ = 4 * HP.p * 12 * ∑ r ∈ F, _ := by rw [← Finset.mul_sum]; ring
    calc _ ≤ ∑ s ∈ T_A, 4 * HP.p * 12 * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), _ :=
          Finset.sum_le_sum hper_s
      _ = 4 * HP.p * 12 * ∑ r : SampleSeq P.L des,
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none), _ := by
          rw [← Finset.mul_sum]; congr 1
          rw [show T_A = Finset.univ.filter (fun s : Fin P.L => P.pattern s = false) from rfl]
          simp_rw [Finset.sum_filter]
          refine (Finset.sum_congr rfl fun s _ => ?_).trans Finset.sum_comm
          by_cases hs : P.pattern s = false <;> simp [hs, ℛ_out]
      _ ≤ 4 * HP.p * 12 * ((163 / cs.lam) * HP.b) :=
          mul_le_mul_of_nonneg_left (LAppMarkWAux.counts_JPlus_A_le P des HP hc hlam VA VB hA hB ψ hψ S)
            (by positivity [HP.p_pos])
      _ = (7824 / cs.lam) * (HP.p * HP.b) := by ring
  have hsum_B_le :
      ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖B_s s r ω‖ ^ 2 ≤ (15648 / cs.lam) * (HP.p * HP.b) := by
    have hc_sq : ‖cRat * (2 : ℂ)‖ ^ 2 ≤ 8 * HP.p := by
      have h1 : ‖cRat * (2 : ℂ)‖ ≤ 4 * HP.p := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          show ‖cRat‖ = HP.p / (1 - HP.p) by
            dsimp only [cRat]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg HP.p_pos.le (by linarith [HP.half_le_one_sub_p]))]]
        rw [show HP.p / (1 - HP.p) * 2 = 2 * HP.p / (1 - HP.p) by ring,
          div_le_iff₀ (by linarith [HP.half_le_one_sub_p])]
        nlinarith [HP.p_pos, HP.half_le_one_sub_p]
      calc ‖cRat * (2 : ℂ)‖ ^ 2 ≤ (4 * HP.p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 16 * HP.p * HP.p := by ring
        _ ≤ 16 * HP.p * (1 / 2) := mul_le_mul_of_nonneg_left HP.p_le_half (by positivity [HP.p_pos])
        _ = 8 * HP.p := by ring
    have hL : P.L ≤ 2 * HP.m := by
      have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
    have hpt : ∀ s ∈ T_A, ∀ r : SampleSeq P.L des,
        ∑ ω, ‖B_s s r ω‖ ^ 2 ≤
          8 * HP.p * 12 *
            (star (ordSideOp P (LC.Ref k) k s *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r) ⬝ᵥ
              (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r))).re := by
      intro s _ r
      let v := ordSideOp P (LC.Ref k) k s *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r
      have hB_sm : ∑ ω, ‖B_s s r ω‖ ^ 2 =
          ‖cRat * (2 : ℂ)‖ ^ 2 * ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ v) ω‖ ^ 2 := by
        dsimp only [B_s]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, norm_mul, mul_pow]
        rfl
      have hJH_out : (Ji ℛ_out des P.pattern HP.a s r .ref)ᴴ = Ji ℛ_out des P.pattern HP.a s r .ref := by
        unfold Ji; exact sampleJ_isHermitian ℛ_out (by simp) (Cu_posDef des P.pattern HP.a s r).posSemidef.isHermitian
      have hsq_eq : ∑ ω, ‖(Ji ℛ_out des P.pattern HP.a s r .ref *ᵥ v) ω‖ ^ 2 =
          (star v ⬝ᵥ (Ji ℛ_out des P.pattern HP.a s r .ref ^ 2 *ᵥ v)).re := by
        rw [← Complex.ofReal_re (∑ ω, _), ← LAppMarkWAAux.star_dotProduct_self,
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hJH_out, ← sq]
      have hci : ci des P.pattern HP.a s r ≤ 3 :=
        LAppMarkWAux.ci_le_three_high HP hL (hlam.trans (by norm_num)) des P.pattern s r
      have hq := (Complex.nonneg_iff.1 ((Matrix.le_iff.1
        (Ji_sq_le ℛ_out des P.pattern HP.a s r (D := .ref) (by simp))).dotProduct_mulVec_nonneg v)).1
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hq
      have hJp_nn : 0 ≤ (star v ⬝ᵥ (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ v)).re := by
        unfold JiPlus
        exact (Complex.nonneg_iff.1 ((sampleJPlus_posSemidef ℛ_out (by simp)
          (Cu_posDef des P.pattern HP.a s r).posSemidef).dotProduct_mulVec_nonneg v)).1
      rw [hB_sm, hsq_eq]
      calc ‖cRat * (2 : ℂ)‖ ^ 2 * _ ≤ (8 * HP.p) * (12 * (star v ⬝ᵥ (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ v)).re) :=
            mul_le_mul hc_sq (by nlinarith)
              (by rw [← hsq_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity [HP.p_pos])
        _ = _ := by ring
    let maskA (i : Fin P.L) : Bool := !P.pattern i
    have hchi := sum_JPlus_chi_le_rec P (LC.outDataLens S) (LC.refDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des S HP.a hp θ ψ maskA
      (fun s hs => by simpa [maskA] using hs)
    have hfilt_eq : ∀ r : SampleSeq P.L des,
        Finset.univ.filter (fun s : Fin P.L => maskA s = true ∧ r s = none) =
          Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none) := fun r => by
      ext s; simp [maskA]
    calc _ ≤ ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              8 * HP.p * 12 * _ := Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun r _ => hpt s hs r
      _ = 8 * HP.p * 12 * ∑ r : SampleSeq P.L des,
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => maskA s = true ∧ r s = none),
              (star (ordSideOp P (LC.Ref k) k s *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r) ⬝ᵥ
                (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ
                  (ordSideOp P (LC.Ref k) k s *ᵥ chiSample P (LC.Ref k) S des VA VB ψ s r))).re := by
          simp_rw [← Finset.mul_sum]; congr 1
          rw [show T_A = Finset.univ.filter (fun s : Fin P.L => P.pattern s = false) from rfl]
          simp_rw [Finset.sum_filter]
          refine (Finset.sum_congr rfl fun s _ => ?_).trans Finset.sum_comm
          cases hpat : P.pattern s <;>
            simp only [maskA, hpat, Bool.not_false, Bool.not_true, Bool.true_eq_false,
              Bool.false_eq_true, true_and, false_and, ite_true, ite_false,
              Finset.sum_const_zero, eq_self]
      _ ≤ 8 * HP.p * 12 * ∑ r : SampleSeq P.L des,
            ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
              (star (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
                (JiPlus ℛ_out des P.pattern HP.a s r .ref *ᵥ
                  (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r))).re := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity [HP.p_pos])
          simpa only [hfilt_eq, ℛ_out, LC.outRegs] using hchi
      _ ≤ 8 * HP.p * 12 * ((163 / cs.lam) * HP.b) :=
          mul_le_mul_of_nonneg_left (LAppMarkWAux.counts_JPlus_A_le P des HP hc hlam VA VB hA hB ψ hψ S)
            (by positivity [HP.p_pos])
      _ = (15648 / cs.lam) * (HP.p * HP.b) := by ring
  have hdiag :
      ∑ r : SampleSeq P.L des, ∑ ω, ‖(∑ s ∈ T_A.filter (fun s => r s = none), (A_s s r - B_s s r)) ω‖ ^ 2 =
        ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖(A_s s r - B_s s r) ω‖ ^ 2 := by
    have hc' :
        ((∑ r : SampleSeq P.L des, ∑ ω, ‖(∑ s ∈ T_A.filter (fun s => r s = none), (A_s s r - B_s s r)) ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
            ∑ ω, ‖(A_s s r - B_s s r) ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      conv_rhs => arg 2; ext s; rw [Complex.ofReal_sum]
      simp_rw [← LAppMarkWAAux.star_dotProduct_self]
      calc ∑ r : SampleSeq P.L des,
              star (∑ s ∈ T_A.filter (fun s => r s = none), (A_s s r - B_s s r)) ⬝ᵥ
                ∑ s ∈ T_A.filter (fun s => r s = none), (A_s s r - B_s s r)
          = ∑ r : SampleSeq P.L des, ∑ s₁ ∈ T_A, ∑ s₂ ∈ T_A,
              if r s₁ = none ∧ r s₂ = none then star (A_s s₁ r - B_s s₁ r) ⬝ᵥ (A_s s₂ r - B_s s₂ r) else 0 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp_rw [star_sum, sum_dotProduct, dotProduct_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun s₁ _ => ?_
              by_cases h1 : r s₁ = none
              · simp [h1]
              · simp [h1]
        _ = ∑ s₁ ∈ T_A, ∑ s₂ ∈ T_A,
              ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
                star (A_s s₁ r - B_s s₁ r) ⬝ᵥ (A_s s₂ r - B_s s₂ r) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => (Finset.sum_filter _ _).symm
        _ = _ := by
              refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
              rw [Finset.sum_eq_single s₁]
              · simp only [and_self]
              · intro s₂ hs₂ hne
                rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
                · have hsw := hcross_eq s₂ hs₂ s₁ hs₁ hlt
                  calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
                          star (A_s s₁ r - B_s s₁ r) ⬝ᵥ (A_s s₂ r - B_s s₂ r)
                      = ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₂ = none ∧ r s₁ = none),
                          star (star (A_s s₂ r - B_s s₂ r) ⬝ᵥ (A_s s₁ r - B_s s₁ r)) :=
                        Finset.sum_congr (by ext r; simp [and_comm]) fun _ _ => by
                          rw [star_dotProduct]
                    _ = star (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₂ = none ∧ r s₁ = none),
                          star (A_s s₂ r - B_s s₂ r) ⬝ᵥ (A_s s₁ r - B_s s₁ r)) := (star_sum _ _).symm
                    _ = 0 := by rw [hsw, star_zero]
                · exact hcross_eq s₁ hs₁ s₂ hs₂ hgt
              · intro hm; exact (hm hs₁).elim
    exact_mod_cast hc'
  have hsub2 : ∀ (u v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      ∑ ω, ‖(u - v) ω‖ ^ 2 ≤ ∑ ω, (2 * ‖u ω‖ ^ 2 + 2 * ‖v ω‖ ^ 2) := fun u v => by
    refine Finset.sum_le_sum fun ω _ => ?_
    have htri := norm_sub_le (u ω) (v ω)
    change ‖u ω - v ω‖ ^ 2 ≤ 2 * ‖u ω‖ ^ 2 + 2 * ‖v ω‖ ^ 2
    nlinarith [norm_nonneg (u ω), norm_nonneg (v ω), norm_nonneg (u ω - v ω), sq_nonneg (‖u ω‖ - ‖v ω‖)]
  rw [hdiff_eq]
  calc ∑ ω, ‖(∑ r : SampleSeq P.L des, (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ
            ∑ s ∈ T_A.filter (fun s => r s = none), (A_s s r - B_s s r)) ω‖ ^ 2
      ≤ ∑ r : SampleSeq P.L des, ∑ ω,
          ‖(∑ s ∈ T_A.filter (fun s => r s = none), (A_s s r - B_s s r)) ω‖ ^ 2 :=
        markW_devOut_conjTranspose_sum_mulVec_normSq_le P des _
    _ = ∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r => r s = none),
          ∑ ω, ‖(A_s s r - B_s s r) ω‖ ^ 2 := hdiag
    _ ≤ 2 * (∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r => r s = none), ∑ ω, ‖A_s s r ω‖ ^ 2) +
          2 * (∑ s ∈ T_A, ∑ r ∈ Finset.univ.filter (fun r => r s = none), ∑ ω, ‖B_s s r ω‖ ^ 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r _ => hsub2 _ _
    _ ≤ 2 * ((7824 / cs.lam) * (HP.p * HP.b)) + 2 * ((15648 / cs.lam) * (HP.p * HP.b)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_A_le (by norm_num))
          (mul_le_mul_of_nonneg_left hsum_B_le (by norm_num))
    _ ≤ (67000 / cs.lam) * (HP.p * HP.b) := by
        have : 0 ≤ (HP.p * HP.b) / cs.lam := by positivity [HP.p_pos, HP.b_pos, cs.lam_pos]
        have : (67000 / cs.lam) * (HP.p * HP.b) -
            (2 * ((7824 / cs.lam) * (HP.p * HP.b)) + 2 * ((15648 / cs.lam) * (HP.p * HP.b))) =
            20056 * ((HP.p * HP.b) / cs.lam) := by ring
        linarith

/-- **Regime `i = s`, removed `χ_s` sum** (from `LAppSumChi.sum_chi_le_countLE` and `HP.pb_le`):
`‖markDW_chiSub(θ)‖ ≤ (2550 / cs.lam) * √(p b)`. -/
theorem markDW_chiSub_norm_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) :
    Real.sqrt (∑ ω, ‖markDW_chiSub P S des HP.a HP.p θ ω‖ ^ 2) ≤
      (2550 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
  let ψ := LC.basisInput S false
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := LC.basisInput_norm S false
  have hsc : ‖Complex.I * ((HP.p / (1 - HP.p) : ℝ) : ℂ)‖ ≤ 2 * HP.p := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg HP.p_pos.le (by linarith [HP.half_le_one_sub_p]))]
    rw [div_le_iff₀ (by linarith [HP.half_le_one_sub_p])]
    nlinarith [HP.p_pos, HP.half_le_one_sub_p]
  have hpull :
      Real.sqrt (∑ ω, ‖markDW_chiSub P S des HP.a HP.p θ ω‖ ^ 2) ≤
        2 * HP.p *
          Real.sqrt (∑ r : SampleSeq P.L des, ∑ ω,
            ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
              (2 : ℂ) • (Ji (LC.outRegs P S) des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ
                  chiSample P (LC.Ref k) S des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ)
                    ψ s r))) ω‖ ^ 2) := by
    unfold markDW_chiSub
    let v_r (r : SampleSeq P.L des) :=
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
        (2 : ℂ) • (Ji (LC.outRegs P S) des P.pattern HP.a s r .ref *ᵥ
          (ordSideOp P (LC.Ref k) k s *ᵥ
            chiSample P (LC.Ref k) S des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) ψ s r))
    have hsm : ∑ ω, ‖((Complex.I * ((HP.p / (1 - HP.p) : ℝ) : ℂ)) •
          ∑ r, (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ v_r r) ω‖ ^ 2 =
        ‖Complex.I * ((HP.p / (1 - HP.p) : ℝ) : ℂ)‖ ^ 2 *
          ∑ ω, ‖(∑ r, (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *ᵥ v_r r) ω‖ ^ 2 := by
      simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [hsm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul hsc
      (Real.sqrt_le_sqrt (markW_devOut_conjTranspose_sum_mulVec_normSq_le P des v_r))
      (Real.sqrt_nonneg _) (by positivity [HP.p_pos])
  have hchi := sum_chi_le_countLE P (LC.outDataLens S) (LC.refDataLens k)
    S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des S HP hc hlam θ ψ hψ
  have hpb_le_one : HP.p * HP.b ≤ 1 := (HP.pb_le.trans cs.δ_le_half).trans (by norm_num)
  have hpb_sqrt : HP.p * HP.b ≤ Real.sqrt (HP.p * HP.b) := by
    have h0 : 0 ≤ HP.p * HP.b := mul_nonneg HP.p_pos.le HP.b_pos.le
    calc HP.p * HP.b = Real.sqrt (HP.p * HP.b) * Real.sqrt (HP.p * HP.b) :=
          (Real.mul_self_sqrt h0).symm
      _ ≤ Real.sqrt (HP.p * HP.b) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hpb_le_one) (Real.sqrt_nonneg _)
      _ = Real.sqrt (HP.p * HP.b) := mul_one _
  calc Real.sqrt (∑ ω, ‖markDW_chiSub P S des HP.a HP.p θ ω‖ ^ 2)
      ≤ 2 * HP.p * ((1275 / cs.lam) * HP.b) :=
        hpull.trans (mul_le_mul_of_nonneg_left hchi (by positivity [HP.p_pos]))
    _ = (2550 / cs.lam) * (HP.p * HP.b) := by ring
    _ ≤ (2550 / cs.lam) * Real.sqrt (HP.p * HP.b) :=
        mul_le_mul_of_nonneg_left hpb_sqrt (by positivity [cs.lam_pos])

/-- Pointwise bound on `𝒟_W v_first(θ)`:
`‖𝒟_W v_first(θ)‖ ≤ (2595 / cs.lam) * √(p b)`. -/
theorem derivW_pt_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k) :
    Real.sqrt (∑ ω, ‖markDW P S des HP.a HP.p θ ω‖ ^ 2) ≤
      (2595 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
  have htri : ∀ u v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      Real.sqrt (∑ ω, ‖(u + v) ω‖ ^ 2) ≤
        Real.sqrt (∑ ω, ‖u ω‖ ^ 2) + Real.sqrt (∑ ω, ‖v ω‖ ^ 2) := by
    intro u v
    let u' : EuclideanSpace ℂ (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      WithLp.toLp 2 u
    let v' : EuclideanSpace ℂ (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      WithLp.toLp 2 v
    have h := norm_add_le u' v'
    simpa only [EuclideanSpace.norm_eq] using h
  have hsplit : markDW P S des HP.a HP.p θ =
      markDW_gt P S des HP.a HP.p θ + markDW_lt P S des HP.a HP.p θ +
        (markDW_eq P S des HP.a HP.p θ - markDW_chiSub P S des HP.a HP.p θ) +
        markDW_chiSub P S des HP.a HP.p θ := by
    rw [markDW_eq_add]; abel
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hpb0 : 0 ≤ HP.p * HP.b := mul_nonneg HP.p_pos.le HP.b_pos.le
  have hcoeff : ∀ (A c : ℝ), 0 ≤ A → 0 ≤ c → A * cs.lam ≤ c ^ 2 →
      Real.sqrt (A / cs.lam * (HP.p * HP.b)) ≤ (c / cs.lam) * Real.sqrt (HP.p * HP.b) := by
    intro A c hA hc0 hle
    rw [Real.sqrt_mul (div_nonneg hA hlam0.le)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg hc0 hlam0.le, ?_⟩
    rw [div_pow, div_le_div_iff₀ hlam0 (pow_pos hlam0 2)]
    have : A * cs.lam * cs.lam ≤ c ^ 2 * cs.lam := mul_le_mul_of_nonneg_right hle hlam0.le
    linarith
  have h1 : Real.sqrt (∑ ω, ‖markDW_gt P S des HP.a HP.p θ ω‖ ^ 2) ≤
      (4 / cs.lam) * Real.sqrt (HP.p * HP.b) :=
    (Real.sqrt_le_sqrt (markDW_gt_sq_le P S des HP hc hlam θ)).trans
      (hcoeff 11000 4 (by norm_num) (by norm_num) (by linarith))
  have h2 : Real.sqrt (∑ ω, ‖markDW_lt P S des HP.a HP.p θ ω‖ ^ 2) ≤
      (4 / cs.lam) * Real.sqrt (HP.p * HP.b) :=
    (Real.sqrt_le_sqrt (markDW_lt_sq_le P S des HP hc hlam θ)).trans
      (hcoeff 11000 4 (by norm_num) (by norm_num) (by linarith))
  have h3 : Real.sqrt (∑ ω,
        ‖(markDW_eq P S des HP.a HP.p θ - markDW_chiSub P S des HP.a HP.p θ) ω‖ ^ 2) ≤
      (10 / cs.lam) * Real.sqrt (HP.p * HP.b) :=
    (Real.sqrt_le_sqrt (markDW_eq_sub_sq_le P S des HP hc hlam θ)).trans
      (hcoeff 67000 10 (by norm_num) (by norm_num) (by linarith))
  have h4 := markDW_chiSub_norm_le P S des HP hc hlam θ
  rw [hsplit]
  have hT : Real.sqrt (∑ ω,
        ‖(markDW_gt P S des HP.a HP.p θ + markDW_lt P S des HP.a HP.p θ +
          (markDW_eq P S des HP.a HP.p θ - markDW_chiSub P S des HP.a HP.p θ) +
          markDW_chiSub P S des HP.a HP.p θ) ω‖ ^ 2) ≤
      Real.sqrt (∑ ω, ‖markDW_gt P S des HP.a HP.p θ ω‖ ^ 2) +
        Real.sqrt (∑ ω, ‖markDW_lt P S des HP.a HP.p θ ω‖ ^ 2) +
        Real.sqrt (∑ ω,
          ‖(markDW_eq P S des HP.a HP.p θ - markDW_chiSub P S des HP.a HP.p θ) ω‖ ^ 2) +
        Real.sqrt (∑ ω, ‖markDW_chiSub P S des HP.a HP.p θ ω‖ ^ 2) :=
    (htri _ _).trans
      (add_le_add ((htri _ _).trans (add_le_add (htri _ _) le_rfl)) le_rfl)
  have hsum : (4 / cs.lam) * Real.sqrt (HP.p * HP.b) + (4 / cs.lam) * Real.sqrt (HP.p * HP.b) +
      (10 / cs.lam) * Real.sqrt (HP.p * HP.b) + (2550 / cs.lam) * Real.sqrt (HP.p * HP.b) ≤
      (2595 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
    have : (0 : ℝ) ≤ Real.sqrt (HP.p * HP.b) / cs.lam := by positivity
    have heq : (2595 / cs.lam) * Real.sqrt (HP.p * HP.b) -
        ((4 / cs.lam) * Real.sqrt (HP.p * HP.b) + (4 / cs.lam) * Real.sqrt (HP.p * HP.b) +
          (10 / cs.lam) * Real.sqrt (HP.p * HP.b) + (2550 / cs.lam) * Real.sqrt (HP.p * HP.b)) =
        27 * (Real.sqrt (HP.p * HP.b) / cs.lam) := by ring
    linarith
  exact hT.trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans hsum)

/-- **`derivW_le`** (plan name; `[H19]` (5)):
`‖𝒟_W v_first‖₂ ≤ (2595 / cs.lam) * √(p b)`. -/
theorem derivW_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768) :
    LC.L2 (LC.haar2 k) (markDW P S des HP.a HP.p) ≤
      (2595 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
  have hRHS : 0 ≤ (2595 / cs.lam) * Real.sqrt (HP.p * HP.b) := by positivity [cs.lam_pos]
  exact LC.L2_le_of_forall_le (LC.haar2 k) hRHS fun θ => by
    have h := derivW_pt_le P S des HP hc hlam θ
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq

/-- **Combined `[H19]` bound for any output-side unitary correction `U θ`** (consumer bridge for
`LAppLemma10`): `‖M_W w_first‖₂ + ‖𝒟_W v_first‖₂ ≤ (2600 / cs.lam) * √(p b)`. -/
theorem normW_le_of_unitary {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768)
    (U : LC.Theta2 k → CMatrix (Fin 2 × Fin D)) (hU : ∀ θ, (U θ)ᴴ * U θ = 1) :
    LC.L2 (LC.haar2 k) (fun θ =>
        weightedMarkTest P S des HP.a *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))) +
      LC.L2 (LC.haar2 k) (markDW P S des HP.a HP.p) ≤
      (2600 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  have h1 := outputW_le_div_lam_of_unitary P S des HP hL hlam U hU
  have h2 := derivW_le P S des HP hc hlam
  calc _ ≤ (5 / cs.lam) * Real.sqrt (HP.p * HP.b) + (2595 / cs.lam) * Real.sqrt (HP.p * HP.b) :=
        add_le_add h1 h2
    _ = (2600 / cs.lam) * Real.sqrt (HP.p * HP.b) := by ring

/-- **Combined `[H19]` bound on `LC.markW`**:
`‖M_W w_first‖₂ + ‖𝒟_W v_first‖₂ ≤ (2600 / cs.lam) * √(p b)`. -/
theorem normW_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 768) :
    LC.L2 (LC.haar2 k) (fun θ =>
        weightedMarkTest P S des HP.a *ᵥ LC.markW P S HP.p 0 0 0 θ) +
      LC.L2 (LC.haar2 k) (markDW P S des HP.a HP.p) ≤
      (2600 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
  let U : LC.Theta2 k → CMatrix (Fin 2 × Fin D) := fun θ =>
    (Matrix.single 0 0 1 : CMatrix (Fin 2)) ⊗ₖ (LC.markRot S θ + (1 - S.pathProj TC.Path.bot)) +
      (Matrix.single 1 1 1 : CMatrix (Fin 2)) ⊗ₖ (1 : CMatrix (Fin D))
  have hU : ∀ θ, (U θ)ᴴ * U θ = 1 := fun θ => by
    have hm := LC.markCorr_mem_unitaryGroup S θ
    have heq : LC.markCorr S θ = U θ ⊗ₖ (1 : CMatrix (LC.Ref k)) := rfl
    rw [heq] at hm
    have h1 : ((U θ)ᴴ * U θ) ⊗ₖ (1 : CMatrix (LC.Ref k)) = 1 := by
      have hm' := Matrix.mem_unitaryGroup_iff'.mp hm
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at hm'
      exact hm'
    ext i j
    have h0 := congrFun (congrFun h1 (i, (0, 0, 0))) (j, (0, 0, 0))
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h0
  exact normW_le_of_unitary P S des HP hc hlam U hU

end DerivBounds

end

end Indefinite.LApp
