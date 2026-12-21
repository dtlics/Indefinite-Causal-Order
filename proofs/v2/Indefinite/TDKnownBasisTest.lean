import Indefinite.TDKnownBasisTestA

/-!
# Tier D, gap TD-07: with a known basis, testing takes `O(1/p)` calls (Section 6)

Paper: `sections/discussion.tex:13-14` (Section 6, Discussion): "Knowing the dephasing basis would
also make testing easy. We could send a basis state repeatedly and check whether it ever changes."

**Gap id.** TD-07 (coverage review, "Module `TDKnownBasisTest`").

**Reading of the claim.**
* "Testing" is the task of Theorem 3 (`thm:c6`, `intro.tex:135-140`): tell the fixed-basis device
  `E_{p,U} = (1-p) id + p Δ_U` (`promiseDephasing p U`) from the depolarizing device
  `M_p = (1-p) id + p Λ` (`promiseDepolarizing p`), eq. (promise) at `noise.tex:52-55`, "with
  success probability at least `2/3` on every instance".  Standing assumptions of that setting:
  `d ≥ 2` and a known `0 < p ≤ 1`.  The device may be given by any Kraus family of its channel.
* "Knowing the dephasing basis": the circuit may depend on `U` (and on the known `p`).
* "Easy": an ordinary circuit (no switch) with `O(1/p)` calls, as for the switch test of
  Theorem 3, against `Ω(√d/p)` calls without the basis (Theorem 3, ordinary part; the next
  sentences of the paragraph recall the `O(√d log d/p)` test of Proposition 13).  `O(1/p)` is
  read as: a constant `C > 0`, uniform in `d`, `p` and `U`, and at most `C/p` calls; the number
  of calls is chosen before the basis `U` (only the circuit depends on `U`).
* Circuits are the ones of `OrdinaryCircuit` (`acceptProbability`; answer `true` = "dephasing");
  both boxes of the tree are the device.

**Main declarations.**
* `knownBasisTree U i₀ q` (in `TDKnownBasisTestA`): the circuit of the second sentence: prepare
  `|u_{i₀}⟩`, then `q` times "call the device, measure in the basis `U`", answer "depolarizing" at
  the first change.
* `knownBasisTree_accept_dephasing`: on `E_{p,U}` it answers "dephasing" with probability `1`.
* `knownBasisTree_accept_depolarizing`: on `M_p` it answers "dephasing" with probability exactly
  `(1 - p(d-1)/(d+1))^q`.
* `knownBasis_calls_le`, `knownBasis_survival_le`: for `q = ⌈6/p⌉`, `q ≤ 7/p` and, if `d ≥ 2`,
  `(1 - p(d-1)/(d+1))^q ≤ 1/3`.
* `known_basis_test` (TD-07): the `O(1/p)` statement (proved here from the four results above,
  with `C = 7`).
* `known_basis_test_kraus` (TD-07): the same for the Kraus families `promiseDephasingKraus`,
  `promiseDepolarizingKraus` of `NoiseModels` (the form of the audit sketch; proved here from
  `known_basis_test`).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace TD

noncomputable section

variable {d : ℕ}

/-- **The known-basis test never rejects dephasing.**  On the fixed-basis device `E_{p,U}`, given
by any Kraus family `K` of its channel, the circuit `knownBasisTree U i₀ q` answers "dephasing"
(`true`) with probability `1`, for every number of calls `q`, every basis index `i₀` and every real
`p`: the device preserves every basis state (`promiseDephasing_basis`), so the measurement after
each call never sees a change.

Paper: `discussion.tex:14`, "We could send a basis state repeatedly and check whether it ever
changes."; `noise.tex:56`, "The first channel preserves every `|u_i⟩`." -/
theorem knownBasisTree_accept_dephasing (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d) (q : ℕ)
    (p : ℝ) {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1)
    (hKE : MatrixMap.ofKraus K = promiseDephasing p (U : CMatrix (Fin d))) :
    acceptProbability (knownBasisTree U i₀ q) K K hK hK = 1 := by
  have hr := kb_deph_sandwich U i₀ p
  rw [← hKE] at hr
  unfold acceptProbability
  rw [kb_tree_accept U i₀ K hK 1 hr q, one_pow, Complex.one_re]

/-- **The known-basis test against depolarizing noise.**  On the depolarizing device `M_p`, given
by any Kraus family `K` of its channel, the circuit `knownBasisTree U i₀ q` answers "dephasing"
(`true`) with probability exactly `(1 - p(d-1)/(d+1))^q`, for every `q`, every basis `U`, every
basis index `i₀` and every real `p`: a call replaces the state by `I/d` with probability
`pd/(d+1)` (`promiseDepolarizing_eq`), so the measurement after it sees a change with probability
`p(d-1)/(d+1)`, and after an unchanged outcome the register is again `|u_{i₀}⟩`.

Paper: `discussion.tex:14`, "We could send a basis state repeatedly and check whether it ever
changes."; `noise.tex:56-57`, "The second replaces the input by `I/d` with probability
`pd/(d+1)`." -/
theorem knownBasisTree_accept_depolarizing (U : Matrix.unitaryGroup (Fin d) ℂ) (i₀ : Fin d)
    (q : ℕ) (p : ℝ) {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hKM : MatrixMap.ofKraus K = promiseDepolarizing p) :
    acceptProbability (knownBasisTree U i₀ q) K K hK hK =
      (1 - p * ((d : ℝ) - 1) / ((d : ℝ) + 1)) ^ q := by
  have hr := kb_depol_sandwich U i₀ p
  rw [← hKM] at hr
  unfold acceptProbability
  rw [kb_tree_accept U i₀ K hK _ hr q, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The number of calls.**  For `0 < p ≤ 1`, `⌈6/p⌉ ≤ 7/p`: the test with `⌈6/p⌉` calls uses
`O(1/p)` calls, with constant `7`.

Paper: `discussion.tex:13`, "Knowing the dephasing basis would also make testing easy." (read as
`O(1/p)` calls). -/
theorem knownBasis_calls_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ((⌈6 / p⌉₊ : ℕ) : ℝ) ≤ 7 / p := by
  have hp' : (0 : ℝ) ≤ 6 / p := by positivity
  have hceil : ((⌈6 / p⌉₊ : ℕ) : ℝ) < 6 / p + 1 := Nat.ceil_lt_add_one hp'
  have h1p : 1 ≤ 1 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have h7 : 7 / p = 6 / p + 1 / p := by ring
  linarith

/-- **Depolarization is seen with probability at least `2/3`.**  For `d ≥ 2` and `0 < p ≤ 1` a call
of `M_p` changes the basis state with probability `p(d-1)/(d+1) ≥ p/3`, so the state survives
`⌈6/p⌉` calls (with a measurement after each) with probability
`(1 - p(d-1)/(d+1))^⌈6/p⌉ ≤ 1/3`.

Paper: `discussion.tex:13-14`, "Knowing the dephasing basis would also make testing easy. We could
send a basis state repeatedly and check whether it ever changes." -/
theorem knownBasis_survival_le (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - p * ((d : ℝ) - 1) / ((d : ℝ) + 1)) ^ ⌈6 / p⌉₊ ≤ 1 / 3 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hx_lo : p / 3 ≤ p * ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd1]
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hd')]
  have hx_hi : p * ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one₀ hd1]
    nlinarith [mul_le_mul_of_nonneg_right hp1 (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith)]
  have h0 : 0 ≤ 1 - p * ((d : ℝ) - 1) / ((d : ℝ) + 1) := by linarith
  have h1 : 1 - p * ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ Real.exp (-(p / 3)) := by
    have := Real.add_one_le_exp (-(p / 3))
    linarith
  have hN : 6 / p ≤ (⌈6 / p⌉₊ : ℝ) := Nat.le_ceil _
  have hpN : 2 ≤ p / 3 * (⌈6 / p⌉₊ : ℝ) := by
    rw [div_le_iff₀ hp0] at hN
    linarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  calc (1 - p * ((d : ℝ) - 1) / ((d : ℝ) + 1)) ^ ⌈6 / p⌉₊
      ≤ Real.exp (-(p / 3)) ^ ⌈6 / p⌉₊ := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-(p / 3 * (⌈6 / p⌉₊ : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3

/-- **TD-07: with a known basis, an ordinary circuit tests dephasing against depolarizing noise
with `O(1/p)` calls.**

Paper: `discussion.tex:13-14`, "Knowing the dephasing basis would also make testing easy. We could
send a basis state repeatedly and check whether it ever changes."

Formal reading: there is a constant `C > 0` such that for every `d ≥ 2` and every `0 < p ≤ 1`
(the setting of Theorem 3, `thm:c6`) there is a number of calls `q ≤ C/p` such that for every
basis `U` some ordinary circuit (trivial input, a workspace `M`, at most `q` calls on every path,
adaptive instruments, a classical answer with `true` = "dephasing") answers `true` with
probability at least `2/3` on the fixed-basis device `E_{p,U}` and with probability at most `1/3`
on the depolarizing device `M_p`, whatever Kraus family realizes the device ("success probability
at least `2/3` on every instance", `intro.tex:136-137`).  The circuit may depend on the known `U`
and `p`; `C` is uniform in `d`, `p` and `U`, and the number of calls `q` is chosen before `U`.
The proof takes `C = 7`, `q = ⌈6/p⌉` and the circuit `knownBasisTree U 0 q` of the second
sentence. -/
theorem known_basis_test :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (p : ℝ), 0 < p → p ≤ 1 →
      ∃ q : ℕ, (q : ℝ) ≤ C / p ∧
        ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
            (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
            (∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
                (hK : ∑ i, (K i)ᴴ * K i = 1),
                MatrixMap.ofKraus K = promiseDephasing p (U : CMatrix (Fin d)) →
                  2 / 3 ≤ acceptProbability tree K K hK hK) ∧
            (∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
                (hK : ∑ i, (K i)ᴴ * K i = 1),
                MatrixMap.ofKraus K = promiseDepolarizing p →
                  acceptProbability tree K K hK hK ≤ 1 / 3) := by
  refine ⟨7, by norm_num, ?_⟩
  intro d hd p hp0 hp1
  have hd0 : 0 < d := by omega
  refine ⟨⌈6 / p⌉₊, knownBasis_calls_le hp0 hp1, ?_⟩
  intro U
  refine ⟨Unit, inferInstance, inferInstance, knownBasisTree U ⟨0, hd0⟩ ⌈6 / p⌉₊, ?_, ?_⟩
  · intro I _ _ K hK hKE
    exact (by norm_num : (2 : ℝ) / 3 ≤ 1).trans
      (knownBasisTree_accept_dephasing U ⟨0, hd0⟩ ⌈6 / p⌉₊ p K hK hKE).symm.le
  · intro I _ _ K hK hKM
    exact (knownBasisTree_accept_depolarizing U ⟨0, hd0⟩ ⌈6 / p⌉₊ p K hK hKM).le.trans
      (knownBasis_survival_le hd hp0 hp1)

/-- **TD-07 for the Kraus families of `NoiseModels`.**  The specialization of `known_basis_test`
to the Kraus families `promiseDephasingKraus p U` (`√(1-p) I` and `√p P_i`) and
`promiseDepolarizingKraus p` of the two devices of eq. (promise) (`noise.tex:52-56`); this is the
form of the audit sketch.  It shows that the Kraus premises of `known_basis_test` are met for
every `d ≥ 2`, `0 < p ≤ 1` and `U` (the binder `NeZero d`, implied by `2 ≤ d`, only provides the
instance `Nonempty (Fin d)` used by `promiseDepolarizingKraus`).

Paper: `discussion.tex:13-14`, "Knowing the dephasing basis would also make testing easy. We could
send a basis state repeatedly and check whether it ever changes." -/
theorem known_basis_test_kraus :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1),
      0 < p → ∃ q : ℕ, (q : ℝ) ≤ C / p ∧
        ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
            (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
            2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
              (promiseDephasingKraus p (U : CMatrix (Fin d)))
              (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U) ∧
            acceptProbability tree (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) ≤
                1 / 3 := by
  obtain ⟨C, hC, h⟩ := known_basis_test
  refine ⟨C, hC, ?_⟩
  intro d _ hd p hp hp0
  obtain ⟨q, hq, hU⟩ := h d hd p hp0 hp.2
  refine ⟨q, hq, fun U => ?_⟩
  obtain ⟨M, hM, hMd, tree, hE, hMp⟩ := hU U
  exact ⟨M, hM, hMd, tree, hE _ _ (ofKraus_promiseDephasingKraus hp _),
    hMp _ _ (ofKraus_promiseDepolarizingKraus hp)⟩

end
end TD
end Indefinite
