import Indefinite.HiddenMeasurement
import Indefinite.TwoDevices
import Indefinite.LBCoin
import Indefinite.LBNumeric

/-!
# The ordinary lower bounds of Theorem 3 and Appendix I

* `ordinary_lower_bound` (Theorem 3, ordinary part): an ordinary circuit that tells the
  fixed-basis devices `E_{p,U}` (every `U`) from the depolarizing device `M_p` with success
  probability at least `2/3` on every instance makes `Ω(√d/p)` device calls.
* `two_device_lower_bound` (Appendix I): an ordinary circuit with access to two devices measuring
  in fixed bases `U` and `V` (each with probability `p`) that tells `MED²(U,V) = 0` from
  `MED²(U,V) ≥ 1/4` with success probability at least `2/3` makes `Ω(√d/p)` calls.
* `coin_mixture_lower_bound` (Appendix I): the same for a single device that chooses one of the
  two devices by a fresh fair coin at each call, distinguishing mean squared disturbance zero from
  at least `1/8`.

The answer `true` means "common/fixed basis".  The devices are given by the explicit Kraus
families of `NoiseModels` (the acceptance probability only depends on the channels).
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite
noncomputable section

/-- **Theorem 3, ordinary part.** -/
theorem ordinary_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
        (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U)) →
        acceptProbability tree (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) ≤ 1 / 3 →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨C, hC, hcore⟩ := OLB.ordinary_core
  refine ⟨1 / (3 * (C + 1)), OLB.lower_const_pos hC (by norm_num), ?_⟩
  intro d _ hd p hp hp0 q M _ _ tree hyes hno
  exact OLB.lower_from_gap hp0 (Nat.pos_of_ne_zero (NeZero.ne d)) hC
    (hcore d p hp tree hyes hno)

/-- **Two measurement devices (Appendix I).**  The first box measures in the fixed basis `U`, the
second in the fixed basis `V`, each with probability `p`. -/
theorem two_device_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ, med2 (U : CMatrix (Fin d)) V = 0 →
          2 / 3 ≤ acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)) →
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ, 1 / 4 ≤ med2 (U : CMatrix (Fin d)) V →
          acceptProbability tree (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V) ≤ 1 / 3) →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨C, hC, hcore⟩ := OLB.two_device_core
  refine ⟨1 / (72 * (C + 1)), OLB.lower_const_pos hC (by norm_num), ?_⟩
  intro d _ hd p hp hp0 q M _ _ tree hyes hno
  obtain ⟨h1, h2⟩ := hcore d hd p hp tree hyes hno
  exact OLB.lower_from_two hd hp0 hC h1 h2

/-- Kraus operators of the coin mixture: with probability `p` measure in the basis `U` or `V`,
chosen by a fair coin; otherwise do nothing. -/
def coinMixtureKraus {n : Type} [Fintype n] [DecidableEq n] (p : ℝ) (U V : Matrix n n ℂ) :
    Option (Bool × n) → Matrix n n ℂ :=
  ICO.OracleLift.mixtureKraus p
    (fun bi : Bool × n => ((Real.sqrt 2)⁻¹ : ℂ) • basisProjection (if bi.1 then U else V) bi.2)

theorem coinMixtureKraus_complete {n : Type} [Fintype n] [DecidableEq n] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (U V : Matrix.unitaryGroup n ℂ) :
    ∑ i, (coinMixtureKraus p (U : Matrix n n ℂ) V i)ᴴ * coinMixtureKraus p (U : Matrix n n ℂ) V i
      = 1 := by
  exact OLB.coinMixture_complete hp U V

/-- The coin mixture is `(1-p) id + p A` with `A = (Δ_U + Δ_V)/2`. -/
theorem ofKraus_coinMixtureKraus {n : Type} [Fintype n] [DecidableEq n] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (U V : Matrix.unitaryGroup n ℂ) :
    MatrixMap.ofKraus (coinMixtureKraus p (U : Matrix n n ℂ) V) =
      (1 - p) • LinearMap.id +
        p • ((1 / 2 : ℝ) • (dephasing (U : Matrix n n ℂ) + dephasing (V : Matrix n n ℂ))) := by
  exact OLB.ofKraus_coinMixture hp U V

/-- **A single device choosing between two fixed bases (Appendix I).**  Distinguishing mean
squared disturbance `S(A,A) = 0` from `S(A,A) ≥ 1/8`, `A = (Δ_U + Δ_V)/2`, takes `Ω(√d/p)` calls. -/
theorem coin_mixture_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit),
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          visibility ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d))))
              ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d)))) = 0 →
          2 / 3 ≤ acceptProbability tree (coinMixtureKraus p (U : CMatrix (Fin d)) V)
            (coinMixtureKraus p (U : CMatrix (Fin d)) V)
            (coinMixtureKraus_complete hp U V) (coinMixtureKraus_complete hp U V)) →
        (∀ U V : Matrix.unitaryGroup (Fin d) ℂ,
          1 / 8 ≤ visibility
              ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d))))
              ((1 / 2 : ℝ) • (dephasing (U : CMatrix (Fin d)) + dephasing (V : CMatrix (Fin d)))) →
          acceptProbability tree (coinMixtureKraus p (U : CMatrix (Fin d)) V)
            (coinMixtureKraus p (U : CMatrix (Fin d)) V)
            (coinMixtureKraus_complete hp U V) (coinMixtureKraus_complete hp U V) ≤ 1 / 3) →
        c * Real.sqrt d / p ≤ q := by
  obtain ⟨C, hC, hcore⟩ := OLB.coin_core
  refine ⟨1 / (72 * (C + 1)), OLB.lower_const_pos hC (by norm_num), ?_⟩
  intro d _ hd p hp hp0 q M _ _ tree hyes hno
  obtain ⟨h1, h2⟩ := hcore d hd p hp tree (fun U V => coinMixtureKraus p (U : CMatrix (Fin d)) V)
    (fun U V => coinMixtureKraus_complete hp U V) (fun U V => ofKraus_coinMixtureKraus hp U V)
    hyes hno
  exact OLB.lower_from_two hd hp0 hC h1 h2

end
end Indefinite
