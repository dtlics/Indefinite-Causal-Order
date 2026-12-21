import Indefinite.LBAvg
import ICO.BudgetContinuity

/-!
# Ordinary lower bounds (blueprint), part 7: continuity and integrability in the hidden bases

* `oracleMap_family_continuous`, `circuitState_continuous` : a circuit state depends continuously
  on Kraus families that depend continuously on a parameter
  (`ICO.BudgetContinuity.output_continuous`; the model for the box is
  `ICO.BudgetContinuity.hidden_continuous`);
* `basisProjection_continuous`, `promiseDephasingKraus_continuous`;
* `integrable_haar_of_continuous`, `integrable_haar_prod_of_continuous` : continuous functions on
  the compact unitary group (or a product of two copies) are Haar integrable
  (`Continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)`, as in
  `ICO.LudersPromise`);
* the three continuity statements used later.

Difficulty: easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

theorem oracleMap_family_continuous {Ω : Type} [TopologicalSpace Ω] {A M I : Type} [Fintype A]
    [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
    (K : Ω → I → CMatrix A) (hKc : ∀ i, Continuous (fun ω => K ω i)) :
    Continuous (fun x : Ω × CMatrix (A × M) =>
      ICO.AllChannelDilation.oracleMap (M := M) (K x.1) x.2) := by
  have hk : ∀ i, Continuous (fun x : Ω × CMatrix (A × M) =>
      Matrix.kronecker (K x.1 i) (1 : CMatrix M)) := by
    intro i
    apply continuous_matrix
    intro o j
    exact (((hKc i).comp continuous_fst).matrix_elem o.1 j.1).mul continuous_const
  change Continuous (fun x : Ω × CMatrix (A × M) =>
    ∑ i, Matrix.kronecker (K x.1 i) (1 : CMatrix M) * x.2 *
      (Matrix.kronecker (K x.1 i) (1 : CMatrix M)).conjTranspose)
  exact continuous_finsetSum _ (fun i _ =>
    ((hk i).matrix_mul continuous_snd).matrix_mul (hk i).matrix_conjTranspose)

theorem circuitState_continuous {Ω : Type} [TopologicalSpace Ω] {d q : ℕ} {M O : Type}
    [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] (tree : QTree (Fin d × M) O q PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : Ω → I → CMatrix (Fin d)) (KB : Ω → J → CMatrix (Fin d))
    (hKA : ∀ ω, ∑ i, (KA ω i)ᴴ * KA ω i = 1) (hKB : ∀ ω, ∑ j, (KB ω j)ᴴ * KB ω j = 1)
    (hKAc : ∀ i, Continuous (fun ω => KA ω i)) (hKBc : ∀ j, Continuous (fun ω => KB ω j)) :
    Continuous (fun ω => circuitState tree (KA ω) (KB ω) (hKA ω) (hKB ω)) := by
  have h := ICO.BudgetContinuity.output_continuous tree
    (fun ω => ICO.AllChannelDilation.oracleChannel (M := M) (KA ω) (hKA ω))
    (fun ω => ICO.AllChannelDilation.oracleChannel (M := M) (KB ω) (hKB ω))
    (oracleMap_family_continuous KA hKAc) (oracleMap_family_continuous KB hKBc)
    (fun _ => (1 : CMatrix PUnit)) continuous_const
  exact h

theorem basisProjection_continuous {n : Type} [Fintype n] [DecidableEq n] (i : n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ => basisProjection (U : CMatrix n) i) := by
  unfold basisProjection
  exact (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose

theorem promiseDephasingKraus_continuous {n : Type} [Fintype n] [DecidableEq n] (p : ℝ)
    (i : Option n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ => promiseDephasingKraus p (U : CMatrix n) i) := by
  cases i with
  | none =>
    show Continuous (fun _ : Matrix.unitaryGroup n ℂ => ((Real.sqrt (1 - p) : ℂ) • (1 : CMatrix n)))
    exact continuous_const
  | some j =>
    show Continuous (fun U : Matrix.unitaryGroup n ℂ =>
      (Real.sqrt p : ℂ) • basisProjection (U : CMatrix n) j)
    exact continuous_const.smul (basisProjection_continuous j)

theorem integrable_haar_of_continuous {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {E : Type} [NormedAddCommGroup E] {g : Matrix.unitaryGroup n ℂ → E} (hg : Continuous g) :
    Integrable g (unitaryHaarMeasure (a := n)) := by
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_haar_prod_of_continuous {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {E : Type} [NormedAddCommGroup E]
    {g : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ → E} (hg : Continuous g) :
    Integrable g ((unitaryHaarMeasure (a := n)).prod (unitaryHaarMeasure (a := n))) := by
  haveI : SecondCountableTopology (Matrix.unitaryGroup n ℂ) := by
    haveI : SecondCountableTopology (CMatrix n) := by
      change SecondCountableTopology (n → n → ℂ)
      infer_instance
    change SecondCountableTopology ({x // x ∈ (Matrix.unitaryGroup n ℂ : Set (CMatrix n))})
    infer_instance
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Specific

variable {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]

/-- The first box measures in the hidden basis, the second is fixed. -/
theorem continuous_circuitState_basis_left (tree : QTree (Fin d × M) O q PUnit) {J : Type}
    [Fintype J] [DecidableEq J] (N : J → CMatrix (Fin d)) (hN : ∑ j, (N j)ᴴ * N j = 1) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (basisProjection (U : CMatrix (Fin d))) N
        (hidden_basis_kraus_complete _ U.2.1 U.2.2) hN) := by
  exact circuitState_continuous tree
    (fun U : Matrix.unitaryGroup (Fin d) ℂ => basisProjection (U : CMatrix (Fin d)))
    (fun _ => N) (fun U => hidden_basis_kraus_complete _ U.2.1 U.2.2) (fun _ => hN)
    (fun i => basisProjection_continuous i) (fun _ => continuous_const)

/-- The first box is `E_{p,U}`, the second is fixed. -/
theorem continuous_circuitState_promise_left (tree : QTree (Fin d × M) O q PUnit) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {J : Type} [Fintype J] [DecidableEq J]
    (N : J → CMatrix (Fin d)) (hN : ∑ j, (N j)ᴴ * N j = 1) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (promiseDephasingKraus p (U : CMatrix (Fin d))) N
        (promiseDephasingKraus_complete hp U) hN) := by
  exact circuitState_continuous tree
    (fun U : Matrix.unitaryGroup (Fin d) ℂ => promiseDephasingKraus p (U : CMatrix (Fin d)))
    (fun _ => N) (fun U => promiseDephasingKraus_complete hp U) (fun _ => hN)
    (fun i => promiseDephasingKraus_continuous p i) (fun _ => continuous_const)

/-- The two boxes are `E_{p,U}` and `E_{p,V}`. -/
theorem continuous_circuitState_promise_pair (tree : QTree (Fin d × M) O q PUnit) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState tree (promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
        (promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp UV.1) (promiseDephasingKraus_complete hp UV.2)) := by
  exact circuitState_continuous tree
    (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      promiseDephasingKraus p (UV.1 : CMatrix (Fin d)))
    (fun UV : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
      promiseDephasingKraus p (UV.2 : CMatrix (Fin d)))
    (fun UV => promiseDephasingKraus_complete hp UV.1)
    (fun UV => promiseDephasingKraus_complete hp UV.2)
    (fun i => (promiseDephasingKraus_continuous p i).comp continuous_fst)
    (fun j => (promiseDephasingKraus_continuous p j).comp continuous_snd)

end Specific

end
end OLB
end Indefinite
