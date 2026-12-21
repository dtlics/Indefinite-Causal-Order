import Indefinite.SimulationEdges
import Indefinite.TCFinal

/-!
# Theorems 2, 5 and 6: the query cost of simulating the switch

An *ordinary circuit* is an October query tree `ICO.BudgetQueryTree.Tree (Fin d × M) O q B`
(arbitrary known operations, unrestricted memory `M`, adaptive choice of the next box; budget `q`
= at most `q` calls on every path).  `QC[A,B]` is `tree.channel` with the first box `A ⊗ id_M` and
the second box `B ⊗ id_M`.  The error is the half diamond norm `½‖QC[A,B] - SW[A,B]‖_◇`
(`Channel.diamondTraceDistance`), the supremum over all channels `A`, `B` on `ℂ^d` (Kraus families
over arbitrary finite index types).

* Theorem 2: `Q_ε(d) = Θ(d²/ε^{1/3})` for `d ≥ 2`, `0 < ε < 1/2` (`simulation_upper_bound`,
  `simulation_lower_bound`; the lower bound even for `A = B` and control `|+⟩`:
  `simulation_lower_bound_plus`).
* Theorem 5: three batches `A^{⊗m} → B^{⊗N} → A^{⊗m}` of parallel calls, `N ≥ m ≥ d²`, error
  `O(a_A a_B²)` with `a_A = d²/m`, `a_B = d²/N` (`three_batch_simulation`).
* Theorem 6: separate budgets `M_A ≤ M_B`: optimal error
  `Θ(min{1, d²/M_A} min{1, d²/M_B}²)` (`separate_budgets_upper`, `separate_budgets_lower`).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

/-- The largest number of calls to box `b` (`false` = first box `A`, `true` = second box `B`) on
a path of the tree. -/
def boxCalls {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O] (b : Bool)
    {q : ℕ} {B : Type} [Fintype B] [DecidableEq B] (tree : ICO.BudgetQueryTree.Tree H O q B) : ℕ := by
  induction tree with
  | stop _ => exact 0
  | query b' _ ih => exact (if b' = b then 1 else 0) + ih
  | node _ _ ih => exact Finset.univ.sup ih

/-- `½‖QC[A,B] - SW[A,B]‖_◇` for a circuit that receives the control and the target. -/
def simulationError {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) : ℝ :=
  (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
      (ICO.AllChannelDilation.oracleChannel (M := M) B hB)).diamondTraceDistance
    (fullSwitchChannel A B hA hB)

/-- **Theorem 2, upper bound.**  `O(d²/ε^{1/3})` calls suffice for every pair `A, B`. -/
theorem simulation_upper_bound :
    ∃ C : ℝ, ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        (q : ℝ) ≤ C * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε := by
  exact TC.simulation_upper_bound'

/-- **Theorem 2, lower bound.**  For `ε` a fixed distance `δ` below `1/2`, every circuit with
worst-case error at most `ε` makes `Ω(d²/ε^{1/3})` calls. -/
theorem simulation_lower_bound :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 / 2 - δ → ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q := by
  exact TC.simulation_lower_bound'

/-- **Theorem 2, lower bound for `A = B` and control `|+⟩`.**  The circuit receives only the
target, both boxes are the same channel, and it is compared with the switch with control `|+⟩`. -/
theorem simulation_lower_bound_plus :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ε ≤ 1 / 2 - δ → ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)),
        (∀ {I : Type} [Fintype I] [DecidableEq I] (A : I → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1),
          (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
              (ICO.AllChannelDilation.oracleChannel (M := M) A hA)).diamondTraceDistance
            (plusSwitchChannel A A hA hA) ≤ ε) →
        c * (d : ℝ) ^ 2 / ε ^ ((1 : ℝ) / 3) ≤ q := by
  exact TC.simulation_lower_bound_plus'

/-- `ℓ` qubits: at fixed `0 < ε < 1/2` the cost is `Θ(4^ℓ)` (a corollary of Theorem 2). -/
theorem qubits_query_cost (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
      (∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
          (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ ℓ) × M) (Fin 2 × Fin (2 ^ ℓ)) q
            (Fin 2 × Fin (2 ^ ℓ))),
          (q : ℝ) ≤ C * 4 ^ ℓ ∧
          ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (A : I → CMatrix (Fin (2 ^ ℓ))) (B : J → CMatrix (Fin (2 ^ ℓ)))
            (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
            simulationError tree A B hA hB ≤ ε) ∧
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin (2 ^ ℓ) × M) (Fin 2 × Fin (2 ^ ℓ)) q
          (Fin 2 × Fin (2 ^ ℓ))),
        (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin (2 ^ ℓ))) (B : J → CMatrix (Fin (2 ^ ℓ)))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤ ε) →
        c * 4 ^ ℓ ≤ q := by
  obtain ⟨C, hC⟩ := TC.qubits_upper' ε hε0 hε1
  obtain ⟨c, hc, hlow⟩ := TC.qubits_lower' ε hε0 hε1
  exact ⟨c, C, hc, fun ℓ hℓ => ⟨hC ℓ hℓ, hlow ℓ hℓ⟩⟩

/-! ### Theorem 5: three batches of parallel calls -/

/-- `A_{i_1} ⊗ ⋯ ⊗ A_{i_k}` on `k` registers. -/
def piKraus {d k : ℕ} {I : Type} (A : I → CMatrix (Fin d)) (i : Fin k → I) :
    CMatrix (Fin k → Fin d) :=
  Matrix.of fun x y => ∏ s, A (i s) (x s) (y s)

theorem piKraus_complete {d k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i : Fin k → I, (piKraus A i)ᴴ * piKraus A i = 1 := by
  exact TC.piKraus_complete A hA

theorem batchKraus_complete {d k : ℕ} {I W : Type} [Fintype I] [DecidableEq I] [Fintype W]
    [DecidableEq W] (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i : Fin k → I, (piKraus A i ⊗ₖ (1 : CMatrix W))ᴴ * (piKraus A i ⊗ₖ (1 : CMatrix W)) = 1 := by
  exact TC.batchKraus_complete A hA

/-- `k` parallel calls to `A`, one on each of `k` registers, next to a workspace `W`. -/
def batch {d : ℕ} (k : ℕ) (W : Type) [Fintype W] [DecidableEq W] {I : Type} [Fintype I]
    [DecidableEq I] (A : I → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    Channel ((Fin k → Fin d) × W) ((Fin k → Fin d) × W) :=
  ICO.EmbeddingChannels.krausChannel (fun i : Fin k → I => piKraus A i ⊗ₖ (1 : CMatrix W))
    (batchKraus_complete A hA)

/-- An ordinary circuit with the fixed schedule `A^{⊗m} → B^{⊗N} → A^{⊗m}`: known channels
before, between and after three batches of parallel calls. -/
structure ThreeBatch (d m N : ℕ) where
  W₁ : Type
  W₂ : Type
  W₃ : Type
  [fintype₁ : Fintype W₁]
  [fintype₂ : Fintype W₂]
  [fintype₃ : Fintype W₃]
  [decEq₁ : DecidableEq W₁]
  [decEq₂ : DecidableEq W₂]
  [decEq₃ : DecidableEq W₃]
  enc : Channel (Fin 2 × Fin d) ((Fin m → Fin d) × W₁)
  mid₁ : Channel ((Fin m → Fin d) × W₁) ((Fin N → Fin d) × W₂)
  mid₂ : Channel ((Fin N → Fin d) × W₂) ((Fin m → Fin d) × W₃)
  dec : Channel ((Fin m → Fin d) × W₃) (Fin 2 × Fin d)

attribute [instance] ThreeBatch.fintype₁ ThreeBatch.fintype₂ ThreeBatch.fintype₃
  ThreeBatch.decEq₁ ThreeBatch.decEq₂ ThreeBatch.decEq₃

/-- `QC[A,B]` for a three-batch circuit. -/
def ThreeBatch.channel {d m N : ℕ} (circ : ThreeBatch d m N) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    Channel (Fin 2 × Fin d) (Fin 2 × Fin d) :=
  circ.dec.comp ((batch m circ.W₃ A hA).comp (circ.mid₂.comp ((batch N circ.W₂ B hB).comp
    (circ.mid₁.comp ((batch m circ.W₁ A hA).comp circ.enc)))))

/-- **Theorem 5.**  For `N ≥ m ≥ d²` a three-batch circuit simulates `SW[A,B]` for every `A, B`
with error `O(a_A a_B²)`, `a_A = d²/m`, `a_B = d²/N`. -/
theorem three_batch_simulation :
    ∃ C : ℝ, ∀ (d m N : ℕ) [NeZero d], 2 ≤ d → d ^ 2 ≤ m → m ≤ N →
      ∃ circ : ThreeBatch d m N,
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          (circ.channel A B hA hB).diamondTraceDistance (fullSwitchChannel A B hA hB) ≤
            C * ((d : ℝ) ^ 2 / m) * ((d : ℝ) ^ 2 / N) ^ 2 := by
  obtain ⟨C, hC⟩ := TC.three_batch_simulation'
  refine ⟨C, ?_⟩
  intro d m N _ hd hm hN
  obtain ⟨circ, hcirc⟩ := hC d m N hd hm hN
  exact ⟨⟨circ.W₁, circ.W₂, circ.W₃, circ.enc, circ.mid₁, circ.mid₂, circ.dec⟩,
    fun A B hA hB => hcirc A B hA hB⟩

/-- A three-batch circuit is an ordinary circuit with `2m + N` calls. -/
theorem ThreeBatch.exists_tree {d m N : ℕ} [NeZero d] (circ : ThreeBatch d m N) :
    ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
      (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) (2 * m + N) (Fin 2 × Fin d)),
      boxCalls false tree ≤ 2 * m ∧ boxCalls true tree ≤ N ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) A hA)
          (ICO.AllChannelDilation.oracleChannel (M := M) B hB)) = circ.channel A B hA hB := by
  exact TC.exists_tree ⟨circ.W₁, circ.W₂, circ.W₃, circ.enc, circ.mid₁, circ.mid₂, circ.dec⟩

/-! ### Theorem 6: separate budgets -/

/-- **Theorem 6, upper bound.** -/
theorem separate_budgets_upper :
    ∃ C : ℝ, ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∃ (q : ℕ) (M : Type) (_ : Fintype M) (_ : DecidableEq M)
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        boxCalls false tree ≤ MA ∧ boxCalls true tree ≤ MB ∧
        ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          simulationError tree A B hA hB ≤
            C * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 := by
  exact TC.separate_budgets_upper'

/-- **Theorem 6, lower bound.** -/
theorem separate_budgets_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (d MA MB : ℕ) [NeZero d], 2 ≤ d → 1 ≤ MA → MA ≤ MB →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)),
        boxCalls false tree ≤ MA → boxCalls true tree ≤ MB →
        ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
          (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d))
          (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
          c * min 1 ((d : ℝ) ^ 2 / MA) * (min 1 ((d : ℝ) ^ 2 / MB)) ^ 2 ≤
            simulationError tree A B hA hB := by
  exact TC.separate_budgets_lower'

end
end Indefinite
