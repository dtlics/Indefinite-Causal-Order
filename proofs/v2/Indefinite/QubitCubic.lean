import Indefinite.SimulationEdges
import Indefinite.QCAssembly

/-!
# Proposition 8: the cubic bound on a qubit (Appendix A)

*For `d ≥ 2` and `q ≥ 1` the worst-case error of a `q`-call circuit is `Ω(q^{-3})` even for
identical channels of Kraus rank at most two, control `|+⟩` and a fixed Bell pair on two target
levels and an untouched reference.*

Circuits are the October trees (as in Theorem 1): `ICO.BudgetQueryTree.Tree (Fin d × M)
(Fin 2 × Fin d) q (Fin d)`, at most `q` calls in total, both boxes equal to the same channel with
Kraus operators `K : Fin 2 → CMatrix (Fin d)` (Kraus rank at most two), acting as `K ⊗ id_M`.
The target is the switch with control `|+⟩` (`plusSwitchChannel K K`).  The error is the trace
distance of the two outputs on the fixed input `bellPairInput d`: target levels `0, 1` maximally
entangled with a reference qubit that is left untouched (`⊗ id`).
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

/-- The input of Proposition 8: `(|0⟩_T|0⟩_R + |1⟩_T|1⟩_R)/√2` on target `Fin d` and reference
qubit `Fin 2`. -/
def bellPairInput (d : ℕ) (hd : 2 ≤ d) : State (Fin d × Fin 2) where
  matrix := Matrix.of fun x y =>
    if (x.1 : ℕ) = (x.2 : ℕ) ∧ (y.1 : ℕ) = (y.2 : ℕ) then (1 / 2 : ℂ) else 0
  pos := qcBellMatrix_posSemidef d
  trace_eq_one := qcBellMatrix_trace hd

/-- **Proposition 8.**  There is an absolute constant `c > 0` such that every circuit with at most
`q ≥ 1` calls fails, for some channel of Kraus rank at most two used in both slots, to reproduce
the switch with control `|+⟩` on the Bell-pair input to trace distance better than `c/q³`. -/
theorem qubit_cubic_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d), 1 ≤ q →
        ∀ tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d),
          ∃ (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1),
            c / (q : ℝ) ^ 3 ≤
              (((tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) K hK)
                    (ICO.AllChannelDilation.oracleChannel (M := M) K hK)).prod
                  (Channel.idChannel (Fin 2))).applyState (bellPairInput d hd)).normalizedTraceDistance
                (((plusSwitchChannel K K hK hK).prod (Channel.idChannel (Fin 2))).applyState
                  (bellPairInput d hd)) := by
  obtain ⟨c, hc, h⟩ := qc_main
  refine ⟨c, hc, ?_⟩
  intro M _ _ d q hd hq tree
  obtain ⟨K, hK, hle⟩ := h hd hq tree
  exact ⟨K, hK, hle⟩

end
end Indefinite
