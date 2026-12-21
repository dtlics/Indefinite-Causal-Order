import Indefinite.NoiseModels
import ICO.BudgetQueryTree
import ICO.AllChannelDilation

/-!
# Ordinary circuits with a classical answer (shared vocabulary for Section 5 and Appendix I)

Circuits are the October query trees `ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit`: trivial
input, workspace `M`, at most `q` calls on every path (`q` is a budget: a branch may stop early),
interleaved with arbitrary channels and instruments (adaptive classical branching).  A call to
the first (second) box applies `K ⊗ id_M` for the Kraus family `K` of that box.

* `circuitState tree KA KB` : the final state on `O`;
* `acceptProbability tree KA KB` : for `O = Bool`, the probability of the answer `true`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
noncomputable section

/-- The final state of a circuit with trivial input whose first box has Kraus family `KA` and
whose second box has Kraus family `KB`. -/
def circuitState {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) : CMatrix O :=
  (tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA)
    (ICO.AllChannelDilation.oracleChannel (M := M) KB hKB)).map 1

/-- The probability that the circuit outputs `true`. -/
def acceptProbability {d q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) Bool q PUnit)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (KA : I → CMatrix (Fin d)) (KB : J → CMatrix (Fin d))
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) : ℝ :=
  (circuitState tree KA KB hKA hKB true true).re

end
end Indefinite
