import Indefinite.LBExpand
import Indefinite.LBTreeMaps

/-!
# Ordinary lower bounds (blueprint), part 3: the boxes `K ⊗ id_M` and the circuit state

A call to a box with Kraus family `K` applies `ICO.AllChannelDilation.oracleMap K`, the Kraus map
of `K i ⊗ 1_M`; by `ICO.OracleLift.oracleMap_lift` this is `liftMap (ofKraus K)`, and `liftMap`
is linear (`ICO.OracleLift.liftLinear`) with `liftMap id = id` (`ICO.OracleLift.liftMap_id`).
Hence affine relations between Kraus maps transfer to the boxes (the model proof is
`ICO.OracleLift.mixture_oracleMap`).  With `LBTree`/`LBTreeMaps` this gives the corresponding
statements for `circuitState`.

Difficulty: easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite
namespace OLB
noncomputable section

/-! ### The boxes -/

section OracleMaps

variable {A M I J J' : Type} [Fintype A] [Fintype M] [Fintype I] [Fintype J] [Fintype J']
  [DecidableEq A] [DecidableEq M] [DecidableEq I] [DecidableEq J] [DecidableEq J']

theorem oracleMap_congr {K : I → CMatrix A} {L : J → CMatrix A}
    (h : MatrixMap.ofKraus K = MatrixMap.ofKraus L) :
    ICO.AllChannelDilation.oracleMap (M := M) K = ICO.AllChannelDilation.oracleMap (M := M) L := by
  rw [ICO.OracleLift.oracleMap_lift, ICO.OracleLift.oracleMap_lift, h]

/-- A box `(1-p) id + p Φ` on the query register is `(1-p) id + p (Φ ⊗ id_M)`. -/
theorem oracleMap_affine {p : ℝ} {K : I → CMatrix A} {L : J → CMatrix A}
    (h : MatrixMap.ofKraus K = (1 - p) • LinearMap.id + p • MatrixMap.ofKraus L) :
    ICO.AllChannelDilation.oracleMap (M := M) K =
      (1 - p) • LinearMap.id + p • ICO.AllChannelDilation.oracleMap (M := M) L := by
  rw [ICO.OracleLift.oracleMap_lift, h, ICO.OracleLift.oracleMap_lift]
  change ((ICO.OracleLift.liftLinear (M := M)).restrictScalars ℝ)
    ((1 - p) • (LinearMap.id : MatrixMap A A) + p • MatrixMap.ofKraus L) = _
  rw [map_add, map_smul, map_smul]
  change (1 - p) • ICO.OracleLift.liftMap (M := M) (LinearMap.id : MatrixMap A A) +
    p • ICO.OracleLift.liftMap (M := M) (MatrixMap.ofKraus L) = _
  rw [ICO.OracleLift.liftMap_id]

/-- A box `(1-r) Φ + r Ψ` on the query register is `(1-r) (Φ ⊗ id_M) + r (Ψ ⊗ id_M)`. -/
theorem oracleMap_mix {r : ℝ} {K : I → CMatrix A} {L : J → CMatrix A} {L' : J' → CMatrix A}
    (h : MatrixMap.ofKraus K = (1 - r) • MatrixMap.ofKraus L + r • MatrixMap.ofKraus L') :
    ICO.AllChannelDilation.oracleMap (M := M) K =
      (1 - r) • ICO.AllChannelDilation.oracleMap (M := M) L +
        r • ICO.AllChannelDilation.oracleMap (M := M) L' := by
  rw [ICO.OracleLift.oracleMap_lift, h, ICO.OracleLift.oracleMap_lift,
    ICO.OracleLift.oracleMap_lift]
  change ((ICO.OracleLift.liftLinear (M := M)).restrictScalars ℝ)
    ((1 - r) • MatrixMap.ofKraus L + r • MatrixMap.ofKraus L') = _
  rw [map_add, map_smul, map_smul]
  rfl

end OracleMaps

/-! ### The circuit state -/

section Circuit

variable {d q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [DecidableEq I]
  [DecidableEq J] [DecidableEq I'] [DecidableEq J']

/-- The circuit state only depends on the channels of the two boxes. -/
theorem circuitState_congr (tree : QTree (Fin d × M) O q PUnit)
    {KA : I → CMatrix (Fin d)} {KB : J → CMatrix (Fin d)}
    {KA' : I' → CMatrix (Fin d)} {KB' : J' → CMatrix (Fin d)}
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1)
    (hKA' : ∑ i, (KA' i)ᴴ * KA' i = 1) (hKB' : ∑ j, (KB' j)ᴴ * KB' j = 1)
    (hA : MatrixMap.ofKraus KA = MatrixMap.ofKraus KA')
    (hB : MatrixMap.ofKraus KB = MatrixMap.ofKraus KB') :
    circuitState tree KA KB hKA hKB = circuitState tree KA' KB' hKA' hKB' := by
  have hF : (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA).map =
      (ICO.AllChannelDilation.oracleChannel (M := M) KA' hKA').map :=
    oracleMap_congr (M := M) hA
  have hG : (ICO.AllChannelDilation.oracleChannel (M := M) KB hKB).map =
      (ICO.AllChannelDilation.oracleChannel (M := M) KB' hKB').map :=
    oracleMap_congr (M := M) hB
  unfold circuitState
  rw [channel_map_congr tree hF hG]

/-- Two equal boxes: only the first box matters (`firstOnly_channel_map`). -/
theorem circuitState_firstOnly (tree : QTree (Fin d × M) O q PUnit)
    {K : I → CMatrix (Fin d)} {N : J → CMatrix (Fin d)}
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hN : ∑ j, (N j)ᴴ * N j = 1) :
    circuitState (firstOnly tree) K N hK hN = circuitState tree K K hK hK := by
  unfold circuitState
  rw [firstOnly_channel_map]

/-- The box swap (`swapTree_channel_map`). -/
theorem circuitState_swapTree (tree : QTree (Fin d × M) O q PUnit)
    {KA : I → CMatrix (Fin d)} {KB : J → CMatrix (Fin d)}
    (hKA : ∑ i, (KA i)ᴴ * KA i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    circuitState (swapTree tree) KA KB hKA hKB = circuitState tree KB KA hKB hKA := by
  unfold circuitState
  rw [swapTree_channel_map]

/-- Relabelling the calls does not matter when both boxes are equal. -/
theorem circuitState_relabel_same (lab : ℕ → Bool → Bool) (tree : QTree (Fin d × M) O q PUnit)
    {K : I → CMatrix (Fin d)} (hK : ∑ i, (K i)ᴴ * K i = 1) :
    circuitState (relabelTree lab tree) K K hK hK = circuitState tree K K hK hK := by
  unfold circuitState
  rw [relabelTree_channel_map_same]

/-- A circuit that never calls the first box does not depend on it. -/
theorem circuitState_eq_of_firstCalls_eq_zero (tree : QTree (Fin d × M) O q PUnit)
    (h : firstCalls tree = 0) {KA : I → CMatrix (Fin d)} {KA' : I' → CMatrix (Fin d)}
    {KB : J → CMatrix (Fin d)} (hKA : ∑ i, (KA i)ᴴ * KA i = 1)
    (hKA' : ∑ i, (KA' i)ᴴ * KA' i = 1) (hKB : ∑ j, (KB j)ᴴ * KB j = 1) :
    circuitState tree KA KB hKA hKB = circuitState tree KA' KB hKA' hKB := by
  unfold circuitState
  rw [channel_map_eq_of_firstCalls_eq_zero tree h
    (ICO.AllChannelDilation.oracleChannel (M := M) KA hKA)
    (ICO.AllChannelDilation.oracleChannel (M := M) KA' hKA')
    (ICO.AllChannelDilation.oracleChannel (M := M) KB hKB)]

end Circuit

end
end OLB
end Indefinite
