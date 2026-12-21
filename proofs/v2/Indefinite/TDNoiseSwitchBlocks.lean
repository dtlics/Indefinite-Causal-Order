import Indefinite.TDNoiseSwitchBlocksA
import Indefinite.LBNoisy
import Indefinite.ProcessBound
import Indefinite.TCDiamondOps
import Indefinite.LCSwitchBridge

/-!
# Why switch blocks? A switch of two noisy calls against two calls (`TDNoiseSwitchBlocks`)

Tier D module for the gaps **TD-29** and **TD-30** of coverage review (section "Gaps",
module `TDNoiseSwitchBlocks`).  Paper: `sections/noise.tex:112-119`, the last paragraph of
Section 5.2 (`sec:noise-lower`, "What can an ordinary circuit learn from repeated calls?"):

> Why switch blocks? Suppose an ordinary circuit can also call the switch of two individual uses
> of `𝒩`. Replace each such switch by `id_C ⊗ 𝒩²`. They agree whenever either call acts as the
> identity, so the error in half diamond norm is at most `p²`. Replacing one switch at a time
> leaves an ordinary circuit. Thus the distinguishing gap with `q` device calls is at most
> `O(qp² + pq/√d)`. For `q = O(1/p)` this goes to zero as `p → 0` and `d → ∞`.

Here `𝒩` is the device of Theorem 3 (`thm:c6`): `E_{p,U} = (1-p) id + p Δ_U` for a Haar-random
basis `U` drawn once (Section 5.2: "draw the fixed basis `U` from Haar measure once"), or
`M_p = (1-p) id + p Λ` (eq. `(promise)`, `noise.tex:50-55`).  Both have the form
`(1-p) id + p Φ` with a channel `Φ`, which is all that TD-29 uses.

## The model (`TDNoiseSwitchBlocksA`)

A circuit is a tree `T : ICO.BudgetQueryTree.Tree ((Fin 2 × Fin d) × M) O nb PUnit` on
control ⊗ target ⊗ workspace with two boxes: box `false` is one use of the device, `id_C ⊗ 𝒩`;
box `true` is the switch of two uses, `SW[𝒩,𝒩]` (`fullSwitchChannel`, Kraus operators
`|0⟩⟨0| ⊗ N_j N_i + |1⟩⟨1| ⊗ N_i N_j`), with the control as an input.  `switchState T K` is its
final state, `replacedState T K` the final state with every switch replaced by `id_C ⊗ 𝒩²`,
`deviceCalls T` the largest number of device uses on a path (one per call to box `false`, two per
call to box `true`).  Ordinary circuits are `Indefinite.circuitState` trees on `Fin d × M'`.
`TC.boxCalls` is the Tier C mirror of `Indefinite.boxCalls` (definitionally equal, checked by
`rfl`); `TC.boxCalls true T` is the largest number of switch calls on a path.

## Main statements

TD-29 (`noise.tex:112-117`):
* `switch_id_left`, `switch_id_right`: `SW[id, X] = id_C ⊗ X = SW[X, id]` ("they agree whenever
  either call acts as the identity");
* `switch_sub_twoUses`: for `𝒩 = (1-p) id + p Φ`,
  `SW[𝒩,𝒩] - id_C ⊗ 𝒩² = p² (SW[Φ,Φ] - id_C ⊗ Φ²)`;
* `switch_two_uses_close`: `½‖SW[𝒩,𝒩] - id_C ⊗ 𝒩²‖_◇ ≤ p²`; the two devices of Theorem 3:
  `switch_two_uses_close_dephasing`, `switch_two_uses_close_depolarizing`;
* `replace_switches`: replacing every switch of a circuit by `id_C ⊗ 𝒩²` moves the final state by
  at most `p²` per switch call on a path (the hybrid argument, "one switch at a time");
* `replaced_ordinary`: the result is an ordinary circuit with at most `deviceCalls T` calls.

TD-30 (`noise.tex:117-119`):
* `switch_calls_gap`: `TD(E_U ρ(E_{p,U}), ρ(M_p)) ≤ C (q p² + p q/√d)` for every circuit with
  switches of individual uses and at most `q` device calls, with `C` independent of `d`, `p`,
  `q`, `M`, `O` and the circuit;
* `switch_calls_accept_gap`: the same for the difference of the acceptance probabilities;
* `switch_calls_gap_tendsto`: for `q = O(1/p)` the gap tends to `0` as `p → 0` and `d → ∞`.

## How the informal claims are read

* "the error in half diamond norm is at most `p²`": QIT's `Channel.diamondTraceDistance` (the
  half diamond distance, reference of the input's dimension) between `SW[𝒩,𝒩]` and
  `id_C ⊗ 𝒩² = (id_{Fin 2}).prod (𝒩 ∘ 𝒩)`, for every Kraus family `N` of `𝒩` and every real
  `p` with `𝒩 = (1-p) id + p Φ`, `Φ` a channel (Kraus family `L`).
* "Replacing one switch at a time": the total effect of replacing all switches, bounded by the
  number of switch calls on a path times `p²`, in normalized trace distance of the final states.
* "leaves an ordinary circuit": an ordinary tree (both boxes the device) on `Fin d × (Fin 2 × M)`
  with budget `deviceCalls T` and the same final state for every device.
* "the distinguishing gap with `q` device calls": the normalized trace distance between the
  Haar-averaged final state of the dephasing model (one basis `U` for all calls, inside and
  outside the switches) and the final state of the depolarizing model (`M_p` in every use), for
  every circuit with `deviceCalls T ≤ q` and any output; also the difference of the acceptance
  probabilities.  "`O(·)`": one constant `C ≥ 0` for all `d ≥ 1`, `p ∈ [0,1]`, `q`, `M`, `O`
  and all circuits.
* "For `q = O(1/p)` this goes to zero as `p → 0` and `d → ∞`": for every `K` and `ε > 0` there
  are `p₀ > 0` and `d₀` such that the gap is at most `ε` for all `d ≥ d₀`, `p ≤ p₀` and all
  circuits with `deviceCalls T · p ≤ K`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory ICO.SwitchObservable
open ICO.EmbeddingChannels (krausChannel)

/- Local shorthand for the adaptive query trees of `ICO.BudgetQueryTree`. -/
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.TD
noncomputable section

/-! ### Private algebraic helpers -/

private theorem switchKrausFull_one_left {d : ℕ} (B : CMatrix (Fin d)) :
    switchKrausFull (1 : CMatrix (Fin d)) B = (1 : CMatrix (Fin 2)) ⊗ₖ B := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> simp [switchKrausFull]

private theorem switchKrausFull_one_right {d : ℕ} (A : CMatrix (Fin d)) :
    switchKrausFull A (1 : CMatrix (Fin d)) = (1 : CMatrix (Fin 2)) ⊗ₖ A := by
  ext ⟨a, s⟩ ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> simp [switchKrausFull]

private theorem ofKraus_one {d : ℕ} :
    MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix (Fin d))) = LinearMap.id := by
  apply LinearMap.ext
  intro X
  simp [TC.ofKraus_apply]

private theorem mapKron_add_right {a b r s : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (Γ : MatrixMap a b) (Φ Ψ : MatrixMap r s) :
    MatrixMap.kron Γ (Φ + Ψ) = MatrixMap.kron Γ Φ + MatrixMap.kron Γ Ψ := by
  apply LinearMap.ext
  intro X
  ext br br'
  simp [MatrixMap.kron, mul_add, Finset.sum_add_distrib]

private theorem mapKron_smul_right {a b r s : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (c : ℂ) (Γ : MatrixMap a b) (Φ : MatrixMap r s) :
    MatrixMap.kron Γ (c • Φ) = c • MatrixMap.kron Γ Φ := by
  apply LinearMap.ext
  intro X
  ext br br'
  simp [MatrixMap.kron, Finset.mul_sum, mul_assoc, mul_left_comm]

private theorem mapKron_sub_left {a b r s : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (Φ Ψ : MatrixMap a b) (Γ : MatrixMap r s) :
    MatrixMap.kron (Φ - Ψ) Γ = MatrixMap.kron Φ Γ - MatrixMap.kron Ψ Γ := by
  apply LinearMap.ext
  intro X
  ext br br'
  simp [MatrixMap.kron, sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem reindex_add {α β : Type*} (e : α ≃ β) (X Y : CMatrix α) :
    Matrix.reindex e e (X + Y) = Matrix.reindex e e X + Matrix.reindex e e Y := by
  ext i j
  rfl

private theorem reindex_smul {α β : Type*} (e : α ≃ β) (c : ℂ) (X : CMatrix α) :
    Matrix.reindex e e (c • X) = c • Matrix.reindex e e X := by
  ext i j
  rfl

/-! ### TD-29: one switch of two uses against two uses -/

/-- **A switch with the identity in the first slot** (TD-29; `noise.tex:114-115`, "They agree
whenever either call acts as the identity"): `SW[id, X] = id_C ⊗ X`, as maps on
control ⊗ target. -/
theorem switch_id_left {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (fullSwitchChannel (fun _ : Unit => (1 : CMatrix (Fin d))) K one_kraus_complete hK).map =
      ((Channel.idChannel (Fin 2)).prod (krausChannel K hK)).map := by
  rw [LC.fullSwitchChannel_map, TC.id_prod_map_ofKraus (Fin 2) (TC.krausChannel_map K hK)]
  have hfun : (fun ij : Unit × I => switchKrausFull (1 : CMatrix (Fin d)) (K ij.2)) =
      fun ij : Unit × I => (1 : CMatrix (Fin 2)) ⊗ₖ K (Equiv.punitProd I ij) := by
    funext ij
    exact switchKrausFull_one_left (K ij.2)
  rw [hfun]
  exact TC.ofKraus_equiv (Equiv.punitProd I) (fun i => (1 : CMatrix (Fin 2)) ⊗ₖ K i)

/-- **A switch with the identity in the second slot** (TD-29; `noise.tex:114-115`, "They agree
whenever either call acts as the identity"): `SW[X, id] = id_C ⊗ X`, as maps on
control ⊗ target. -/
theorem switch_id_right {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (fullSwitchChannel K (fun _ : Unit => (1 : CMatrix (Fin d))) hK one_kraus_complete).map =
      ((Channel.idChannel (Fin 2)).prod (krausChannel K hK)).map := by
  rw [LC.fullSwitchChannel_map, TC.id_prod_map_ofKraus (Fin 2) (TC.krausChannel_map K hK)]
  have hfun : (fun ij : I × Unit => switchKrausFull (K ij.1) (1 : CMatrix (Fin d))) =
      fun ij : I × Unit => (1 : CMatrix (Fin 2)) ⊗ₖ K (Equiv.prodPUnit I ij) := by
    funext ij
    exact switchKrausFull_one_right (K ij.1)
  rw [hfun]
  exact TC.ofKraus_equiv (Equiv.prodPUnit I) (fun i => (1 : CMatrix (Fin 2)) ⊗ₖ K i)

/-- **Only the terms in which both calls act nontrivially differ** (TD-29; `noise.tex:113-116`,
"Replace each such switch by $\id_C\otimes\mathcal N^2$. They agree whenever either call acts as
the identity").  For a device `𝒩 = (1-p) id + p Φ` (Kraus family `N`, `Φ` a channel with Kraus
family `L`; any real `p`),
`SW[𝒩,𝒩] - id_C ⊗ 𝒩² = p² (SW[Φ,Φ] - id_C ⊗ Φ²)` as maps on control ⊗ target: expand both
sides bilinearly and use `switch_id_left`, `switch_id_right`. -/
theorem switch_sub_twoUses {d : ℕ} (p : ℝ) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (N : I → CMatrix (Fin d)) (hN : ∑ i, (N i)ᴴ * N i = 1)
    (L : J → CMatrix (Fin d)) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (hNL : MatrixMap.ofKraus N = (1 - p) • LinearMap.id + p • MatrixMap.ofKraus L) :
    (fullSwitchChannel N N hN hN).map -
        ((Channel.idChannel (Fin 2)).prod ((krausChannel N hN).comp (krausChannel N hN))).map =
      (p ^ 2) • ((fullSwitchChannel L L hL hL).map -
        ((Channel.idChannel (Fin 2)).prod ((krausChannel L hL).comp (krausChannel L hL))).map) := by
  let idK : Unit → CMatrix (Fin d) := fun _ => (1 : CMatrix (Fin d))
  let qC : ℂ := ((1 - p : ℝ) : ℂ)
  let pC : ℂ := (p : ℂ)
  have hNLc : MatrixMap.ofKraus N = qC • MatrixMap.ofKraus idK + pC • MatrixMap.ofKraus L := by
    rw [hNL, ProcessBoundAux.real_smul_eq (1 - p), ProcessBoundAux.real_smul_eq p,
      show MatrixMap.ofKraus idK = LinearMap.id from ofKraus_one]
  have hNLid : MatrixMap.ofKraus N = qC • LinearMap.id + pC • MatrixMap.ofKraus L := by
    rw [hNL, ProcessBoundAux.real_smul_eq (1 - p), ProcessBoundAux.real_smul_eq p]
  -- Bilinear expansion of `SW[N, N]`
  have hSW : (fullSwitchChannel N N hN hN).map =
      (qC * qC) • ((Channel.idChannel (Fin 2)).prod (krausChannel idK one_kraus_complete)).map +
        (qC * pC) • ((Channel.idChannel (Fin 2)).prod (krausChannel L hL)).map +
        (pC * qC) • ((Channel.idChannel (Fin 2)).prod (krausChannel L hL)).map +
        (pC * pC) • (fullSwitchChannel L L hL hL).map := by
    apply LinearMap.ext
    intro X
    let σ := LC.sumEquiv d
    let Y := Matrix.reindex σ σ X
    have hback : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (A : ι → CMatrix (Fin d)) (B : κ → CMatrix (Fin d))
        (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1),
        Matrix.reindex σ.symm σ.symm (fullSwitchOf (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) Y) =
          (fullSwitchChannel A B hA hB).map X := by
      intro ι κ _ _ _ _ A B hA hB
      rw [← fullSwitch_eq_fullSwitchOf, ← LC.fullSwitch_reindex A B hA hB X]
    calc (fullSwitchChannel N N hN hN).map X
        = Matrix.reindex σ.symm σ.symm
            (fullSwitchOf (MatrixMap.ofKraus N) (MatrixMap.ofKraus N) Y) :=
          (hback N N hN hN).symm
      _ = Matrix.reindex σ.symm σ.symm
            (qC • (qC • fullSwitchOf (MatrixMap.ofKraus idK) (MatrixMap.ofKraus idK) Y +
                pC • fullSwitchOf (MatrixMap.ofKraus idK) (MatrixMap.ofKraus L) Y) +
              pC • (qC • fullSwitchOf (MatrixMap.ofKraus L) (MatrixMap.ofKraus idK) Y +
                pC • fullSwitchOf (MatrixMap.ofKraus L) (MatrixMap.ofKraus L) Y)) := by
          rw [hNLc, ProcessBoundAux.fullSwitchOf_add_left, ProcessBoundAux.fullSwitchOf_smul_left,
            ProcessBoundAux.fullSwitchOf_smul_left, ProcessBoundAux.fullSwitchOf_add_right,
            ProcessBoundAux.fullSwitchOf_add_right, ProcessBoundAux.fullSwitchOf_smul_right,
            ProcessBoundAux.fullSwitchOf_smul_right, ProcessBoundAux.fullSwitchOf_smul_right,
            ProcessBoundAux.fullSwitchOf_smul_right]
      _ = qC • (qC • (fullSwitchChannel idK idK one_kraus_complete one_kraus_complete).map X +
              pC • (fullSwitchChannel idK L one_kraus_complete hL).map X) +
            pC • (qC • (fullSwitchChannel L idK hL one_kraus_complete).map X +
              pC • (fullSwitchChannel L L hL hL).map X) := by
          simp only [reindex_add, reindex_smul]
          rw [hback idK idK one_kraus_complete one_kraus_complete,
            hback idK L one_kraus_complete hL, hback L idK hL one_kraus_complete,
            hback L L hL hL]
      _ = ((qC * qC) • ((Channel.idChannel (Fin 2)).prod (krausChannel idK one_kraus_complete)).map +
            (qC * pC) • ((Channel.idChannel (Fin 2)).prod (krausChannel L hL)).map +
            (pC * qC) • ((Channel.idChannel (Fin 2)).prod (krausChannel L hL)).map +
            (pC * pC) • (fullSwitchChannel L L hL hL).map) X := by
          rw [switch_id_left idK one_kraus_complete, switch_id_left L hL, switch_id_right L hL]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, add_assoc]
  -- Bilinear expansion of `id_C ⊗ N²`
  have hNN : ((krausChannel N hN).comp (krausChannel N hN)).map =
      (qC * qC) • (krausChannel idK one_kraus_complete).map +
        (qC * pC) • (krausChannel L hL).map +
        (pC * qC) • (krausChannel L hL).map +
        (pC * pC) • ((krausChannel L hL).comp (krausChannel L hL)).map := by
    rw [TC.channel_comp_map, TC.krausChannel_map, hNLid]
    dsimp only [idK]
    simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.comp_id, LinearMap.id_comp, smul_add, smul_smul, TC.channel_comp_map,
      TC.krausChannel_map, ofKraus_one, add_assoc]
  have hTwo : ((Channel.idChannel (Fin 2)).prod ((krausChannel N hN).comp (krausChannel N hN))).map =
      (qC * qC) • ((Channel.idChannel (Fin 2)).prod (krausChannel idK one_kraus_complete)).map +
        (qC * pC) • ((Channel.idChannel (Fin 2)).prod (krausChannel L hL)).map +
        (pC * qC) • ((Channel.idChannel (Fin 2)).prod (krausChannel L hL)).map +
        (pC * pC) • ((Channel.idChannel (Fin 2)).prod ((krausChannel L hL).comp (krausChannel L hL))).map := by
    rw [TC.channel_prod_map, hNN]
    simp only [mapKron_add_right, mapKron_smul_right, TC.channel_prod_map]
  rw [hSW, hTwo, ProcessBoundAux.real_smul_eq (p ^ 2)]
  have hp2 : ((p ^ 2 : ℝ) : ℂ) = pC * pC := by
    simp only [pC, sq, Complex.ofReal_mul]
  rw [hp2, smul_sub]
  abel

/-- **TD-29: replacing a switch of two uses costs at most `p²`** (`noise.tex:112-116`):
"Suppose an ordinary circuit can also call the switch of two individual uses of $\mathcal N$.
Replace each such switch by $\id_C\otimes\mathcal N^2$. They agree whenever either call acts as
the identity, so the error in half diamond norm is at most $p^2$."

`𝒩 = (1-p) id + p Φ` with Kraus family `N`, where `Φ` is any channel (Kraus family `L`) and `p`
is any real number (the paper has `0 < p ≤ 1`; the bound does not need it).  `SW[𝒩,𝒩]` is the
switch with the control as an input (`fullSwitchChannel N N`), `id_C ⊗ 𝒩²` is
`(id_{Fin 2}).prod (𝒩 ∘ 𝒩)`, and the half diamond norm is QIT's `diamondTraceDistance`.  Standing
assumption: `d ≥ 1` (`NeZero d`). -/
theorem switch_two_uses_close {d : ℕ} [NeZero d] (p : ℝ) {I J : Type} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] (N : I → CMatrix (Fin d))
    (hN : ∑ i, (N i)ᴴ * N i = 1) (L : J → CMatrix (Fin d)) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (hNL : MatrixMap.ofKraus N = (1 - p) • LinearMap.id + p • MatrixMap.ofKraus L) :
    (fullSwitchChannel N N hN hN).diamondTraceDistance
        ((Channel.idChannel (Fin 2)).prod ((krausChannel N hN).comp (krausChannel N hN))) ≤
      p ^ 2 := by
  let r := Fin 2 × Fin d
  let A := fullSwitchChannel N N hN hN
  let B := (Channel.idChannel (Fin 2)).prod ((krausChannel N hN).comp (krausChannel N hN))
  let A' := fullSwitchChannel L L hL hL
  let B' := (Channel.idChannel (Fin 2)).prod ((krausChannel L hL).comp (krausChannel L hL))
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  let ρ₁ := (A'.prod (Channel.idChannel r)).applyState ω
  let ρ₂ := (B'.prod (Channel.idChannel r)).applyState ω
  have hsub := switch_sub_twoUses p N hN L hL hNL
  have hmat : ((A.prod (Channel.idChannel r)).applyState ω).matrix -
      ((B.prod (Channel.idChannel r)).applyState ω).matrix =
      ((p ^ 2 : ℝ) : ℂ) • (ρ₁.matrix - ρ₂.matrix) := by
    change MatrixMap.kron A.map (Channel.idChannel r).map ω.matrix -
        MatrixMap.kron B.map (Channel.idChannel r).map ω.matrix =
      ((p ^ 2 : ℝ) : ℂ) • (MatrixMap.kron A'.map (Channel.idChannel r).map ω.matrix -
        MatrixMap.kron B'.map (Channel.idChannel r).map ω.matrix)
    rw [← LinearMap.sub_apply, ← mapKron_sub_left, hsub, ProcessBoundAux.real_smul_eq (p ^ 2),
      SimulationEdgesAux.mapKron_smul_left, mapKron_sub_left, LinearMap.smul_apply,
      LinearMap.sub_apply]
  rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub, hmat, traceNorm_real_smul_eq (sq_nonneg p)]
  have h1 := SimulationEdgesAux.state_dist_le_one ρ₁ ρ₂
  rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub] at h1
  nlinarith [sq_nonneg p]

/-- **TD-29 for the fixed-basis device `E_{p,U}`** (`noise.tex:113-116`, "the error in half
diamond norm is at most $p^2$", with `𝒩 = E_{p,U} = (1-p) id + p Δ_U`, eq. `(promise)`). -/
theorem switch_two_uses_close_dephasing {d : ℕ} [NeZero d] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (fullSwitchChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (U : CMatrix (Fin d))) (promiseDephasingKraus_complete hp U)
        (promiseDephasingKraus_complete hp U)).diamondTraceDistance
      ((Channel.idChannel (Fin 2)).prod
        ((krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U)).comp
          (krausChannel (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U)))) ≤
      p ^ 2 :=
  switch_two_uses_close p _ (promiseDephasingKraus_complete hp U)
    (basisProjection (U : CMatrix (Fin d))) (hidden_basis_kraus_complete _ U.2.1 U.2.2)
    (OLB.ofKraus_promiseDephasingKraus_eq hp _)

/-- **TD-29 for the depolarizing device `M_p`** (`noise.tex:113-116`, "the error in half diamond
norm is at most $p^2$", with `𝒩 = M_p = (1-p) id + p Λ`, eq. `(promise)`). -/
theorem switch_two_uses_close_depolarizing {d : ℕ} [NeZero d] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (fullSwitchChannel (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDepolarizingKraus (n := Fin d) p) (promiseDepolarizingKraus_complete hp)
        (promiseDepolarizingKraus_complete hp)).diamondTraceDistance
      ((Channel.idChannel (Fin 2)).prod
        ((krausChannel (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDepolarizingKraus_complete hp)).comp
          (krausChannel (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDepolarizingKraus_complete hp)))) ≤
      p ^ 2 :=
  switch_two_uses_close p _ (promiseDepolarizingKraus_complete hp) (OLB.twirledKraus (Fin d))
    (OLB.twirledKraus_complete (Fin d)) (OLB.ofKraus_promiseDepolarizingKraus_eq hp)

/-! ### Private helpers for the hybrid argument and ordinary circuit compilation -/

private theorem posSemidef_trace_re_nonneg {n : Type} [Fintype n] [DecidableEq n] {X : CMatrix n}
    (hX : X.PosSemidef) : 0 ≤ X.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1

private theorem traceNorm_post_sub_le {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] {c : ℝ} (hc : 0 ≤ c) {G₁ G₂ G₁' G₂' : Channel H H}
    (hG : G₁.map - G₂.map = (c : ℂ) • (G₁'.map - G₂'.map)) (Φ : Channel H O) {X : CMatrix H}
    (hX : X.PosSemidef) :
    traceNorm (Φ.map (G₁.map X) - Φ.map (G₂.map X)) ≤ 2 * c * X.trace.re := by
  have heq : Φ.map (G₁.map X) - Φ.map (G₂.map X) =
      (c : ℂ) • (Φ.map (G₁'.map X) - Φ.map (G₂'.map X)) := by
    rw [← map_sub, ← LinearMap.sub_apply, hG, LinearMap.smul_apply, LinearMap.sub_apply,
      map_smul, map_sub]
  rw [heq, traceNorm_real_smul_eq hc]
  have h1 : (Φ.map (G₁'.map X)).PosSemidef := Φ.mapsPositive _ (G₁'.mapsPositive X hX)
  have h2 : (Φ.map (G₂'.map X)).PosSemidef := Φ.mapsPositive _ (G₂'.mapsPositive X hX)
  have ht1 : (Φ.map (G₁'.map X)).trace = X.trace := by rw [Φ.tracePreserving, G₁'.tracePreserving]
  have ht2 : (Φ.map (G₂'.map X)).trace = X.trace := by rw [Φ.tracePreserving, G₂'.tracePreserving]
  have htri := traceNorm_add_le (Φ.map (G₁'.map X)) (-Φ.map (G₂'.map X))
  rw [traceNorm_neg, ← sub_eq_add_neg, traceNorm_posSemidef_eq_trace_re _ h1,
    traceNorm_posSemidef_eq_trace_re _ h2, ht1, ht2] at htri
  nlinarith

private theorem tree_replace_second_le {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] {c : ℝ} (hc : 0 ≤ c) {F G₁ G₂ G₁' G₂' : Channel H H}
    (hG : G₁.map - G₂.map = (c : ℂ) • (G₁'.map - G₂'.map)) {nb : ℕ} {B : Type} [Fintype B]
    [DecidableEq B] (T : QTree H O nb B) :
    ∀ (X : CMatrix B), X.PosSemidef →
      traceNorm ((T.channel F G₁).map X - (T.channel F G₂).map X) ≤
        (TC.boxCalls true T : ℝ) * (2 * c) * X.trace.re := by
  induction T with
  | stop after =>
    intro X _
    simp [ICO.BudgetQueryTree.Tree.stop_map, traceNorm_zero]
  | query b after ih =>
    intro X hX
    cases b with
    | false =>
      rw [TC.boxCalls_query]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      change traceNorm ((after.channel F G₁).map (F.map X) - (after.channel F G₂).map (F.map X)) ≤ _
      have h := ih (F.map X) (F.mapsPositive X hX)
      rwa [F.tracePreserving] at h
    | true =>
      rw [TC.boxCalls_query]
      simp only [↓reduceIte]
      change traceNorm ((after.channel F G₁).map (G₁.map X) -
          (after.channel F G₂).map (G₂.map X)) ≤ _
      have htri := OLB.traceNorm_sub_triangle
        ((after.channel F G₁).map (G₁.map X))
        ((after.channel F G₁).map (G₂.map X))
        ((after.channel F G₂).map (G₂.map X))
      have hstep := traceNorm_post_sub_le hc hG (after.channel F G₁) hX
      have hrest := ih (G₂.map X) (G₂.mapsPositive X hX)
      rw [G₂.tracePreserving] at hrest
      push_cast
      linarith
  | node I next ih =>
    intro X hX
    rw [SimulationEdgesAux.tree_node_map, SimulationEdgesAux.tree_node_map,
      ← Finset.sum_sub_distrib]
    have htr : ∑ l, (I.op l * X * (I.op l)ᴴ).trace = X.trace := by
      calc ∑ l, (I.op l * X * (I.op l)ᴴ).trace
          = ∑ l, ((I.op l)ᴴ * I.op l * X).trace := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        _ = ((∑ l, (I.op l)ᴴ * I.op l) * X).trace := by
            rw [← Matrix.trace_sum, ← Finset.sum_mul]
        _ = X.trace := by rw [I.complete, Matrix.one_mul]
    calc traceNorm (∑ l, (((next l).channel F G₁).map (I.op l * X * (I.op l)ᴴ) -
            ((next l).channel F G₂).map (I.op l * X * (I.op l)ᴴ)))
        ≤ ∑ l, traceNorm (((next l).channel F G₁).map (I.op l * X * (I.op l)ᴴ) -
            ((next l).channel F G₂).map (I.op l * X * (I.op l)ᴴ)) :=
          traceNorm_sum_le_sum_traceNorm _ _
      _ ≤ ∑ l, (TC.boxCalls true (next l) : ℝ) * (2 * c) *
            (I.op l * X * (I.op l)ᴴ).trace.re :=
          Finset.sum_le_sum fun l _ => ih l _ (hX.mul_mul_conjTranspose_same (I.op l))
      _ ≤ ∑ l, (TC.boxCalls true (ICO.BudgetQueryTree.Tree.node I next) : ℝ) * (2 * c) *
            (I.op l * X * (I.op l)ᴴ).trace.re := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hle : TC.boxCalls true (next l) ≤
              TC.boxCalls true (ICO.BudgetQueryTree.Tree.node I next) := by
            rw [TC.boxCalls_node]
            exact Finset.le_sup (f := fun l => TC.boxCalls true (next l)) (Finset.mem_univ l)
          have hleR : (TC.boxCalls true (next l) : ℝ) ≤
              (TC.boxCalls true (ICO.BudgetQueryTree.Tree.node I next) : ℝ) := by
            exact_mod_cast hle
          have hnn : 0 ≤ (I.op l * X * (I.op l)ᴴ).trace.re :=
            posSemidef_trace_re_nonneg (hX.mul_mul_conjTranspose_same (I.op l))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleR (by linarith)) hnn
      _ = (TC.boxCalls true (ICO.BudgetQueryTree.Tree.node I next) : ℝ) * (2 * c) *
            ∑ l, (I.op l * X * (I.op l)ᴴ).trace.re := by
          rw [Finset.mul_sum]
      _ = (TC.boxCalls true (ICO.BudgetQueryTree.Tree.node I next) : ℝ) * (2 * c) * X.trace.re := by
          rw [← Complex.re_sum, htr]

private theorem oracleChannel_map_eq_kron {A M I : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype I] [DecidableEq I] (K : I → CMatrix A)
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (ICO.AllChannelDilation.oracleChannel (M := M) K hK).map =
      MatrixMap.kron (krausChannel K hK).map (Channel.idChannel M).map := by
  rw [TC.oracleChannel_map, ← TC.prod_id_map_ofKraus M (TC.krausChannel_map K hK),
    TC.channel_prod_map]

private theorem ctrlId_twoUses_map {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (krausChannel (ctrlId (twoUses K)) (ctrlId_complete (twoUses K) (twoUses_complete K hK))).map =
      ((Channel.idChannel (Fin 2)).prod ((krausChannel K hK).comp (krausChannel K hK))).map := by
  rw [ctrlId_map (twoUses K) (twoUses_complete K hK)]
  have htwo : krausChannel (twoUses K) (twoUses_complete K hK) =
      (krausChannel K hK).comp (krausChannel K hK) :=
    TC.channel_ext (twoUses_map K hK)
  rw [htwo]

/-- **TD-29: replacing the switches one at a time** (`noise.tex:113-117`): "Replace each such
switch by $\id_C\otimes\mathcal N^2$. [...] the error in half diamond norm is at most $p^2$.
Replacing one switch at a time leaves an ordinary circuit."

For a device `𝒩 = (1-p) id + p Φ` (Kraus family `N`, `Φ` with Kraus family `L`, any real `p`)
and any circuit `T` that may call `id_C ⊗ 𝒩` (box `false`) and the switch `SW[𝒩,𝒩]` (box
`true`), replacing every switch by `id_C ⊗ 𝒩²` changes the final state by at most `p²` for each
switch call on a path: the normalized trace distance is at most `TC.boxCalls true T · p²`
(`TC.boxCalls` is the Tier C mirror of `Indefinite.boxCalls`, definitionally equal to it). -/
theorem replace_switches {d : ℕ} (p : ℝ) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (N : I → CMatrix (Fin d)) (hN : ∑ i, (N i)ᴴ * N i = 1)
    (L : J → CMatrix (Fin d)) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (hNL : MatrixMap.ofKraus N = (1 - p) • LinearMap.id + p • MatrixMap.ofKraus L)
    {nb : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit) :
    normalizedTraceDistance (switchState T N hN) (replacedState T N hN) ≤
      (TC.boxCalls true T : ℝ) * p ^ 2 := by
  let F := ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId N) (ctrlId_complete N hN)
  let G₁ := ICO.AllChannelDilation.oracleChannel (M := M) (switchUses N) (switchUses_complete N hN)
  let G₂ := ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId (twoUses N))
    (ctrlId_complete (twoUses N) (twoUses_complete N hN))
  let G₁' := ICO.AllChannelDilation.oracleChannel (M := M) (switchUses L) (switchUses_complete L hL)
  let G₂' := ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId (twoUses L))
    (ctrlId_complete (twoUses L) (twoUses_complete L hL))
  have hG : G₁.map - G₂.map = ((p ^ 2 : ℝ) : ℂ) • (G₁'.map - G₂'.map) := by
    simp only [G₁, G₂, G₁', G₂', oracleChannel_map_eq_kron]
    rw [krausChannel_switchUses N hN, ctrlId_twoUses_map N hN,
      krausChannel_switchUses L hL, ctrlId_twoUses_map L hL,
      ← mapKron_sub_left, switch_sub_twoUses p N hN L hL hNL,
      ProcessBoundAux.real_smul_eq (p ^ 2), SimulationEdgesAux.mapKron_smul_left,
      mapKron_sub_left]
  have hbd := tree_replace_second_le (sq_nonneg p) (F := F) hG T (1 : CMatrix PUnit)
    Matrix.PosSemidef.one
  have htr1 : ((1 : CMatrix PUnit).trace).re = 1 := by simp
  rw [htr1, mul_one] at hbd
  rw [normalizedTraceDistance_eq, traceNormDistance_eq_traceNorm_sub]
  change (1 / 2 : ℝ) * traceNorm ((T.channel F G₁).map 1 - (T.channel F G₂).map 1) ≤ _
  linarith

/-! ### Private helpers for compiling to an ordinary circuit -/

private def reassocEquiv (d : ℕ) (M : Type) : (Fin 2 × Fin d) × M ≃ Fin d × (Fin 2 × M) where
  toFun x := (x.1.2, (x.1.1, x.2))
  invFun y := ((y.2.1, y.1), y.2.2)
  left_inv := by rintro ⟨⟨c, s⟩, m⟩; rfl
  right_inv := by rintro ⟨s, ⟨c, m⟩⟩; rfl

private def reassocMat (d : ℕ) (M : Type) [DecidableEq M] :
    Matrix (Fin d × (Fin 2 × M)) ((Fin 2 × Fin d) × M) ℂ :=
  Matrix.of fun y x => if reassocEquiv d M x = y then 1 else 0

private theorem reassocMat_isometry (d : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    (reassocMat d M)ᴴ * reassocMat d M = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reassocMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (reassocEquiv d M x₁)]
  · simp [(reassocEquiv d M).injective.eq_iff, eq_comm]
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem reassocMat_mul_conjTranspose (d : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    reassocMat d M * (reassocMat d M)ᴴ = 1 := by
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reassocMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((reassocEquiv d M).symm y₁)]
  · simp [SimulationEdgesAux.star_ite_aux, Equiv.apply_symm_apply]
  · intro x _ hx
    have hne : reassocEquiv d M x ≠ y₁ := fun h => hx ((reassocEquiv d M).eq_symm_apply.mpr h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem reassocMat_conjTranspose_isometry (d : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    ((reassocMat d M)ᴴ)ᴴ * (reassocMat d M)ᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact reassocMat_mul_conjTranspose d M

private theorem reassocMat_mul_ctrlId {d : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (A : CMatrix (Fin d)) :
    reassocMat d M * (((1 : CMatrix (Fin 2)) ⊗ₖ A) ⊗ₖ (1 : CMatrix M)) =
      (A ⊗ₖ (1 : CMatrix (Fin 2 × M))) * reassocMat d M := by
  ext ⟨s', c', m'⟩ ⟨⟨c, s⟩, m⟩
  simp only [Matrix.mul_apply, reassocMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (((c', s'), m'))]
  · rw [Finset.sum_eq_single (s, (c, m))]
    · simp only [reassocEquiv, Equiv.coe_fn_mk, ↓reduceIte, one_mul, mul_one,
        Matrix.kronecker_apply, Matrix.one_apply]
      by_cases hc : c' = c <;> by_cases hm : m' = m <;> simp [hc, hm]
    · intro y _ hy
      have hne : reassocEquiv d M ((c, s), m) ≠ y := fun h => hy h.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hne : reassocEquiv d M x ≠ (s', (c', m')) := by
      intro h
      apply hx
      have := congrArg (reassocEquiv d M).symm h
      simpa [reassocEquiv] using this
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem reassoc_conj_oracle {d : ℕ} {M I : Type} [Fintype M] [DecidableEq M] [Fintype I]
    [DecidableEq I] (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ((TC.isoChannel (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M)).comp
        ((ICO.AllChannelDilation.oracleChannel (M := Fin 2 × M) K hK).comp
          (TC.isoChannel (reassocMat d M) (reassocMat_isometry d M)))).map =
      (ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId K) (ctrlId_complete K hK)).map := by
  let U := reassocMat d M
  have hU : Uᴴ * U = 1 := reassocMat_isometry d M
  apply LinearMap.ext
  intro X
  simp only [TC.channel_comp_map, LinearMap.comp_apply, TC.isoChannel_apply,
    Matrix.conjTranspose_conjTranspose, TC.oracleChannel_map, TC.ofKraus_apply,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomm : Uᴴ * (K i ⊗ₖ (1 : CMatrix (Fin 2 × M))) * U = ctrlId K i ⊗ₖ (1 : CMatrix M) := by
    calc Uᴴ * (K i ⊗ₖ (1 : CMatrix (Fin 2 × M))) * U
        = Uᴴ * ((K i ⊗ₖ (1 : CMatrix (Fin 2 × M))) * U) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * (ctrlId K i ⊗ₖ (1 : CMatrix M))) := by
          rw [← reassocMat_mul_ctrlId (M := M) (K i)]
          rfl
      _ = (Uᴴ * U) * (ctrlId K i ⊗ₖ (1 : CMatrix M)) := by simp only [Matrix.mul_assoc]
      _ = ctrlId K i ⊗ₖ (1 : CMatrix M) := by rw [hU, Matrix.one_mul]
  calc Uᴴ * ((K i ⊗ₖ (1 : CMatrix (Fin 2 × M))) * (U * X * Uᴴ) *
          (K i ⊗ₖ (1 : CMatrix (Fin 2 × M)))ᴴ) * U
      = (Uᴴ * (K i ⊗ₖ (1 : CMatrix (Fin 2 × M))) * U) * X *
          (Uᴴ * (K i ⊗ₖ (1 : CMatrix (Fin 2 × M))) * U)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (ctrlId K i ⊗ₖ (1 : CMatrix M)) * X * (ctrlId K i ⊗ₖ (1 : CMatrix M))ᴴ := by
        rw [hcomm]

private theorem oracle_ctrlId_comp_self {d : ℕ} {M I : Type} [Fintype M] [DecidableEq M]
    [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ((ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId K) (ctrlId_complete K hK)).comp
        (ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId K) (ctrlId_complete K hK))).map =
      (ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId (twoUses K))
        (ctrlId_complete (twoUses K) (twoUses_complete K hK))).map := by
  rw [TC.comp_map_ofKraus (TC.oracleChannel_map _ _) (TC.oracleChannel_map _ _),
    TC.oracleChannel_map]
  congr 1
  funext ij
  simp only [ctrlId, twoUses, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem reassoc_conj_oracle_sq {d : ℕ} {M I : Type} [Fintype M] [DecidableEq M]
    [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ((TC.isoChannel (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M)).comp
        ((ICO.AllChannelDilation.oracleChannel (M := Fin 2 × M) K hK).comp
          ((ICO.AllChannelDilation.oracleChannel (M := Fin 2 × M) K hK).comp
            (TC.isoChannel (reassocMat d M) (reassocMat_isometry d M))))).map =
      (ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId (twoUses K))
        (ctrlId_complete (twoUses K) (twoUses_complete K hK))).map := by
  let U := reassocMat d M
  let Uch := TC.isoChannel U (reassocMat_isometry d M)
  let Uinv := TC.isoChannel Uᴴ (reassocMat_conjTranspose_isometry d M)
  let G := ICO.AllChannelDilation.oracleChannel (M := Fin 2 × M) K hK
  have hid : (Uch.comp Uinv).map = (Channel.idChannel (Fin d × (Fin 2 × M))).map := by
    apply LinearMap.ext
    intro X
    simp only [Uch, Uinv, TC.channel_comp_map, LinearMap.comp_apply, TC.isoChannel_apply,
      Matrix.conjTranspose_conjTranspose, TC.idChannel_map_apply]
    calc U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [reassocMat_mul_conjTranspose d M, Matrix.one_mul, Matrix.mul_one]
  have hidCh : Uch.comp Uinv = Channel.idChannel (Fin d × (Fin 2 × M)) := TC.channel_ext hid
  have h1 : (Uinv.comp (G.comp (G.comp Uch))).map =
      ((Uinv.comp (G.comp Uch)).comp (Uinv.comp (G.comp Uch))).map := by
    have hch : Uinv.comp (G.comp (G.comp Uch)) =
        (Uinv.comp (G.comp Uch)).comp (Uinv.comp (G.comp Uch)) := by
      calc Uinv.comp (G.comp (G.comp Uch))
          = Uinv.comp (G.comp ((Channel.idChannel _).comp (G.comp Uch))) := by
            rw [TC.idChannel_comp]
        _ = Uinv.comp (G.comp ((Uch.comp Uinv).comp (G.comp Uch))) := by rw [hidCh]
        _ = (Uinv.comp (G.comp Uch)).comp (Uinv.comp (G.comp Uch)) := by
            simp only [TC.channel_comp_assoc]
    rw [hch]
  rw [h1, TC.channel_comp_map, reassoc_conj_oracle K hK, ← TC.channel_comp_map,
    oracle_ctrlId_comp_self K hK]

private def isoInstrument {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (V : Matrix C B ℂ) (hV : Vᴴ * V = 1) :
    ICO.InstrumentCompression.Instrument B C Unit where
  op _ := V
  complete := by
    rw [Fintype.sum_unique]
    exact hV

private def prependIso {H O B C : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] {q : ℕ}
    (V : Matrix C B ℂ) (hV : Vᴴ * V = 1) (t : QTree H O q C) : QTree H O q B :=
  .node (isoInstrument V hV) (fun _ => t)

private theorem prependIso_channel_map {H O B C : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] {q : ℕ}
    (V : Matrix C B ℂ) (hV : Vᴴ * V = 1) (t : QTree H O q C) (F G : Channel H H) :
    ((prependIso V hV t).channel F G).map =
      (t.channel F G).map.comp (TC.isoChannel V hV).map := by
  apply LinearMap.ext
  intro X
  rw [prependIso, SimulationEdgesAux.tree_node_map, Fintype.sum_unique]
  simp [isoInstrument, TC.isoChannel_apply]

private def castTree {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype B] [DecidableEq B] {q q' : ℕ} (h : q = q') (t : QTree H O q B) : QTree H O q' B :=
  h ▸ t

private theorem castTree_channel_map {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] [Fintype B] [DecidableEq B] {q q' : ℕ} (h : q = q')
    (t : QTree H O q B) (F G : Channel H H) :
    ((castTree h t).channel F G).map = (t.channel F G).map := by
  subst h
  rfl

private def raiseTree {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype B] [DecidableEq B] (j : ℕ) {q : ℕ} (t : QTree H O q B) : QTree H O (q + j) B := by
  induction j with
  | zero => exact t
  | succ j ih => exact OLB.liftTree ih

private theorem raiseTree_channel_map {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] [Fintype B] [DecidableEq B] (j : ℕ) {q : ℕ} (t : QTree H O q B)
    (F G : Channel H H) :
    ((raiseTree j t).channel F G).map = (t.channel F G).map := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((OLB.liftTree (raiseTree j t)).channel F G).map = _
    rw [OLB.liftTree_channel_map, ih]

private def raiseTreeTo {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    [Fintype B] [DecidableEq B] {q q' : ℕ} (h : q ≤ q') (t : QTree H O q B) : QTree H O q' B :=
  castTree (by omega) (raiseTree (q' - q) t)

private theorem raiseTreeTo_channel_map {H O B : Type} [Fintype H] [DecidableEq H] [Fintype O]
    [DecidableEq O] [Fintype B] [DecidableEq B] {q q' : ℕ} (h : q ≤ q') (t : QTree H O q B)
    (F G : Channel H H) :
    ((raiseTreeTo h t).channel F G).map = (t.channel F G).map := by
  rw [raiseTreeTo, castTree_channel_map, raiseTree_channel_map]

private def compileOrdinary {d : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] {nb : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree ((Fin 2 × Fin d) × M) O nb B) :
    QTree (Fin d × (Fin 2 × M)) O (deviceCalls T) B := by
  induction T with
  | stop after => exact .stop after
  | query b after ih =>
    cases b with
    | false =>
      exact castTree (by rw [deviceCalls_query]; simp; omega)
        (prependIso (reassocMat d M) (reassocMat_isometry d M)
          (.query false
            (prependIso (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M) ih)))
    | true =>
      exact castTree (by rw [deviceCalls_query]; simp; omega)
        (prependIso (reassocMat d M) (reassocMat_isometry d M)
          (.query false (.query false
            (prependIso (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M) ih))))
  | node I next ih =>
    exact .node I fun l =>
      raiseTreeTo (Finset.le_sup (f := fun l => deviceCalls (next l)) (Finset.mem_univ l)) (ih l)

private theorem compileOrdinary_stop {d : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] {nb : ℕ} {B : Type} [Fintype B] [DecidableEq B] (after : Channel B O) :
    compileOrdinary (ICO.BudgetQueryTree.Tree.stop after :
        QTree ((Fin 2 × Fin d) × M) O nb B) = .stop after :=
  rfl

private theorem compileOrdinary_query_false {d : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] {nb : ℕ}
    (after : QTree ((Fin 2 × Fin d) × M) O nb ((Fin 2 × Fin d) × M)) :
    compileOrdinary (ICO.BudgetQueryTree.Tree.query false after) =
      castTree (by rw [deviceCalls_query]; simp; omega)
        (prependIso (reassocMat d M) (reassocMat_isometry d M)
          (.query false
            (prependIso (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M)
              (compileOrdinary after)))) :=
  rfl

private theorem compileOrdinary_query_true {d : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] {nb : ℕ}
    (after : QTree ((Fin 2 × Fin d) × M) O nb ((Fin 2 × Fin d) × M)) :
    compileOrdinary (ICO.BudgetQueryTree.Tree.query true after) =
      castTree (by rw [deviceCalls_query]; simp; omega)
        (prependIso (reassocMat d M) (reassocMat_isometry d M)
          (.query false (.query false
            (prependIso (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M)
              (compileOrdinary after))))) :=
  rfl

private theorem compileOrdinary_node {d : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] {nb : ℕ} {B C L : Type} [Fintype B] [Fintype C] [Fintype L]
    [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (I : ICO.InstrumentCompression.Instrument B C L)
    (next : L → QTree ((Fin 2 × Fin d) × M) O nb C) :
    compileOrdinary (ICO.BudgetQueryTree.Tree.node I next) =
      .node I fun l =>
        raiseTreeTo (Finset.le_sup (f := fun l => deviceCalls (next l)) (Finset.mem_univ l))
          (compileOrdinary (next l)) :=
  rfl

private theorem compileOrdinary_channel_map {d : ℕ} {M O : Type} [Fintype M] [DecidableEq M]
    [Fintype O] [DecidableEq O] {nb : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (T : QTree ((Fin 2 × Fin d) × M) O nb B) {I : Type} [Fintype I] [DecidableEq I]
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ((compileOrdinary T).channel
        (ICO.AllChannelDilation.oracleChannel (M := Fin 2 × M) K hK)
        (ICO.AllChannelDilation.oracleChannel (M := Fin 2 × M) K hK)).map =
      (T.channel
        (ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId K) (ctrlId_complete K hK))
        (ICO.AllChannelDilation.oracleChannel (M := M) (ctrlId (twoUses K))
          (ctrlId_complete (twoUses K) (twoUses_complete K hK)))).map := by
  induction T with
  | stop after =>
    rw [compileOrdinary_stop]
    rfl
  | query b after ih =>
    cases b with
    | false =>
      rw [compileOrdinary_query_false, castTree_channel_map, prependIso_channel_map]
      change (((prependIso (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M)
          (compileOrdinary after)).channel _ _).map.comp _).comp _ = _
      rw [prependIso_channel_map, ih]
      have h1 := reassoc_conj_oracle (M := M) K hK
      simp only [TC.channel_comp_map] at h1
      change (((after.channel _ _).map.comp _).comp _).comp _ = (after.channel _ _).map.comp _
      simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.comp_assoc, h1]
    | true =>
      rw [compileOrdinary_query_true, castTree_channel_map, prependIso_channel_map]
      change ((((prependIso (reassocMat d M)ᴴ (reassocMat_conjTranspose_isometry d M)
          (compileOrdinary after)).channel _ _).map.comp _).comp _).comp _ = _
      rw [prependIso_channel_map, ih]
      have h2 := reassoc_conj_oracle_sq (M := M) K hK
      simp only [TC.channel_comp_map] at h2
      change ((((after.channel _ _).map.comp _).comp _).comp _).comp _ =
        (after.channel _ _).map.comp _
      simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.comp_assoc, h2]
  | node I next ih =>
    rw [compileOrdinary_node]
    apply LinearMap.ext
    intro X
    rw [SimulationEdgesAux.tree_node_map, SimulationEdgesAux.tree_node_map]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [raiseTreeTo_channel_map, ih l]

/-- **TD-29: what is left is an ordinary circuit** (`noise.tex:116-117`): "Replacing one switch at
a time leaves an ordinary circuit."

For every circuit `T` with switches of individual uses there is one ordinary circuit `T'` (an
October tree on target ⊗ (control ⊗ workspace) whose two boxes are both the device, as in
`Indefinite.circuitState`) with at most `deviceCalls T` calls on every path, such that for every
device `K` the final state of `T'` is the final state of `T` with every switch replaced by
`id_C ⊗ K²`. -/
theorem replaced_ordinary {d : ℕ} {nb : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O]
    [DecidableEq O] (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit) :
    ∃ T' : QTree (Fin d × (Fin 2 × M)) O (deviceCalls T) PUnit,
      ∀ {I : Type} [Fintype I] [DecidableEq I] (K : I → CMatrix (Fin d))
        (hK : ∑ i, (K i)ᴴ * K i = 1),
        circuitState T' K K hK hK = replacedState T K hK := by
  refine ⟨compileOrdinary T, fun K hK => ?_⟩
  unfold circuitState replacedState ctrlCircuitState
  rw [compileOrdinary_channel_map T K hK]

/-! ### Continuity of `switchState` for Haar integrability -/

private theorem continuous_ctrlId_promise {d : ℕ} (p : ℝ) (i : Option (Fin d)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ctrlId (promiseDephasingKraus p (U : CMatrix (Fin d))) i) := by
  apply continuous_matrix
  intro a b
  show Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
    (1 : CMatrix (Fin 2)) a.1 b.1 * promiseDephasingKraus p (U : CMatrix (Fin d)) i a.2 b.2)
  exact continuous_const.mul ((OLB.promiseDephasingKraus_continuous p i).matrix_elem a.2 b.2)

private theorem continuous_switchUses_promise {d : ℕ} (p : ℝ)
    (ij : Option (Fin d) × Option (Fin d)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      switchUses (promiseDephasingKraus p (U : CMatrix (Fin d))) ij) := by
  apply continuous_matrix
  intro a b
  show Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
    if a.1 = b.1 then
      if a.1 = 0 then
        (promiseDephasingKraus p (U : CMatrix (Fin d)) ij.2 *
          promiseDephasingKraus p (U : CMatrix (Fin d)) ij.1) a.2 b.2
      else
        (promiseDephasingKraus p (U : CMatrix (Fin d)) ij.1 *
          promiseDephasingKraus p (U : CMatrix (Fin d)) ij.2) a.2 b.2
    else 0)
  by_cases h1 : a.1 = b.1
  · simp only [if_pos h1]
    by_cases h2 : a.1 = 0
    · simp only [if_pos h2]
      exact ((OLB.promiseDephasingKraus_continuous p ij.2).matrix_mul
        (OLB.promiseDephasingKraus_continuous p ij.1)).matrix_elem a.2 b.2
    · simp only [if_neg h2]
      exact ((OLB.promiseDephasingKraus_continuous p ij.1).matrix_mul
        (OLB.promiseDephasingKraus_continuous p ij.2)).matrix_elem a.2 b.2
  · simp only [if_neg h1]
    exact continuous_const

private theorem oracleTree_continuous {Ω : Type} [TopologicalSpace Ω] {A M O : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O] {nb : ℕ}
    (T : QTree (A × M) O nb PUnit) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (KA : Ω → I → CMatrix A) (KB : Ω → J → CMatrix A)
    (hKA : ∀ ω, ∑ i, (KA ω i)ᴴ * KA ω i = 1) (hKB : ∀ ω, ∑ j, (KB ω j)ᴴ * KB ω j = 1)
    (hKAc : ∀ i, Continuous (fun ω => KA ω i)) (hKBc : ∀ j, Continuous (fun ω => KB ω j)) :
    Continuous (fun ω =>
      (T.channel (ICO.AllChannelDilation.oracleChannel (M := M) (KA ω) (hKA ω))
        (ICO.AllChannelDilation.oracleChannel (M := M) (KB ω) (hKB ω))).map 1) := by
  have h := ICO.BudgetContinuity.output_continuous T
    (fun ω => ICO.AllChannelDilation.oracleChannel (M := M) (KA ω) (hKA ω))
    (fun ω => ICO.AllChannelDilation.oracleChannel (M := M) (KB ω) (hKB ω))
    (OLB.oracleMap_family_continuous KA hKAc) (OLB.oracleMap_family_continuous KB hKBc)
    (fun _ => (1 : CMatrix PUnit)) continuous_const
  exact h

private theorem continuous_switchState_promise {d nb : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
    (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      switchState T (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U)) :=
  oracleTree_continuous T
    (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ctrlId (promiseDephasingKraus p (U : CMatrix (Fin d))))
    (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      switchUses (promiseDephasingKraus p (U : CMatrix (Fin d))))
    (fun U => ctrlId_complete (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U))
    (fun U => switchUses_complete (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U))
    (continuous_ctrlId_promise p)
    (continuous_switchUses_promise p)

private theorem continuous_diag {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × X → Y) (hf : Continuous f) : Continuous (fun x => f (x, x)) :=
  hf.comp (continuous_id.prodMk continuous_id)

/-! ### TD-30: the distinguishing gap with switches of individual uses -/

/-- **TD-30: switches of individual uses do not help much** (`noise.tex:117-118`): "Thus the
distinguishing gap with $q$ device calls is at most $O(qp^2+pq/\sqrt d)$."

There is one constant `C ≥ 0` such that for every `d ≥ 1`, `p ∈ [0,1]`, workspace `M`, output
`O`, every circuit `T` that may call one use of the device (`id_C ⊗ 𝒩`) and the switch of two
uses (`SW[𝒩,𝒩]`, control as input), and every `q` bounding its device uses on every path
(`deviceCalls T ≤ q`, a switch counting as two uses), the normalized trace distance between the
final state averaged over a Haar-random basis `U` with the device `E_{p,U}` (the same `U` in every
use) and the final state with the device `M_p` is at most `C (q p² + p q/√d)`.  The Haar average
is entrywise (`OLB.avg`).  Standing assumption: `d ≥ 1` (`NeZero d`). -/
theorem switch_calls_gap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) {nb : ℕ}
      {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
      (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit) (q : ℕ), deviceCalls T ≤ q →
      normalizedTraceDistance
          (OLB.avg (unitaryHaarMeasure (a := Fin d))
            (fun U => switchState T (promiseDephasingKraus p (U : CMatrix (Fin d)))
              (promiseDephasingKraus_complete hp U)))
          (switchState T (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDepolarizingKraus_complete hp)) ≤
        C * ((q : ℝ) * p ^ 2 + p * q / Real.sqrt d) := by
  obtain ⟨C₀, hC₀, hnoisy⟩ := OLB.noisy_same_bound
  refine ⟨max 1 (C₀ / 2), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro d _ p hp nb M O _ _ _ _ T q hq
  obtain ⟨T', hT'⟩ := replaced_ordinary T
  let μ := unitaryHaarMeasure (a := Fin d)
  let ρU : Matrix.unitaryGroup (Fin d) ℂ → CMatrix O := fun U =>
    switchState T (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U)
  let σU : Matrix.unitaryGroup (Fin d) ℂ → CMatrix O := fun U =>
    replacedState T (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U)
  let ρM : CMatrix O := switchState T (promiseDepolarizingKraus (n := Fin d) p)
    (promiseDepolarizingKraus_complete hp)
  let σM : CMatrix O := replacedState T (promiseDepolarizingKraus (n := Fin d) p)
    (promiseDepolarizingKraus_complete hp)
  have h2s : (2 : ℝ) * (TC.boxCalls true T : ℝ) ≤ (q : ℝ) := by
    have hnat : 2 * TC.boxCalls true T ≤ q :=
      (two_mul_boxCalls_true_le_deviceCalls T).trans hq
    exact_mod_cast hnat
  have hqR : (deviceCalls T : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- Integrability of `ρU` and `σU`
  have hρU_cont : Continuous ρU := continuous_switchState_promise hp T
  have hσU_eq : σU = fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      circuitState T' (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus p (U : CMatrix (Fin d)))
        (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp U) := by
    funext U
    exact (hT' _ _).symm
  have hσU_cont : Continuous σU := by
    rw [hσU_eq]
    exact continuous_diag _ (OLB.continuous_circuitState_promise_pair T' hp)
  have hρU_int : ∀ a b, Integrable (fun U => ρU U a b) μ := fun a b =>
    OLB.integrable_haar_of_continuous (hρU_cont.matrix_elem a b)
  have hσU_int : ∀ a b, Integrable (fun U => σU U a b) μ := fun a b =>
    OLB.integrable_haar_of_continuous (hσU_cont.matrix_elem a b)
  -- Piece 1: `‖E_U ρU - E_U σU‖₁ ≤ q p²`
  have h1 : traceNorm (OLB.avg μ ρU - OLB.avg μ σU) ≤ (q : ℝ) * p ^ 2 := by
    refine OLB.traceNorm_avg_sub_avg_le μ hρU_int hσU_int fun U => ?_
    have hr := replace_switches p (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U) (basisProjection (U : CMatrix (Fin d)))
      (hidden_basis_kraus_complete _ U.2.1 U.2.2) (OLB.ofKraus_promiseDephasingKraus_eq hp _) T
    rw [normalizedTraceDistance_eq, traceNormDistance_eq_traceNorm_sub] at hr
    have hr' : traceNorm (ρU U - σU U) ≤ (2 : ℝ) * (TC.boxCalls true T : ℝ) * p ^ 2 := by
      linarith
    exact hr'.trans (mul_le_mul_of_nonneg_right h2s (sq_nonneg p))
  -- Piece 2: `‖E_U σU - σM‖₁ ≤ C₀ p q / √d`
  have h2 : traceNorm (OLB.avg μ σU - σM) ≤ C₀ * (p * (q : ℝ) / Real.sqrt d) := by
    have hσM_eq : σM = circuitState T' (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDepolarizingKraus (n := Fin d) p)
        (promiseDepolarizingKraus_complete hp) (promiseDepolarizingKraus_complete hp) :=
      (hT' _ _).symm
    rw [hσU_eq, hσM_eq]
    have hb := hnoisy hp T'
    have hmono : C₀ * p * (deviceCalls T : ℝ) / Real.sqrt d ≤
        C₀ * (p * (q : ℝ) / Real.sqrt d) := by
      rw [← mul_div_assoc, ← mul_assoc]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left hqR (mul_nonneg hC₀ hp.1)
    exact hb.trans hmono
  -- Piece 3: `‖σM - ρM‖₁ ≤ q p²`
  have h3 : traceNorm (σM - ρM) ≤ (q : ℝ) * p ^ 2 := by
    have hr := replace_switches p (promiseDepolarizingKraus (n := Fin d) p)
      (promiseDepolarizingKraus_complete hp) (OLB.twirledKraus (Fin d))
      (OLB.twirledKraus_complete (Fin d)) (OLB.ofKraus_promiseDepolarizingKraus_eq hp) T
    rw [normalizedTraceDistance_eq, traceNormDistance_eq_traceNorm_sub] at hr
    have hsym : traceNorm (σM - ρM) = traceNorm (ρM - σM) := by
      rw [← traceNorm_neg, neg_sub]
    rw [hsym]
    have hr' : traceNorm (ρM - σM) ≤ (2 : ℝ) * (TC.boxCalls true T : ℝ) * p ^ 2 := by
      linarith
    exact hr'.trans (mul_le_mul_of_nonneg_right h2s (sq_nonneg p))
  -- Combine by triangle inequality
  have htot : traceNorm (OLB.avg μ ρU - ρM) ≤
      2 * ((q : ℝ) * p ^ 2) + C₀ * (p * (q : ℝ) / Real.sqrt d) := by
    have ht1 := OLB.traceNorm_sub_triangle (OLB.avg μ ρU) (OLB.avg μ σU) ρM
    have ht2 := OLB.traceNorm_sub_triangle (OLB.avg μ σU) σM ρM
    linarith
  rw [normalizedTraceDistance_eq, traceNormDistance_eq_traceNorm_sub]
  have ha : 0 ≤ (q : ℝ) * p ^ 2 := by positivity
  have hb : 0 ≤ p * (q : ℝ) / Real.sqrt d := div_nonneg (mul_nonneg hp.1 (Nat.cast_nonneg q))
    (Real.sqrt_nonneg _)
  have hc1 : (1 : ℝ) ≤ max 1 (C₀ / 2) := le_max_left _ _
  have hc2 : C₀ / 2 ≤ max 1 (C₀ / 2) := le_max_right _ _
  nlinarith

/-- **TD-30, acceptance probabilities** (`noise.tex:117-118`): "Thus the distinguishing gap with
$q$ device calls is at most $O(qp^2+pq/\sqrt d)$."  The same bound for the difference between the
Haar-averaged probability that a circuit with switches of individual uses outputs `true` on the
fixed-basis device `E_{p,U}` and that probability on `M_p`. -/
theorem switch_calls_accept_gap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) [NeZero d] (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) {nb : ℕ}
      {M : Type} [Fintype M] [DecidableEq M] (T : QTree ((Fin 2 × Fin d) × M) Bool nb PUnit)
      (q : ℕ), deviceCalls T ≤ q →
      |(∫ U, switchAccept T (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) ∂unitaryHaarMeasure (a := Fin d)) -
          switchAccept T (promiseDepolarizingKraus (n := Fin d) p)
            (promiseDepolarizingKraus_complete hp)| ≤
        C * ((q : ℝ) * p ^ 2 + p * q / Real.sqrt d) := by
  obtain ⟨C, hC0, hC⟩ := switch_calls_gap
  refine ⟨2 * C, by linarith, ?_⟩
  intro d _ p hp nb M _ _ T q hq
  let μ := unitaryHaarMeasure (a := Fin d)
  let ρU : Matrix.unitaryGroup (Fin d) ℂ → CMatrix Bool := fun U =>
    switchState T (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U)
  let ρM : CMatrix Bool := switchState T (promiseDepolarizingKraus (n := Fin d) p)
    (promiseDepolarizingKraus_complete hp)
  have hint : Integrable (fun U => ρU U true true) μ :=
    OLB.integrable_haar_of_continuous ((continuous_switchState_promise hp T).matrix_elem true true)
  have hre : (∫ U, switchAccept T (promiseDephasingKraus p (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hp U) ∂μ) = (OLB.avg μ ρU true true).re :=
    (OLB.re_avg_apply μ hint).symm
  rw [hre]
  have hgap : |((OLB.avg μ ρU - ρM) true true).re| ≤ traceNorm (OLB.avg μ ρU - ρM) :=
    OLB.abs_re_apply_le_traceNorm (OLB.avg μ ρU - ρM) true
  rw [Matrix.sub_apply, Complex.sub_re] at hgap
  have htd := hC d p hp T q hq
  rw [normalizedTraceDistance_eq, traceNormDistance_eq_traceNorm_sub] at htd
  change |(OLB.avg μ ρU true true).re - (ρM true true).re| ≤ _
  linarith

/-- **TD-30: `O(1/p)` calls with switches of individual uses do not suffice**
(`noise.tex:118-119`): "For $q=O(1/p)$ this goes to zero as $p\to0$ and $d\to\infty$."

Read as a joint limit, uniform over circuits: for every constant `K` and every `ε > 0` there are
`p₀ > 0` and `d₀` such that for all `d ≥ d₀`, `p ∈ [0, p₀]` (with `p ≤ 1`) and every circuit with
switches of individual uses whose number of device uses satisfies `deviceCalls T · p ≤ K`
(`q ≤ K/p`), the distinguishing gap of `switch_calls_gap` is at most `ε`.  (At `p = 0` both
devices are the identity and the gap is `0`.) -/
theorem switch_calls_gap_tendsto (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ d₀ : ℕ, ∀ (d : ℕ) [NeZero d], d₀ ≤ d →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), p ≤ p₀ →
      ∀ {nb : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (T : QTree ((Fin 2 × Fin d) × M) O nb PUnit), (deviceCalls T : ℝ) * p ≤ K →
        normalizedTraceDistance
            (OLB.avg (unitaryHaarMeasure (a := Fin d))
              (fun U => switchState T (promiseDephasingKraus p (U : CMatrix (Fin d)))
                (promiseDephasingKraus_complete hp U)))
            (switchState T (promiseDepolarizingKraus (n := Fin d) p)
              (promiseDepolarizingKraus_complete hp)) ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := switch_calls_gap
  let C' : ℝ := max C 1
  let K' : ℝ := max K 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hCC' : C ≤ C' := le_max_left C 1
  have hKK' : K ≤ K' := le_max_left K 1
  refine ⟨ε / (2 * C' * K'), by positivity, Nat.ceil ((2 * C' * K' / ε) ^ 2) + 1, ?_⟩
  intro d _ hd p hp hp0 nb M O _ _ _ _ T hKp
  have hgap := hC d p hp T (deviceCalls T) le_rfl
  have hKp' : (deviceCalls T : ℝ) * p ≤ K' := hKp.trans hKK'
  have hterm1 : (deviceCalls T : ℝ) * p ^ 2 ≤ K' * p := by
    have hmul : (deviceCalls T : ℝ) * p ^ 2 = ((deviceCalls T : ℝ) * p) * p := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hKp' hp.1
  have hterm2 : p * (deviceCalls T : ℝ) / Real.sqrt d ≤ K' / Real.sqrt d := by
    rw [mul_comm p (deviceCalls T : ℝ)]
    exact div_le_div_of_nonneg_right hKp' (Real.sqrt_nonneg _)
  have hpart1 : C' * (K' * p) ≤ ε / 2 := by
    have h1 : C' * (K' * p) ≤ C' * (K' * (ε / (2 * C' * K'))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp0 hK'pos.le) hC'pos.le
    have heq : C' * (K' * (ε / (2 * C' * K'))) = ε / 2 := by
      have hC'ne : C' ≠ 0 := hC'pos.ne'
      have hK'ne : K' ≠ 0 := hK'pos.ne'
      field_simp [hC'ne, hK'ne]
    linarith
  have hsqrt : 2 * C' * K' / ε ≤ Real.sqrt d := by
    apply Real.le_sqrt_of_sq_le
    have hceil : (2 * C' * K' / ε) ^ 2 ≤ (Nat.ceil ((2 * C' * K' / ε) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have hd' : (Nat.ceil ((2 * C' * K' / ε) ^ 2) + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpart2 : C' * (K' / Real.sqrt d) ≤ ε / 2 := by
    have hsqrt_pos : 0 < Real.sqrt d := lt_of_lt_of_le (by positivity) hsqrt
    rw [← mul_div_assoc, div_le_iff₀ hsqrt_pos]
    have hmul : (ε / 2) * (2 * C' * K' / ε) ≤ (ε / 2) * Real.sqrt d :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    have heq : (ε / 2) * (2 * C' * K' / ε) = C' * K' := by
      have hεne : ε ≠ 0 := hε.ne'
      field_simp [hεne]
    linarith
  have hp_nonneg : 0 ≤ p := hp.1
  have hnonneg : 0 ≤ (deviceCalls T : ℝ) * p ^ 2 + p * (deviceCalls T : ℝ) / Real.sqrt d := by
    positivity
  calc normalizedTraceDistance
        (OLB.avg (unitaryHaarMeasure (a := Fin d))
          (fun U => switchState T (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U)))
        (switchState T (promiseDepolarizingKraus (n := Fin d) p)
          (promiseDepolarizingKraus_complete hp))
      ≤ C * ((deviceCalls T : ℝ) * p ^ 2 + p * (deviceCalls T : ℝ) / Real.sqrt d) := hgap
    _ ≤ C' * ((deviceCalls T : ℝ) * p ^ 2 + p * (deviceCalls T : ℝ) / Real.sqrt d) :=
        mul_le_mul_of_nonneg_right hCC' hnonneg
    _ ≤ C' * (K' * p + K' / Real.sqrt d) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC'pos.le
    _ = C' * (K' * p) + C' * (K' / Real.sqrt d) := by ring
    _ ≤ ε := by linarith

end
end Indefinite.TD
