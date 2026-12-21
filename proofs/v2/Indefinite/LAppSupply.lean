import Indefinite.LAppSupplyA
import Indefinite.LCHistory
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The Bell-pair supply and `eq:deriv` (`LAppSupply`)

Tier C module `LAppSupply` (claim `[H24]`). The supply state, the purification and the Gaussian
bound are in the imported first part `LAppSupplyA`, which is re-exported; consumers import only
this file.

**Paper.** Appendix E (`sampling.tex`), subsection `app:supply` ("Averaging a derivative over Pauli
directions").
* The supply: prepare `2m` pairs `p(U)`; "The circuit uses at most `m` pairs". "At each use take
  the next pair and increment a counter coherently. This defines an isometry `𝒱`". For identical
  pairs, `𝒱 p(U)^{⊗2m} = ⊕_{k ≤ m} v_k(U) ⊗ p(U)^{⊗(2m-k)}`, where `v_k` is the part of the
  history `v(U)` of degree `k` in `U`.
* Phases: replacing `U` by `e^{iφ}U` multiplies `v_k` by `e^{ikφ}`, and averaging over `φ`
  "separates the squared norms, also after a right derivative".
* Equation `eq:deriv`, for coefficients `W_H` independent of `U` and `A_H = W_H 𝒱`:
  `E_U ‖∑_H W_H d_H v‖² ≤ ‖∑_H A_H ρ^{1/2} Q_H‖²_HS ≤ ∫ ‖∑_H Tr(Hᵀ D) A_H ρ^{1/2} q(g)‖² dμ(g)`.
  For the first bound "differentiate the entire supply": in each counter sector the extra
  derivative on the unused pairs is orthogonal to the undifferentiated pairs by tracelessness.
* Pauli completeness: "the argument `Hᵀ/N` of a linear coefficient becomes
  `M(g) = (D - av(D) I)/n`".

**Plan.**
* lower-bound appendix outline:
  * claim `[H24]` (Part 1.D) and its proof steps (1)–(6) (Part 2): (1) the supply isometry,
    (2) the phase average, (3) the first inequality with `[ρ, Q_H] = 0`, (4)–(5) the second
    inequality (`LAppSupplyA`), (6) Pauli completeness;
  * module `LAppSupply` in §5.4, with `supplyIso`, `supply_decomp` and `eq_deriv`;
  * flag FL10.
* Tier C outline: Part 5.8 (row `LAppSupply`: imports `LAppGaussMoments`, `LCHistory`).

## Names (plan or paper → Lean)

| plan or paper | here |
|---|---|
| `v_k(U)`, `v(U)` | `supplyHistPart L k U = L k *ᵥ p(U)^{⊗k}`, `supplyHist L U = ∑ₖ v_k(U)` |
| `d_H v` (right derivative) | `supplyHistDeriv L H U` (bridge: `hasDerivAt_supplyHist`) |
| `supplyIso m` (`𝒱`) | `supplyIso L`; its sectors `supplyIsoSector L k` |
| `supply_decomp` | `supply_decomp` |
| `A_H = W_H 𝒱` | `supplyIso (fun k => W a * L k)` |
| step (2), phase average | `integral_normSq_sum_homogeneous` |
| first inequality | `supply_deriv_le_hs` |
| second inequality | `hs_le_integral_gauss` (`LAppSupplyA`) |
| `eq_deriv` | `eq_deriv`; after Pauli completeness, `eq_deriv_pauli` |
| step (6) | `pauli_completeness` |

## Conventions

* The pair conventions are those of `LAppSupplyA`: retained leg first,
  `supplyPair U (j, i) = U i j / √n`, `p(UV) = (Vᵀ ⊗ 1) p(U)`.
* **Abstract history.** `U` acts only forward, so the history is a polynomial of degree `≤ m` in
  the entries of `U`. Its degree-`k` part is a linear function of `p(U)^{⊗k}`, whose coordinates
  are `∏ₜ U_{iₜjₜ} / n^{k/2}`. The data of the history are therefore the maps
  `L k : Matrix Ω (TensorPower (c × c) k) ℂ` for `k ≤ m` (`k : Fin (m + 1)`), applied to the
  pairs in the order of use: `v_k(U) = L k *ᵥ p(U)^{⊗k}`. `Ω` is the configuration space of the
  history. The consumer (`LAppDerivUV`) produces `L` from the purified circuit of `LCHistory`.
* **Counter map.** The supply has `2m` pairs (`TensorPower (c × c) (2 * m)`). In the counter
  sector `k` the first `k` pairs (`usedPairs k`) have been used and the last `2m - k`
  (`unusedPairs k`) are untouched. Sector `k` of `𝒱` is `L k ⊗ 1` (`supplyIsoSector L k`), and
  `𝒱 = supplyIso L` stacks the sectors on `Σ k, Ω × TensorPower (c × c) (2m - k)`. For the actual
  circuit `𝒱` is an isometry. This is not assumed anywhere here (none of the statements needs
  it); `supplyIso_conjTranspose_mul_apply` reduces it to the sectors for the consumers.
* **Derivatives.** `d_H` is the right derivative `d/dt|₀ v(U e^{itH})`. It is defined
  algebraically, `d_H v_k = L k *ᵥ (i Q_H^{(k)} p(U)^{⊗k})` with
  `Q_H^{(k)} = tpOneBody k (Hᵀ ⊗ₖ 1)`. `hasDerivAt_supplyHist` identifies it with the derivative
  along any curve `u` with `u 0 = 1` and `u' 0 = i H` (entrywise).
* **Coefficients and directions.** The directions form a finite family `H : κ → Matrix c c ℂ` of
  traceless matrices ("all sums omitting `I`"). The coefficients `W : κ → Matrix X Ω ℂ` do not
  depend on `U`. They are extended trivially to the counter and the unused pairs:
  `A_a = W a 𝒱 = supplyIso (fun k => W a * L k)`.
* `ρ^{1/2}` acts on `Sym^{2m}` in occupation coordinates. `E = occupationEmbedding (2 * m)` maps
  them into the tensor power, so the paper's `A_H ρ^{1/2} q(g)` is
  `supplyIso (fun k => W a * L k) *ᵥ (E *ᵥ (supplySqrt (2 * m) *ᵥ gaussQ (2 * m) g))`.
  Hilbert–Schmidt norms are double sums of squared entries.

## Consumers

* `LAppGenerator` (`[H25]`): `supplyM`, and the supply measure and retained marginals of
  `LAppSupplyA`.
* `LAppReserve` (`[H26](1)`): `supplyIsoSector_sym`. In each counter sector the unused pairs of a
  symmetric supply form a symmetric state, so the next unused pair is exchangeable with the
  reserve.
* `LAppDerivUV` (`[H27]`): `eq_deriv_pauli` (`eq:deriv` with a single random matrix `M(g)`),
  `hasDerivAt_supplyHist`, `supply_decomp`, `supplyIso_conjTranspose_mul_apply`.

## Proof routes

* `tpVec_split`: `Fin (2m)` splits as the first `k` and the last `2m - k` indices
  (`Fin.prod_univ_add` after `2m = k + (2m - k)`, or `Finset.prod_filter_mul_prod_filter_not`
  for the predicate `i < k`); `Equiv.apply_symm_apply` for `tensorPowerEquiv`.
* `supply_decomp`: `w ↦ (usedPairs k w, unusedPairs k w)` is a bijection
  `TensorPower (c × c) (2m) ≃ TensorPower (c × c) k × TensorPower (c × c) (2m - k)` (build it from
  `tensorPowerEquiv` and `Fin.append`). Sum over the fibre `unusedPairs k w = x.2.2` and use
  `tpVec_split`.
* `supplyIso_conjTranspose_mul_apply`: `Matrix.mul_apply`, `Fintype.sum_sigma`,
  `Fintype.sum_prod_type`, and the `if` collapses the sum over the unused coordinate.
* `supplyIsoSector_sym`: permutations of the last `2m - k` sites commute with
  `supplyIsoSector L k` (as permutations of all `2m` sites fixing the first `k`) and fix the
  columns of `E` (`symmetricProjection_occupationEmbedding`). Average them to get
  `symmetricProjectionMatrix (2m - k)`.
* `hasDerivAt_supplyHist`: `supplyPair_mul`. Each coordinate of `tpVec (supplyPair (U * u t)) k`
  is a finite product of affine functions of the entries of `u t`; use `HasDerivAt.finset_prod`
  (or induction on `k`), `HasDerivAt.sum`, `HasDerivAt.const_mul`, and evaluate with `u 0 = 1`.
* `integral_normSq_sum_homogeneous`: for `ζ` an `(m+1)`-th root of unity, `ζ • 1` is unitary and
  `U ↦ (ζ • 1) * U` preserves the Haar measure (left invariance, `integral_mul_left_eq_self`).
  Average the left side over the `m + 1` roots and use `∑_ζ ζ^{k - k'} = 0` for
  `0 < |k - k'| ≤ m` (`IsPrimitiveRoot.geom_sum_eq_zero`; `Complex.isPrimitiveRoot_exp`).
  Integrability: continuity on the compact unitary group.
* `supply_deriv_le_hs` (`[H24](2)–(3)`):
  1. apply `integral_normSq_sum_homogeneous` to
     `Y k U = ∑ₐ W a *ᵥ (L k *ᵥ (i Q_{H a}^{(k)} p(U)^{⊗k}))` (homogeneous of degree `k`:
     `supplyPair_smul`, `tpVec_smul`);
  2. in sector `k`, `∑ₐ (W a L k ⊗ 1) Q_{H a}^{(2m)} p(U)^{⊗2m} = (-i) Y k U ⊗ p(U)^{⊗(2m-k)} +
     ∑ₐ W a v_k(U) ⊗ Q_{H a}^{(2m-k)} p(U)^{⊗(2m-k)}` (`supply_decomp` with `tpOneBody` split
     into the sites `< k` and `≥ k`);
  3. the two terms are orthogonal: `⟨p^{⊗r}, Q_H^{(r)} p^{⊗r}⟩ = r Tr(H)/n = 0`
     (`star_supplyPair_kronecker_mulVec`), and `‖p(U)‖ = 1` (`sum_normSq_supplyPair`);
  4. sum over the sectors, write `p(U)^{⊗2m} = E ψ_U` (`occupationEmbedding_mulVec_supplyVec`) and
     `Q_H E = E symOneBody` (`tpOneBody_mul_occupationEmbedding`), then use
     `E_U ‖Z ψ_U‖² = Tr(Z ρ Z†) = ‖Z ρ^{1/2}‖²_HS` (`trace_mul_supplyState`,
     `supplySqrt_mul_self`, `supplySqrt_isHermitian`) and `supplySqrt_commute`.
* `eq_deriv`: `supply_deriv_le_hs`, then `hs_le_integral_gauss` with
  `B a = supplyIso (fun k => W a * L k) * E * supplySqrt (2m)` and `Matrix.mulVec_mulVec`.
* `pauli_completeness`: `map_sum`, `map_smul`, the hypothesis at `Z = gaussD g`, and unfold
  `supplyM` (for `n = 0` both sides vanish).
* `eq_deriv_pauli`: `eq_deriv` with `W a = Wmap ((n²)⁻¹ • (H a)ᵀ)`. In the integrand,
  `∑ₐ Tr(H aᵀ D) • (supplyIso (fun k => W a * L k) *ᵥ ψ) = supplyIso (fun k => Wmap (M g) * L k) *ᵥ ψ`,
  by linearity of `supplyIso` in `L`, `Matrix.sum_mul`, `Finset.sum_smul`, and
  `pauli_completeness`.

`LCHistory` is imported as in the master plan. None of the statements here uses it; it is
available to the proofs that build `L` from a purified circuit.

Private helpers, if any, go in the namespace `Indefinite.LApp.LAppSupplyAux`.
-/

set_option autoImplicit false

namespace Indefinite.LApp

open MeasureTheory ComplexConjugate QIT
open scoped Nat Matrix ComplexOrder MatrixOrder Kronecker

noncomputable section

namespace LAppSupplyAux

theorem used_lt {m : ℕ} (k : Fin (m + 1)) (i : Fin k) : (i : ℕ) < 2 * m := by
  have hk := k.2
  have hi := i.2
  omega

theorem unused_lt {m : ℕ} (k : Fin (m + 1)) (j : Fin (2 * m - k)) : (k : ℕ) + j < 2 * m := by
  have hj := j.2
  omega

end LAppSupplyAux

variable {c : Type} [Fintype c] [DecidableEq c] {m : ℕ} {Ω : Type*}

/-! ### Used and unused pairs -/

/-- In the counter sector `k`, the used pairs are the first `k` pairs of the supply, in order of
use. -/
def usedPairs (k : Fin (m + 1)) (w : QIT.TensorPower (c × c) (2 * m)) :
    QIT.TensorPower (c × c) k :=
  (QIT.tensorPowerEquiv (a := c × c) k).symm fun i =>
    QIT.tensorPowerEquiv (a := c × c) (2 * m) w ⟨(i : ℕ), LAppSupplyAux.used_lt k i⟩

/-- In the counter sector `k`, the unused pairs are the last `2m - k` pairs of the supply. -/
def unusedPairs (k : Fin (m + 1)) (w : QIT.TensorPower (c × c) (2 * m)) :
    QIT.TensorPower (c × c) (2 * m - k) :=
  (QIT.tensorPowerEquiv (a := c × c) (2 * m - k)).symm fun j =>
    QIT.tensorPowerEquiv (a := c × c) (2 * m) w
      ⟨(k : ℕ) + (j : ℕ), LAppSupplyAux.unused_lt k j⟩

/-- `v^{⊗2m} = v^{⊗k} ⊗ v^{⊗(2m-k)}` along the split into used and unused pairs. -/
theorem tpVec_split (v : c × c → ℂ) (k : Fin (m + 1)) (w : QIT.TensorPower (c × c) (2 * m)) :
    tpVec v (2 * m) w = tpVec v k (usedPairs k w) * tpVec v (2 * m - k) (unusedPairs k w) := by
  let f : Fin (2 * m) → c × c := QIT.tensorPowerEquiv (a := c × c) (2 * m) w
  have heq : (k : ℕ) + (2 * m - k) = 2 * m := by
    have hk := k.2
    omega
  simp only [tpVec_apply, usedPairs, unusedPairs, Equiv.apply_symm_apply]
  have hre : ∏ t : Fin (2 * m), v (f t) = ∏ t : Fin ((k : ℕ) + (2 * m - k)), v (f (t.cast heq)) :=
    (Equiv.prod_comp (finCongr heq) (fun t : Fin (2 * m) => v (f t))).symm
  rw [hre, Fin.prod_univ_add]
  congr 1

/-! ### The counter isometry `𝒱` -/

/-- The counter sector `k` of `𝒱`: `L k` on the used pairs, tensored with the identity on the
unused pairs. -/
def supplyIsoSector (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (k : Fin (m + 1)) :
    Matrix (Ω × QIT.TensorPower (c × c) (2 * m - k)) (QIT.TensorPower (c × c) (2 * m)) ℂ :=
  Matrix.of fun x w => if unusedPairs k w = x.2 then L k x.1 (usedPairs k w) else 0

/-- **The counter map `𝒱`** (plan: `supplyIso`, `[H24](1)`). It sends the `2m` supply pairs to
`⊕_{k ≤ m} ℂ^Ω ⊗ (ℂ^c ⊗ ℂ^c)^{⊗(2m-k)}`, with the sector `k` given by `supplyIsoSector L k`. -/
def supplyIso (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ) :
    Matrix (Σ k : Fin (m + 1), Ω × QIT.TensorPower (c × c) (2 * m - k))
      (QIT.TensorPower (c × c) (2 * m)) ℂ :=
  Matrix.of fun x w => supplyIsoSector L x.1 x.2 w

omit [Fintype c] in
theorem supplyIso_apply (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (x : Σ k : Fin (m + 1), Ω × QIT.TensorPower (c × c) (2 * m - k))
    (w : QIT.TensorPower (c × c) (2 * m)) :
    supplyIso L x w = supplyIsoSector L x.1 x.2 w :=
  rfl

/-! ### The history and its right derivative -/

/-- `v_k(U) = L k *ᵥ p(U)^{⊗k}`, the part of the history of degree `k` in `U`. -/
def supplyHistPart (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (k : Fin (m + 1)) (U : Matrix c c ℂ) : Ω → ℂ :=
  L k *ᵥ tpVec (supplyPair U) k

/-- The history `v(U) = ∑_{k ≤ m} v_k(U)`. -/
def supplyHist (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (U : Matrix c c ℂ) : Ω → ℂ :=
  ∑ k, supplyHistPart L k U

/-- The right derivative `d_H v(U) = d/dt|₀ v(U e^{itH})`. On the degree-`k` part it inserts
`i Hᵀ` on the retained leg of each used pair: `d_H v_k = L k *ᵥ (i ∑ₜ (Hᵀ ⊗ 1)ₜ p(U)^{⊗k})`. -/
def supplyHistDeriv (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (H U : Matrix c c ℂ) : Ω → ℂ :=
  ∑ k : Fin (m + 1), L k *ᵥ (Complex.I • (tpOneBody (k : ℕ) (Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ
    tpVec (supplyPair U) k))

/-! ### The supply decomposition -/

namespace LAppSupplyAux

private def splitPairsEquiv {c : Type} [DecidableEq c] {m : ℕ} (k : Fin (m + 1)) :
    QIT.TensorPower (c × c) (2 * m) ≃
      QIT.TensorPower (c × c) k × QIT.TensorPower (c × c) (2 * m - k) := by
  have heq : (k : ℕ) + (2 * m - k) = 2 * m := by
    have hk := k.2
    omega
  exact (QIT.tensorPowerEquiv (a := c × c) (2 * m)).trans
    ((Equiv.arrowCongr (finCongr heq).symm (Equiv.refl (c × c))).trans
      (Fin.appendEquiv (k : ℕ) (2 * m - k)).symm) |>.trans
      (Equiv.prodCongr (QIT.tensorPowerEquiv (a := c × c) k).symm
        (QIT.tensorPowerEquiv (a := c × c) (2 * m - k)).symm)

private theorem splitPairsEquiv_apply {c : Type} [DecidableEq c] {m : ℕ} (k : Fin (m + 1))
    (w : QIT.TensorPower (c × c) (2 * m)) :
    splitPairsEquiv k w = (usedPairs k w, unusedPairs k w) := by
  apply Prod.ext
  · apply (QIT.tensorPowerEquiv (a := c × c) k).injective
    funext i
    simp [splitPairsEquiv, usedPairs, Fin.appendEquiv_symm_apply]
    rfl
  · apply (QIT.tensorPowerEquiv (a := c × c) (2 * m - k)).injective
    funext j
    simp [splitPairsEquiv, unusedPairs, Fin.appendEquiv_symm_apply]
    rfl

private theorem sum_sector_apply {c : Type} [Fintype c] [DecidableEq c] {m : ℕ} {Ω : Type*}
    (k : Fin (m + 1)) (M : Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (ω : Ω) (u : QIT.TensorPower (c × c) (2 * m - k))
    (g : QIT.TensorPower (c × c) k → QIT.TensorPower (c × c) (2 * m - k) → ℂ) :
    ∑ w : QIT.TensorPower (c × c) (2 * m),
        (if unusedPairs k w = u then M ω (usedPairs k w) else 0) *
          g (usedPairs k w) (unusedPairs k w) =
      ∑ a : QIT.TensorPower (c × c) k, M ω a * g a u := by
  have h := Equiv.sum_comp (splitPairsEquiv (c := c) k).symm
    (fun w => (if unusedPairs k w = u then M ω (usedPairs k w) else 0) *
      g (usedPairs k w) (unusedPairs k w))
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single u]
  · have hs : splitPairsEquiv k ((splitPairsEquiv k).symm (a, u)) = (a, u) :=
      Equiv.apply_symm_apply _ _
    rw [splitPairsEquiv_apply] at hs
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    dsimp only at h1 h2
    rw [h1, h2, if_pos rfl]
  · intro u' _ hu'
    have hs : splitPairsEquiv k ((splitPairsEquiv k).symm (a, u')) = (a, u') :=
      Equiv.apply_symm_apply _ _
    rw [splitPairsEquiv_apply] at hs
    have h2 := congrArg Prod.snd hs
    dsimp only at h2
    rw [h2, if_neg hu', zero_mul]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

private def extendPerm {m : ℕ} (k : Fin (m + 1)) (σ : Equiv.Perm (Fin (2 * m - k))) :
    Equiv.Perm (Fin (2 * m)) := by
  have heq : (k : ℕ) + (2 * m - k) = 2 * m := by
    have hk := k.2
    omega
  exact (finCongr heq).symm.trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl (Fin k)) σ).trans
        (finSumFinEquiv.trans (finCongr heq))))

private theorem extendPerm_symm_used {m : ℕ} (k : Fin (m + 1))
    (σ : Equiv.Perm (Fin (2 * m - k))) (i : Fin k) :
    (extendPerm k σ)⁻¹ ⟨(i : ℕ), used_lt k i⟩ = ⟨(i : ℕ), used_lt k i⟩ := by
  apply (extendPerm k σ).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have heq : (k : ℕ) + (2 * m - k) = 2 * m := by
    have hk := k.2
    omega
  apply Fin.ext
  dsimp only [extendPerm]
  simp only [Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  have h1 : finSumFinEquiv.symm (Fin.cast heq.symm ⟨(i : ℕ), used_lt k i⟩) = Sum.inl i := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finSumFinEquiv_apply_left]
  rw [h1]
  simp [finSumFinEquiv_apply_left]

private theorem extendPerm_symm_unused {m : ℕ} (k : Fin (m + 1))
    (σ : Equiv.Perm (Fin (2 * m - k))) (j : Fin (2 * m - k)) :
    (extendPerm k σ)⁻¹ ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩ =
      ⟨(k : ℕ) + ((σ⁻¹ j : Fin (2 * m - k)) : ℕ), unused_lt k (σ⁻¹ j)⟩ := by
  apply (extendPerm k σ).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have heq : (k : ℕ) + (2 * m - k) = 2 * m := by
    have hk := k.2
    omega
  apply Fin.ext
  dsimp only [extendPerm]
  simp only [Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  have h1 : finSumFinEquiv.symm
      (Fin.cast heq.symm ⟨(k : ℕ) + ((σ⁻¹ j : Fin (2 * m - k)) : ℕ), unused_lt k (σ⁻¹ j)⟩) =
      Sum.inr (σ⁻¹ j) := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finSumFinEquiv_apply_right]
  rw [h1]
  simp [finSumFinEquiv_apply_right]

private theorem usedPairs_permEquiv {c : Type} [DecidableEq c] {m : ℕ}
    (k : Fin (m + 1)) (σ : Equiv.Perm (Fin (2 * m - k)))
    (w : QIT.TensorPower (c × c) (2 * m)) :
    usedPairs k (QIT.permEquiv (2 * m) (extendPerm k σ) w) = usedPairs k w := by
  apply (QIT.tensorPowerEquiv (a := c × c) k).injective
  funext i
  simp only [usedPairs, Equiv.apply_symm_apply, QIT.tensorPowerEquiv_permEquiv,
    extendPerm_symm_used]

private theorem unusedPairs_permEquiv {c : Type} [DecidableEq c] {m : ℕ}
    (k : Fin (m + 1)) (σ : Equiv.Perm (Fin (2 * m - k)))
    (w : QIT.TensorPower (c × c) (2 * m)) :
    unusedPairs k (QIT.permEquiv (2 * m) (extendPerm k σ) w) =
      QIT.permEquiv (2 * m - k) σ (unusedPairs k w) := by
  apply (QIT.tensorPowerEquiv (a := c × c) (2 * m - k)).injective
  funext j
  simp only [unusedPairs, Equiv.apply_symm_apply, QIT.tensorPowerEquiv_permEquiv,
    extendPerm_symm_unused]

private theorem tpSite_mulVec_tpVec {c : Type} [Fintype c] [DecidableEq c]
    (r : ℕ) (t : Fin r) (M : Matrix (c × c) (c × c) ℂ) (v : c × c → ℂ)
    (w : QIT.TensorPower (c × c) r) :
    (tpSite r t M *ᵥ tpVec v r) w =
      (M *ᵥ v) (QIT.tensorPowerEquiv r w t) *
        ∏ s ∈ Finset.univ.erase t, v (QIT.tensorPowerEquiv r w s) := by
  let f := QIT.tensorPowerEquiv (a := c × c) r w
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (QIT.tensorPowerEquiv (a := c × c) r).symm]
  simp only [tpSite_apply, tpVec_apply, Equiv.apply_symm_apply]
  have hterm : ∀ g : Fin r → c × c,
      (if ∀ s, s ≠ t → f s = g s then M (f t) (g t) else 0) * ∏ s, v (g s) =
        if g = Function.update f t (g t) then
          M (f t) (g t) * v (g t) * ∏ s ∈ Finset.univ.erase t, v (f s)
        else 0 := by
    intro g
    have hiff : (∀ s, s ≠ t → f s = g s) ↔ g = Function.update f t (g t) := by
      constructor
      · intro h
        funext s
        by_cases hst : s = t
        · subst hst; simp
        · simp [hst, (h s hst).symm]
      · intro h s hst
        have hs := congrFun h s
        simp [hst] at hs
        exact hs.symm
    by_cases h : ∀ s, s ≠ t → f s = g s
    · rw [if_pos h, if_pos (hiff.mp h)]
      have hprod : ∏ s, v (g s) = v (g t) * ∏ s ∈ Finset.univ.erase t, v (f s) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun s => v (g s)) (Finset.mem_univ t)]
        congr 1
        refine Finset.prod_congr rfl fun s hs => ?_
        rw [h s (Finset.ne_of_mem_erase hs)]
      rw [hprod]
      ring
    · rw [if_neg h, if_neg (mt hiff.mpr h), zero_mul]
  rw [Finset.sum_congr rfl fun g _ => hterm g]
  have hinj : ∀ a : c × c,
      ∑ g : Fin r → c × c,
        (if g = Function.update f t (g t) ∧ g t = a then
          M (f t) (g t) * v (g t) * ∏ s ∈ Finset.univ.erase t, v (f s)
        else 0) =
      M (f t) a * v a * ∏ s ∈ Finset.univ.erase t, v (f s) := by
    intro a
    rw [Finset.sum_eq_single (Function.update f t a)]
    · simp
    · intro g _ hg
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hg (h2 ▸ h1)
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ g : Fin r → c × c,
          (if g = Function.update f t (g t) then
            M (f t) (g t) * v (g t) * ∏ s ∈ Finset.univ.erase t, v (f s)
          else 0)
      = ∑ g : Fin r → c × c, ∑ a : c × c,
          (if g = Function.update f t (g t) ∧ g t = a then
            M (f t) (g t) * v (g t) * ∏ s ∈ Finset.univ.erase t, v (f s)
          else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (g t)]
        · simp
        · intro a _ ha
          simp [Ne.symm ha]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = ∑ a : c × c, M (f t) a * v a * ∏ s ∈ Finset.univ.erase t, v (f s) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => hinj a
    _ = (M *ᵥ v) (f t) * ∏ s ∈ Finset.univ.erase t, v (f s) := by
        rw [← Finset.sum_mul]
        rfl

private theorem tpOneBody_split_mulVec {c : Type} [Fintype c] [DecidableEq c] {m : ℕ}
    (k : Fin (m + 1)) (M : Matrix (c × c) (c × c) ℂ) (v : c × c → ℂ)
    (w : QIT.TensorPower (c × c) (2 * m)) :
    (tpOneBody (2 * m) M *ᵥ tpVec v (2 * m)) w =
      (tpOneBody (k : ℕ) M *ᵥ tpVec v k) (usedPairs k w) * tpVec v (2 * m - k) (unusedPairs k w) +
      tpVec v k (usedPairs k w) *
        (tpOneBody (2 * m - k) M *ᵥ tpVec v (2 * m - k)) (unusedPairs k w) := by
  have heq : (k : ℕ) + (2 * m - k) = 2 * m := by
    have hk := k.2
    omega
  have hprod_split : ∀ (f : Fin (2 * m) → ℂ),
      ∏ s : Fin (2 * m), f s =
        (∏ i : Fin k, f ⟨(i : ℕ), used_lt k i⟩) *
          (∏ j : Fin (2 * m - k), f ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩) := by
    intro f
    have hre : ∏ s : Fin (2 * m), f s = ∏ s : Fin ((k : ℕ) + (2 * m - k)), f (s.cast heq) :=
      (Equiv.prod_comp (finCongr heq) f).symm
    rw [hre, Fin.prod_univ_add]
    congr 1
  have hsum_split : ∀ (f : Fin (2 * m) → ℂ),
      ∑ s : Fin (2 * m), f s =
        (∑ i : Fin k, f ⟨(i : ℕ), used_lt k i⟩) +
          (∑ j : Fin (2 * m - k), f ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩) := by
    intro f
    have hre : ∑ s : Fin (2 * m), f s = ∑ s : Fin ((k : ℕ) + (2 * m - k)), f (s.cast heq) :=
      (Equiv.sum_comp (finCongr heq) f).symm
    rw [hre, Fin.sum_univ_add]
    congr 1
  let fw := QIT.tensorPowerEquiv (a := c × c) (2 * m) w
  have hleft : ∀ i : Fin k,
      (tpSite (2 * m) ⟨(i : ℕ), used_lt k i⟩ M *ᵥ tpVec v (2 * m)) w =
        (tpSite (k : ℕ) i M *ᵥ tpVec v k) (usedPairs k w) * tpVec v (2 * m - k) (unusedPairs k w) := by
    intro i
    rw [tpSite_mulVec_tpVec, tpSite_mulVec_tpVec]
    simp only [usedPairs, unusedPairs, Equiv.apply_symm_apply, tpVec_apply]
    let g : Fin (2 * m) → ℂ := fun s => if s = ⟨(i : ℕ), used_lt k i⟩ then 1 else v (fw s)
    have h1 : ∏ s ∈ Finset.univ.erase ⟨(i : ℕ), used_lt k i⟩, v (fw s) = ∏ s, g s := by
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ ⟨(i : ℕ), used_lt k i⟩)]
      simp only [g, if_true, one_mul]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [if_neg (Finset.ne_of_mem_erase hs)]
    have h2 : ∏ i' ∈ Finset.univ.erase i, v (fw ⟨(i' : ℕ), used_lt k i'⟩) =
        ∏ i' : Fin k, g ⟨(i' : ℕ), used_lt k i'⟩ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i' : Fin k => g ⟨(i' : ℕ), used_lt k i'⟩)
        (Finset.mem_univ i)]
      simp only [g, if_true, one_mul]
      refine Finset.prod_congr rfl fun i' hi' => ?_
      have hne : (⟨(i' : ℕ), used_lt k i'⟩ : Fin (2 * m)) ≠ ⟨(i : ℕ), used_lt k i⟩ :=
        fun h => Finset.ne_of_mem_erase hi' (Fin.ext (Fin.mk.inj h))
      rw [if_neg hne]
    have h3 : ∏ j : Fin (2 * m - k), g ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩ =
        ∏ j : Fin (2 * m - k), v (fw ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩) :=
      Finset.prod_congr rfl fun j _ => by
        have hne : (⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩ : Fin (2 * m)) ≠ ⟨(i : ℕ), used_lt k i⟩ :=
          fun h => by
            have := congrArg Fin.val h
            dsimp only at this
            have hi := i.2
            omega
        simp only [g, if_neg hne]
    rw [h1, hprod_split g, h2, h3]
    ring
  have hright : ∀ j : Fin (2 * m - k),
      (tpSite (2 * m) ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩ M *ᵥ tpVec v (2 * m)) w =
        tpVec v k (usedPairs k w) *
          (tpSite (2 * m - k) j M *ᵥ tpVec v (2 * m - k)) (unusedPairs k w) := by
    intro j
    rw [tpSite_mulVec_tpVec, tpSite_mulVec_tpVec]
    simp only [usedPairs, unusedPairs, Equiv.apply_symm_apply, tpVec_apply]
    let g : Fin (2 * m) → ℂ :=
      fun s => if s = ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩ then 1 else v (fw s)
    have h1 : ∏ s ∈ Finset.univ.erase ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩, v (fw s) = ∏ s, g s := by
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩)]
      simp only [g, if_true, one_mul]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [if_neg (Finset.ne_of_mem_erase hs)]
    have h2 : ∏ i : Fin k, g ⟨(i : ℕ), used_lt k i⟩ =
        ∏ i : Fin k, v (fw ⟨(i : ℕ), used_lt k i⟩) :=
      Finset.prod_congr rfl fun i _ => by
        have hne : (⟨(i : ℕ), used_lt k i⟩ : Fin (2 * m)) ≠ ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩ :=
          fun h => by
            have := congrArg Fin.val h
            dsimp only at this
            have hi := i.2
            omega
        simp only [g, if_neg hne]
    have h3 : ∏ j' ∈ Finset.univ.erase j, v (fw ⟨(k : ℕ) + (j' : ℕ), unused_lt k j'⟩) =
        ∏ j' : Fin (2 * m - k), g ⟨(k : ℕ) + (j' : ℕ), unused_lt k j'⟩ := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j' : Fin (2 * m - k) => g ⟨(k : ℕ) + (j' : ℕ), unused_lt k j'⟩)
        (Finset.mem_univ j)]
      simp only [g, if_true, one_mul]
      refine Finset.prod_congr rfl fun j' hj' => ?_
      have hne : (⟨(k : ℕ) + (j' : ℕ), unused_lt k j'⟩ : Fin (2 * m)) ≠
          ⟨(k : ℕ) + (j : ℕ), unused_lt k j⟩ :=
        fun h => Finset.ne_of_mem_erase hj' (Fin.ext (by
          have := congrArg Fin.val h
          dsimp only at this
          omega))
      rw [if_neg hne]
    rw [h1, hprod_split g, h2, h3]
    ring
  simp only [tpOneBody, Matrix.sum_mulVec, Finset.sum_apply]
  rw [hsum_split]
  simp_rw [hleft, hright, ← Finset.sum_mul, ← Finset.mul_sum]

private theorem inner_tpVec_tpOneBody_mulVec {c : Type} [Fintype c] [DecidableEq c]
    (r : ℕ) (M : Matrix (c × c) (c × c) ℂ) (v : c × c → ℂ) :
    star (tpVec v r) ⬝ᵥ (tpOneBody r M *ᵥ tpVec v r) =
      (r : ℂ) * (star v ⬝ᵥ (M *ᵥ v)) * (star v ⬝ᵥ v) ^ (r - 1) := by
  simp only [tpOneBody, Matrix.sum_mulVec, dotProduct_sum]
  have h : ∀ t : Fin r, star (tpVec v r) ⬝ᵥ (tpSite r t M *ᵥ tpVec v r) =
      (star v ⬝ᵥ (M *ᵥ v)) * (star v ⬝ᵥ v) ^ (r - 1) := by
    intro t
    simp only [dotProduct, Pi.star_apply, tpSite_mulVec_tpVec, tpVec_apply]
    rw [← Equiv.sum_comp (QIT.tensorPowerEquiv (a := c × c) r).symm]
    simp only [Equiv.apply_symm_apply]
    have hpt : ∀ f : Fin r → c × c,
        star (∏ s, v (f s)) * ((M *ᵥ v) (f t) * ∏ s ∈ Finset.univ.erase t, v (f s)) =
          ∏ s : Fin r, if s = t then star (v (f s)) * (M *ᵥ v) (f s)
            else star (v (f s)) * v (f s) := by
      intro f
      have hs : star (∏ s, v (f s)) = ∏ s, star (v (f s)) := by
        change conj (∏ s, v (f s)) = ∏ s, conj (v (f s))
        exact map_prod _ _ _
      rw [hs, ← Finset.mul_prod_erase Finset.univ (fun s => star (v (f s))) (Finset.mem_univ t),
        ← Finset.mul_prod_erase Finset.univ
          (fun s => if s = t then star (v (f s)) * (M *ᵥ v) (f s) else star (v (f s)) * v (f s))
          (Finset.mem_univ t), if_pos rfl]
      have hrest : (∏ s ∈ Finset.univ.erase t, star (v (f s))) *
            (∏ s ∈ Finset.univ.erase t, v (f s)) =
          ∏ s ∈ Finset.univ.erase t,
            if s = t then star (v (f s)) * (M *ᵥ v) (f s) else star (v (f s)) * v (f s) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s hs => by rw [if_neg (Finset.ne_of_mem_erase hs)]
      rw [← hrest]
      ring
    simp_rw [hpt]
    rw [← Fintype.prod_sum fun (s : Fin r) (x : c × c) =>
        if s = t then star (v x) * (M *ᵥ v) x else star (v x) * v x]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
    simp only [if_true]
    have hrest : ∏ s ∈ Finset.univ.erase t,
          ∑ x : c × c, (if s = t then star (v x) * (M *ᵥ v) x else star (v x) * v x) =
        (∑ x : c × c, star (v x) * v x) ^ (r - 1) := by
      have heq : ∏ s ∈ Finset.univ.erase t,
            ∑ x : c × c, (if s = t then star (v x) * (M *ᵥ v) x else star (v x) * v x) =
          ∏ _s ∈ Finset.univ.erase t, ∑ x : c × c, star (v x) * v x :=
        Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
      rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
        Fintype.card_fin]
    rw [hrest]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem sum_normSq_tpVec_local {c : Type} [Fintype c] [DecidableEq c]
    (v : c × c → ℂ) (k : ℕ) :
    ∑ w : QIT.TensorPower (c × c) k, ‖tpVec v k w‖ ^ 2 = (∑ x, ‖v x‖ ^ 2) ^ k := by
  rw [← Equiv.sum_comp (QIT.tensorPowerEquiv (a := c × c) k).symm]
  have h : ∀ f : Fin k → c × c,
      ‖tpVec v k ((QIT.tensorPowerEquiv (a := c × c) k).symm f)‖ ^ 2 = ∏ t, ‖v (f t)‖ ^ 2 := by
    intro f
    simp only [tpVec_apply, Equiv.apply_symm_apply, norm_prod, Finset.prod_pow]
  simp_rw [h]
  rw [← Fintype.prod_sum fun (_ : Fin k) x => ‖v x‖ ^ 2, Finset.prod_const, Finset.card_fin]

private theorem root_of_unity_sum {N : ℕ} (hN : 0 < N) (k k' : Fin N) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    ∑ j : Fin N, (ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ)) =
      if k = k' then (N : ℂ) else 0 := by
  intro ζ
  have hζnorm : ‖ζ‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I / (N : ℂ) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [ζ]
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hζN : ζ ^ N = 1 := by
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hgeom : ∀ r : ℕ, 0 < r → r < N → ∑ j : Fin N, (ζ ^ r) ^ (j : ℕ) = 0 := by
    intro r hr0 hrN
    have hne : ζ ^ r ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hdiv : ((r : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((r : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I)
            = (r : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      have hq : (r : ℂ) / (N : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hdiv
      have hrn : (r : ℤ) = n * (N : ℤ) := by
        have h' : (r : ℂ) = (n : ℂ) * (N : ℂ) := (div_eq_iff hNc).mp hq
        exact_mod_cast h'
      have hNpos : (0 : ℤ) < (N : ℤ) := by omega
      by_cases hnpos : n ≤ 0
      · have : n * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnpos hNpos.le
        omega
      · have : (N : ℤ) ≤ n * (N : ℤ) := by
          have : 1 ≤ n := by omega
          nlinarith
        omega
    have hpowN : (ζ ^ r) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
    calc ∑ j : Fin N, (ζ ^ r) ^ (j : ℕ)
        = ∑ j ∈ Finset.range N, (ζ ^ r) ^ j := Fin.sum_univ_eq_sum_range _ N
      _ = ((ζ ^ r) ^ N - 1) / (ζ ^ r - 1) := geom_sum_eq hne N
      _ = 0 := by rw [hpowN, sub_self, zero_div]
  have hunit : ∀ a : ℕ, ζ ^ a * conj (ζ ^ a) = 1 := by
    intro a
    rw [mul_comm, Complex.conj_mul', norm_pow, hζnorm, one_pow]
    norm_num
  by_cases heq : k = k'
  · subst heq
    rw [if_pos rfl]
    have h1 : ∀ j : Fin N, (ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k : ℕ)) = 1 :=
      fun j => by rw [← pow_mul]; exact hunit _
    simp_rw [h1]
    simp
  · rw [if_neg heq]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hpt : ∀ j : Fin N,
          (ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ)) =
            conj ((ζ ^ ((k' : ℕ) - (k : ℕ))) ^ (j : ℕ)) := by
        intro j
        have hsplit : (j : ℕ) * (k' : ℕ) = (j : ℕ) * (k : ℕ) + ((k' : ℕ) - (k : ℕ)) * (j : ℕ) := by
          have : (k : ℕ) ≤ (k' : ℕ) := Nat.le_of_lt hlt
          zify [this]
          ring
        rw [← pow_mul, ← pow_mul, ← pow_mul, hsplit, pow_add, map_mul]
        calc ζ ^ ((j : ℕ) * (k : ℕ)) *
              (conj (ζ ^ ((j : ℕ) * (k : ℕ))) * conj (ζ ^ (((k' : ℕ) - (k : ℕ)) * (j : ℕ))))
            = (ζ ^ ((j : ℕ) * (k : ℕ)) * conj (ζ ^ ((j : ℕ) * (k : ℕ)))) *
                conj (ζ ^ (((k' : ℕ) - (k : ℕ)) * (j : ℕ))) := by ring
          _ = conj (ζ ^ (((k' : ℕ) - (k : ℕ)) * (j : ℕ))) := by rw [hunit, one_mul]
      simp_rw [hpt]
      rw [← map_sum, hgeom ((k' : ℕ) - (k : ℕ)) (by omega) (by omega), map_zero]
    · have hpt : ∀ j : Fin N,
          (ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ)) =
            (ζ ^ ((k : ℕ) - (k' : ℕ))) ^ (j : ℕ) := by
        intro j
        have hsplit : (j : ℕ) * (k : ℕ) = (j : ℕ) * (k' : ℕ) + ((k : ℕ) - (k' : ℕ)) * (j : ℕ) := by
          have : (k' : ℕ) ≤ (k : ℕ) := Nat.le_of_lt hgt
          zify [this]
          ring
        rw [← pow_mul, ← pow_mul, ← pow_mul, hsplit, pow_add]
        calc ζ ^ ((j : ℕ) * (k' : ℕ)) * ζ ^ (((k : ℕ) - (k' : ℕ)) * (j : ℕ)) *
              conj (ζ ^ ((j : ℕ) * (k' : ℕ)))
            = (ζ ^ ((j : ℕ) * (k' : ℕ)) * conj (ζ ^ ((j : ℕ) * (k' : ℕ)))) *
                ζ ^ (((k : ℕ) - (k' : ℕ)) * (j : ℕ)) := by ring
          _ = ζ ^ (((k : ℕ) - (k' : ℕ)) * (j : ℕ)) := by rw [hunit, one_mul]
      simp_rw [hpt]
      exact hgeom ((k : ℕ) - (k' : ℕ)) (by omega) (by omega)

end LAppSupplyAux

/-- **`supply_decomp`** (`[H24](1)`):
`𝒱 p(U)^{⊗2m} = ⊕_{k ≤ m} v_k(U) ⊗ p(U)^{⊗(2m-k)}`, for every matrix `U`. -/
theorem supply_decomp (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (U : Matrix c c ℂ) :
    supplyIso L *ᵥ tpVec (supplyPair U) (2 * m) =
      fun x => supplyHistPart L x.1 U x.2.1 * tpVec (supplyPair U) (2 * m - x.1) x.2.2 := by
  funext ⟨k, ω, u⟩
  simp only [Matrix.mulVec, dotProduct, supplyIso_apply, supplyIsoSector, Matrix.of_apply,
    tpVec_split _ k]
  rw [LAppSupplyAux.sum_sector_apply k (L k) ω u
    (fun a b => tpVec (supplyPair U) k a * tpVec (supplyPair U) (2 * m - k) b)]
  simp only [supplyHistPart, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The Gram matrix of `𝒱` is the sum of the Gram matrices of its sectors. On `(used, unused)`
coordinates the sector `k` contributes `L kᴴ L k ⊗ 1`. So `𝒱` is an isometry iff these
contributions add up to the identity. -/
theorem supplyIso_conjTranspose_mul_apply [Fintype Ω]
    (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (w w' : QIT.TensorPower (c × c) (2 * m)) :
    ((supplyIso L)ᴴ * supplyIso L) w w' =
      ∑ k, if unusedPairs k w = unusedPairs k w' then
        ((L k)ᴴ * L k) (usedPairs k w) (usedPairs k w') else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hu : unusedPairs k w = unusedPairs k w'
  · rw [if_pos hu, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (unusedPairs k w)]
    · simp only [Matrix.conjTranspose_apply, supplyIso_apply, supplyIsoSector, Matrix.of_apply,
        if_true, if_pos hu.symm]
    · intro u _ hne
      simp only [Matrix.conjTranspose_apply, supplyIso_apply, supplyIsoSector, Matrix.of_apply,
        if_neg hne.symm, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hu]
    refine Finset.sum_eq_zero fun ω _ => Finset.sum_eq_zero fun u _ => ?_
    simp only [Matrix.conjTranspose_apply, supplyIso_apply, supplyIsoSector, Matrix.of_apply]
    by_cases h1 : unusedPairs k w = u
    · rw [if_pos h1, if_neg (fun h2 => hu (h1.trans h2.symm)), mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

/-- **Exchangeability of the unused pairs** (for `[H26](1)`). On the symmetric subspace
`Sym^{2m}` (the columns of `E = occupationEmbedding (2m)`), every counter sector maps into
`ℂ^Ω ⊗ Sym^{2m-k}`: the unused pairs remain in a symmetric state. -/
theorem supplyIsoSector_sym [Fintype Ω] [DecidableEq Ω]
    (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ) (k : Fin (m + 1)) :
    ((1 : Matrix Ω Ω ℂ) ⊗ₖ symmetricProjectionMatrix (a := c × c) (2 * m - k)) *
        supplyIsoSector L k * ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) =
      supplyIsoSector L k * ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) := by
  let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m)
  rw [Matrix.mul_assoc]
  ext ⟨ω, u⟩ p
  have hsym : (fun u' => (supplyIsoSector L k * E) (ω, u') p) ∈
      symmetricSubspace (a := c × c) (2 * m - k) := by
    rw [mem_symmetric]
    intro σ
    funext u'
    simp only [Function.comp_apply, Matrix.mul_apply, supplyIsoSector, Matrix.of_apply]
    conv_lhs => rw [← Equiv.sum_comp (QIT.permEquiv (a := c × c) (2 * m)
      (LAppSupplyAux.extendPerm k σ))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [LAppSupplyAux.usedPairs_permEquiv, LAppSupplyAux.unusedPairs_permEquiv]
    have hE : E (QIT.permEquiv (2 * m) (LAppSupplyAux.extendPerm k σ) w) p = E w p := by
      show tensorPowerProfileUnitVector p
          (QIT.permEquiv (2 * m) (LAppSupplyAux.extendPerm k σ) w) =
        tensorPowerProfileUnitVector p w
      rw [tensorPowerProfileUnitVector_apply, tensorPowerProfileUnitVector_apply]
      have hiff' : QIT.permEquiv (2 * m) (LAppSupplyAux.extendPerm k σ) w ∈
            tensorPowerProfileClass p ↔ w ∈ tensorPowerProfileClass p := by
        rw [mem_tensorPowerProfileClass, mem_tensorPowerProfileClass,
          tensorPowerTypeProfile_eq_of_permEquiv]
      by_cases hw : w ∈ tensorPowerProfileClass p
      · rw [if_pos (hiff'.mpr hw), if_pos hw]
      · rw [if_neg (mt hiff'.mp hw), if_neg hw]
    have hiff : QIT.permEquiv (2 * m - k) σ (unusedPairs k w) =
        QIT.permEquiv (2 * m - k) σ u' ↔ unusedPairs k w = u' :=
      (QIT.permEquiv (a := c × c) (2 * m - k) σ).injective.eq_iff
    rw [hE]
    by_cases h : unusedPairs k w = u'
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hfix := congrFun
    ((mem_symmetric_iff_symmetricProjectionMatrix_mulVec_eq_self (2 * m - k) _).mp hsym) u
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ω]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    simpa only [Matrix.mulVec, dotProduct] using hfix
  · intro ω' _ hω'
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne' hω', zero_mul,
      Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ ω) h

/-! ### Degrees and derivatives -/

/-- `v_k(ζ U) = ζ^k v_k(U)` ("`U` only occurs in the forward direction"). -/
theorem supplyHistPart_smul (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (k : Fin (m + 1)) (ζ : ℂ) (U : Matrix c c ℂ) :
    supplyHistPart L k (ζ • U) = ζ ^ (k : ℕ) • supplyHistPart L k U := by
  simp only [supplyHistPart, supplyPair_smul, tpVec_smul, Matrix.mulVec_smul]

/-- `supplyHistDeriv` is the right derivative: along any curve `u` of matrices with `u 0 = 1` and
entrywise derivative `i H` at `0` (for instance `u t = e^{itH}`), the history `v(U u(t))` has the
derivative `d_H v(U)` at `t = 0`. -/
theorem hasDerivAt_supplyHist (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (H U : Matrix c c ℂ) (u : ℝ → Matrix c c ℂ) (hu0 : u 0 = 1)
    (hu : ∀ i j, HasDerivAt (fun t => u t i j) (Complex.I * H i j) 0) (ω : Ω) :
    HasDerivAt (fun t => supplyHist L (U * u t) ω) (supplyHistDeriv L H U ω) 0 := by
  have hp_deriv : ∀ x : c × c,
      HasDerivAt (fun t => supplyPair (U * u t) x)
        (Complex.I * (((Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ supplyPair U) x)) 0 := by
    intro x
    have hmul : (fun t => supplyPair (U * u t) x) =
        fun t => ∑ y : c × c, ((u t)ᵀ ⊗ₖ (1 : Matrix c c ℂ)) x y * supplyPair U y :=
      funext fun t => by rw [supplyPair_mul]; rfl
    rw [hmul]
    have hterm : ∀ y : c × c,
        HasDerivAt (fun t => ((u t)ᵀ ⊗ₖ (1 : Matrix c c ℂ)) x y * supplyPair U y)
          (Complex.I * ((Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) x y * supplyPair U y)) 0 := by
      intro ⟨y1, y2⟩
      have hd := (hu y1 x.1).mul_const ((1 : Matrix c c ℂ) x.2 y2 * supplyPair U (y1, y2))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
        ring
      · simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
        ring
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun y _ => hterm y).congr_deriv ?_
    rw [← Finset.mul_sum]
    rfl
  have hp0 : ∀ x : c × c, supplyPair (U * u 0) x = supplyPair U x := fun x => by
    rw [hu0, Matrix.mul_one]
  have htp_deriv : ∀ (k : Fin (m + 1)) (w : QIT.TensorPower (c × c) k),
      HasDerivAt (fun t => tpVec (supplyPair (U * u t)) k w)
        ((Complex.I • (tpOneBody (k : ℕ) (Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ tpVec (supplyPair U) k)) w) 0 := by
    intro k w
    let fw := QIT.tensorPowerEquiv (a := c × c) k w
    have h := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin k)))
      (f := fun s t => supplyPair (U * u t) (fw s))
      (f' := fun s => Complex.I * (((Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ supplyPair U) (fw s)))
      (x := 0) fun s _ => hp_deriv (fw s)
    have h' : HasDerivAt (fun t => ∏ s : Fin k, supplyPair (U * u t) (fw s))
        (∑ s : Fin k, (∏ r ∈ Finset.univ.erase s, supplyPair (U * u 0) (fw r)) *
          (Complex.I * (((Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ supplyPair U) (fw s)))) 0 := by
      have hf : (∏ s : Fin k, fun t => supplyPair (U * u t) (fw s)) =
          fun t => ∏ s : Fin k, supplyPair (U * u t) (fw s) :=
        funext fun t => Finset.prod_apply t _ _
      rw [hf] at h
      simpa only [smul_eq_mul] using h
    refine h'.congr_deriv ?_
    simp only [Pi.smul_apply, smul_eq_mul, tpOneBody, Matrix.sum_mulVec, Finset.sum_apply,
      LAppSupplyAux.tpSite_mulVec_tpVec, hp0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hpart_deriv : ∀ k : Fin (m + 1),
      HasDerivAt (fun t => supplyHistPart L k (U * u t) ω)
        ((L k *ᵥ (Complex.I • (tpOneBody (k : ℕ) (Hᵀ ⊗ₖ (1 : Matrix c c ℂ)) *ᵥ
          tpVec (supplyPair U) k))) ω) 0 := by
    intro k
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun w _ =>
      (htp_deriv k w).const_mul (L k ω w)
    exact h
  have heq : (fun t => supplyHist L (U * u t) ω) =
      fun t => ∑ k : Fin (m + 1), supplyHistPart L k (U * u t) ω :=
    funext fun t => Finset.sum_apply ω Finset.univ (fun k => supplyHistPart L k (U * u t))
  rw [heq]
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hpart_deriv k
  refine h.congr_deriv ?_
  rw [supplyHistDeriv, Finset.sum_apply]

/-- **The phase average separates the degrees** (`[H24](2)`). If `Y k` is homogeneous of degree
`k` under unit scalars, `Y k (ζ U) = ζ^k Y k U`, then
`E_U ‖∑_{k ≤ m} Y k U‖² = ∑_{k ≤ m} E_U ‖Y k U‖²` for the Haar measure. -/
theorem integral_normSq_sum_homogeneous [Nonempty c] {X : Type*} [Fintype X]
    (Y : Fin (m + 1) → Matrix c c ℂ → X → ℂ)
    (hY : ∀ (k : Fin (m + 1)) (U : Matrix c c ℂ) (ζ : ℂ), ‖ζ‖ = 1 →
      Y k (ζ • U) = ζ ^ (k : ℕ) • Y k U)
    (hc : ∀ (k : Fin (m + 1)) (x : X), Continuous fun U : Matrix c c ℂ => Y k U x) :
    ∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) =
      ∑ k, ∫ U, ∑ x, ‖Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) := by
  let N := m + 1
  have hNpos : 0 < N := Nat.succ_pos m
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζnorm : ‖ζ‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I / (N : ℂ) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [ζ]
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  let phaseU : Fin N → Matrix.unitaryGroup c ℂ := fun j =>
    ⟨(ζ ^ (j : ℕ)) • (1 : Matrix c c ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      change ((ζ ^ (j : ℕ)) • (1 : Matrix c c ℂ)) * ((ζ ^ (j : ℕ)) • (1 : Matrix c c ℂ))ᴴ = 1
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
      have h1 : ζ ^ (j : ℕ) * star (ζ ^ (j : ℕ)) = 1 := by
        change ζ ^ (j : ℕ) * conj (ζ ^ (j : ℕ)) = 1
        rw [mul_comm, Complex.conj_mul', norm_pow, hζnorm, one_pow]
        norm_num
      rw [h1, one_smul]⟩
  let Ikk : Fin N → Fin N → ℂ := fun k k' =>
    ∫ U, ∑ x, Y k (U : Matrix c c ℂ) x * conj (Y k' (U : Matrix c c ℂ) x)
      ∂QIT.unitaryHaarMeasure (a := c)
  have hint_pair : ∀ (k k' : Fin N) (x : X),
      Integrable (fun U : Matrix.unitaryGroup c ℂ =>
        Y k (U : Matrix c c ℂ) x * conj (Y k' (U : Matrix c c ℂ) x))
        (QIT.unitaryHaarMeasure (a := c)) := fun k k' x =>
    (((hc k x).comp continuous_subtype_val).mul
      (Complex.continuous_conj.comp ((hc k' x).comp continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_sum_x : ∀ (k k' : Fin N),
      Integrable (fun U : Matrix.unitaryGroup c ℂ =>
        ∑ x, Y k (U : Matrix c c ℂ) x * conj (Y k' (U : Matrix c c ℂ) x))
        (QIT.unitaryHaarMeasure (a := c)) := fun k k' =>
    integrable_finsetSum _ fun x _ => hint_pair k k' x
  have hshift : ∀ j : Fin N,
      (∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℂ) =
        ∑ k : Fin N, ∑ k' : Fin N,
          ((ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ))) * Ikk k k' := by
    intro j
    have hL : (∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℂ) =
        ∫ U, ((∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 : ℝ) : ℂ)
          ∂QIT.unitaryHaarMeasure (a := c) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    rw [hL, ← integral_mul_left_eq_self
      (fun U : Matrix.unitaryGroup c ℂ => ((∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 : ℝ) : ℂ))
      (phaseU j)]
    have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
        ((∑ x, ‖∑ k, Y k ((phaseU j * U : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) x‖ ^ 2 : ℝ) : ℂ) =
          ∑ k : Fin N, ∑ k' : Fin N,
            ((ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ))) *
              ∑ x, Y k (U : Matrix c c ℂ) x * conj (Y k' (U : Matrix c c ℂ) x) := by
      intro U
      have hmat : ((phaseU j * U : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) =
          (ζ ^ (j : ℕ)) • (U : Matrix c c ℂ) := by
        change ((ζ ^ (j : ℕ)) • (1 : Matrix c c ℂ)) * (U : Matrix c c ℂ) = _
        rw [Matrix.smul_mul, Matrix.one_mul]
      have hnorm : ‖ζ ^ (j : ℕ)‖ = 1 := by rw [norm_pow, hζnorm, one_pow]
      have hYφ : ∀ k : Fin N, ∀ x : X,
          Y k ((phaseU j * U : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) x =
            (ζ ^ (j : ℕ)) ^ (k : ℕ) * Y k (U : Matrix c c ℂ) x := fun k x => by
        rw [hmat, hY k (U : Matrix c c ℂ) (ζ ^ (j : ℕ)) hnorm, Pi.smul_apply, smul_eq_mul]
      rw [Complex.ofReal_sum]
      calc ∑ x : X, ((‖∑ k, Y k ((phaseU j * U : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) x‖ ^ 2 : ℝ) : ℂ)
          = ∑ x : X, (∑ k, Y k ((phaseU j * U : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) x) *
              conj (∑ k', Y k' ((phaseU j * U : Matrix.unitaryGroup c ℂ) : Matrix c c ℂ) x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
        _ = ∑ x : X, ∑ k : Fin N, ∑ k' : Fin N,
              ((ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ))) *
                (Y k (U : Matrix c c ℂ) x * conj (Y k' (U : Matrix c c ℂ) x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [hYφ, map_sum, map_mul]
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
        _ = ∑ k : Fin N, ∑ k' : Fin N,
              ((ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ))) *
                ∑ x, Y k (U : Matrix c c ℂ) x * conj (Y k' (U : Matrix c c ℂ) x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ => by rw [Finset.mul_sum]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun k' _ => (hint_sum_x k k').const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun k' _ => (hint_sum_x k k').const_mul _]
    refine Finset.sum_congr rfl fun k' _ => by rw [integral_const_mul]
  have hsum : (N : ℂ) *
        (∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℂ) =
      (N : ℂ) * ∑ k : Fin N, Ikk k k := by
    calc (N : ℂ) *
            (∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℂ)
        = ∑ j : Fin N,
            (∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin N, ∑ k : Fin N, ∑ k' : Fin N,
            ((ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ))) * Ikk k k' :=
          Finset.sum_congr rfl fun j _ => hshift j
      _ = ∑ k : Fin N, ∑ k' : Fin N,
            (∑ j : Fin N, (ζ ^ (j : ℕ)) ^ (k : ℕ) * conj ((ζ ^ (j : ℕ)) ^ (k' : ℕ))) * Ikk k k' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => by rw [Finset.sum_mul]
      _ = ∑ k : Fin N, ∑ k' : Fin N, (if k = k' then (N : ℂ) else 0) * Ikk k k' := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
          rw [LAppSupplyAux.root_of_unity_sum hNpos k k']
      _ = (N : ℂ) * ∑ k : Fin N, Ikk k k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'
            simp [Ne.symm hk']
          · intro h
            exact absurd (Finset.mem_univ k) h
  have hceq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hNpos.ne') hsum
  have hdiag : ∀ k : Fin N,
      Ikk k k = (∫ U, ∑ x, ‖Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℂ) := by
    intro k
    dsimp only [Ikk]
    have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
        ∑ x, Y k (U : Matrix c c ℂ) x * conj (Y k (U : Matrix c c ℂ) x) =
          ((∑ x, ‖Y k (U : Matrix c c ℂ) x‖ ^ 2 : ℝ) : ℂ) := fun U => by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hpt]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  simp_rw [hdiag] at hceq
  have hL : (∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℂ) =
      ((∫ U, ∑ x, ‖∑ k, Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum]
    exact integral_ofReal
  have hR : (∑ k : Fin N, ∫ U, ∑ x, ‖Y k (U : Matrix c c ℂ) x‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) : ℂ) =
      ((∑ k : Fin N, ∫ U, ∑ x, ‖Y k (U : Matrix c c ℂ) x‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum]
    exact integral_ofReal
  rw [hL, hR] at hceq
  exact Complex.ofReal_injective hceq

/-! ### `eq:deriv` -/

/-- **The first inequality of `eq:deriv`** (`[H24](2)–(3)`):
`E_U ‖∑ₐ W_a d_{H_a} v‖² ≤ ‖∑ₐ A_a ρ^{1/2} Q_{H_a}‖²_HS` with `A_a = W_a 𝒱`, for traceless
directions `H a` and coefficients `W a` independent of `U`. The right side is written in
occupation coordinates: `A_a E ρ^{1/2} Q_{H_a}` with `E = occupationEmbedding (2m)`. -/
theorem supply_deriv_le_hs [Nonempty c] [Fintype Ω] {X κ : Type*} [Fintype X] [Fintype κ]
    (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (H : κ → Matrix c c ℂ) (hH : ∀ a, (H a).trace = 0) (W : κ → Matrix X Ω ℂ) :
    ∫ U, ∑ x, ‖(∑ a, W a *ᵥ supplyHistDeriv L (H a) (U : Matrix c c ℂ)) x‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) ≤
      ∑ y, ∑ p, ‖(∑ a, supplyIso (fun k => W a * L k) *
          ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) * supplySqrt (c := c) (2 * m) *
          symOneBody (2 * m) ((H a)ᵀ ⊗ₖ (1 : Matrix c c ℂ))) y p‖ ^ 2 := by
  let M : κ → Matrix (c × c) (c × c) ℂ := fun a => (H a)ᵀ ⊗ₖ (1 : Matrix c c ℂ)
  let Y : Fin (m + 1) → Matrix c c ℂ → X → ℂ := fun k U =>
    ∑ a, W a *ᵥ (L k *ᵥ (Complex.I • (tpOneBody (k : ℕ) (M a) *ᵥ tpVec (supplyPair U) k)))
  have hsumY : ∀ U : Matrix c c ℂ,
      ∑ a, W a *ᵥ supplyHistDeriv L (H a) U = ∑ k, Y k U := by
    intro U
    dsimp only [Y, supplyHistDeriv]
    simp_rw [Matrix.mulVec_sum]
    exact Finset.sum_comm
  have hYhom : ∀ (k : Fin (m + 1)) (U : Matrix c c ℂ) (ζ : ℂ), ‖ζ‖ = 1 →
      Y k (ζ • U) = ζ ^ (k : ℕ) • Y k U := by
    intro k U ζ _
    dsimp only [Y]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [supplyPair_smul, tpVec_smul, Matrix.mulVec_smul (tpOneBody (k : ℕ) (M a)),
      smul_comm Complex.I (ζ ^ (k : ℕ)), Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hYcont : ∀ (k : Fin (m + 1)) (x : X), Continuous fun U : Matrix c c ℂ => Y k U x := by
    intro k x
    have hp : Continuous (supplyPair (c := c)) :=
      continuous_pi fun z => continuous_const.mul ((continuous_apply z.1).comp (continuous_apply z.2))
    have htp : ∀ w : QIT.TensorPower (c × c) k,
        Continuous fun U : Matrix c c ℂ => tpVec (supplyPair U) k w := fun w =>
      continuous_finsetProd _ fun s _ => (continuous_apply _).comp hp
    have heq : (fun U : Matrix c c ℂ => Y k U x) =
        fun U => ∑ a, ∑ ω, W a x ω * ∑ w, L k ω w *
          (Complex.I * ∑ w', tpOneBody (k : ℕ) (M a) w w' * tpVec (supplyPair U) k w') :=
      funext fun U => by
        dsimp only [Y]
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun ω _ =>
      continuous_const.mul (continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun w' _ =>
          continuous_const.mul (htp w'))))
  let E := ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m)
  let Z : Matrix (Σ k : Fin (m + 1), X × QIT.TensorPower (c × c) (2 * m - k))
      (QIT.TensorPower (c × c) (2 * m)) ℂ :=
    ∑ a, supplyIso (fun k => W a * L k) * tpOneBody (2 * m) (M a)
  have hZcont : ∀ y, Continuous fun U : Matrix.unitaryGroup c ℂ =>
      (Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y := by
    intro y
    have hp : Continuous fun U : Matrix.unitaryGroup c ℂ => supplyPair (U : Matrix c c ℂ) :=
      continuous_pi fun z => continuous_const.mul
        ((continuous_apply z.1).comp ((continuous_apply z.2).comp continuous_subtype_val))
    have htp : ∀ w : QIT.TensorPower (c × c) (2 * m),
        Continuous fun U : Matrix.unitaryGroup c ℂ =>
          tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m) w := fun w =>
      continuous_finsetProd _ fun s _ => (continuous_apply _).comp hp
    exact continuous_finsetSum _ fun w _ => continuous_const.mul (htp w)
  have hsector : ∀ (U : Matrix.unitaryGroup c ℂ) (k : Fin (m + 1)) (x : X),
      ∑ u : QIT.TensorPower (c × c) (2 * m - k),
          ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) ⟨k, x, u⟩‖ ^ 2 ≥
        ‖Y k (U : Matrix c c ℂ) x‖ ^ 2 := by
    intro U k x
    let v := supplyPair (U : Matrix c c ℂ)
    let r := 2 * m - k
    let α : ℂ := (-Complex.I) * Y k (U : Matrix c c ℂ) x
    let bvec : QIT.TensorPower (c × c) r → ℂ := fun u =>
      ∑ a, ((W a * L k) *ᵥ tpVec v k) x * (tpOneBody r (M a) *ᵥ tpVec v r) u
    have hdecomp : ∀ u : QIT.TensorPower (c × c) r,
        (Z *ᵥ tpVec v (2 * m)) ⟨k, x, u⟩ = α * tpVec v r u + bvec u := by
      intro u
      have h1 : (Z *ᵥ tpVec v (2 * m)) ⟨k, x, u⟩ =
          ∑ a, (supplyIso (fun k' => W a * L k') *ᵥ
            (tpOneBody (2 * m) (M a) *ᵥ tpVec v (2 * m))) ⟨k, x, u⟩ := by
        dsimp only [Z]
        rw [Matrix.sum_mulVec, Finset.sum_apply]
        refine Finset.sum_congr rfl fun a _ => by rw [← Matrix.mulVec_mulVec]
      rw [h1]
      have h2 : ∀ a : κ,
          (supplyIso (fun k' => W a * L k') *ᵥ
            (tpOneBody (2 * m) (M a) *ᵥ tpVec v (2 * m))) ⟨k, x, u⟩ =
          ((W a * L k) *ᵥ (tpOneBody (k : ℕ) (M a) *ᵥ tpVec v k)) x * tpVec v r u +
            ((W a * L k) *ᵥ tpVec v k) x * (tpOneBody r (M a) *ᵥ tpVec v r) u := by
        intro a
        simp only [Matrix.mulVec, dotProduct, supplyIso_apply, supplyIsoSector, Matrix.of_apply]
        have hsp := fun w => LAppSupplyAux.tpOneBody_split_mulVec k (M a) v w
        have hsum_eq : ∑ w, (if unusedPairs k w = u then (W a * L k) x (usedPairs k w) else 0) *
              (tpOneBody (2 * m) (M a) *ᵥ tpVec v (2 * m)) w =
            ∑ w, (if unusedPairs k w = u then (W a * L k) x (usedPairs k w) else 0) *
              ((tpOneBody (k : ℕ) (M a) *ᵥ tpVec v k) (usedPairs k w) *
                  tpVec v (2 * m - k) (unusedPairs k w) +
                tpVec v k (usedPairs k w) *
                  (tpOneBody (2 * m - k) (M a) *ᵥ tpVec v (2 * m - k)) (unusedPairs k w)) :=
          Finset.sum_congr rfl fun w _ => by rw [hsp w]
        change ∑ w, (if unusedPairs k w = u then (W a * L k) x (usedPairs k w) else 0) *
              (tpOneBody (2 * m) (M a) *ᵥ tpVec v (2 * m)) w = _
        rw [hsum_eq, LAppSupplyAux.sum_sector_apply k (W a * L k) x u
          (fun p1 p2 =>
            (tpOneBody (k : ℕ) (M a) *ᵥ tpVec v k) p1 * tpVec v r p2 +
            tpVec v k p1 * (tpOneBody r (M a) *ᵥ tpVec v r) p2)]
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        rfl
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      congr 1
      dsimp only [α, Y]
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, ← Matrix.mulVec_mulVec]
    have horth : star (fun u => α * tpVec v r u) ⬝ᵥ bvec = 0 := by
      have hterm : ∀ a : κ, star (tpVec v r) ⬝ᵥ (tpOneBody r (M a) *ᵥ tpVec v r) = 0 := by
        intro a
        rw [LAppSupplyAux.inner_tpVec_tpOneBody_mulVec,
          star_supplyPair_kronecker_mulVec U.2 (H a)ᵀ, Matrix.trace_transpose, hH a,
          mul_zero, mul_zero, zero_mul]
      dsimp only [bvec]
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hfactor : ∑ u, star (α * tpVec v r u) *
            (((W a * L k) *ᵥ tpVec v k) x * (tpOneBody r (M a) *ᵥ tpVec v r) u) =
          star α * ((W a * L k) *ᵥ tpVec v k) x *
            (star (tpVec v r) ⬝ᵥ (tpOneBody r (M a) *ᵥ tpVec v r)) := by
        simp only [dotProduct, Pi.star_apply, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hfactor, hterm a, mul_zero]
    have hpyth : ∑ u : QIT.TensorPower (c × c) r, ‖α * tpVec v r u + bvec u‖ ^ 2 =
        ∑ u, ‖α * tpVec v r u‖ ^ 2 + ∑ u, ‖bvec u‖ ^ 2 := by
      have h' : star bvec ⬝ᵥ (fun u => α * tpVec v r u) = 0 := by
        have := congrArg star horth
        rw [star_zero] at this
        simpa only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, mul_comm] using this
      have hexp : star ((fun u => α * tpVec v r u) + bvec) ⬝ᵥ ((fun u => α * tpVec v r u) + bvec) =
          star (fun u => α * tpVec v r u) ⬝ᵥ (fun u => α * tpVec v r u) + star bvec ⬝ᵥ bvec := by
        rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, h', add_zero, zero_add]
      have hself : ∀ f : QIT.TensorPower (c × c) r → ℂ,
          star f ⬝ᵥ f = ((∑ u, ‖f u‖ ^ 2 : ℝ) : ℂ) := fun f => by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun u _ => by
          change conj _ * _ = _
          rw [Complex.conj_mul']
      rw [hself, hself, hself, ← Complex.ofReal_add] at hexp
      exact_mod_cast hexp
    have hnormα : ∑ u : QIT.TensorPower (c × c) r, ‖α * tpVec v r u‖ ^ 2 =
        ‖Y k (U : Matrix c c ℂ) x‖ ^ 2 := by
      simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, LAppSupplyAux.sum_normSq_tpVec_local]
      have hv : ∑ x, ‖v x‖ ^ 2 = 1 := sum_normSq_supplyPair U.2
      rw [hv, one_pow, mul_one]
      dsimp only [α]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [show (∑ u : QIT.TensorPower (c × c) (2 * m - k),
        ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) ⟨k, x, u⟩‖ ^ 2) =
        ∑ u : QIT.TensorPower (c × c) r, ‖α * tpVec v r u + bvec u‖ ^ 2 from
      Finset.sum_congr rfl fun u _ => by rw [hdecomp u]]
    rw [hpyth, hnormα]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => sq_nonneg _)
  have h1 : ∫ U, ∑ x, ‖(∑ a, W a *ᵥ supplyHistDeriv L (H a) (U : Matrix c c ℂ)) x‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) =
      ∫ U, ∑ k, ∑ x, ‖Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) := by
    simp_rw [hsumY, Finset.sum_apply]
    rw [integral_normSq_sum_homogeneous Y hYhom hYcont]
    symm
    exact integral_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun x _ =>
        ((hYcont k x).comp continuous_subtype_val).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ U, ∑ k, ∑ x, ‖Y k (U : Matrix c c ℂ) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) ≤
      ∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) := by
    refine integral_mono
      ((continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun x _ =>
        ((hYcont k x).comp continuous_subtype_val).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_finsetSum _ fun y _ => (hZcont y).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ => hsector U k x
  let B := Z * E
  let S := supplySqrt (c := c) (2 * m)
  have h3 : ∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) =
      ∑ y, ∑ p, ‖(B * S) y p‖ ^ 2 := by
    have hpt : ∀ U : Matrix.unitaryGroup c ℂ,
        ((∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2 : ℝ) : ℂ) =
          star (supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
            ((Bᴴ * B) *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) := by
      intro U
      rw [← occupationEmbedding_mulVec_supplyVec (2 * m) (U : Matrix c c ℂ), Matrix.mulVec_mulVec]
      symm
      calc star (supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
              ((Bᴴ * B) *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ))
          = star (supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
              (Bᴴ *ᵥ (B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ))) := by
            rw [Matrix.mulVec_mulVec]
        _ = star (B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) ⬝ᵥ
              (B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = ((∑ y, ‖(B *ᵥ supplyVec (2 * m) (U : Matrix c c ℂ)) y‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
            exact Finset.sum_congr rfl fun y _ => by
              change conj _ * _ = _
              rw [Complex.conj_mul']
    have hceq : ((∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
          ∂QIT.unitaryHaarMeasure (a := c) : ℝ) : ℂ) =
        ((∑ y, ∑ p, ‖(B * S) y p‖ ^ 2 : ℝ) : ℂ) := by
      rw [show ((∫ U, ∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2
          ∂QIT.unitaryHaarMeasure (a := c) : ℝ) : ℂ) =
          ∫ U, ((∑ y, ‖(Z *ᵥ tpVec (supplyPair (U : Matrix c c ℂ)) (2 * m)) y‖ ^ 2 : ℝ) : ℂ)
            ∂QIT.unitaryHaarMeasure (a := c) from integral_ofReal.symm]
      simp_rw [hpt]
      rw [← trace_mul_supplyState, ← supplySqrt_mul_self]
      have htr : (Bᴴ * B * (S * S)).trace = ((B * S)ᴴ * (B * S)).trace := by
        have hSH : Sᴴ = S := (supplySqrt_isHermitian (c := c) (2 * m)).eq
        calc (Bᴴ * B * (S * S)).trace
            = (S * (Bᴴ * B * S)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (Sᴴ * Bᴴ * (B * S)).trace := by rw [hSH]; simp only [Matrix.mul_assoc]
          _ = ((B * S)ᴴ * (B * S)).trace := by rw [Matrix.conjTranspose_mul B S]
      rw [htr, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum,
        Complex.ofReal_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
      change conj _ * _ = _
      rw [Complex.conj_mul']
    exact Complex.ofReal_injective hceq
  have hBS : B * S = ∑ a, supplyIso (fun k => W a * L k) * E * S *
      symOneBody (2 * m) ((H a)ᵀ ⊗ₖ (1 : Matrix c c ℂ)) := by
    dsimp only [B, Z]
    rw [Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc (supplyIso (fun k => W a * L k) * tpOneBody (2 * m) (M a)) * E * S
        = supplyIso (fun k => W a * L k) * (tpOneBody (2 * m) (M a) * E) * S := by
          simp only [Matrix.mul_assoc]
      _ = supplyIso (fun k => W a * L k) * (E * symOneBody (2 * m) (M a)) * S := by
          rw [tpOneBody_mul_occupationEmbedding]
      _ = supplyIso (fun k => W a * L k) * E * (symOneBody (2 * m) (M a) * S) := by
          simp only [Matrix.mul_assoc]
      _ = supplyIso (fun k => W a * L k) * E * (S * symOneBody (2 * m) (M a)) := by
          rw [(supplySqrt_commute (c := c) (2 * m) (H a)ᵀ).eq]
      _ = supplyIso (fun k => W a * L k) * E * S * symOneBody (2 * m) (M a) := by
          simp only [Matrix.mul_assoc]
  rw [h1]
  exact h2.trans (le_of_eq (by rw [h3, hBS]))

/-- **`eq:deriv`** (`[H24]`; plan: `eq_deriv`). For traceless directions `H a` and coefficients
`W a` independent of `U`,
`E_U ‖∑ₐ W_a d_{H_a} v‖² ≤ ∫ ‖∑ₐ Tr(H_aᵀ D) A_a ρ^{1/2} q(g)‖² dμ(g)`,
with `A_a = W_a 𝒱 = supplyIso (fun k => W a * L k)`, `D = gaussD g` (retained legs first),
`ρ^{1/2} = supplySqrt (2m)` on `Sym^{2m}` and `E = occupationEmbedding (2m)`. -/
theorem eq_deriv [Nonempty c] [Fintype Ω] {X κ : Type*} [Fintype X] [Fintype κ]
    (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (H : κ → Matrix c c ℂ) (hH : ∀ a, (H a).trace = 0) (W : κ → Matrix X Ω ℂ) :
    ∫ U, ∑ x, ‖(∑ a, W a *ᵥ supplyHistDeriv L (H a) (U : Matrix c c ℂ)) x‖ ^ 2
        ∂QIT.unitaryHaarMeasure (a := c) ≤
      ∫ g, ∑ y, ‖(∑ a, ((H a)ᵀ * gaussD g).trace •
          (supplyIso (fun k => W a * L k) *ᵥ
            (ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *ᵥ
              (supplySqrt (2 * m) *ᵥ gaussQ (2 * m) g)))) y‖ ^ 2 ∂cgaussPi (c × c) := by
  refine (supply_deriv_le_hs L H hH W).trans ?_
  let B : κ → Matrix (Σ k : Fin (m + 1), X × QIT.TensorPower (c × c) (2 * m - k))
      (TensorPowerProfile (c × c) (2 * m)) ℂ := fun a =>
    supplyIso (fun k => W a * L k) * ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *
      supplySqrt (c := c) (2 * m)
  have h := hs_le_integral_gauss (2 * m) B H hH
  have hmv : ∀ (g : c × c → ℂ) (a : κ),
      B a *ᵥ gaussQ (2 * m) g =
        supplyIso (fun k => W a * L k) *ᵥ
          (ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *ᵥ
            (supplySqrt (2 * m) *ᵥ gaussQ (2 * m) g)) := fun g a => by
    dsimp only [B]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simpa only [hmv] using h

/-! ### Pauli completeness -/

/-- **Pauli completeness** (`[H24](6)`). Let the directions `H a` be complete with the identity
omitted: `∑ₐ Tr(H_aᵀ Z) H_aᵀ = n Z - Tr(Z) 1` for all `Z`. For the non-identity Paulis on `k`
qubits, `n = 2^k`, this is the Pauli expansion. Then for every linear map `Wmap`,
`∑ₐ Tr(H_aᵀ D) Wmap(H_aᵀ / N) = Wmap(M(g))` with `N = n²` and `M(g) = supplyM g`. -/
theorem pauli_completeness {κ M : Type*} [Fintype κ] [AddCommGroup M] [Module ℂ M]
    (H : κ → Matrix c c ℂ)
    (hcomp : ∀ Z : Matrix c c ℂ,
      ∑ a, ((H a)ᵀ * Z).trace • (H a)ᵀ = (Fintype.card c : ℂ) • Z - Z.trace • (1 : Matrix c c ℂ))
    (Wmap : Matrix c c ℂ →ₗ[ℂ] M) (g : c × c → ℂ) :
    ∑ a, ((H a)ᵀ * gaussD g).trace • Wmap (((Fintype.card c : ℂ) ^ 2)⁻¹ • (H a)ᵀ) =
      Wmap (supplyM g) := by
  have hlin : ∑ a, ((H a)ᵀ * gaussD g).trace • Wmap (((Fintype.card c : ℂ) ^ 2)⁻¹ • (H a)ᵀ) =
      Wmap (((Fintype.card c : ℂ) ^ 2)⁻¹ • ∑ a, ((H a)ᵀ * gaussD g).trace • (H a)ᵀ) := by
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, smul_comm]
  rw [hlin, hcomp (gaussD g)]
  congr 1
  dsimp only [supplyM]
  by_cases hn : (Fintype.card c : ℂ) = 0
  · simp [hn]
  · ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    field_simp

/-- **`eq:deriv` with a single random matrix** (`[H24]` with step (6)). For linear coefficients
`W_a = Wmap(H_aᵀ / N)` of a complete traceless family, the sum over directions becomes the
single random matrix `M(g)`:
`E_U ‖∑ₐ Wmap(H_aᵀ/N) d_{H_a} v‖² ≤ ∫ ‖Wmap(M(g)) 𝒱 ρ^{1/2} q(g)‖² dμ(g)`, where `Wmap(M(g))` is
extended trivially to the counter and the unused pairs. -/
theorem eq_deriv_pauli [Nonempty c] [Fintype Ω] {X κ : Type*} [Fintype X] [Fintype κ]
    (L : (k : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) k) ℂ)
    (H : κ → Matrix c c ℂ) (hH : ∀ a, (H a).trace = 0)
    (hcomp : ∀ Z : Matrix c c ℂ,
      ∑ a, ((H a)ᵀ * Z).trace • (H a)ᵀ = (Fintype.card c : ℂ) • Z - Z.trace • (1 : Matrix c c ℂ))
    (Wmap : Matrix c c ℂ →ₗ[ℂ] Matrix X Ω ℂ) :
    ∫ U, ∑ x, ‖(∑ a, Wmap (((Fintype.card c : ℂ) ^ 2)⁻¹ • (H a)ᵀ) *ᵥ
          supplyHistDeriv L (H a) (U : Matrix c c ℂ)) x‖ ^ 2 ∂QIT.unitaryHaarMeasure (a := c) ≤
      ∫ g, ∑ y, ‖(supplyIso (fun k => Wmap (supplyM g) * L k) *ᵥ
          (ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *ᵥ
            (supplySqrt (2 * m) *ᵥ gaussQ (2 * m) g))) y‖ ^ 2 ∂cgaussPi (c × c) := by
  let W : κ → Matrix X Ω ℂ := fun a => Wmap (((Fintype.card c : ℂ) ^ 2)⁻¹ • (H a)ᵀ)
  refine (eq_deriv L H hH W).trans (le_of_eq ?_)
  congr 1
  funext g
  refine Finset.sum_congr rfl fun ⟨k, x, u⟩ _ => ?_
  congr 2
  let ψ := ICO.MHSymmetric.occupationEmbedding (a := c × c) (2 * m) *ᵥ
    (supplySqrt (2 * m) *ᵥ gaussQ (2 * m) g)
  have hsum : ∑ a, ((H a)ᵀ * gaussD g).trace • (W a * L k) = Wmap (supplyM g) * L k := by
    have h1 : ∑ a, ((H a)ᵀ * gaussD g).trace • (W a * L k) =
        (∑ a, ((H a)ᵀ * gaussD g).trace • W a) * L k := by
      rw [Matrix.sum_mul]
      exact Finset.sum_congr rfl fun a _ => (Matrix.smul_mul _ _ _).symm
    rw [h1, pauli_completeness H hcomp Wmap g]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ a, ((H a)ᵀ * gaussD g).trace *
      ∑ w, (if unusedPairs k w = u then (W a * L k) x (usedPairs k w) else 0) * ψ w =
    ∑ w, (if unusedPairs k w = u then (Wmap (supplyM g) * L k) x (usedPairs k w) else 0) * ψ w
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hu : unusedPairs k w = u
  · simp only [if_pos hu]
    calc ∑ a, ((H a)ᵀ * gaussD g).trace * ((W a * L k) x (usedPairs k w) * ψ w)
        = (∑ a, ((H a)ᵀ * gaussD g).trace * (W a * L k) x (usedPairs k w)) * ψ w := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = (Wmap (supplyM g) * L k) x (usedPairs k w) * ψ w := by
          congr 1
          have h := congrFun (congrFun hsum x) (usedPairs k w)
          simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  · simp [hu]

end

end Indefinite.LApp
