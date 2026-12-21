import Indefinite.PBTCoxeter
import Indefinite.PBTPermRep

/-!
# PBT track 4: the local rules of the Jucys–Murphy weights (module `PBTWeightsLocal`)

* **Plan.** Tier C outline, Part 5.11, row `PBTWeightsLocal` ("joint weights: `a₁ = 0`,
  `a_{i+1} ≠ a_i`; `a_{i+1} = a_i ± 1 ⇒ s_iv = ±v`; otherwise a swapped weight occurs"), for the
  external results X1 (one-sided port-based-teleportation spectrum, `PortBound`, used by
  Lemma 9) and X2 (two-sided, `PortBoundTwoSided`, used by the fixed-error track) of Part 6,
  along the Okounkov–Vershik route.  It replaces the local half of `LAppOVSpectrum1..3` in the
  `LAppYoung*` track (lower-bound appendix outline, Part 3 item E1 and §5.1).  Imports only
  `PBTCoxeter` and `PBTPermRep`.
* **Paper.** Appendix C (`sections/locations.tex`), subsection "How many Bell pairs can share a
  register?" (`app:port`), bound `eq:portbound`, citing Christandl et al. (CMP 2021,
  Lemmas 3.6–3.7): `h(V†V − I)` is the difference of the transposition sums on all sites and on
  the remaining sites, and "on each Young diagram the sum acts by the total content" (the content
  rule, used again in Appendix D, `sections/weights.tex`, after `eq:transfer`).  On the
  Okounkov–Vershik route the content rule rests on the theorem that every joint eigenvalue vector
  (*weight*) of the Jucys–Murphy operators is the content vector of a standard tableau
  (`PBTContentVectors`).  This module proves the local rules from which that theorem follows.

## Main results

For a representation `ρ` of `S_{n+1}` and a weight `α : Fin (n + 1) → ℂ` (the eigenvalues of
`X_1, …, X_{n+1}`, 0-based), with the Coxeter generator `s_i` (`i : Fin n`) swapping the sites
`i.castSucc` and `i.succ`:

* `IsWeight.apply_zero`: `a₁ = 0` (no unitarity needed).

For a unitary `ρ` (`hρ : IsUnitaryRep ρ`):

* `IsUnitaryRep.isH2`: `(ρ s_i, X_i, X_{i+1})` satisfies the `H(2)` relations of `PBTCoxeter`;
* `IsUnitaryRep.weight_succ_ne`: `a_{i+1} ≠ a_i`;
* `IsUnitaryRep.swap_apply_eq_self`, `IsUnitaryRep.swap_apply_eq_neg`:
  `a_{i+1} = a_i ± 1 ⇒ s_iv = ±v`, with the converses `succ_of_swap_apply_eq_self` and
  `pred_of_swap_apply_eq_neg`;
* `IsUnitaryRep.heckeSwap_mem_weightSpace`: the Okounkov–Vershik swap
  `s_iv − (a_{i+1} − a_i)⁻¹v` of a weight vector has the swapped weight `α ∘ s_i`;
  `IsUnitaryRep.swap_apply_mem_sup`: `s_i` maps the weight space of `α` into the sum of the weight
  spaces of `α` and `α ∘ s_i`;
* `IsUnitaryRep.isWeight_swap`: if `a_{i+1} ≠ a_i ± 1`, the swapped weight `α ∘ s_i` occurs;
* `IsUnitaryRep.not_braid`: no weight has the pattern `(a, a ± 1, a)` in three adjacent positions
  (braid relation `sAdj_braid`).

The set of weights therefore satisfies the purely combinatorial `LocalRules` (for every `k`,
adjacency in `Fin k` written `(b : ℕ) = a + 1` as in `PBTTableauxMoves`):
`IsUnitaryRep.localRules`.  From `LocalRules` alone, chains of swaps ("moves") give
contradictions:

* `LocalRules.false_of_far`: a nonzero entry with no entry `±1` from it at an earlier position
  cannot occur (move it to the front, against `a₁ = 0`);
* `LocalRules.false_of_eq`: two equal entries `a` with no `a − e` strictly between them and at
  most one `a + e` strictly between them (`e = ±1`) cannot occur (moves produce `(a, a)` or
  `(a, a + e, a)` in adjacent positions);
* `LocalRules.false_of_obstruction`: the three patterns of `PBTTableaux`'s
  `StdTableau.obstruction_of_not_addable`, verbatim with `c i = α i.castSucc` and
  `a = α (Fin.last k)`, cannot occur in a weight.

## Conventions

* Indices are 0-based as in `PBTGroupAlgebra`: the paper's `X_{i+1}` is `jm i`, the paper's
  `a_{i+1}` is `α i`, and for `i : Fin n` the paper's `s_{i+1} = (i+1, i+2)` is
  `Equiv.swap i.castSucc i.succ` (`sAdj i` in `ℂ[S_{n+1}]`); `α i.castSucc`, `α i.succ` are the
  paper's `a_{i+1}`, `a_{i+2}`.
* Weights are complex (`Fin k → ℂ`), as in `PBTPermRep` and `PBTTableaux`; weight vectors are
  given through `v ∈ weightSpace ρ α`, weights through `IsWeight ρ α`.  The swapped weight is
  `α ∘ Equiv.swap a b`, the form of `PBTTableauxMoves` (`StdTableau.contentVec_swap`).
* The representation lemmas live on an arbitrary complex inner product space `E` (no finite
  dimension is needed); unitarity is the hypothesis `hρ : IsUnitaryRep ρ`.

## Consumers

* `PBTContentVectors` (every weight is the content vector of a standard tableau): induction on
  `k` through `restrictRep` (`IsWeight.restrict`, `IsUnitaryRep.restrict`); in the step, if the
  last entry `a` of a weight `α` is not the content of a box addable to the shape of the tableau
  `T` of the first `k` entries, `hρ.localRules.false_of_obstruction hα hc rfl
  (StdTableau.obstruction_of_not_addable T a hna)` is a contradiction.
* `PBTContentVectors2` (all tableaux of a realised shape occur): `LocalRules.swap_mem` is the
  closure hypothesis of `StdTableau.contentVec_mem_of_shape_eq`.
* `PBTShapeProjections` (the span of the weight spaces of one shape is stable under every
  `s_i`): `swap_apply_mem_sup`, `heckeSwap_mem_weightSpace`, `swap_apply_eq_self` and
  `swap_apply_eq_neg`.
* `PBTFirstRow` (on a Gelfand–Tsetlin vector whose first entries fill the first row, resp. the
  first column, the transpositions of the first sites act by `+1`, resp. `−1`):
  `swap_apply_eq_self`, `swap_apply_eq_neg`.
-/

namespace Indefinite
namespace PBT

/-! ### `a₁ = 0` -/

section Zero

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ (Equiv.Perm (Fin (n + 1))) E}

/-- **`a₁ = 0`.**  The first entry of every weight of `S_{n+1}` vanishes, because `X_1 = 0`
(0-based: `jmOp ρ 0 = 0`, `jmOp_zero`).  No unitarity is needed. -/
theorem IsWeight.apply_zero {α : Fin (n + 1) → ℂ} (hα : IsWeight ρ α) : α 0 = 0 := by
  obtain ⟨v, hv, hv0⟩ := isWeight_iff.mp hα
  have h := jmOp_apply_of_mem hv 0
  rw [jmOp_zero, LinearMap.zero_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hv0

end Zero

/-! ### The local rules in a unitary representation of `S_{n+1}` -/

section Unitary

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (Equiv.Perm (Fin (n + 1))) E}

namespace IsUnitaryRep

/-- **`H(2)` in a unitary representation.**  `(ρ s_i, X_i, X_{i+1})` satisfies the relations of
the degenerate affine Hecke algebra of `PBTCoxeter` (`IsH2.ofIsometry` for `algRep ρ`, read with
`algRep_transp` and `algRep_jm`). -/
theorem isH2 (hρ : IsUnitaryRep ρ) (i : Fin n) :
    IsH2 (ρ (Equiv.swap i.castSucc i.succ)) (jmOp ρ i.castSucc) (jmOp ρ i.succ) := by
  simpa only [sAdj_def, algRep_transp, algRep_jm] using
    IsH2.ofIsometry (algRep ρ) hρ.inner_algRep_ofPerm i

/-- **`a_{i+1} ≠ a_i`.**  Adjacent entries of a weight differ (`IsH2.weight_ne`). -/
theorem weight_succ_ne (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} (hα : IsWeight ρ α)
    (i : Fin n) : α i.succ ≠ α i.castSucc := by
  obtain ⟨v, hv, hv0⟩ := isWeight_iff.mp hα
  exact ((hρ.isH2 i).weight_ne hv0 (jmOp_apply_of_mem hv _) (jmOp_apply_of_mem hv _)).symm

/-- **`a_{i+1} = a_i + 1 ⇒ s_iv = v`** on the weight space of `α` (`IsH2.apply_eq_self`). -/
theorem swap_apply_eq_self (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) (i : Fin n) (h : α i.succ = α i.castSucc + 1) :
    ρ (Equiv.swap i.castSucc i.succ) v = v :=
  (hρ.isH2 i).apply_eq_self (jmOp_apply_of_mem hv _) (jmOp_apply_of_mem hv _) h

/-- **`a_{i+1} = a_i − 1 ⇒ s_iv = −v`** on the weight space of `α` (`IsH2.apply_eq_neg`). -/
theorem swap_apply_eq_neg (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) (i : Fin n) (h : α i.succ = α i.castSucc - 1) :
    ρ (Equiv.swap i.castSucc i.succ) v = -v :=
  (hρ.isH2 i).apply_eq_neg (jmOp_apply_of_mem hv _) (jmOp_apply_of_mem hv _) h

/-- Converse of `swap_apply_eq_self`: if `s_i` fixes a nonzero weight vector of `α`, then
`a_{i+1} = a_i + 1`. -/
theorem succ_of_swap_apply_eq_self (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) (hv0 : v ≠ 0) (i : Fin n)
    (hs : ρ (Equiv.swap i.castSucc i.succ) v = v) : α i.succ = α i.castSucc + 1 :=
  (hρ.isH2 i).succ_of_apply_eq_self hv0 (jmOp_apply_of_mem hv _) (jmOp_apply_of_mem hv _) hs

/-- Converse of `swap_apply_eq_neg`: if `s_i` negates a nonzero weight vector of `α`, then
`a_{i+1} = a_i − 1`. -/
theorem pred_of_swap_apply_eq_neg (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) (hv0 : v ≠ 0) (i : Fin n)
    (hs : ρ (Equiv.swap i.castSucc i.succ) v = -v) : α i.succ = α i.castSucc - 1 :=
  (hρ.isH2 i).pred_of_apply_eq_neg hv0 (jmOp_apply_of_mem hv _) (jmOp_apply_of_mem hv _) hs

/-- **The swapped weight vector.**  For `v` in the weight space of `α`, the Okounkov–Vershik swap
`heckeSwap (ρ s_i) a_i a_{i+1} v = s_iv − (a_{i+1} − a_i)⁻¹v` lies in the weight space of the
swapped weight `α ∘ s_i`: its `X_i`- and `X_{i+1}`-eigenvalues are exchanged
(`IsH2.X_heckeSwap`, `IsH2.Y_heckeSwap`), and every other `X_j` commutes with `s_i`
(`commute_swap_jmOp`, `heckeSwap_eigen_of_commute`).  No hypothesis on `α` is needed: if
`a_i = a_{i+1}`, the weight space of `α` is `0` by `weight_succ_ne`. -/
theorem heckeSwap_mem_weightSpace (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) (i : Fin n) :
    heckeSwap (ρ (Equiv.swap i.castSucc i.succ)) (α i.castSucc) (α i.succ) v ∈
      weightSpace ρ (α ∘ Equiv.swap i.castSucc i.succ) := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [heckeSwap, map_zero, smul_zero, sub_zero]
    exact Submodule.zero_mem _
  have hX := jmOp_apply_of_mem hv i.castSucc
  have hY := jmOp_apply_of_mem hv i.succ
  have hab : α i.castSucc ≠ α i.succ := (hρ.isH2 i).weight_ne hv0 hX hY
  rw [mem_weightSpace_iff]
  intro j
  rw [Function.comp_apply]
  by_cases hj₁ : j = i.castSucc
  · subst hj₁
    rw [Equiv.swap_apply_left]
    exact (hρ.isH2 i).X_heckeSwap hX hY hab
  by_cases hj₂ : j = i.succ
  · subst hj₂
    rw [Equiv.swap_apply_right]
    exact (hρ.isH2 i).Y_heckeSwap hX hY hab
  rw [Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]
  -- every other `X_j` commutes with `s_i`
  refine heckeSwap_eigen_of_commute ?_ (jmOp_apply_of_mem hv j) _ _
  refine (commute_swap_jmOp ρ (Ne.symm hj₁) (Ne.symm hj₂) ⟨fun hlt => ?_, fun hlt => ?_⟩).symm
  · exact lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp hlt) (Ne.symm hj₂)
  · exact Fin.castSucc_lt_succ.trans hlt

/-- `s_i` maps the weight space of `α` into the sum of the weight spaces of `α` and of the
swapped weight `α ∘ s_i`: `s_iv = heckeSwap + (a_{i+1} − a_i)⁻¹v` (`apply_eq_heckeSwap_add`). -/
theorem swap_apply_mem_sup (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} {v : E}
    (hv : v ∈ weightSpace ρ α) (i : Fin n) :
    ρ (Equiv.swap i.castSucc i.succ) v ∈
      weightSpace ρ α ⊔ weightSpace ρ (α ∘ Equiv.swap i.castSucc i.succ) := by
  rw [apply_eq_heckeSwap_add (ρ (Equiv.swap i.castSucc i.succ)) (α i.castSucc) (α i.succ) v,
    sup_comm]
  exact Submodule.add_mem_sup (hρ.heckeSwap_mem_weightSpace hv i) (Submodule.smul_mem _ _ hv)

/-- **Otherwise a swapped weight occurs.**  If `a_{i+1} ≠ a_i ± 1`, the swapped weight `α ∘ s_i`
is again a weight: the swap of a nonzero weight vector is nonzero (`IsH2.heckeSwap_ne_zero`). -/
theorem isWeight_swap (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} (hα : IsWeight ρ α)
    (i : Fin n) (h₁ : α i.succ ≠ α i.castSucc + 1) (h₂ : α i.succ ≠ α i.castSucc - 1) :
    IsWeight ρ (α ∘ Equiv.swap i.castSucc i.succ) := by
  obtain ⟨v, hv, hv0⟩ := isWeight_iff.mp hα
  exact isWeight_iff.mpr
    ⟨_, hρ.heckeSwap_mem_weightSpace hv i, (hρ.isH2 i).heckeSwap_ne_zero hv0 h₁ h₂⟩

/-- **No pattern `(a, a ± 1, a)`.**  If the entries of a weight at the adjacent positions
`i, i + 1, i + 2` (here `i.castSucc`, `i.succ = j.castSucc`, `j.succ` with `j = i + 1`) are
`a, b, a`, then `b ≠ a ± 1`.  For `b = a + 1`: `s_iv = v` and `s_{i+1}v = −v`
(`swap_apply_eq_self`, `swap_apply_eq_neg`), so the braid relation `s_is_{i+1}s_i =
s_{i+1}s_is_{i+1}` (`sAdj_braid`) gives `−v = v`, i.e. `v = 0`; `b = a − 1` is symmetric. -/
theorem not_braid (hρ : IsUnitaryRep ρ) {α : Fin (n + 1) → ℂ} (hα : IsWeight ρ α)
    {i j : Fin n} (hj : (j : ℕ) = i + 1) (heq : α j.succ = α i.castSucc) :
    α i.succ ≠ α i.castSucc + 1 ∧ α i.succ ≠ α i.castSucc - 1 := by
  obtain ⟨v, hv, hv0⟩ := isWeight_iff.mp hα
  -- the middle site: `j.castSucc = i.succ`
  have hji : j.castSucc = i.succ :=
    Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have hji' : α j.castSucc = α i.succ := by rw [hji]
  -- the braid relation `s_i s_j s_i = s_j s_i s_j` applied to `v`
  have hbraid : ρ (Equiv.swap i.castSucc i.succ) (ρ (Equiv.swap j.castSucc j.succ)
      (ρ (Equiv.swap i.castSucc i.succ) v)) = ρ (Equiv.swap j.castSucc j.succ)
      (ρ (Equiv.swap i.castSucc i.succ) (ρ (Equiv.swap j.castSucc j.succ) v)) := by
    simpa only [map_mul, sAdj_def, algRep_transp, Module.End.mul_apply] using
      LinearMap.congr_fun (congrArg (algRep ρ) (sAdj_braid hj)) v
  -- `-w = w` forces `w = 0`
  have hneg : ∀ w : E, -w = w → w = 0 := fun w hw => by
    have h2 : (2 : ℂ) • w = 0 := by
      rw [two_smul]
      calc w + w = -w + w := by rw [hw]
        _ = 0 := neg_add_cancel w
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨fun h => hv0 (hneg v ?_), fun h => hv0 (hneg v ?_)⟩
  · -- `s_i v = v` and `s_j v = -v`
    have hsi := hρ.swap_apply_eq_self hv i h
    have hsj := hρ.swap_apply_eq_neg hv j (by linear_combination heq - hji' - h)
    simp only [hsi, hsj, map_neg, neg_neg] at hbraid
    exact hbraid
  · -- `s_i v = -v` and `s_j v = v`
    have hsi := hρ.swap_apply_eq_neg hv i h
    have hsj := hρ.swap_apply_eq_self hv j (by linear_combination heq - hji' - h)
    simp only [hsi, hsj, map_neg, neg_neg] at hbraid
    exact hbraid.symm

end IsUnitaryRep

end Unitary

/-! ### The local rules as a property of a set of vectors -/

/-- The **local rules** of the Jucys–Murphy weights, for a set `W` of vectors `Fin k → ℂ` (the
weights of a unitary representation of `S_k`, `IsUnitaryRep.localRules`).  Adjacent positions
`a`, `b` of `Fin k` are written `(b : ℕ) = a + 1`, as in `PBTTableauxMoves`. -/
structure LocalRules {k : ℕ} (W : Set (Fin k → ℂ)) : Prop where
  /-- `a₁ = 0`: the entry at position `0` vanishes. -/
  apply_zero : ∀ α ∈ W, ∀ i : Fin k, (i : ℕ) = 0 → α i = 0
  /-- `a_{i+1} ≠ a_i`: adjacent entries differ. -/
  adj_ne : ∀ α ∈ W, ∀ a b : Fin k, (b : ℕ) = (a : ℕ) + 1 → α b ≠ α a
  /-- The swapped vector is again in `W` when adjacent entries do not differ by `±1`. -/
  swap_mem : ∀ α ∈ W, ∀ a b : Fin k, (b : ℕ) = (a : ℕ) + 1 → α b ≠ α a + 1 →
    α b ≠ α a - 1 → α ∘ Equiv.swap a b ∈ W
  /-- No pattern `(a, a ± 1, a)` in three adjacent positions. -/
  no_braid : ∀ α ∈ W, ∀ a b c : Fin k, (b : ℕ) = (a : ℕ) + 1 → (c : ℕ) = (b : ℕ) + 1 →
    α c = α a → α b ≠ α a + 1 ∧ α b ≠ α a - 1

namespace PBTWeightsLocalAux

/-- Adjacent positions `a`, `b` of `Fin (n + 1)` are `i.castSucc`, `i.succ` for some `i : Fin n`. -/
theorem exists_castSucc_succ {n : ℕ} {a b : Fin (n + 1)} (h : (b : ℕ) = a + 1) :
    ∃ i : Fin n, i.castSucc = a ∧ i.succ = b :=
  ⟨⟨a, by have := b.isLt; omega⟩, Fin.ext rfl, Fin.ext (by rw [Fin.val_succ]; exact h.symm)⟩

/-- An entry avoiding `a − e` and `a + e` (`e = ±1`) is far from `a`: `x ≠ a ± 1`. -/
theorem far_of_ne {x a e : ℂ} (he : e = 1 ∨ e = -1) (h1 : x ≠ a - e) (h2 : x ≠ a + e) :
    x ≠ a + 1 ∧ x ≠ a - 1 := by
  rcases he with rfl | rfl
  · exact ⟨h2, h1⟩
  · exact ⟨fun h => h1 (by linear_combination h), fun h => h2 (by linear_combination h)⟩

/-- Being far (`x ≠ y ± 1`) is symmetric. -/
theorem far_symm {x y : ℂ} (h : x ≠ y + 1 ∧ x ≠ y - 1) : y ≠ x + 1 ∧ y ≠ x - 1 :=
  ⟨fun h' => h.2 (by linear_combination -h'), fun h' => h.1 (by linear_combination -h')⟩

end PBTWeightsLocalAux

section Rules

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (Equiv.Perm (Fin k)) E}

/-- **The weights of a unitary representation satisfy the local rules** (`k = 0` is vacuous; for
`k = n + 1` the four rules are `IsWeight.apply_zero`, `IsUnitaryRep.weight_succ_ne`,
`IsUnitaryRep.isWeight_swap` and `IsUnitaryRep.not_braid`, with `a = i.castSucc`, `b = i.succ`
for `i : Fin n`). -/
theorem IsUnitaryRep.localRules (hρ : IsUnitaryRep ρ) :
    LocalRules {α : Fin k → ℂ | IsWeight ρ α} := by
  rcases k with _ | n
  · exact ⟨fun _ _ i => (Nat.not_lt_zero _ i.isLt).elim,
      fun _ _ a => (Nat.not_lt_zero _ a.isLt).elim,
      fun _ _ a => (Nat.not_lt_zero _ a.isLt).elim,
      fun _ _ a => (Nat.not_lt_zero _ a.isLt).elim⟩
  · refine ⟨fun α hα i hi => ?_, fun α hα a b hab => ?_, fun α hα a b hab h₁ h₂ => ?_,
      fun α hα a b c hab hbc hca => ?_⟩
    · obtain rfl : i = 0 := Fin.ext (by simpa using hi)
      exact IsWeight.apply_zero hα
    · obtain ⟨i, rfl, rfl⟩ := PBTWeightsLocalAux.exists_castSucc_succ hab
      exact hρ.weight_succ_ne hα i
    · obtain ⟨i, rfl, rfl⟩ := PBTWeightsLocalAux.exists_castSucc_succ hab
      exact hρ.isWeight_swap hα i h₁ h₂
    · obtain ⟨i, rfl, rfl⟩ := PBTWeightsLocalAux.exists_castSucc_succ hab
      obtain ⟨j, hj, rfl⟩ := PBTWeightsLocalAux.exists_castSucc_succ hbc
      exact hρ.not_braid hα (i := i) (j := j) (by simpa using congrArg Fin.val hj) hca

end Rules

/-! ### Moves: contradictions from the local rules -/

namespace LocalRules

section Moves

variable {k : ℕ} {W : Set (Fin k → ℂ)}

/-- `false_of_far` by induction on the position `m = q`: swap the entry at `q` with its left
neighbour and recurse. -/
private theorem false_of_far_aux (hW : LocalRules W) (m : ℕ) : ∀ α : Fin k → ℂ, α ∈ W →
    ∀ q : Fin k, (q : ℕ) = m → α q ≠ 0 → (∀ j, j < q → α j ≠ α q + 1 ∧ α j ≠ α q - 1) →
      False := by
  induction m with
  | zero => exact fun α hα q hq h0 _ => h0 (hW.apply_zero α hα q hq)
  | succ m ih =>
    intro α hα q hq h0 hfar
    obtain ⟨p, hp⟩ : ∃ p : Fin k, (p : ℕ) = m := ⟨⟨m, by have := q.isLt; omega⟩, rfl⟩
    have hpq : p < q := by rw [Fin.lt_def]; omega
    have hf := PBTWeightsLocalAux.far_symm (hfar p hpq)
    have hmem : α ∘ Equiv.swap p q ∈ W := hW.swap_mem α hα p q (by omega) hf.1 hf.2
    refine ih (α ∘ Equiv.swap p q) hmem p hp ?_ fun j hj => ?_
    · simpa only [Function.comp_apply, Equiv.swap_apply_left] using h0
    · have hjq : j < q := hj.trans hpq
      simp only [Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hj.ne hjq.ne]
      exact hfar j hjq

/-- `false_of_eq` by induction on `d = q − p − 1`.  If the right neighbour `s` of `p` is not
`a + e`, swap `p, s` (the entry `a` moves right); if it is, it is the only `a + e` in between, so
either `q = s + 1` (pattern `(a, a + e, a)`) or the left neighbour `r` of `q` is far from `a` and
the swap `r, q` moves the entry `a` left. -/
private theorem false_of_eq_aux (hW : LocalRules W) {e : ℂ} (he : e = 1 ∨ e = -1) (d : ℕ) :
    ∀ α : Fin k → ℂ, α ∈ W → ∀ p q : Fin k, (q : ℕ) = p + d + 1 → α p = α q →
      (∀ j, p < j → j < q → α j ≠ α q - e) →
      (∀ i j, p < i → i < q → p < j → j < q → α i = α q + e → α j = α q + e → i = j) →
      False := by
  induction d with
  | zero => exact fun α hα p q hq heq _ _ => hW.adj_ne α hα p q hq heq.symm
  | succ d ih =>
    intro α hα p q hq heq hno hone
    obtain ⟨s, hs⟩ : ∃ s : Fin k, (s : ℕ) = p + 1 :=
      ⟨⟨p + 1, by have := q.isLt; omega⟩, rfl⟩
    have hps : p < s := by rw [Fin.lt_def]; omega
    have hsq : s < q := by rw [Fin.lt_def]; omega
    by_cases hse : α s = α q + e
    · -- the right neighbour of `p` is the unique entry `a + e` between `p` and `q`
      obtain ⟨r, hr⟩ : ∃ r : Fin k, (r : ℕ) = p + d + 1 :=
        ⟨⟨p + d + 1, by have := q.isLt; omega⟩, rfl⟩
      have hpr : p < r := by rw [Fin.lt_def]; omega
      have hrq : r < q := by rw [Fin.lt_def]; omega
      by_cases hrs : r = s
      · -- the pattern `(a, a + e, a)` at `p, s, q`
        have hrs' : (r : ℕ) = s := congrArg Fin.val hrs
        have hb := hW.no_braid α hα p s q hs (by omega) heq.symm
        rw [hse, heq] at hb
        rcases he with rfl | rfl
        · exact hb.1 rfl
        · exact hb.2 (by ring)
      · -- the left neighbour `r` of `q` is far from `a`: move the entry at `q` to the left
        have hrfar : α r ≠ α q + 1 ∧ α r ≠ α q - 1 :=
          PBTWeightsLocalAux.far_of_ne he (hno r hpr hrq)
            fun h => hrs (hone r s hpr hrq hps hsq h hse)
        have hf := PBTWeightsLocalAux.far_symm hrfar
        have hmem : α ∘ Equiv.swap r q ∈ W := hW.swap_mem α hα r q (by omega) hf.1 hf.2
        have hp' : Equiv.swap r q p = p :=
          Equiv.swap_apply_of_ne_of_ne hpr.ne (hpr.trans hrq).ne
        refine ih (α ∘ Equiv.swap r q) hmem p r hr ?_ (fun j hpj hjr => ?_)
          (fun i j hpi hir hpj hjr => ?_)
        · simp only [Function.comp_apply, Equiv.swap_apply_left, hp']
          exact heq
        · simp only [Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hjr.ne (hjr.trans hrq).ne]
          exact hno j hpj (hjr.trans hrq)
        · simp only [Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hir.ne (hir.trans hrq).ne,
            Equiv.swap_apply_of_ne_of_ne hjr.ne (hjr.trans hrq).ne]
          exact hone i j hpi (hir.trans hrq) hpj (hjr.trans hrq)
    · -- the right neighbour `s` of `p` is far from `a`: move the entry at `p` to the right
      have hsfar : α s ≠ α p + 1 ∧ α s ≠ α p - 1 := by
        rw [heq]
        exact PBTWeightsLocalAux.far_of_ne he (hno s hps hsq) hse
      have hmem : α ∘ Equiv.swap p s ∈ W := hW.swap_mem α hα p s hs hsfar.1 hsfar.2
      have hq' : Equiv.swap p s q = q :=
        Equiv.swap_apply_of_ne_of_ne (hps.trans hsq).ne' hsq.ne'
      refine ih (α ∘ Equiv.swap p s) hmem s q (by omega) ?_ (fun j hsj hjq => ?_)
        (fun i j hsi hiq hsj hjq => ?_)
      · simp only [Function.comp_apply, Equiv.swap_apply_right, hq']
        exact heq
      · simp only [Function.comp_apply, hq',
          Equiv.swap_apply_of_ne_of_ne (hps.trans hsj).ne' hsj.ne']
        exact hno j (hps.trans hsj) hjq
      · simp only [Function.comp_apply, hq',
          Equiv.swap_apply_of_ne_of_ne (hps.trans hsi).ne' hsi.ne',
          Equiv.swap_apply_of_ne_of_ne (hps.trans hsj).ne' hsj.ne']
        exact hone i j (hps.trans hsi) hiq (hps.trans hsj) hjq

/-- **A nonzero entry cannot be preceded only by far entries.**  If `α ∈ W`, `α q ≠ 0`, and no
entry at a position `j < q` differs from `α q` by `±1`, then the swaps of positions `q − 1, q`,
then `q − 2, q − 1`, … are all allowed and move the entry `α q` to position `0`, against
`apply_zero`.  (Induction on `q`; an entry equal to `α q` that becomes adjacent contradicts
`adj_ne`.) -/
theorem false_of_far (hW : LocalRules W) {α : Fin k → ℂ} (hα : α ∈ W) (q : Fin k)
    (h0 : α q ≠ 0) (hfar : ∀ j, j < q → α j ≠ α q + 1 ∧ α j ≠ α q - 1) : False := by
  exact false_of_far_aux hW (q : ℕ) α hα q rfl h0 hfar

/-- **Two equal entries need both neighbours `a ± 1` in between, the second one twice.**  Let
`α ∈ W` with `α p = α q = a` for `p < q`, let `e = ±1`, and suppose that no entry strictly
between `p` and `q` equals `a − e` and at most one equals `a + e`.  Then moving the entry at `q`
to the left and the entry at `p` to the right (by allowed swaps) produces `(a, a)` in adjacent
positions, against `adj_ne`, or `(a, a + e, a)`, against `no_braid`.  (Induction on `q − p`.) -/
theorem false_of_eq (hW : LocalRules W) {α : Fin k → ℂ} (hα : α ∈ W) {p q : Fin k}
    (hpq : p < q) (heq : α p = α q) {e : ℂ} (he : e = 1 ∨ e = -1)
    (hno : ∀ j, p < j → j < q → α j ≠ α q - e)
    (hone : ∀ i j, p < i → i < q → p < j → j < q → α i = α q + e → α j = α q + e → i = j) :
    False := by
  have h := Fin.lt_def.mp hpq
  exact false_of_eq_aux hW he ((q : ℕ) - p - 1) α hα p q (by omega) heq hno hone

end Moves

section Obstruction

variable {k : ℕ} {W : Set (Fin (k + 1) → ℂ)}

/-- **The obstruction patterns cannot occur in a weight** (the form used by
`PBTContentVectors`).  Let `α ∈ W` have first entries `c i = α i.castSucc` and last entry
`a = α (Fin.last k)`.  The hypothesis `h` is, verbatim, the conclusion of
`StdTableau.obstruction_of_not_addable T a` (`PBTTableaux`, with `R = ℂ`) for a tableau `T` with
`(T.contentVec i : ℂ) = c i`:

1. `a ≠ 0` and none of `a − 1`, `a`, `a + 1` occurs in `c` — impossible by `false_of_far` at the
   last position;
2. `a` occurs in `c`, last at `p`; after `p`, `a − 1` never occurs and `a + 1` at most once —
   impossible by `false_of_eq` with `e = 1` at the positions `p.castSucc`, `Fin.last k`;
3. the same with `a − 1` and `a + 1` exchanged — `false_of_eq` with `e = −1`. -/
theorem false_of_obstruction (hW : LocalRules W) {α : Fin (k + 1) → ℂ} (hα : α ∈ W)
    {c : Fin k → ℂ} {a : ℂ} (hc : ∀ i, α i.castSucc = c i) (ha : α (Fin.last k) = a)
    (h : (a ≠ 0 ∧ ∀ i, c i ≠ a - 1 ∧ c i ≠ a ∧ c i ≠ a + 1) ∨
      (∃ p, c p = a ∧ (∀ i, p < i → c i ≠ a) ∧ (∀ i, p < i → c i ≠ a - 1) ∧
        ∀ i j, p < i → p < j → c i = a + 1 → c j = a + 1 → i = j) ∨
      (∃ p, c p = a ∧ (∀ i, p < i → c i ≠ a) ∧ (∀ i, p < i → c i ≠ a + 1) ∧
        ∀ i j, p < i → p < j → c i = a - 1 → c j = a - 1 → i = j)) :
    False := by
  -- the positions before the last one are the `castSucc`s
  have hlast : ∀ j : Fin (k + 1), j < Fin.last k → ∃ i : Fin k, i.castSucc = j :=
    fun j hj => ⟨j.castPred hj.ne, Fin.castSucc_castPred _ _⟩
  rcases h with ⟨ha0, hfar⟩ | ⟨p, hp, -, hno, hone⟩ | ⟨p, hp, -, hno, hone⟩
  · -- 1. `a ≠ 0` and no entry is `a ± 1`
    refine hW.false_of_far hα (Fin.last k) (by rw [ha]; exact ha0) fun j hj => ?_
    obtain ⟨i, rfl⟩ := hlast j hj
    rw [hc, ha]
    exact ⟨(hfar i).2.2, (hfar i).1⟩
  · -- 2. `e = 1`
    refine hW.false_of_eq hα (Fin.castSucc_lt_last p) (by rw [hc, ha, hp]) (e := 1) (Or.inl rfl)
      (fun j hpj hjq => ?_) (fun i j hpi hiq hpj hjq hi hj => ?_)
    · obtain ⟨i, rfl⟩ := hlast j hjq
      rw [hc, ha]
      exact hno i (Fin.castSucc_lt_castSucc_iff.mp hpj)
    · obtain ⟨i, rfl⟩ := hlast i hiq
      obtain ⟨j, rfl⟩ := hlast j hjq
      rw [hc, ha] at hi hj
      rw [hone i j (Fin.castSucc_lt_castSucc_iff.mp hpi) (Fin.castSucc_lt_castSucc_iff.mp hpj)
        hi hj]
  · -- 3. `e = -1`
    refine hW.false_of_eq hα (Fin.castSucc_lt_last p) (by rw [hc, ha, hp]) (e := -1)
      (Or.inr rfl) (fun j hpj hjq => ?_) (fun i j hpi hiq hpj hjq hi hj => ?_)
    · obtain ⟨i, rfl⟩ := hlast j hjq
      rw [hc, ha, sub_neg_eq_add]
      exact hno i (Fin.castSucc_lt_castSucc_iff.mp hpj)
    · obtain ⟨i, rfl⟩ := hlast i hiq
      obtain ⟨j, rfl⟩ := hlast j hjq
      rw [hc, ha, ← sub_eq_add_neg] at hi hj
      rw [hone i j (Fin.castSucc_lt_castSucc_iff.mp hpi) (Fin.castSucc_lt_castSucc_iff.mp hpj)
        hi hj]

end Obstruction

end LocalRules

end PBT
end Indefinite
