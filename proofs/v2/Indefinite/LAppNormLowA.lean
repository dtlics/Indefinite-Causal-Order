import Indefinite.LAppWeightsDef
import Indefinite.LCHistory
import Indefinite.LAppLoewner

/-!
# Auxiliary-`Y` operators `W_s`, `A_s`, `L_H` for the low-range norm bound (`LAppNormLowA`)

First, self-contained part of Tier C module `LAppNormLow` (row `LAppNormLow` of
Tier C outline Part 5.7, Lemma 9 chain; split at a lemma boundary
as in Part 3.2).  `Indefinite/LAppNormLow.lean` imports and re-exports
this file; consumers (`LAppDerivLow`, `LAppLemma9`) import `Indefinite.LAppNormLow` only.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:derivlow` (lines 248–260 and
294–305): on the enlarged configuration space `RefEnvYCfg` carrying an untouched auxiliary `Y`
register at address `.out`, define
* `D_s = E_Yᴴ R_s (Π^C_s Φ_{I_s Y}) R_s E_Y` (imported from `LAppWeightsDef.DsAux`),
* `W_s = D_s - av_Y D_s`, `A_s = D_s + av_Y D_s`,
* `L_H(S) = ∑_{s ∈ S} Hᵀ_{O_s} W_s` (and `L_H(t) = L_H({s ∈ slotSet P (!π) | s < t})`).
Then `±W_s ⪯ A_s`, `∑_s A_s ⪯ (2(1+λ)/λ) I`, `av_Y(A_s + W_s²) ⪯ ((2(1+λ)² + (1+λ)⁴)/N) I`,
and `‖L_H(S)‖ ≤ 2(1+λ)/λ` (all `O_λ(1)` for `0 < λ ≤ 1`).

**Plan.**  Tier C outline Part 5.7 (row `LAppNormLow`: imports `LAppWeightsDef`,
`LCHistory`, `LAppLoewner`); lower-bound appendix outline `[L23]`(2)–(3), `[L25]` (last case `i = s`),
and §5.3 entry `LAppNormLow` (`LH_norm_le`).

## Contents

* **Definitions:** `WsAux`, `AsAux`, `LHAux`, `LHAuxLt` on `RefEnvYCfg P k κ`.
* **Bounds (`[L23]`(2)):** `WsAux_isHermitian`, `AsAux_posSemidef`, `AsAux_isHermitian`,
  `WsAux_pm`, `sum_avY_DsAux_le`, `sum_AsAux_le`, `sum_AsAux_le_subset`, `sum_AsAux_le_low`,
  `AsAux_le`, `WsAux_sq_le`, `avY_WsAux`, `avY_AsAux_le`, `avY_WsAux_sq_le`,
  `avY_AsAux_add_WsAux_sq_le`, `avY_AsAux_add_WsAux_sq_le_low`.
* **Tag absorption and commutations:** `tagCProjRefEnvY_mul_DsAux`, `tagCProjRefEnvY_mul_WsAux`,
  `tagCProjRefEnvY_mul_AsAux`, `WsAux_commute_op1_slotOut`, `AsAux_commute_op1_slotOut`,
  `one_kron_BtEnv_commute_DsAux`, `one_kron_BtEnv_commute_WsAux`,
  `one_kron_BtEnv_commute_AsAux`, `one_kron_BtEnv_commute_LHAux`.
* **Operator norm bound (`[L23]`(3)):** **`LH_norm_le`**, `LH_norm_le_low`, `LH_norm_le_lt`.
* **Reindexing to `LC`'s `(Dat k × Ref k) × Env`:** `refEnvYEquiv`, `toRefY`, algebra lemmas,
  `toRefY_DsAux_suppLT`, `toRefY_WsAux_suppLT`, `toRefY_AsAux_suppLT`, `toRefY_LHAux_suppLT`,
  `toRefY_LHAuxLt_suppLT`, `toRefY_one_kron_BtEnv_suppLE`, and
  `toRefY_pauli_mul_WsAux_centered` (for `H ≠ 0`, used by `LC.prefix_ineq`).
* **Case `i = s` helper for `LAppDerivLow` (`weights.tex` line 299):**
  `sum_normSq_Bt_sum_WsAux_le`.

## Conventions

* All bounds are given with explicit constants in `λ, θ` (no hidden `C_λ`); `*_low` variants
  specialize to `0 < λ ≤ 1`.
* `LHAux` is parameterized by an arbitrary `S : Finset (Fin P.L)` so `LAppDerivLow` can take
  `s < i`, `i < s < t`, or `{i}` directly.
* `toRefY` reassociates `RefEnvYCfg P k κ = Dat k × (Ref k × LowEnv P k κ)` to
  `(Dat k × Ref k) × LowEnv P k κ`, letting `LC.SuppLT`, `LC.CenteredTest`, and `LC.prefix_ineq`
  apply with enlarged reference `R' = Dat k × Ref k`.
* `LH_norm_le` holds for every `H : LC.PIdx k` (including `H = 0`); `toRefY_pauli_mul_WsAux_centered`
  requires `H ≠ 0` so `Tr (pauli H)ᵀ = 0`.
* In `LH_norm_le`, the unitary passed to `norm_sum_mul_le_of_pm` is
  `U_s = op1 (Oreg s) (pauli H)ᵀ + (1 - op1 (Oreg s) 1)`, which agrees with `op1 (Oreg s) (pauli H)ᵀ`
  on `DsAux s` and `av_Y DsAux s` because `tagCProjRefEnvY s * op1 (Oreg s) 1 = tagCProjRefEnvY s`.

## Proof routes

* `WsAux_pm`: `DsAux_posSemidef` and `avAt_posSemidef`; `AsAux - WsAux = 2 • av_Y DsAux ⪰ 0`,
  `WsAux - (-AsAux) = 2 • DsAux ⪰ 0`.
* `sum_avY_DsAux_le`, `sum_AsAux_le`: linearity/positivity of `avAt`, `avAt_one`, `sum_DsAux_le`.
* `WsAux_sq_le`: `sq_le_smul_of_pm` with `WsAux_pm` and `AsAux_le`.
* `avY_WsAux`: prove `avAt_avAt` (`ℛ.avAt a (ℛ.avAt a X) = ℛ.avAt a X`) from `avAt_apply_of_get` /
  `avAt_apply_of_get_eq_none_*`, then `map_sub`.
* `avY_WsAux_sq_le`: `av_Y ((D - av_Y D)²) = av_Y (D²) - (av_Y D)² ≤ av_Y (D²)` (since `av_Y D`
  commutes with `op1 .out A` by `avAt_commute_op1`, so `avAt_mul_left`/`right` apply and
  `(av_Y D)² ⪰ 0`); then `D² ≤ (1+λ)² D` (from `0 ≤ D ≤ (1+λ)²` via `Commute.mul_nonneg`) and
  `avY_DsAux_le`.
* `LH_norm_le`: `norm_sum_mul_le_of_pm` with `U s = op1 (Oreg s) (pauli H)ᵀ + (1 - op1 (Oreg s) 1)`,
  using `pauli_transpose_isHermitian`/`mul_self`, `WsAux_pm`, `DsAux_commute_op1_slotOut`,
  `tagCProjRefEnvY_mul_WsAux`, and `sum_AsAux_le_subset`.
* `one_kron_BtEnv_commute_DsAux`: `DsAux` acts only on `.out`, `Ireg i` (`i ∈ slotSet P (!π)`),
  and `tagCProjRefEnvY i`, whereas `1 ⊗ₖ BtEnv t` acts only on `.ref`, `Ireg j` (`j ∈ slotSet P π`),
  and `tagPProjRefEnvY j`; disjointness follows from `ne_of_mem_slotSet_ne`.
* `toRefY_DsAux_suppLT`: unfold `LC.SuppLT`, use `RsEnv_suppLE`, `refEnvYRegs`, `op1`/`bellAt`.
* `toRefY_pauli_mul_WsAux_centered`: `avAt (Oreg s) (op1 (Oreg s) (pauli H)ᵀ * WsAux s) = 0` by
  `avAt_mul_right` (`WsAux_commute_op1_slotOut`), `avAt_op1`, and `LC.trace_pauli`; then apply
  `slotOp_conjTranspose_mul_centered` (for `R' = Dat k × Ref k`, identical proof since `slotOp`
  acts as identity on `R'`).
* `sum_normSq_Bt_sum_WsAux_le`: for each `t ∈ slotSet P π` and `a`, apply `rowsign_le` with
  `z s = (1 ⊗ₖ BtEnv t) *ᵥ χ s a`, use `one_kron_BtEnv_commute_WsAux`/`AsAux`, swap sums over
  `t, s`, and bound `∑_{t ∈ slotSet P π, s < t} (1 ⊗ₖ BtEnv t)² ≤ ((1+θ)/θ) • 1` via `sum_BtEnv_sq_le`.

Private helpers go in the namespace `Indefinite.LApp.LAppNormLowAAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Auxiliary-`Y` operators `W_s`, `A_s`, `L_H` (`weights.tex` lines 253–255) -/

section AuxDefs

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- **`W_s = D_s - av_Y D_s`** (`weights.tex` line 254) on `RefEnvYCfg P k κ` (with `Y` at `.out`). -/
def WsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    CMatrix (RefEnvYCfg P k κ) :=
  DsAux P k κ π lam E₀ s - (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s)

variable (k κ) in
/-- **`A_s = D_s + av_Y D_s`** (`weights.tex` line 254) on `RefEnvYCfg P k κ` (with `Y` at `.out`). -/
def AsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    CMatrix (RefEnvYCfg P k κ) :=
  DsAux P k κ π lam E₀ s + (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s)

variable (k κ) in
/-- **`L_H(S) = ∑_{s ∈ S} Hᵀ_{O_s} W_s`** (`weights.tex` line 255) on `RefEnvYCfg P k κ`. -/
def LHAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    (S : Finset (Fin P.L)) : CMatrix (RefEnvYCfg P k κ) :=
  ∑ s ∈ S, (refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s

variable (k κ) in
/-- **`L_H(τ) = ∑_{s ∈ slotSet P (!π), s < τ} Hᵀ_{O_s} W_s`** (`weights.tex` line 255). -/
def LHAuxLt (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) (τ : ℕ) :
    CMatrix (RefEnvYCfg P k κ) :=
  LHAux P k κ π lam E₀ H ((slotSet P (!π)).filter fun s => (s : ℕ) < τ)

theorem LHAux_empty (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) :
    LHAux P k κ π lam E₀ H ∅ = 0 := by
  simp [LHAux]

theorem LHAuxLt_zero (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k) :
    LHAuxLt P k κ π lam E₀ H 0 = 0 := by
  simp [LHAuxLt, LHAux]

theorem LHAuxLt_succ (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    {τ : ℕ} (hτ : τ < P.L) :
    LHAuxLt P k κ π lam E₀ H (τ + 1) =
      LHAuxLt P k κ π lam E₀ H τ +
        if (⟨τ, hτ⟩ : Fin P.L) ∈ slotSet P (!π) then
          (refEnvYRegs P k κ).op1 (Oreg ⟨τ, hτ⟩) (LC.pauli H)ᵀ *
            WsAux P k κ π lam E₀ ⟨τ, hτ⟩
        else 0 := by
  simp only [LHAuxLt, LHAux]
  by_cases hmem : (⟨τ, hτ⟩ : Fin P.L) ∈ slotSet P (!π)
  · rw [if_pos hmem]
    have hset : (slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < τ + 1) =
        insert (⟨τ, hτ⟩ : Fin P.L) ((slotSet P (!π)).filter (fun s : Fin P.L => (s : ℕ) < τ)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hs, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨hs, h⟩
        · exact Or.inl (Fin.ext h)
      · rintro (heq | ⟨hs, hlt⟩)
        · subst heq; exact ⟨hmem, Nat.lt_succ_self τ⟩
        · exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
    rw [hset, Finset.sum_insert (by simp), add_comm]
  · rw [if_neg hmem, add_zero]
    congr 1; ext s
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hs, hlt⟩
      refine ⟨hs, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact h
      · exfalso; exact hmem (by
          have : (⟨τ, hτ⟩ : Fin P.L) = s := Fin.ext h.symm
          rwa [this])
    · rintro ⟨hs, hlt⟩
      exact ⟨hs, Nat.lt_succ_of_lt hlt⟩

theorem LHAuxLt_of_length_le (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (H : LC.PIdx k)
    {τ : ℕ} (hτ : P.L ≤ τ) :
    LHAuxLt P k κ π lam E₀ H τ = LHAux P k κ π lam E₀ H (slotSet P (!π)) := by
  rw [LHAuxLt]
  congr 1
  ext s
  simp [lt_of_lt_of_le s.isLt hτ]

end AuxDefs

/-! ### Loewner, `±`, and `av_Y` bounds for `W_s` and `A_s` (`[L23]`(2)) -/

section AuxBounds

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `avAt` is idempotent: `av_a (av_a X) = av_a X`. -/
theorem avAt_avAt {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ} (ℛ : TC.Regs Ω L k)
    (a : TC.Addr L) (X : CMatrix Ω) : ℛ.avAt a (ℛ.avAt a X) = ℛ.avAt a X := by
  ext ω ω'
  have hℓ : (ℛ.lens a).Lawful := ℛ.lawful a
  cases hω : (ℛ.lens a).get ω with
  | none =>
    rw [ℛ.avAt_apply_of_get_eq_none_left hω, ℛ.avAt_apply_of_get_eq_none_left hω]
    split_ifs <;> rfl
  | some u =>
    cases hω' : (ℛ.lens a).get ω' with
    | none =>
      rw [ℛ.avAt_apply_of_get_eq_none_right hω', ℛ.avAt_apply_of_get_eq_none_right hω',
        if_neg (by simp [hω]), if_neg (by simp [hω])]
    | some u' =>
      rw [ℛ.avAt_apply_of_get hω hω', ℛ.avAt_apply_of_get hω hω']
      split_ifs with hu
      · have hterm : ∀ v : TC.Dat k,
            ℛ.avAt a X ((ℛ.lens a).set ω v) ((ℛ.lens a).set ω' v) =
              (2 ^ k : ℂ)⁻¹ * ∑ w : TC.Dat k, X ((ℛ.lens a).set ω w) ((ℛ.lens a).set ω' w) := by
          intro v
          have hg1 : (ℛ.lens a).get ((ℛ.lens a).set ω v) = some v := by
            rw [hℓ.get_set, hω, Option.map_some]
          have hg2 : (ℛ.lens a).get ((ℛ.lens a).set ω' v) = some v := by
            rw [hℓ.get_set, hω', Option.map_some]
          rw [ℛ.avAt_apply_of_get hg1 hg2, if_pos rfl]
          simp only [hℓ.set_set]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_mul]
      · rfl

theorem avY_DsAux_posSemidef (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : ((refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s)).PosSemidef :=
  (refEnvYRegs P k κ).avAt_posSemidef .out (DsAux_posSemidef P π hlam E₀ s)

theorem WsAux_isHermitian (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : (WsAux P k κ π lam E₀ s).IsHermitian :=
  (DsAux_posSemidef P π hlam E₀ s).isHermitian.sub
    (avY_DsAux_posSemidef P π hlam E₀ s).isHermitian

theorem AsAux_posSemidef (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : (AsAux P k κ π lam E₀ s).PosSemidef :=
  (DsAux_posSemidef P π hlam E₀ s).add (avY_DsAux_posSemidef P π hlam E₀ s)

theorem AsAux_isHermitian (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : (AsAux P k κ π lam E₀ s).IsHermitian :=
  (AsAux_posSemidef P π hlam E₀ s).isHermitian

/-- **`±W_s ⪯ A_s`** (`weights.tex` line 257, `[L23]`(2)). -/
theorem WsAux_pm (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    -AsAux P k κ π lam E₀ s ≤ WsAux P k κ π lam E₀ s ∧
      WsAux P k κ π lam E₀ s ≤ AsAux P k κ π lam E₀ s := by
  have hD : 0 ≤ DsAux P k κ π lam E₀ s := (DsAux_posSemidef P π hlam E₀ s).nonneg
  have hA : 0 ≤ (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) :=
    (avY_DsAux_posSemidef P π hlam E₀ s).nonneg
  constructor
  · rw [Matrix.le_iff]
    have e : WsAux P k κ π lam E₀ s - -AsAux P k κ π lam E₀ s =
        DsAux P k κ π lam E₀ s + DsAux P k κ π lam E₀ s := by
      simp only [WsAux, AsAux]; abel
    rw [e]
    exact (Matrix.nonneg_iff_posSemidef.mp hD).add (Matrix.nonneg_iff_posSemidef.mp hD)
  · rw [Matrix.le_iff]
    have e : AsAux P k κ π lam E₀ s - WsAux P k κ π lam E₀ s =
        (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) +
          (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) := by
      simp only [WsAux, AsAux]; abel
    rw [e]
    exact (Matrix.nonneg_iff_posSemidef.mp hA).add (Matrix.nonneg_iff_posSemidef.mp hA)

theorem avY_WsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    (refEnvYRegs P k κ).avAt .out (WsAux P k κ π lam E₀ s) = 0 := by
  rw [WsAux, map_sub, avAt_avAt, sub_self]

theorem sum_avY_DsAux_le (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) ≤
      (((1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  rw [← map_sum, Matrix.le_iff]
  have h := (refEnvYRegs P k κ).avAt_posSemidef .out
    (Matrix.le_iff.mp (sum_DsAux_le P π hlam hE))
  rwa [map_sub, map_smul, (refEnvYRegs P k κ).avAt_one] at h

/-- **`∑_s A_s ⪯ (2(1+λ)/λ) I`** (`weights.tex` line 257, `[L23]`(2)). -/
theorem sum_AsAux_le (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), AsAux P k κ π lam E₀ s ≤
      ((2 * (1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  have heq : ∑ s ∈ slotSet P (!π), AsAux P k κ π lam E₀ s =
      (∑ s ∈ slotSet P (!π), DsAux P k κ π lam E₀ s) +
        ∑ s ∈ slotSet P (!π), (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) := by
    simp only [AsAux, Finset.sum_add_distrib]
  rw [heq]
  refine (add_le_add (sum_DsAux_le P π hlam hE) (sum_avY_DsAux_le P π hlam hE)).trans_eq ?_
  rw [← add_smul, ← Complex.ofReal_add]
  congr 2; ring

/-- Subset version of `sum_AsAux_le`. -/
theorem sum_AsAux_le_subset (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) {S : Finset (Fin P.L)} (hS : S ⊆ slotSet P (!π)) :
    ∑ s ∈ S, AsAux P k κ π lam E₀ s ≤
      ((2 * (1 + lam) / lam : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS fun s _ _ =>
    (AsAux_posSemidef P π hlam.le E₀ s).nonneg).trans (sum_AsAux_le P π hlam hE)

/-- Low-range form of `sum_AsAux_le`: `∑_s A_s ⪯ (4/λ) I` for `0 < λ ≤ 1`. -/
theorem sum_AsAux_le_low (π : Bool) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) :
    ∑ s ∈ slotSet P (!π), AsAux P k κ π lam E₀ s ≤
      ((4 / lam : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  refine (sum_AsAux_le P π hl0 hE).trans ?_
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  refine Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
  exact div_le_div_of_nonneg_right (by linarith) hl0.le

theorem AsAux_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (s : Fin P.L) :
    AsAux P k κ π lam E₀ s ≤ ((2 * (1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  have h1 := DsAux_le P (κ := κ) π hlam hE s
  have h2 : (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) ≤
      (((1 + lam) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
    refine (avY_DsAux_le P π hlam hE s).trans ?_
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    refine Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
  exact (add_le_add h1 h2).trans_eq (by rw [← add_smul, ← Complex.ofReal_add]; congr 2; ring)

theorem WsAux_sq_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (s : Fin P.L) :
    WsAux P k κ π lam E₀ s ^ 2 ≤
      ((2 * (1 + lam) ^ 2 : ℝ) : ℂ) • AsAux P k κ π lam E₀ s :=
  sq_le_smul_of_pm (WsAux_pm P π hlam E₀ s) (by positivity) (AsAux_le P π hlam hE s)

theorem avY_AsAux_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (s : Fin P.L) :
    (refEnvYRegs P k κ).avAt .out (AsAux P k κ π lam E₀ s) ≤
      ((2 * (1 + lam) ^ 2 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  rw [AsAux, map_add, avAt_avAt]
  exact (add_le_add (avY_DsAux_le P π hlam hE s) (avY_DsAux_le P π hlam hE s)).trans_eq
    (by rw [← add_smul, ← Complex.ofReal_add]; congr 2; ring)

/-- **`av_Y W_s² ⪯ ((1+λ)⁴ / N) I`** (`weights.tex` line 258, `[L23]`(2)). -/
theorem avY_WsAux_sq_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (s : Fin P.L) :
    (refEnvYRegs P k κ).avAt .out (WsAux P k κ π lam E₀ s ^ 2) ≤
      (((1 + lam) ^ 4 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  set D_s := DsAux P k κ π lam E₀ s
  set A_s := (refEnvYRegs P k κ).avAt .out D_s
  have hcomm : ∀ A, Commute A_s ((refEnvYRegs P k κ).op1 .out A) :=
    fun A => (refEnvYRegs P k κ).avAt_commute_op1 .out D_s A
  have hWsq : (refEnvYRegs P k κ).avAt .out (WsAux P k κ π lam E₀ s ^ 2) =
      (refEnvYRegs P k κ).avAt .out (D_s ^ 2) - A_s * A_s := by
    have hexp : WsAux P k κ π lam E₀ s ^ 2 = D_s ^ 2 - D_s * A_s - A_s * D_s + A_s * A_s := by
      simp only [WsAux, D_s, A_s, sq]; noncomm_ring
    rw [hexp, map_add, map_sub, map_sub,
      (refEnvYRegs P k κ).avAt_mul_right hcomm,
      (refEnvYRegs P k κ).avAt_mul_left hcomm,
      (refEnvYRegs P k κ).avAt_mul_left hcomm,
      avAt_avAt]
    change (refEnvYRegs P k κ).avAt .out (D_s ^ 2) - A_s * A_s - A_s * A_s + A_s * A_s = _
    abel
  have hA2 : (A_s * A_s).PosSemidef := by
    have hH := (avY_DsAux_posSemidef P (κ := κ) π hlam E₀ s).isHermitian
    have hp := Matrix.posSemidef_conjTranspose_mul_self A_s
    rwa [hH.eq] at hp
  have h1 : (refEnvYRegs P k κ).avAt .out (WsAux P k κ π lam E₀ s ^ 2) ≤
      (refEnvYRegs P k κ).avAt .out (D_s ^ 2) := by
    rw [hWsq, Matrix.le_iff, sub_sub_cancel]
    exact hA2
  have hD_psd : D_s.PosSemidef := DsAux_posSemidef P π hlam E₀ s
  have hDsq : D_s ^ 2 ≤ (((1 + lam) ^ 2 : ℝ) : ℂ) • D_s :=
    sq_le_smul_of_pm ⟨by
      rw [Matrix.le_iff, sub_neg_eq_add]
      exact hD_psd.add hD_psd, le_rfl⟩ (sq_nonneg _) (DsAux_le P π hlam hE s)
  have h2 : (refEnvYRegs P k κ).avAt .out (D_s ^ 2) ≤
      (((1 + lam) ^ 2 : ℝ) : ℂ) • A_s := by
    rw [Matrix.le_iff]
    have h := (refEnvYRegs P k κ).avAt_posSemidef .out (Matrix.le_iff.mp hDsq)
    rwa [map_sub, map_smul] at h
  have h3 : (((1 + lam) ^ 2 : ℝ) : ℂ) • A_s ≤
      (((1 + lam) ^ 4 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
    have h := (Matrix.le_iff.mp (avY_DsAux_le P (κ := κ) π hlam hE s)).smul
      (Complex.zero_le_real.mpr (sq_nonneg (1 + lam)))
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul] at h
    rw [Matrix.le_iff]
    have heq : (1 + lam) ^ 2 * ((1 + lam) ^ 2 / (4 : ℝ) ^ k) = (1 + lam) ^ 4 / (4 : ℝ) ^ k := by
      ring
    rwa [heq] at h
  exact (h1.trans h2).trans h3

/-- **`av_Y(A_s + W_s²) ⪯ ((2(1+λ)² + (1+λ)⁴) / N) I`** (`weights.tex` line 258, `[L23]`(2)). -/
theorem avY_AsAux_add_WsAux_sq_le (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (s : Fin P.L) :
    (refEnvYRegs P k κ).avAt .out (AsAux P k κ π lam E₀ s + WsAux P k κ π lam E₀ s ^ 2) ≤
      (((2 * (1 + lam) ^ 2 + (1 + lam) ^ 4) / (4 : ℝ) ^ k : ℝ) : ℂ) •
        (1 : CMatrix (RefEnvYCfg P k κ)) := by
  rw [map_add]
  exact (add_le_add (avY_AsAux_le P π hlam hE s) (avY_WsAux_sq_le P π hlam hE s)).trans_eq
    (by rw [← add_smul, ← Complex.ofReal_add]; congr 2; ring)

/-- Low-range form of `avY_AsAux_add_WsAux_sq_le`: `av_Y(A_s + W_s²) ⪯ (24 / N) I` for
`0 ≤ λ ≤ 1`. -/
theorem avY_AsAux_add_WsAux_sq_le_low (π : Bool) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) (s : Fin P.L) :
    (refEnvYRegs P k κ).avAt .out (AsAux P k κ π lam E₀ s + WsAux P k κ π lam E₀ s ^ 2) ≤
      ((24 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
  refine (avY_AsAux_add_WsAux_sq_le P π hl0 hE s).trans ?_
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  refine Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (1 + lam) ^ 2 ≤ 4 := by nlinarith
  have h2 : (1 + lam) ^ 4 ≤ 16 := by nlinarith [sq_nonneg (1 + lam)]
  linarith

end AuxBounds

/-! ### Tag absorption, commutations, and `‖L_H(S)‖ ≤ 2(1+λ)/λ` (`[L23]`(3)) -/

section CommuteAndNorm

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem tagCProjRefEnvY_mul_DsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    tagCProjRefEnvY P k κ s * DsAux P k κ π lam E₀ s = DsAux P k κ π lam E₀ s :=
  tagC_mul_weightEAt _ _ (refEnvYTagProjData P k κ) (fun _ => Commute.one_left _) s lam E₀

theorem tagCProjRefEnvY_mul_avY_DsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) :
    tagCProjRefEnvY P k κ s * (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) =
      (refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s) := by
  have hc : ∀ A, Commute (tagCProjRefEnvY P k κ s) ((refEnvYRegs P k κ).op1 .out A) :=
    fun A => (refEnvYTagProjData P k κ).tagC_commute_op1 s .out A
  rw [← (refEnvYRegs P k κ).avAt_mul_left hc, tagCProjRefEnvY_mul_DsAux]

theorem tagCProjRefEnvY_mul_WsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    tagCProjRefEnvY P k κ s * WsAux P k κ π lam E₀ s = WsAux P k κ π lam E₀ s := by
  rw [WsAux, Matrix.mul_sub, tagCProjRefEnvY_mul_DsAux, tagCProjRefEnvY_mul_avY_DsAux]

theorem tagCProjRefEnvY_mul_AsAux (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k)) (s : Fin P.L) :
    tagCProjRefEnvY P k κ s * AsAux P k κ π lam E₀ s = AsAux P k κ π lam E₀ s := by
  rw [AsAux, Matrix.mul_add, tagCProjRefEnvY_mul_DsAux, tagCProjRefEnvY_mul_avY_DsAux]

namespace LAppNormLowAAux

private theorem bellAt_eq_sum_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) :
    ℛ.bellAt a b = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        ℛ.op1 a (Matrix.single x y 1) * ℛ.op1 b (Matrix.single x y 1) := by
  have hbp : LC.bellProj (TC.Dat k) = (2 ^ k : ℂ)⁻¹ •
      ∑ x : TC.Dat k, ∑ y : TC.Dat k,
        Matrix.single x y (1 : ℂ) ⊗ₖ Matrix.single x y (1 : ℂ) := by
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, Matrix.smul_apply,
      smul_eq_mul]
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
    by_cases hx : x1 = x2 <;> by_cases hy : y1 = y2
    · subst hx; subst hy
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x1]
      · rw [Finset.sum_eq_single y1]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ y1) h
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ x1) h
    · rw [if_neg fun h => hy h.2]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x1 ∧ b = y1
          · rw [if_pos h1, if_neg (fun hh => hy (h1.2.symm.trans hh.2)), mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
    · rw [if_neg fun h => hx h.1]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x1 ∧ b = y1
          · rw [if_pos h1, if_neg (fun hh => hx (h1.1.symm.trans hh.1)), mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
    · rw [if_neg fun h => hx h.1]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) * (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x1 ∧ b = y1
          · rw [if_pos h1, if_neg (fun hh => hx (h1.1.symm.trans hh.1)), mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
  rw [TC.Regs.bellAt, hbp, ℛ.op2_smul, ℛ.op2_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ℛ.op2_sum]
  exact Finset.sum_congr rfl fun y _ => (ℛ.op1_mul_op1 hab _ _).symm

private theorem commute_bellAt_of_commute_pair {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : ℕ}
    (ℛ : TC.Regs Ω L k) {a b : TC.Addr L} (hab : a ≠ b) {X : CMatrix Ω}
    (ha : ∀ A, Commute X (ℛ.op1 a A)) (hb : ∀ A, Commute X (ℛ.op1 b A)) :
    Commute X (ℛ.bellAt a b) := by
  rw [bellAt_eq_sum_single ℛ hab]
  exact (Commute.sum_right _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ =>
    (ha _).mul_right (hb _)).smul_right _

private theorem tagPProjEnv_mul_tagCProjEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ] (u : Fin P.L) :
    tagPProjEnv P k κ u * tagCProjEnv P k κ u = 0 := by
  ext q₁ q₂
  by_cases h : q₁ = q₂
  · subst h
    simp only [tagPProjEnv, tagCProjEnv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.zero_apply]
    split_ifs with hP hC
    · exact absurd ⟨hP, hC⟩ (not_isSlotTagP_and_isSlotTagC P u _)
    · simp
    · simp
    · simp
  · simp [tagPProjEnv, tagCProjEnv, Matrix.diagonal_apply_ne _ h]

private theorem tagPProjRefEnvY_mul_tagCProjRefEnvY {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ] (u : Fin P.L) :
    tagPProjRefEnvY P k κ u * tagCProjRefEnvY P k κ u = 0 := by
  simp only [tagPProjRefEnvY, tagCProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    tagPProjEnv_mul_tagCProjEnv, Matrix.kronecker_zero]

private theorem isUnit_erase_of_isUnit_retSum_env {R Lab : Type*} [Fintype R] [DecidableEq R]
    [Fintype Lab] [DecidableEq Lab] {L k : ℕ} [TC.HasData Lab k]
    (o_tag : Fin L → Option Lab → Bool) (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (hnone : ∀ t, o_tag t none = false)
    (tagC : Fin L → CMatrix (R × TC.Env L Lab))
    (htagC : ∀ i, tagC i = Matrix.diagonal fun q => if o_tag i (q.2 i) then 1 else 0)
    (retSlots : Finset (Fin L)) (s t : Fin L) (lam : ℝ)
    (hct : Commute (tagC t) ((TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt (.slotIn s) (.slotIn t)))
    (hA : IsUnit (1 + (lam : ℂ) •
      ∑ i ∈ retSlots.filter (· < s),
        tagC i * (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt (.slotIn s) (.slotIn i)).det) :
    IsUnit (1 + (lam : ℂ) •
      ∑ i ∈ (retSlots.filter (· < s)).erase t,
        tagC i * (TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)).bellAt (.slotIn s) (.slotIn i)).det := by
  set ℛ := TC.Regs.refEnv rL hrL (L := L) (Lab := Lab)
  set S := retSlots.filter (· < s)
  set A := 1 + (lam : ℂ) • ∑ i ∈ S, tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)
  set B := 1 + (lam : ℂ) • ∑ i ∈ S.erase t, tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)
  by_cases htS : t ∈ S
  · by_contra hB
    obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rwa [isUnit_iff_ne_zero, not_not] at hB)
    have hex0 : ∃ q₀, v q₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    obtain ⟨q₀, hq₀⟩ := hex0
    let x₀ : Option Lab := q₀.2 t
    let upd : R × TC.Env L Lab → Option Lab → R × TC.Env L Lab :=
      fun q o => (q.1, Function.update q.2 t o)
    let w : R × TC.Env L Lab → ℂ := fun q => if q.2 t = none then v (upd q x₀) else 0
    have hw0 : w ≠ 0 := by
      intro hw
      have h1 := congrFun hw (upd q₀ none)
      have h2 : upd (upd q₀ none) x₀ = q₀ := by
        rcases q₀ with ⟨r, e⟩
        simp [upd, x₀, Function.update_idem, Function.update_eq_self]
      dsimp only [w] at h1
      rw [if_pos (by simp [upd]), h2] at h1
      exact hq₀ h1
    have hact : ∀ (M : CMatrix (R × TC.Env L Lab)),
        (∀ q₁ q₂, M q₁ q₂ ≠ 0 → q₁.2 t = q₂.2 t) →
        (∀ q₁ q₂, q₁.2 t = q₂.2 t → M (upd q₁ x₀) (upd q₂ x₀) = M q₁ q₂) →
        ∀ q, (M *ᵥ w) q = if q.2 t = none then (M *ᵥ v) (upd q x₀) else 0 := by
      intro M hpres hinv q
      by_cases hqt : q.2 t = none
      · rw [if_pos hqt]
        simp only [Matrix.mulVec, dotProduct]
        have hL : ∑ q', M q q' * w q' =
            ∑ q' ∈ Finset.univ.filter (fun q' => q'.2 t = none), M q q' * v (upd q' x₀) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q' => q'.2 t = none)]
          have hz : ∑ q' ∈ Finset.univ.filter (fun q' => ¬ q'.2 t = none), M q q' * w q' = 0 :=
            Finset.sum_eq_zero fun q' hq' => by simp [w, (Finset.mem_filter.mp hq').2]
          rw [hz, add_zero]
          exact Finset.sum_congr rfl fun q' hq' => by simp [w, (Finset.mem_filter.mp hq').2]
        have hR : ∑ q', M (upd q x₀) q' * v q' =
            ∑ q' ∈ Finset.univ.filter (fun q' => q'.2 t = x₀), M (upd q x₀) q' * v q' := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun q' _ hq' => ?_
          have hne : (upd q x₀).2 t ≠ q'.2 t := by
            simp only [upd, Function.update_self]
            exact fun h => hq' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
          have h0 : M (upd q x₀) q' = 0 := by by_contra hn; exact hne (hpres _ _ hn)
          simp [h0]
        rw [hL, hR]
        refine Finset.sum_bij (fun q' _ => upd q' x₀) ?_ ?_ ?_ ?_
        · intro q' _; simp [upd]
        · intro q₁ h₁ q₂ h₂ heq
          have h1t : q₁.2 t = none := (Finset.mem_filter.mp h₁).2
          have h2t : q₂.2 t = none := (Finset.mem_filter.mp h₂).2
          rcases q₁ with ⟨r₁, e₁⟩; rcases q₂ with ⟨r₂, e₂⟩
          simp only [upd, Prod.mk.injEq] at heq
          refine Prod.ext heq.1 (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt; exact h1t.trans h2t.symm
          · have := congrFun heq.2 j; simpa [Function.update_of_ne hjt] using this
        · intro q' hq'
          refine ⟨upd q' none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [upd]⟩, ?_⟩
          rcases q' with ⟨r', e'⟩
          have hxt : e' t = x₀ := (Finset.mem_filter.mp hq').2
          simp [upd, hxt, Function.update_idem]
        · intro q' hq'
          rw [hinv q q' (hqt.trans (Finset.mem_filter.mp hq').2.symm)]
      · rw [if_neg hqt]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun q' _ => ?_
        by_cases hq't : q'.2 t = none
        · have h0 : M q q' = 0 := by by_contra hn; exact hqt ((hpres q q' hn).trans hq't)
          simp [h0]
        · simp [w, hq't]
    have hterm_pres : ∀ i ∈ S.erase t, ∀ q₁ q₂,
        (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) q₁ q₂ ≠ 0 → q₁.2 t = q₂.2 t := by
      intro i hi q₁ q₂ hne
      have hit : i ≠ t := (Finset.mem_erase.mp hi).1
      have his : i ≠ s := ne_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      have hst : t ≠ s := ne_of_lt (Finset.mem_filter.mp htS).2
      rw [htagC i, Matrix.diagonal_mul] at hne
      have hb : ℛ.bellAt (.slotIn s) (.slotIn i) q₁ q₂ ≠ 0 := fun hz => by simp [hz] at hne
      rw [TC.Regs.bellAt, TC.Regs.op2_apply] at hb
      cases hlk : ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).link q₁ q₂ with
      | none => simp [hlk] at hb
      | some p =>
        have hset := ((TC.Lens.link_eq_some_iff
          (ℛ.pair_lawful (fun h => his (TC.Addr.slotIn.inj h).symm))).mp hlk).2
        rw [← hset]; simp only [TC.Lens.pair]
        split_ifs
        · simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
            Function.update_of_ne hst, Function.update_of_ne hit.symm]
        · rfl
    have hterm_inv : ∀ i ∈ S.erase t, ∀ q₁ q₂, q₁.2 t = q₂.2 t →
        (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) (upd q₁ x₀) (upd q₂ x₀) =
          (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) q₁ q₂ := by
      intro i hi q₁ q₂ hq12
      have hit : i ≠ t := (Finset.mem_erase.mp hi).1
      have his : i ≠ s := ne_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      have hst : t ≠ s := ne_of_lt (Finset.mem_filter.mp htS).2
      rw [htagC i, Matrix.diagonal_mul, Matrix.diagonal_mul]
      rw [show (upd q₁ x₀).2 i = q₁.2 i from Function.update_of_ne hit x₀ q₁.2]
      congr 1
      have hget_s : ∀ q, (ℛ.lens (.slotIn s)).get (upd q x₀) = (ℛ.lens (.slotIn s)).get q :=
        fun q => by simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
          TC.Lens.pi, upd, Function.update_of_ne hst.symm]
      have hget_i : ∀ q, (ℛ.lens (.slotIn i)).get (upd q x₀) = (ℛ.lens (.slotIn i)).get q :=
        fun q => by simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens,
          TC.Lens.pi, upd, Function.update_of_ne hit]
      have hset_eq : ∀ q p,
          ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).set (upd q x₀) p =
            upd (((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).set q p) x₀ := by
        intro q p; simp only [TC.Lens.pair, hget_s, hget_i]
        split_ifs
        · rcases q with ⟨r, e⟩
          refine Prod.ext rfl (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt
            simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
              upd, Function.update_of_ne hst, Function.update_of_ne hit.symm]
          · by_cases hjs : j = s <;> by_cases hji : j = i
            · subst hjs; exact absurd hji his.symm
            · subst hjs
              simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                upd, Function.update_of_ne his.symm, Function.update_of_ne hst.symm,
                Function.update_of_ne hit]
            · subst hji
              simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                upd, Function.update_of_ne hjs, Function.update_of_ne hit]
            · simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                upd, Function.update_of_ne hjs, Function.update_of_ne hji, Function.update_of_ne hjt]
        · rfl
      have hlink : ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).link (upd q₁ x₀) (upd q₂ x₀) =
          ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).link q₁ q₂ := by
        simp only [TC.Lens.link]
        have hgp : ∀ q, ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get (upd q x₀) =
            ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get q := fun q => by
          simp only [TC.Lens.pair, hget_s, hget_i]
        rw [hgp, hgp]
        cases ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get q₁ <;>
          cases ((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).get q₂ <;> try rfl
        rename_i a b
        refine if_congr ?_ rfl rfl
        constructor
        · intro h
          rw [hset_eq q₁ b] at h
          have h1t : (((ℛ.lens (.slotIn s)).pair (ℛ.lens (.slotIn i))).set q₁ b).2 t = q₁.2 t := by
            simp only [TC.Lens.pair]; split_ifs
            · simp [ℛ, TC.Regs.refEnv, TC.refEnvLens, TC.Lens.snd, TC.slotInLens, TC.Lens.pi,
                Function.update_of_ne hst, Function.update_of_ne hit.symm]
            · rfl
          refine Prod.ext (by simpa [upd] using congrArg Prod.fst h) (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt; exact h1t.trans hq12
          · have := congrFun (congrArg Prod.snd h) j; simpa [upd, Function.update_of_ne hjt] using this
        · intro h; rw [hset_eq q₁ b, h]
      simp only [TC.Regs.bellAt, TC.Regs.op2_apply, hlink]
    have hB_pres : ∀ q₁ q₂, B q₁ q₂ ≠ 0 → q₁.2 t = q₂.2 t := by
      intro q₁ q₂ hne; by_contra hqt; apply hne
      simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      have h1 : q₁ ≠ q₂ := fun h => hqt (by rw [h])
      have hs0 : ∑ i ∈ S.erase t, (tagC i * ℛ.bellAt (.slotIn s) (.slotIn i)) q₁ q₂ = 0 :=
        Finset.sum_eq_zero fun i hi => by by_contra hn; exact hqt (hterm_pres i hi q₁ q₂ hn)
      simp [h1, hs0]
    have hB_inv : ∀ q₁ q₂, q₁.2 t = q₂.2 t → B (upd q₁ x₀) (upd q₂ x₀) = B q₁ q₂ := by
      intro q₁ q₂ hq12
      simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      have heq_iff : upd q₁ x₀ = upd q₂ x₀ ↔ q₁ = q₂ := by
        constructor
        · intro h; rcases q₁ with ⟨r₁, e₁⟩; rcases q₂ with ⟨r₂, e₂⟩
          simp only [upd, Prod.mk.injEq] at h
          refine Prod.ext h.1 (funext fun j => ?_)
          by_cases hjt : j = t
          · subst hjt; exact hq12
          · have := congrFun h.2 j; simpa [Function.update_of_ne hjt] using this
        · intro h; rw [h]
      rw [if_congr heq_iff rfl rfl]; congr 2
      exact Finset.sum_congr rfl fun i hi => hterm_inv i hi q₁ q₂ hq12
    have hBw : B *ᵥ w = 0 := by
      funext q; rw [hact B hB_pres hB_inv q]; split_ifs <;> [exact congrFun hBv _; rfl]
    have hAB_w : (A - B) *ᵥ w = 0 := by
      have hsub : A - B = (lam : ℂ) • (tagC t * ℛ.bellAt (.slotIn s) (.slotIn t)) := by
        simp only [A, B]
        rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.add_sum_erase S _ htS,
          add_sub_cancel_right]
      have htw : tagC t *ᵥ w = 0 := by
        funext q; rw [htagC t, Matrix.mulVec_diagonal]
        by_cases hqt : q.2 t = none
        · simp [hqt, hnone t]
        · simp [w, hqt]
      rw [hsub, Matrix.smul_mulVec, hct.eq, ← Matrix.mulVec_mulVec, htw, Matrix.mulVec_zero,
        smul_zero]
    have hAw : A *ᵥ w = 0 := by
      rw [← sub_add_cancel A B, Matrix.add_mulVec, hAB_w, hBw, add_zero]
    have hAw' := congrArg (fun u => A⁻¹ *ᵥ u) hAw
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hAw'
    exact hw0 hAw'
  · have hBA : B = A := by simp only [B, A, Finset.erase_eq_of_notMem htS]
    rwa [hBA]

private theorem BtEnv_commute_of_parts {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t : Fin P.L)
    {X : CMatrix (LC.Ref k × LowEnv P k κ)}
    (hP : ∀ j, Commute X (tagPProjEnv P k κ j))
    (hR : ∀ A, Commute X ((refEnvRegs P.L k κ).op1 .ref A))
    (hbell : ∀ j, j ∈ (slotSet P π).filter (· < t) ∨ j = t →
      Commute X ((refEnvRegs P.L k κ).bellAt .ref (Ireg j))) :
    Commute (BtEnv P k κ π θ D₀ t) X := by
  have hK : Commute X (KtEnv P k κ π θ t) :=
    commute_nonsing_inv ((Commute.one_right X).add_right
      ((Commute.sum_right _ _ _ fun j hj =>
        (hP j).mul_right (hbell j (Or.inl hj))).smul_right _))
  have hD : Commute X ((refEnvRegs P.L k κ).op1 .ref D₀)ᴴ := by
    rw [(refEnvRegs P.L k κ).op1_conjTranspose]; exact hR D₀ᴴ
  have hLt : Commute X (LtEnv P k κ t) := (hP t).mul_right (hbell t (Or.inr rfl))
  exact ((((hD.mul_right hK).mul_right hLt).mul_right hK).mul_right (hR D₀)).symm

private theorem BtEnv_commute_tagCProjEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t i : Fin P.L) :
    Commute (BtEnv P k κ π θ D₀ t) (tagCProjEnv P k κ i) :=
  BtEnv_commute_of_parts P π θ D₀ t
    (fun j => ((refEnvTagProjData P k κ).tagP_commute_tagC j i).symm)
    (fun A => tagCProjEnv_commute_op1 P i .ref A)
    (fun _ _ => commute_bellAt_of_commute_op1 (refEnvRegs P.L k κ)
      (tagCProjEnv_commute_op1 P i) (by intro h; cases h))

private theorem BtEnv_commute_tagPProjEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t j : Fin P.L) :
    Commute (BtEnv P k κ π θ D₀ t) (tagPProjEnv P k κ j) :=
  BtEnv_commute_of_parts P π θ D₀ t
    (fun i => (refEnvTagProjData P k κ).tagP_commute_tagP j i)
    (fun A => tagPProjEnv_commute_op1 P j .ref A)
    (fun _ _ => commute_bellAt_of_commute_op1 (refEnvRegs P.L k κ)
      (tagPProjEnv_commute_op1 P j) (by intro h; cases h))

private theorem BtEnv_commute_op1_slotOut {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ : ℝ) (D₀ : CMatrix (TC.Dat k)) (t s' : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (BtEnv P k κ π θ D₀ t) ((refEnvRegs P.L k κ).op1 (Oreg s') A) :=
  weightB_commute_op1 (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π)
    (tagPProjEnv_commute_op1 P) θ D₀ t (ref_ne_Oreg s').symm
    (fun j _ => (Ireg_ne_Oreg j s').symm) (Ireg_ne_Oreg t s').symm A

private theorem BtEnv_commute_RsEnv {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ lam : ℝ) (D₀ : CMatrix (TC.Dat k)) {s t : Fin P.L}
    (hs : s ∈ slotSet P (!π)) (hst : s ≠ t) :
    Commute (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t) (RsEnv P k κ π lam s) := by
  let ℛ := refEnvRegs P.L k κ
  let hT := refEnvTagProjData P k κ
  set S := (slotSet P (!π)).filter (· < s)
  set A := 1 + (lam : ℂ) • ∑ i ∈ S, tagCProjEnv P k κ i * ℛ.bellAt (Ireg s) (Ireg i)
  set B := 1 + (lam : ℂ) • ∑ i ∈ S.erase t, tagCProjEnv P k κ i * ℛ.bellAt (Ireg s) (Ireg i)
  by_cases hAdet : IsUnit A.det
  · have hBdet : IsUnit B.det :=
      isUnit_erase_of_isUnit_retSum_env (isSlotTagC P) (refDataLens k) (refDataLens_lawful k)
        (fun u => by cases hu : P.pattern u <;> simp [isSlotTagC, hu])
        (tagCProjEnv P k κ) (fun _ => rfl) (slotSet P (!π)) s t lam
        (commute_bellAt_of_commute_op1 ℛ (hT.tagC_commute_op1 t)
          (fun h => hst (Ireg_injective h))) hAdet
    have hdisj : Disjoint (slotSet P (!π)) (slotSet P π) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (ne_of_mem_slotSet_ne (by cases π <;> decide) h1 h2) rfl
    have hcP_A : Commute (tagPProjEnv P k κ t) A :=
      (Commute.one_right _).add_right ((Commute.sum_right _ _ _ fun i hi =>
        (hT.tagP_commute_tagC t i).mul_right
          (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 t)
            (fun h => (ne_of_lt (Finset.mem_filter.mp hi).2)
              (Ireg_injective h).symm))).smul_right _)
    have hPAB : tagPProjEnv P k κ t * A = tagPProjEnv P k κ t * B := by
      by_cases htS : t ∈ S
      · simp only [A, B, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
        congr 2
        rw [← Finset.add_sum_erase S _ htS, Matrix.mul_add, ← Matrix.mul_assoc,
          tagPProjEnv_mul_tagCProjEnv, Matrix.zero_mul, zero_add]
      · simp [A, B, Finset.erase_eq_of_notMem htS]
    have hPAinv : tagPProjEnv P k κ t * A⁻¹ = tagPProjEnv P k κ t * B⁻¹ := by
      set P0 := tagPProjEnv P k κ t
      have hPABinv : P0 * A⁻¹ * B = P0 * B * A⁻¹ :=
        calc P0 * A⁻¹ * B
            = A⁻¹ * (P0 * B) := by
              rw [← Matrix.mul_assoc, (commute_nonsing_inv hcP_A).eq, Matrix.mul_assoc]
          _ = A⁻¹ * (P0 * A) := by rw [← hPAB]
          _ = P0 * (A⁻¹ * A) := by
              rw [← Matrix.mul_assoc, (commute_nonsing_inv hcP_A).symm.eq, Matrix.mul_assoc]
          _ = P0 := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]
          _ = (P0 * B) * A⁻¹ := by
              rw [← hPAB, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
      calc P0 * A⁻¹
          = P0 * A⁻¹ * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one]
        _ = (P0 * A⁻¹ * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (P0 * B) * A⁻¹ * B⁻¹ := by rw [hPABinv]
        _ = (P0 * A) * A⁻¹ * B⁻¹ := by rw [← hPAB]
        _ = P0 * B⁻¹ := by
            rw [Matrix.mul_assoc P0 A A⁻¹, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
    have hcP_R : Commute (tagPProjEnv P k κ t) (RsEnv P k κ π lam s) :=
      weightRAt_commute_of_commute ℛ (slotSet P (!π)) hT (Ireg s) s lam
        (hT.tagP_commute_tagC t) (hT.tagP_commute_op1 t)
    have hPR : tagPProjEnv P k κ t * RsEnv P k κ π lam s =
        tagPProjEnv P k κ t * ℛ.ptAt (Ireg s) B⁻¹ := by
      have hpO : ∀ M, Commute (tagPProjEnv P k κ t) (ℛ.op1 (Ireg s) M) :=
        hT.tagP_commute_op1 t (Ireg s)
      change tagPProjEnv P k κ t * ℛ.ptAt (Ireg s) A⁻¹ = tagPProjEnv P k κ t * ℛ.ptAt (Ireg s) B⁻¹
      rw [← ℛ.ptAt_mul_left hpO, ← ℛ.ptAt_mul_left hpO, hPAinv]
    set Bt0 := BtEnv P k κ π θ D₀ t
    have hBt_Is : ∀ M, Commute Bt0 (ℛ.op1 (Ireg s) M) := fun M =>
      BtEnv_commute_of_parts P π θ D₀ t
        (fun j => (hT.tagP_commute_op1 j (Ireg s) M).symm)
        (fun X => ℛ.op1_commute (by intro h; cases h) _ _)
        (fun j hj => ℛ.op1_op2_commute (by intro h; cases h) (by intro h; cases h)
          (by rcases hj with hj | rfl
              · exact fun h => Finset.disjoint_left.mp hdisj hs
                  (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
              · exact fun h => hst (Ireg_injective h))
          M (LC.bellProj (TC.Dat k)))
    have hBt_R' : Commute Bt0 (ℛ.ptAt (Ireg s) B⁻¹) := by
      have hB_comm : Commute Bt0 B := by
        refine (Commute.one_right _).add_right (Commute.smul_right ?_ _)
        refine Commute.sum_right _ _ _ fun i hi => ?_
        have hiS := Finset.mem_of_mem_erase hi
        have hit : i ≠ t := (Finset.mem_erase.mp hi).1
        have hi_ret : i ∈ slotSet P (!π) := (Finset.mem_filter.mp hiS).1
        have his : i ≠ s := ne_of_lt (Finset.mem_filter.mp hiS).2
        have hcC : Commute Bt0 (tagCProjEnv P k κ i) :=
          BtEnv_commute_tagCProjEnv P (κ := κ) π θ D₀ t i
        have hBt_bell : Commute Bt0 (ℛ.bellAt (Ireg s) (Ireg i)) := by
          have hsi : Ireg s ≠ Ireg i := fun h => his (Ireg_injective h).symm
          have hsj : ∀ j, j ∈ (slotSet P π).filter (· < t) ∨ j = t → Ireg s ≠ Ireg j := by
            rintro j (hj | rfl) h
            · exact Finset.disjoint_left.mp hdisj hs (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
            · exact hst (Ireg_injective h)
          have hij : ∀ j, j ∈ (slotSet P π).filter (· < t) ∨ j = t → Ireg i ≠ Ireg j := by
            rintro j (hj | rfl) h
            · exact Finset.disjoint_left.mp hdisj hi_ret (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
            · exact hit (Ireg_injective h)
          exact BtEnv_commute_of_parts P π θ D₀ t
            (fun j => (commute_bellAt_of_commute_op1 ℛ (hT.tagP_commute_op1 j) hsi).symm)
            (fun M => (ℛ.op1_op2_commute (a := Ireg s) (b := Ireg i) (c := .ref) hsi
              (ref_ne_Ireg s) (ref_ne_Ireg i) M (LC.bellProj (TC.Dat k))).symm)
            (fun j hj =>
              show Commute (ℛ.op2 (Ireg s) (Ireg i) (LC.bellProj (TC.Dat k)))
                (ℛ.op2 .ref (Ireg j) (LC.bellProj (TC.Dat k))) from
              (ℛ.op2_commute_of_disjoint (a := .ref) (b := Ireg j) (c := Ireg s) (e := Ireg i)
                (ref_ne_Ireg j) hsi (ref_ne_Ireg s) (ref_ne_Ireg i)
                (hsj j hj).symm (hij j hj).symm (LC.bellProj (TC.Dat k)) (LC.bellProj (TC.Dat k))).symm)
        exact hcC.mul_right hBt_bell
      have hK : Commute Bt0 B⁻¹ := commute_nonsing_inv hB_comm
      change Bt0 * ℛ.ptAt (Ireg s) B⁻¹ = ℛ.ptAt (Ireg s) B⁻¹ * Bt0
      rw [← ℛ.ptAt_mul_left hBt_Is, ← ℛ.ptAt_mul_right hBt_Is, hK.eq]
    change tagPProjEnv P k κ t * Bt0 * RsEnv P k κ π lam s =
      RsEnv P k κ π lam s * (tagPProjEnv P k κ t * Bt0)
    calc tagPProjEnv P k κ t * Bt0 * RsEnv P k κ π lam s
        = Bt0 * (tagPProjEnv P k κ t * RsEnv P k κ π lam s) := by
          rw [(BtEnv_commute_tagPProjEnv P π θ D₀ t t).symm.eq, Matrix.mul_assoc]
      _ = Bt0 * (tagPProjEnv P k κ t * ℛ.ptAt (Ireg s) B⁻¹) := by rw [hPR]
      _ = (tagPProjEnv P k κ t * ℛ.ptAt (Ireg s) B⁻¹) * Bt0 :=
          ((BtEnv_commute_tagPProjEnv P π θ D₀ t t).mul_right hBt_R').eq
      _ = (tagPProjEnv P k κ t * RsEnv P k κ π lam s) * Bt0 := by rw [← hPR]
      _ = RsEnv P k κ π lam s * (tagPProjEnv P k κ t * Bt0) := by
          rw [hcP_R.eq, Matrix.mul_assoc]
  · have h0 : RsEnv P k κ π lam s = 0 := by
      simp only [RsEnv, weightRAt, bellResolventAt, retSumAt]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hAdet, map_zero]
    rw [h0]; exact Commute.zero_right _

end LAppNormLowAAux

theorem WsAux_commute_op1_slotOut (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    (s s' : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (WsAux P k κ π lam E₀ s) ((refEnvYRegs P k κ).op1 (Oreg s') A) := by
  have hD := DsAux_commute_op1_slotOut P (κ := κ) π lam E₀ s s' A
  have hO : ∀ B, Commute ((refEnvYRegs P k κ).op1 (Oreg s') A) ((refEnvYRegs P k κ).op1 .out B) :=
    fun B => (refEnvYRegs P k κ).op1_commute (by intro h; cases h) A B
  have hA : Commute ((refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s))
      ((refEnvYRegs P k κ).op1 (Oreg s') A) := by
    change (refEnvYRegs P k κ).avAt .out _ * _ = _ * (refEnvYRegs P k κ).avAt .out _
    rw [← (refEnvYRegs P k κ).avAt_mul_right hO, ← (refEnvYRegs P k κ).avAt_mul_left hO, hD.eq]
  exact hD.sub_left hA

theorem AsAux_commute_op1_slotOut (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    (s s' : Fin P.L) (A : CMatrix (TC.Dat k)) :
    Commute (AsAux P k κ π lam E₀ s) ((refEnvYRegs P k κ).op1 (Oreg s') A) := by
  have hD := DsAux_commute_op1_slotOut P (κ := κ) π lam E₀ s s' A
  have hO : ∀ B, Commute ((refEnvYRegs P k κ).op1 (Oreg s') A) ((refEnvYRegs P k κ).op1 .out B) :=
    fun B => (refEnvYRegs P k κ).op1_commute (by intro h; cases h) A B
  have hA : Commute ((refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s))
      ((refEnvYRegs P k κ).op1 (Oreg s') A) := by
    change (refEnvYRegs P k κ).avAt .out _ * _ = _ * (refEnvYRegs P k κ).avAt .out _
    rw [← (refEnvYRegs P k κ).avAt_mul_right hO, ← (refEnvYRegs P k κ).avAt_mul_left hO, hD.eq]
  exact hD.add_left hA

theorem one_kron_BtEnv_commute_DsAux (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    {s : Fin P.L} (hs : s ∈ slotSet P (!π)) (t : Fin P.L) :
    Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) (DsAux P k κ π lam E₀ s) := by
  have hBtP : BtEnv P k κ π θ D₀ t = tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t :=
    (tagPProjEnv_mul_BtEnv P π θ D₀ t).symm
  by_cases hst : s = t
  · subst hst
    have hP_Bt : (1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ s =
        tagPProjRefEnvY P k κ s * ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ s) := by
      rw [tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hBtP]
    have hBt_P : (1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ s =
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ s) * tagPProjRefEnvY P k κ s := by
      rw [tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        ← (LAppNormLowAAux.BtEnv_commute_tagPProjEnv P (κ := κ) π θ D₀ s s).symm.eq, ← hBtP]
    have hC_D : DsAux P k κ π lam E₀ s =
        tagCProjRefEnvY P k κ s * DsAux P k κ π lam E₀ s :=
      (tagCProjRefEnvY_mul_DsAux P π lam E₀ s).symm
    have hD_C : DsAux P k κ π lam E₀ s =
        DsAux P k κ π lam E₀ s * tagCProjRefEnvY P k κ s := by
      let hT := refEnvYTagProjData P k κ
      have hc : Commute (tagCProjRefEnvY P k κ s) (DsAux P k κ π lam E₀ s) := by
        rw [DsAux_eq_Rs_bell_Rs]
        have hcO : ∀ A, Commute (tagCProjRefEnvY P k κ s) ((refEnvYRegs P k κ).op1 .out A) :=
          hT.tagC_commute_op1 s .out
        have hcOh : Commute (tagCProjRefEnvY P k κ s) ((refEnvYRegs P k κ).op1 .out E₀)ᴴ := by
          rw [(refEnvYRegs P k κ).op1_conjTranspose]; exact hcO E₀ᴴ
        have hcR : Commute (tagCProjRefEnvY P k κ s)
            ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) := by
          rw [tagCProjRefEnvY]
          show ((1 : CMatrix (TC.Dat k)) ⊗ₖ tagCProjEnv P k κ s) *
              ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) =
            ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) *
              ((1 : CMatrix (TC.Dat k)) ⊗ₖ tagCProjEnv P k κ s)
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
          congr 1
          exact (weightRAt_commute_of_commute (refEnvRegs P.L k κ) (slotSet P (!π))
            (refEnvTagProjData P k κ) (Ireg s) s lam
            (fun i => (refEnvTagProjData P k κ).tagC_commute_tagC s i)
            ((refEnvTagProjData P k κ).tagC_commute_op1 s)).eq
        have hcB : Commute (tagCProjRefEnvY P k κ s) ((refEnvYRegs P k κ).bellAt (Ireg s) .out) :=
          commute_bellAt_of_commute_op1 (refEnvYRegs P k κ) (hT.tagC_commute_op1 s)
            (by intro h; cases h)
        exact (((hcOh.mul_right hcR).mul_right ((Commute.refl _).mul_right hcB)).mul_right hcR).mul_right (hcO E₀)
      rw [← hc.eq, ← hC_D]
    have hL : ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ s) * DsAux P k κ π lam E₀ s = 0 := by
      rw [hBt_P, hC_D, Matrix.mul_assoc, ← Matrix.mul_assoc (tagPProjRefEnvY P k κ s),
        LAppNormLowAAux.tagPProjRefEnvY_mul_tagCProjRefEnvY, Matrix.zero_mul, Matrix.mul_zero]
    have hR : DsAux P k κ π lam E₀ s * ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ s) = 0 := by
      have hcp : tagCProjRefEnvY P k κ s * tagPProjRefEnvY P k κ s = 0 := by
        have hc : tagPProjRefEnvY P k κ s * tagCProjRefEnvY P k κ s =
            tagCProjRefEnvY P k κ s * tagPProjRefEnvY P k κ s :=
          ((refEnvYTagProjData P k κ).tagP_commute_tagC s s).eq
        rw [← hc, LAppNormLowAAux.tagPProjRefEnvY_mul_tagCProjRefEnvY]
      rw [hD_C, hP_Bt, Matrix.mul_assoc, ← Matrix.mul_assoc (tagCProjRefEnvY P k κ s),
        hcp, Matrix.zero_mul, Matrix.mul_zero]
    exact hL.trans hR.symm
  · have hBt_eq : (1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t =
        (1 : CMatrix (TC.Dat k)) ⊗ₖ (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t) := by
      rw [← hBtP]
    rw [hBt_eq, DsAux_eq_Rs_bell_Rs]
    have hdisj : Disjoint (slotSet P (!π)) (slotSet P π) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (ne_of_mem_slotSet_ne (by cases π <;> decide) h1 h2) rfl
    have hc_out : ∀ A, Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t)) ((refEnvYRegs P k κ).op1 .out A) := fun A => by
      rw [refEnvYRegs, TC.Regs.cfg_op1_out, TC.Lens.op_whole]
      show ((1 : CMatrix _) ⊗ₖ _) * (A ⊗ₖ (1 : CMatrix _)) = (A ⊗ₖ (1 : CMatrix _)) * ((1 : CMatrix _) ⊗ₖ _)
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    have hc_outh : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t)) ((refEnvYRegs P k κ).op1 .out E₀)ᴴ := by
      rw [(refEnvYRegs P k κ).op1_conjTranspose]; exact hc_out E₀ᴴ
    have hc_R : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t))
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ RsEnv P k κ π lam s) := by
      show ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _) = ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _)
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        (LAppNormLowAAux.BtEnv_commute_RsEnv P π θ lam D₀ hs hst).eq]
    have hc_C : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t)) (tagCProjRefEnvY P k κ s) := by
      rw [tagCProjRefEnvY]
      show ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _) = ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _)
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      congr 1
      exact (((refEnvTagProjData P k κ).tagP_commute_tagC t s).mul_left
        (LAppNormLowAAux.BtEnv_commute_tagCProjEnv P π θ D₀ t s)).eq
    have hc_Is : ∀ A, Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t)) ((refEnvYRegs P k κ).op1 (Ireg s) A) := fun A => by
      rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)]
      show ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _) = ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _)
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      congr 1
      refine ((tagPProjEnv_commute_op1 P t (Ireg s) A).mul_left ?_).eq
      exact LAppNormLowAAux.BtEnv_commute_of_parts P π θ D₀ t
        (fun j => (tagPProjEnv_commute_op1 P j (Ireg s) A).symm)
        (fun B => (refEnvRegs P.L k κ).op1_commute (by intro h; cases h) _ _)
        (fun j hj => (refEnvRegs P.L k κ).op1_op2_commute (by intro h; cases h) (by intro h; cases h)
          (by rcases hj with hj | rfl
              · exact fun h => Finset.disjoint_left.mp hdisj hs
                  (Ireg_injective h ▸ (Finset.mem_filter.mp hj).1)
              · exact fun h => hst (Ireg_injective h))
          A (LC.bellProj (TC.Dat k)))
    have hc_bell : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (tagPProjEnv P k κ t * BtEnv P k κ π θ D₀ t)) ((refEnvYRegs P k κ).bellAt (Ireg s) .out) :=
      LAppNormLowAAux.commute_bellAt_of_commute_pair (refEnvYRegs P k κ) (by intro h; cases h)
        hc_Is hc_out
    exact (((hc_outh.mul_right hc_R).mul_right (hc_C.mul_right hc_bell)).mul_right hc_R).mul_right (hc_out E₀)

theorem one_kron_BtEnv_commute_WsAux (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    {s : Fin P.L} (hs : s ∈ slotSet P (!π)) (t : Fin P.L) :
    Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) (WsAux P k κ π lam E₀ s) := by
  have hD := one_kron_BtEnv_commute_DsAux P (κ := κ) π θ lam D₀ E₀ hs t
  have hO : ∀ A, Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
      ((refEnvYRegs P k κ).op1 .out A) := fun A => by
    rw [refEnvYRegs, TC.Regs.cfg_op1_out, TC.Lens.op_whole]
    show ((1 : CMatrix _) ⊗ₖ _) * (A ⊗ₖ (1 : CMatrix _)) = (A ⊗ₖ (1 : CMatrix _)) * ((1 : CMatrix _) ⊗ₖ _)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have hA : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
      ((refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s)) := by
    change _ * (refEnvYRegs P k κ).avAt .out _ = (refEnvYRegs P k κ).avAt .out _ * _
    rw [← (refEnvYRegs P k κ).avAt_mul_left hO, ← (refEnvYRegs P k κ).avAt_mul_right hO, hD.eq]
  exact hD.sub_right hA

theorem one_kron_BtEnv_commute_AsAux (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    {s : Fin P.L} (hs : s ∈ slotSet P (!π)) (t : Fin P.L) :
    Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) (AsAux P k κ π lam E₀ s) := by
  have hD := one_kron_BtEnv_commute_DsAux P (κ := κ) π θ lam D₀ E₀ hs t
  have hO : ∀ A, Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
      ((refEnvYRegs P k κ).op1 .out A) := fun A => by
    rw [refEnvYRegs, TC.Regs.cfg_op1_out, TC.Lens.op_whole]
    show ((1 : CMatrix _) ⊗ₖ _) * (A ⊗ₖ (1 : CMatrix _)) = (A ⊗ₖ (1 : CMatrix _)) * ((1 : CMatrix _) ⊗ₖ _)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have hA : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
      ((refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s)) := by
    change _ * (refEnvYRegs P k κ).avAt .out _ = (refEnvYRegs P k κ).avAt .out _ * _
    rw [← (refEnvYRegs P k κ).avAt_mul_left hO, ← (refEnvYRegs P k κ).avAt_mul_right hO, hD.eq]
  exact hD.add_right hA

theorem one_kron_BtEnv_commute_LHAux (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) {S : Finset (Fin P.L)} (hS : S ⊆ slotSet P (!π)) (t : Fin P.L) :
    Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) (LHAux P k κ π lam E₀ H S) := by
  refine Commute.sum_right _ _ _ fun s hs => ?_
  have hcO : Commute ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
      ((refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ) := by
    rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)]
    show ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _) = ((1 : CMatrix _) ⊗ₖ _) * ((1 : CMatrix _) ⊗ₖ _)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact congrArg ((1 : CMatrix (TC.Dat k)) ⊗ₖ ·)
      (LAppNormLowAAux.BtEnv_commute_op1_slotOut P π θ D₀ t s (LC.pauli H)ᵀ).eq
  exact hcO.mul_right (one_kron_BtEnv_commute_WsAux P π θ lam D₀ E₀ (hS hs) t)

/-- **Plan `LH_norm_le`** (`weights.tex` line 258, `[L23]`(3)): for any subset
`S ⊆ slotSet P (!π)`, `0 < λ`, `‖E₀‖ ≤ 1`, and any Pauli `H : LC.PIdx k`,
`‖L_H(S)‖ ≤ 2(1+λ)/λ`. -/
theorem LH_norm_le (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1)
    (H : LC.PIdx k) {S : Finset (Fin P.L)} (hS : S ⊆ slotSet P (!π)) :
    ‖LHAux P k κ π lam E₀ H S‖ ≤ 2 * (1 + lam) / lam := by
  let ℛ := refEnvYRegs P k κ
  let U : Fin P.L → CMatrix (RefEnvYCfg P k κ) := fun s =>
    ℛ.op1 (Oreg s) (LC.pauli H)ᵀ + (1 - ℛ.op1 (Oreg s) 1)
  have hLH : LHAux P k κ π lam E₀ H S = ∑ s ∈ S, U s * WsAux P k κ π lam E₀ s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have htag : ℛ.op1 (Oreg s) 1 * tagCProjRefEnvY P k κ s = tagCProjRefEnvY P k κ s := by
      have hc := (refEnvYTagProjData P k κ).tagC_commute_op1 s (Oreg s) 1
      change ℛ.op1 (Oreg s) 1 * (refEnvYTagProjData P k κ).tagC s = (refEnvYTagProjData P k κ).tagC s
      rw [← hc.eq]
      exact (refEnvYTagProjData P k κ).tagC_mul_slotOut_one s
    have hkill : (1 - ℛ.op1 (Oreg s) 1) * WsAux P k κ π lam E₀ s = 0 := by
      rw [← tagCProjRefEnvY_mul_WsAux P π lam E₀ s, ← Matrix.mul_assoc, Matrix.sub_mul,
        Matrix.one_mul, htag, sub_self, Matrix.zero_mul]
    show ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s =
      (ℛ.op1 (Oreg s) (LC.pauli H)ᵀ + (1 - ℛ.op1 (Oreg s) 1)) * WsAux P k κ π lam E₀ s
    rw [Matrix.add_mul, hkill, add_zero]
  rw [hLH]
  refine norm_sum_mul_le_of_pm S (A := AsAux P k κ π lam E₀) (J := WsAux P k κ π lam E₀) (U := U)
    (fun s _ => WsAux_pm P π hlam.le E₀ s)
    (fun s _ => ?_)
    (fun s _ => (AsAux_commute_op1_slotOut P π lam E₀ s s (LC.pauli H)ᵀ).symm.add_left
      ((Commute.one_left _).sub_left (AsAux_commute_op1_slotOut P π lam E₀ s s 1).symm))
    (by positivity)
    (sum_AsAux_le_subset P π hlam hE hS)
  have hUH : (U s)ᴴ = U s := by
    simp only [U, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      ℛ.op1_conjTranspose, (LC.pauli_transpose_isHermitian H).eq, Matrix.conjTranspose_one]
  have hUU : U s * U s = 1 := by
    have hqq : ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * ℛ.op1 (Oreg s) (LC.pauli H)ᵀ =
        ℛ.op1 (Oreg s) 1 := by
      rw [← ℛ.op1_mul, LC.pauli_transpose_mul_self]
    have hqp : ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * ℛ.op1 (Oreg s) 1 =
        ℛ.op1 (Oreg s) (LC.pauli H)ᵀ := by
      rw [← ℛ.op1_mul, Matrix.mul_one]
    have hpq : ℛ.op1 (Oreg s) 1 * ℛ.op1 (Oreg s) (LC.pauli H)ᵀ =
        ℛ.op1 (Oreg s) (LC.pauli H)ᵀ := by
      rw [← ℛ.op1_mul, Matrix.one_mul]
    have hpp : ℛ.op1 (Oreg s) 1 * ℛ.op1 (Oreg s) 1 = ℛ.op1 (Oreg s) 1 := by
      rw [← ℛ.op1_mul, Matrix.mul_one]
    simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hqq, hqp, hpq, hpp]
    abel
  rw [Matrix.mem_unitaryGroup_iff]
  change U s * (U s)ᴴ = 1
  rw [hUH, hUU]

/-- Low-range form of `LH_norm_le`: `‖L_H(S)‖ ≤ 4 / λ` for `0 < λ ≤ 1`. -/
theorem LH_norm_le_low (π : Bool) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    {E₀ : CMatrix (TC.Dat k)} (hE : ‖E₀‖ ≤ 1) (H : LC.PIdx k) {S : Finset (Fin P.L)}
    (hS : S ⊆ slotSet P (!π)) :
    ‖LHAux P k κ π lam E₀ H S‖ ≤ 4 / lam :=
  (LH_norm_le P π hl0 hE H hS).trans (div_le_div_of_nonneg_right (by linarith) hl0.le)

/-- Prefix form of `LH_norm_le`: `‖L_H(τ)‖ ≤ 2(1+λ)/λ`. -/
theorem LH_norm_le_lt (π : Bool) {lam : ℝ} (hlam : 0 < lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) (H : LC.PIdx k) (τ : ℕ) :
    ‖LHAuxLt P k κ π lam E₀ H τ‖ ≤ 2 * (1 + lam) / lam :=
  LH_norm_le P π hlam hE H (Finset.filter_subset _ _)

end CommuteAndNorm

/-! ### Reindexing `RefEnvYCfg` to `(Dat k × Ref k) × LowEnv` for `LC.SuppLT` and `LC.prefix_ineq` -/

section ReindexY

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- Reassociate `RefEnvYCfg P k κ = Dat k × (Ref k × LowEnv)` to `(Dat k × Ref k) × LowEnv`. -/
def refEnvYEquiv : RefEnvYCfg P k κ ≃ (TC.Dat k × LC.Ref k) × LowEnv P k κ :=
  (Equiv.prodAssoc (TC.Dat k) (LC.Ref k) (LowEnv P k κ)).symm

variable (k κ) in
/-- Reindex a matrix on `RefEnvYCfg P k κ` to `(Dat k × Ref k) × LowEnv P k κ`. -/
def toRefY (M : CMatrix (RefEnvYCfg P k κ)) :
    CMatrix ((TC.Dat k × LC.Ref k) × LowEnv P k κ) :=
  M.submatrix (refEnvYEquiv P k κ).symm (refEnvYEquiv P k κ).symm

omit [Fintype κ] [DecidableEq κ] in
theorem toRefY_apply (M : CMatrix (RefEnvYCfg P k κ))
    (a b : (TC.Dat k × LC.Ref k) × LowEnv P k κ) :
    toRefY P k κ M a b = M (a.1.1, a.1.2, a.2) (b.1.1, b.1.2, b.2) :=
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem toRefY_zero : toRefY P k κ (0 : CMatrix (RefEnvYCfg P k κ)) = 0 := rfl

omit [Fintype κ] in
theorem toRefY_one : toRefY P k κ (1 : CMatrix (RefEnvYCfg P k κ)) = 1 := by
  ext ⟨⟨y₁, r₁⟩, e₁⟩ ⟨⟨y₂, r₂⟩, e₂⟩
  simp [toRefY_apply, Matrix.one_apply, Prod.ext_iff, and_assoc]

omit [Fintype κ] [DecidableEq κ] in
theorem toRefY_add (A B : CMatrix (RefEnvYCfg P k κ)) :
    toRefY P k κ (A + B) = toRefY P k κ A + toRefY P k κ B := rfl

omit [Fintype κ] [DecidableEq κ] in
theorem toRefY_sub (A B : CMatrix (RefEnvYCfg P k κ)) :
    toRefY P k κ (A - B) = toRefY P k κ A - toRefY P k κ B := rfl

omit [Fintype κ] [DecidableEq κ] in
theorem toRefY_smul (c : ℂ) (A : CMatrix (RefEnvYCfg P k κ)) :
    toRefY P k κ (c • A) = c • toRefY P k κ A := rfl

omit [Fintype κ] [DecidableEq κ] in
theorem toRefY_sum {ι : Type*} (s : Finset ι) (A : ι → CMatrix (RefEnvYCfg P k κ)) :
    toRefY P k κ (∑ i ∈ s, A i) = ∑ i ∈ s, toRefY P k κ (A i) := by
  ext a b; simp [toRefY_apply, Matrix.sum_apply]

omit [DecidableEq κ] in
theorem toRefY_mul (A B : CMatrix (RefEnvYCfg P k κ)) :
    toRefY P k κ (A * B) = toRefY P k κ A * toRefY P k κ B := by
  ext a b
  simp only [toRefY, Matrix.submatrix_apply, Matrix.mul_apply]
  exact ((refEnvYEquiv P k κ).symm.sum_comp (fun x => A _ x * B x _)).symm

omit [Fintype κ] [DecidableEq κ] in
theorem toRefY_conjTranspose (A : CMatrix (RefEnvYCfg P k κ)) :
    toRefY P k κ Aᴴ = (toRefY P k κ A)ᴴ := rfl

namespace LAppNormLowAAux

private theorem toRefY_one_kron_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {τ : ℕ} {M : CMatrix (LC.Ref k × LowEnv P k κ)} (hM : LC.SuppLT τ M) :
    LC.SuppLT τ (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ M)) := by
  intro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ e₁ e₂
  simp only [toRefY_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hM r₁ r₂ e₁ e₂]
  split_ifs <;> simp

private theorem toRefY_op1_out_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (τ : ℕ) (A : CMatrix (TC.Dat k)) :
    LC.SuppLT τ (toRefY P k κ ((refEnvYRegs P k κ).op1 .out A)) := by
  intro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ e₁ e₂
  rw [refEnvYRegs, TC.Regs.cfg_op1_out, TC.Lens.op_whole]
  simp only [toRefY_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : ∀ j : Fin P.L, τ ≤ (j : ℕ) → e₁ j = e₂ j
  · rw [if_pos h]
    have he_iff : e₁ = e₂ ↔ LC.cutEnv τ e₁ = LC.cutEnv τ e₂ := by
      constructor
      · rintro rfl; rfl
      · intro hc; funext j
        by_cases hj : (j : ℕ) < τ
        · have := congrFun hc j; simpa [LC.cutEnv_apply, hj] using this
        · exact h j (not_lt.mp hj)
    simp only [he_iff]
  · rw [if_neg h]
    have hne : e₁ ≠ e₂ := fun he => h fun j _ => by rw [he]
    simp [hne]

private theorem toRefY_avAt_out_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {τ : ℕ} {M : CMatrix (RefEnvYCfg P k κ)} (hM : LC.SuppLT τ (toRefY P k κ M)) :
    LC.SuppLT τ (toRefY P k κ ((refEnvYRegs P k κ).avAt .out M)) := by
  rw [(refEnvYRegs P k κ).avAt_apply, refEnvYRegs_op1_out_one, sub_self,
    Matrix.zero_mul, Matrix.zero_mul, add_zero, toRefY_smul, toRefY_sum]
  refine LC.SuppLT.smul (LC.SuppLT.sum _ fun v _ => ?_) _
  rw [toRefY_sum]
  refine LC.SuppLT.sum _ fun w _ => ?_
  rw [toRefY_mul, toRefY_mul]
  exact ((toRefY_op1_out_suppLT P τ _).mul hM).mul (toRefY_op1_out_suppLT P τ _)

private theorem toRefY_tagCProjRefEnvY_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : Fin P.L} {τ : ℕ} (hs : (s : ℕ) < τ) :
    LC.SuppLT τ (toRefY P k κ (tagCProjRefEnvY P k κ s)) := by
  rw [tagCProjRefEnvY]
  refine toRefY_one_kron_suppLT P fun r₁ r₂ e₁ e₂ => ?_
  simp only [tagCProjEnv, Matrix.diagonal_apply]
  by_cases h : ∀ j : Fin P.L, τ ≤ (j : ℕ) → e₁ j = e₂ j
  · rw [if_pos h]
    have he_iff : (r₁, e₁) = (r₂, e₂) ↔ (r₁, LC.cutEnv τ e₁) = (r₂, LC.cutEnv τ e₂) := by
      simp only [Prod.mk.injEq]
      refine and_congr_right fun _ => ⟨fun he => by rw [he], fun hc => funext fun j => ?_⟩
      by_cases hj : (j : ℕ) < τ
      · have := congrFun hc j; simpa [LC.cutEnv_apply, hj] using this
      · exact h j (not_lt.mp hj)
    rw [if_congr he_iff rfl rfl]
    simp only [LC.cutEnv_apply, if_pos hs]
  · rw [if_neg h, if_neg]
    intro he; exact h fun j _ => congrFun (Prod.mk.inj he).2 j

private theorem toRefY_pi_op_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : Fin P.L} {τ : ℕ} (hs : (s : ℕ) < τ)
    (ℓ : TC.Lens (Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (TC.Dat k)) (A : CMatrix (TC.Dat k)) :
    LC.SuppLT τ (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ
      ((1 : CMatrix (LC.Ref k)) ⊗ₖ (TC.Lens.pi s ℓ).op A))) := by
  refine toRefY_one_kron_suppLT P fun r₁ r₂ e₁ e₂ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Lens.op_apply]
  have hcs : ∀ e : LowEnv P k κ, LC.cutEnv τ e s = e s := fun e => if_pos hs
  by_cases h : ∀ j : Fin P.L, τ ≤ (j : ℕ) → e₁ j = e₂ j
  · rw [if_pos h]
    have hlink : (TC.Lens.pi s ℓ).link e₁ e₂ =
        (TC.Lens.pi s ℓ).link (LC.cutEnv τ e₁) (LC.cutEnv τ e₂) := by
      simp only [TC.Lens.link, TC.Lens.pi, hcs]
      cases ℓ.get (e₁ s) <;> cases ℓ.get (e₂ s) <;> try rfl
      rename_i u v
      refine if_congr ?_ rfl rfl
      constructor
      · intro he; funext j
        by_cases hjs : j = s
        · subst hjs; simpa [hcs] using congrFun he j
        · simp only [Function.update_of_ne hjs, LC.cutEnv_apply]
          split_ifs
          · simpa [Function.update_of_ne hjs] using congrFun he j
          · rfl
      · intro he; funext j
        by_cases hjs : j = s
        · subst hjs; simpa [hcs] using congrFun he j
        · simp only [Function.update_of_ne hjs]
          by_cases hj : (j : ℕ) < τ
          · have := congrFun he j; rw [Function.update_of_ne hjs] at this
            simpa [LC.cutEnv_apply, hj] using this
          · exact h j (not_lt.mp hj)
    rw [hlink]
  · rw [if_neg h]
    have hlink : (TC.Lens.pi s ℓ).link e₁ e₂ = none := by
      simp only [TC.Lens.link, TC.Lens.pi]
      cases ℓ.get (e₁ s) <;> cases ℓ.get (e₂ s) <;> try rfl
      refine if_neg fun he => h fun j hj => ?_
      have hjs : j ≠ s := fun h' => by subst h'; omega
      simpa [Function.update_of_ne hjs] using congrFun he j
    rw [hlink]; simp

private theorem toRefY_op1_slotIn_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : Fin P.L} {τ : ℕ} (hs : (s : ℕ) < τ) (A : CMatrix (TC.Dat k)) :
    LC.SuppLT τ (toRefY P k κ ((refEnvYRegs P k κ).op1 (Ireg s) A)) := by
  rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
    TC.Regs.refEnv_op1_slotIn]
  exact toRefY_pi_op_suppLT P hs _ A

private theorem toRefY_op1_slotOut_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : Fin P.L} {τ : ℕ} (hs : (s : ℕ) < τ) (A : CMatrix (TC.Dat k)) :
    LC.SuppLT τ (toRefY P k κ ((refEnvYRegs P k κ).op1 (Oreg s) A)) := by
  rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h),
    TC.Regs.refEnv_op1_slotOut]
  exact toRefY_pi_op_suppLT P hs _ A

private theorem toRefY_bellAt_slotIn_out_suppLT {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : Fin P.L} {τ : ℕ} (hs : (s : ℕ) < τ) :
    LC.SuppLT τ (toRefY P k κ ((refEnvYRegs P k κ).bellAt (Ireg s) .out)) := by
  rw [bellAt_eq_sum_single (refEnvYRegs P k κ) (by intro h; cases h),
    toRefY_smul, toRefY_sum]
  refine LC.SuppLT.smul (LC.SuppLT.sum _ fun x _ => ?_) _
  rw [toRefY_sum]
  refine LC.SuppLT.sum _ fun y _ => ?_
  rw [toRefY_mul]
  exact (toRefY_op1_slotIn_suppLT P hs _).mul (toRefY_op1_out_suppLT P τ _)

private theorem slotOp_conj_liftRun_apply {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (R' : Type) [Fintype R'] [DecidableEq R']
    (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (s : Fin P.L)
    (N : CMatrix (R' × LowEnv P k κ))
    (x₁ x₂ : Fin D) (m₁ m₂ : P.Mem) (a₁ a₂ : R') (e₁ e₂ : LowEnv P k κ) :
    ((LC.slotOp P R' VA VB s)ᴴ * LC.liftRun P N * LC.slotOp P R' VA VB s)
      ((x₁, m₁), a₁, e₁) ((x₂, m₂), a₂, e₂) =
    if m₁ = m₂ then
      ∑ x' : Fin D, ∑ e'' : LowEnv P k κ, ∑ e' : LowEnv P k κ,
        (if Function.update e'' s none = e₁ then
          star ((e'' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x₁)
         else 0) *
        N (a₁, e'') (a₂, e') *
        (if Function.update e' s none = e₂ then
          (e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x₂
         else 0)
    else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    LC.slotOp_apply, LC.liftRun_apply]
  have hinner : ∀ (x' : Fin D) (m' : P.Mem) (a' : R') (e' : LowEnv P k κ),
      ∑ x'' : Fin D, ∑ m'' : P.Mem, ∑ a'' : R', ∑ e'' : LowEnv P k κ,
        star (if m'' = m₁ ∧ a'' = a₁ ∧ Function.update e'' s none = e₁ then
          (e'' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x'' x₁
         else 0) *
        (if (x'', m'') = (x', m') then N (a'', e'') (a', e') else 0) =
      ∑ e'' : LowEnv P k κ,
        (if m' = m₁ ∧ Function.update e'' s none = e₁ then
          star ((e'' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x₁)
         else 0) * N (a₁, e'') (a', e') := by
    intro x' m' a' e'
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single a₁]
        · refine Finset.sum_congr rfl fun e'' _ => ?_
          simp only [if_true, true_and]
          split_ifs <;> simp
        · intro a'' _ ha''
          exact Finset.sum_eq_zero fun e'' _ => by simp [ha'']
        · intro h; exact absurd (Finset.mem_univ a₁) h
      · intro m'' _ hm''
        exact Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun e'' _ => by simp [hm'']
      · intro h; exact absurd (Finset.mem_univ m') h
    · intro x'' _ hx''
      exact Finset.sum_eq_zero fun m'' _ => Finset.sum_eq_zero fun a'' _ =>
        Finset.sum_eq_zero fun e'' _ => by simp [hx'']
    · intro h; exact absurd (Finset.mem_univ x') h
  simp_rw [hinner]
  have hcollapse : ∀ x' : Fin D,
      ∑ m' : P.Mem, ∑ a' : R', ∑ e' : LowEnv P k κ,
        (∑ e'' : LowEnv P k κ,
          (if m' = m₁ ∧ Function.update e'' s none = e₁ then
            star ((e'' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x₁)
           else 0) * N (a₁, e'') (a', e')) *
        (if m' = m₂ ∧ a' = a₂ ∧ Function.update e' s none = e₂ then
          (e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x₂
         else 0) =
      if m₁ = m₂ then
        ∑ e'' : LowEnv P k κ, ∑ e' : LowEnv P k κ,
          (if Function.update e'' s none = e₁ then
            star ((e'' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x₁)
           else 0) *
          N (a₁, e'') (a₂, e') *
          (if Function.update e' s none = e₂ then
            (e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x₂
           else 0)
      else 0 := by
    intro x'
    rw [Finset.sum_eq_single m₂]
    · rw [Finset.sum_eq_single a₂]
      · by_cases hm : m₁ = m₂
        · rw [if_pos hm]
          simp only [hm, true_and]
          calc ∑ e' : LowEnv P k κ, (∑ e'' : LowEnv P k κ, _) * _
              = ∑ e' : LowEnv P k κ, ∑ e'' : LowEnv P k κ, _ :=
                Finset.sum_congr rfl fun e' _ => Finset.sum_mul ..
            _ = ∑ e'' : LowEnv P k κ, ∑ e' : LowEnv P k κ, _ := Finset.sum_comm
        · rw [if_neg hm]
          exact Finset.sum_eq_zero fun e' _ => by simp [Ne.symm hm]
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun e' _ => by simp [ha']
      · intro h; exact absurd (Finset.mem_univ a₂) h
    · intro m' _ hm'
      exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun e' _ => by simp [hm']
    · intro h; exact absurd (Finset.mem_univ m₂) h
  simp_rw [hcollapse]
  by_cases hm : m₁ = m₂
  · simp [hm]
  · simp [hm]

private theorem slotOp_conjTranspose_mul_centered_refY {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ) (s : Fin P.L)
    (M : CMatrix (RefEnvYCfg P k κ))
    (hM : (refEnvYRegs P k κ).op1 (Oreg s) 1 * M * (refEnvYRegs P k κ).op1 (Oreg s) 1 = M)
    (hav : (refEnvYRegs P k κ).avAt (Oreg s) M = 0) :
    LC.CenteredTest P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso s
      (toRefY P k κ M) := by
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  ext ⟨⟨x₁, m₁⟩, ⟨y₁, r₁⟩, e₁⟩ ⟨⟨x₂, m₂⟩, ⟨y₂, r₂⟩, e₂⟩
  let My : CMatrix (LC.Ref k × LowEnv P k κ) := Matrix.of fun q₁ q₂ => M (y₁, q₁) (y₂, q₂)
  have hkron_slice : ∀ (A B : CMatrix (LC.Ref k × LowEnv P k κ)) (q₁ q₂ : LC.Ref k × LowEnv P k κ),
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ A) * M * ((1 : CMatrix (TC.Dat k)) ⊗ₖ B)) (y₁, q₁) (y₂, q₂) =
        (A * My * B) q₁ q₂ := fun A B q₁ q₂ => by
    have hmul_l : ∀ (q' : RefEnvYCfg P k κ),
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ A) * M) (y₁, q₁) q' =
          ∑ q'' : LC.Ref k × LowEnv P k κ, A q₁ q'' * M (y₁, q'') q' := fun q' => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y₁]
      · refine Finset.sum_congr rfl fun q'' _ => ?_
        simp [Matrix.kroneckerMap_apply]
      · intro y'' _ hy''
        exact Finset.sum_eq_zero fun q'' _ => by
          simp [Matrix.kroneckerMap_apply, Ne.symm hy'']
      · intro h; exact absurd (Finset.mem_univ y₁) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y₂]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [hmul_l (y₂, q'), Matrix.mul_apply]
      simp [Matrix.kroneckerMap_apply, My]
    · intro y' _ hy'
      exact Finset.sum_eq_zero fun q' _ => by
        simp [Matrix.kroneckerMap_apply, hy']
    · intro h; exact absurd (Finset.mem_univ y₂) h
  have hMy : (refEnvRegs P.L k κ).op1 (Oreg s) 1 * My * (refEnvRegs P.L k κ).op1 (Oreg s) 1 = My := by
    ext q₁ q₂
    have h1 := congrFun (congrFun hM (y₁, q₁)) (y₂, q₂)
    rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)] at h1
    change (((1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 (Oreg s) 1) * M *
      ((1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 (Oreg s) 1)) (y₁, q₁) (y₂, q₂) =
      My q₁ q₂ at h1
    rwa [hkron_slice] at h1
  have havy : (refEnvRegs P.L k κ).avAt (Oreg s) My = 0 := by
    ext q₁ q₂
    have hop : ∀ A : CMatrix (TC.Dat k),
        (refEnvYRegs P k κ).op1 (Oreg s) A =
          (1 : CMatrix (TC.Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 (Oreg s) A := fun A =>
      TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h) A
    have h1 := congrFun (congrFun hav (y₁, q₁)) (y₂, q₂)
    rw [(refEnvYRegs P k κ).avAt_apply] at h1
    simp_rw [hop] at h1
    rw [(refEnvRegs P.L k κ).avAt_apply]
    have hQ : (1 : CMatrix (RefEnvYCfg P k κ)) - (1 : CMatrix (TC.Dat k)) ⊗ₖ
        (refEnvRegs P.L k κ).op1 (Oreg s) 1 =
        (1 : CMatrix (TC.Dat k)) ⊗ₖ (1 - (refEnvRegs P.L k κ).op1 (Oreg s) 1) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      by_cases ha : a = a' <;> simp [ha, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hQ] at h1
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hkron_slice, Matrix.zero_apply] at h1
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    rw [Matrix.sum_apply] at h1 ⊢
    rw [← h1]
    congr 1
    refine congrArg ((2 ^ k : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun v _ => ?_)
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun w _ => (hkron_slice _ _ q₁ q₂).symm
  have hcent := slotOp_conjTranspose_mul_centered P S_sec pA ηA pB ηB r ϕ s My hMy havy
  have hentry := congrFun (congrFun hcent ((x₁, m₁), r₁, e₁)) ((x₂, m₂), r₂, e₂)
  rw [Matrix.zero_apply] at hentry ⊢
  rw [← hentry]
  change ((LC.slotOp P (TC.Dat k × LC.Ref k) VA VB s)ᴴ * LC.liftRun P (toRefY P k κ M) *
      LC.slotOp P (TC.Dat k × LC.Ref k) VA VB s) ((x₁, m₁), (y₁, r₁), e₁) ((x₂, m₂), (y₂, r₂), e₂) =
    ((LC.slotOp P (LC.Ref k) VA VB s)ᴴ * LC.liftRun P My *
      LC.slotOp P (LC.Ref k) VA VB s) ((x₁, m₁), r₁, e₁) ((x₂, m₂), r₂, e₂)
  rw [slotOp_conj_liftRun_apply P (TC.Dat k × LC.Ref k) VA VB s (toRefY P k κ M),
    slotOp_conj_liftRun_apply P (LC.Ref k) VA VB s My]
  rfl

end LAppNormLowAAux

theorem toRefY_DsAux_suppLT (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : LC.SuppLT ((s : ℕ) + 1) (toRefY P k κ (DsAux P k κ π lam E₀ s)) := by
  rw [DsAux_eq_Rs_bell_Rs]
  simp only [toRefY_mul, toRefY_conjTranspose]
  have hE := LAppNormLowAAux.toRefY_op1_out_suppLT P (κ := κ) ((s : ℕ) + 1) E₀
  have hR := LAppNormLowAAux.toRefY_one_kron_suppLT P (RsEnv_suppLE P (k := k) (κ := κ) π hlam s)
  have hC := LAppNormLowAAux.toRefY_tagCProjRefEnvY_suppLT P (k := k) (κ := κ) (Nat.lt_succ_self (s : ℕ))
  have hB := LAppNormLowAAux.toRefY_bellAt_slotIn_out_suppLT P (k := k) (κ := κ) (Nat.lt_succ_self (s : ℕ))
  exact (((hE.conjTranspose.mul hR).mul (hC.mul hB)).mul hR).mul hE

theorem toRefY_WsAux_suppLT (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : LC.SuppLT ((s : ℕ) + 1) (toRefY P k κ (WsAux P k κ π lam E₀ s)) := by
  rw [WsAux, toRefY_sub]
  have hD := toRefY_DsAux_suppLT P (κ := κ) π hlam E₀ s
  exact hD.sub (LAppNormLowAAux.toRefY_avAt_out_suppLT P hD)

theorem toRefY_AsAux_suppLT (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (s : Fin P.L) : LC.SuppLT ((s : ℕ) + 1) (toRefY P k κ (AsAux P k κ π lam E₀ s)) := by
  rw [AsAux, toRefY_add]
  have hD := toRefY_DsAux_suppLT P (κ := κ) π hlam E₀ s
  exact hD.add (LAppNormLowAAux.toRefY_avAt_out_suppLT P hD)

theorem toRefY_LHAux_suppLT (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) {S : Finset (Fin P.L)} {τ : ℕ} (hS : ∀ s ∈ S, (s : ℕ) < τ) :
    LC.SuppLT τ (toRefY P k κ (LHAux P k κ π lam E₀ H S)) := by
  rw [LHAux, toRefY_sum]
  refine LC.SuppLT.sum S fun s hs => ?_
  rw [toRefY_mul]
  have hlt := hS s hs
  exact (LAppNormLowAAux.toRefY_op1_slotOut_suppLT P hlt _).mul
    ((toRefY_WsAux_suppLT P π hlam E₀ s).mono hlt)

theorem toRefY_LHAuxLt_suppLT (π : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) (τ : ℕ) :
    LC.SuppLT τ (toRefY P k κ (LHAuxLt P k κ π lam E₀ H τ)) :=
  toRefY_LHAux_suppLT P π hlam E₀ H fun _ hs => (Finset.mem_filter.mp hs).2

theorem toRefY_one_kron_BtEnv_suppLE (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (D₀ : CMatrix (TC.Dat k))
    (t : Fin P.L) :
    LC.SuppLE (t : ℕ) (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) :=
  LAppNormLowAAux.toRefY_one_kron_suppLT P (BtEnv_suppLE P π hθ D₀ t)

/-- For any traceless Pauli `H ≠ 0`, the increment `Hᵀ_{O_s} W_s` is centered at slot `s`
for the regime-1 boxes (with enlarged reference `R' = Dat k × Ref k`). -/
theorem toRefY_pauli_mul_WsAux_centered (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (ϕ : LC.Theta1 k κ) (π : Bool) (lam : ℝ) (E₀ : CMatrix (TC.Dat k))
    {H : LC.PIdx k} (hH : H ≠ 0) (s : Fin P.L) :
    LC.CenteredTest P
      (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso s
      (toRefY P k κ ((refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ *
        WsAux P k κ π lam E₀ s)) := by
  let ℛ := refEnvYRegs P k κ
  have hM : ℛ.op1 (Oreg s) 1 * (ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s) *
      ℛ.op1 (Oreg s) 1 = ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s := by
    rw [← Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.one_mul, Matrix.mul_assoc,
      (WsAux_commute_op1_slotOut P π lam E₀ s s 1).eq, ← Matrix.mul_assoc,
      ← ℛ.op1_mul, Matrix.mul_one]
  have hav : ℛ.avAt (Oreg s) (ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s) = 0 := by
    have hcomm : ∀ A, Commute (WsAux P k κ π lam E₀ s) (ℛ.op1 (Oreg s) A) :=
      fun A => WsAux_commute_op1_slotOut P (κ := κ) π lam E₀ s s A
    have hmul : ℛ.avAt (Oreg s) (ℛ.op1 (Oreg s) (LC.pauli H)ᵀ * WsAux P k κ π lam E₀ s) =
        ℛ.avAt (Oreg s) (ℛ.op1 (Oreg s) (LC.pauli H)ᵀ) * WsAux P k κ π lam E₀ s :=
      ℛ.avAt_mul_right hcomm _
    have hav1 : ℛ.avAt (Oreg s) (ℛ.op1 (Oreg s) (LC.pauli H)ᵀ) = 0 := by
      rw [ℛ.avAt_op1, Matrix.trace_transpose, LC.trace_pauli, if_neg hH, zero_div, zero_smul]
    rw [hmul, hav1, Matrix.zero_mul]
  exact LAppNormLowAAux.slotOp_conjTranspose_mul_centered_refY P S_sec pA ηA pB ηB r ϕ s _ hM hav

end ReindexY

/-! ### `rowsign` bound for case `i = s` of `LAppDerivLow` (`weights.tex` line 299) -/

section CaseEqualHelper

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **Case `i = s` helper for `LAppDerivLow`** (`weights.tex` lines 299–301):
`∑_t ‖B_t ∑_{s < t} W_s χ_s‖₂² ≤ (2(1+λ)/λ) ((1+θ)/θ) ∑_s ⟨A_s⟩_{χ_s}`. -/
theorem sum_normSq_Bt_sum_WsAux_le {α : Type*} [Fintype α] (π : Bool)
    {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    {D₀ E₀ : CMatrix (TC.Dat k)} (hD : ‖D₀‖ ≤ 1) (hE : ‖E₀‖ ≤ 1)
    {S : Finset (Fin P.L)} (hS : S ⊆ slotSet P (!π))
    (χ : Fin P.L → α → RefEnvYCfg P k κ → ℂ) :
    ∑ t ∈ slotSet P π, ∑ a : α, ∑ ω : RefEnvYCfg P k κ,
        ‖(((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ
          ∑ s ∈ S.filter (· < t), WsAux P k κ π lam E₀ s *ᵥ χ s a) ω‖ ^ 2 ≤
      (2 * (1 + lam) / lam) * ((1 + θ) / θ) *
        ∑ s ∈ S, ∑ a : α, (star (χ s a) ⬝ᵥ (AsAux P k κ π lam E₀ s *ᵥ χ s a)).re := by
  have hL : 0 ≤ 2 * (1 + lam) / lam := by positivity
  have hstep1 : ∀ t ∈ slotSet P π, ∀ a : α,
      ∑ ω : RefEnvYCfg P k κ,
          ‖(((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ
            ∑ s ∈ S.filter (· < t), WsAux P k κ π lam E₀ s *ᵥ χ s a) ω‖ ^ 2 ≤
        (2 * (1 + lam) / lam) * ∑ s ∈ S.filter (· < t),
          (star (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a) ⬝ᵥ
            (AsAux P k κ π lam E₀ s *ᵥ
              (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a))).re := by
    intro t _ a
    refine rowsign_le (S.filter (· < t)) (A := AsAux P k κ π lam E₀) (J := WsAux P k κ π lam E₀)
      (fun s _ => WsAux_pm P π hlam.le E₀ s) hL
      (sum_AsAux_le_subset P π hlam hE ((Finset.filter_subset _ _).trans hS))
      (fun s => ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a) ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (one_kron_BtEnv_commute_WsAux P π θ lam D₀ E₀ (hS (Finset.mem_filter.mp hs).1) t).eq]
  have hquad : ∀ (t s : Fin P.L), s ∈ S → ∀ a : α,
      (star (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a) ⬝ᵥ
        (AsAux P k κ π lam E₀ s *ᵥ
          (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a))).re =
      (star (χ s a) ⬝ᵥ ((((1 : CMatrix (TC.Dat k)) ⊗ₖ
        (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) * AsAux P k κ π lam E₀ s) *ᵥ χ s a)).re := by
    intro t s hs a
    have hBH : ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)ᴴ =
        (1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (BtEnv_posSemidef P π hθ.le D₀ t).isHermitian.eq]
    congr 1
    rw [Matrix.star_mulVec, hBH, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc,
      (one_kron_BtEnv_commute_AsAux P π θ lam D₀ E₀ (hS hs) t).symm.eq,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc ∑ t ∈ slotSet P π, ∑ a : α, ∑ ω : RefEnvYCfg P k κ,
          ‖(((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ
            ∑ s ∈ S.filter (· < t), WsAux P k κ π lam E₀ s *ᵥ χ s a) ω‖ ^ 2
      ≤ ∑ t ∈ slotSet P π, ∑ a : α, (2 * (1 + lam) / lam) * ∑ s ∈ S.filter (· < t),
          (star (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a) ⬝ᵥ
            (AsAux P k κ π lam E₀ s *ᵥ
              (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a))).re :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun a _ => hstep1 t ht a
    _ = (2 * (1 + lam) / lam) * ∑ s ∈ S, ∑ a : α,
          (star (χ s a) ⬝ᵥ (((∑ t ∈ (slotSet P π).filter (s < ·),
            (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *
              AsAux P k κ π lam E₀ s) *ᵥ χ s a)).re := by
        simp_rw [← Finset.mul_sum]
        congr 1
        calc ∑ t ∈ slotSet P π, ∑ a : α, ∑ s ∈ S.filter (· < t),
              (star (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a) ⬝ᵥ
                (AsAux P k κ π lam E₀ s *ᵥ
                  (((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *ᵥ χ s a))).re
            = ∑ t ∈ slotSet P π, ∑ s ∈ S, ∑ a : α,
                if s < t then
                  (star (χ s a) ⬝ᵥ ((((1 : CMatrix (TC.Dat k)) ⊗ₖ
                    (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *
                      AsAux P k κ π lam E₀ s) *ᵥ χ s a)).re
                else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun a _ => ?_
              split_ifs with hlt
              · exact hquad t s hs a
              · rfl
          _ = ∑ s ∈ S, ∑ a : α, ∑ t ∈ (slotSet P π).filter (s < ·),
                (star (χ s a) ⬝ᵥ ((((1 : CMatrix (TC.Dat k)) ⊗ₖ
                  (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *
                    AsAux P k κ π lam E₀ s) *ᵥ χ s a)).re := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
          _ = ∑ s ∈ S, ∑ a : α,
                (star (χ s a) ⬝ᵥ (((∑ t ∈ (slotSet P π).filter (s < ·),
                  (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *
                    AsAux P k κ π lam E₀ s) *ᵥ χ s a)).re := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.sum_mul, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    _ ≤ (2 * (1 + lam) / lam) * ∑ s ∈ S, ∑ a : α,
          ((1 + θ) / θ) * (star (χ s a) ⬝ᵥ (AsAux P k κ π lam E₀ s *ᵥ χ s a)).re := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs =>
          Finset.sum_le_sum fun a _ => ?_) hL
        have hsum_sq : ∑ t ∈ (slotSet P π).filter (s < ·),
              (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t) ≤
            (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) := by
          have hkr : ∑ t ∈ (slotSet P π).filter (s < ·),
                (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t) =
              (1 : CMatrix (TC.Dat k)) ⊗ₖ ∑ t ∈ (slotSet P π).filter (s < ·),
                BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t := by
            ext ⟨y₁, q₁⟩ ⟨y₂, q₂⟩
            simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
          rw [hkr]
          have hle_env : ∑ t ∈ (slotSet P π).filter (s < ·),
                BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t ≤
              (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => by
              have hBH := (BtEnv_posSemidef P (κ := κ) π hθ.le D₀ t).isHermitian
              have hp := Matrix.posSemidef_conjTranspose_mul_self (BtEnv P k κ π θ D₀ t)
              rw [hBH.eq] at hp
              exact hp.nonneg).trans
              (sum_BtEnv_sq_le P π hθ hD)
          rw [Matrix.le_iff]
          have hsub : (((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) -
              (1 : CMatrix (TC.Dat k)) ⊗ₖ ∑ t ∈ (slotSet P π).filter (s < ·),
                BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t =
              (1 : CMatrix (TC.Dat k)) ⊗ₖ ((((1 + θ) / θ : ℝ) : ℂ) • 1 -
                ∑ t ∈ (slotSet P π).filter (s < ·),
                  BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t) := by
            ext ⟨y₁, q₁⟩ ⟨y₂, q₂⟩
            by_cases hy : y₁ = y₂ <;> simp [hy, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [hsub]
          exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp hle_env)
        have hcomm : Commute ((((1 + θ) / θ : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) -
            ∑ t ∈ (slotSet P π).filter (s < ·),
              (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t))
            (AsAux P k κ π lam E₀ s) :=
          ((Commute.one_left _).smul_left _).sub_left (Commute.sum_left _ _ _ fun t _ => by
            have hc := one_kron_BtEnv_commute_AsAux P (κ := κ) π θ lam D₀ E₀ (hS hs) t
            have hsq : (1 : CMatrix (TC.Dat k)) ⊗ₖ
                  (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t) =
                ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *
                  ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) := by
              symm; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
            rw [hsq]
            exact hc.mul_left hc)
        have hpsd : ((((1 + θ) / θ : ℝ) : ℂ) • AsAux P k κ π lam E₀ s -
            (∑ t ∈ (slotSet P π).filter (s < ·),
              (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *
              AsAux P k κ π lam E₀ s).PosSemidef := by
          have heq : (((1 + θ) / θ : ℝ) : ℂ) • AsAux P k κ π lam E₀ s -
              (∑ t ∈ (slotSet P π).filter (s < ·),
                (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *
                AsAux P k κ π lam E₀ s =
              ((((1 + θ) / θ : ℝ) : ℂ) • 1 -
                ∑ t ∈ (slotSet P π).filter (s < ·),
                  (1 : CMatrix (TC.Dat k)) ⊗ₖ (BtEnv P k κ π θ D₀ t * BtEnv P k κ π θ D₀ t)) *
                AsAux P k κ π lam E₀ s := by
            rw [sub_mul, Matrix.smul_mul, Matrix.one_mul]
          rw [heq]
          exact Matrix.nonneg_iff_posSemidef.mp
            (Commute.mul_nonneg (sub_nonneg.mpr hsum_sq)
              (AsAux_posSemidef P π hlam.le E₀ s).nonneg hcomm)
        have hre := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (χ s a))).1
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hre
        linarith
    _ = (2 * (1 + lam) / lam) * ((1 + θ) / θ) *
          ∑ s ∈ S, ∑ a : α, (star (χ s a) ⬝ᵥ (AsAux P k κ π lam E₀ s *ᵥ χ s a)).re := by
        simp_rw [← Finset.mul_sum, mul_assoc]

end CaseEqualHelper

end

end Indefinite.LApp
