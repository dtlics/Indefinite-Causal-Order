import Indefinite.LAppMarkCountA
import Indefinite.LAppChernoff

/-!
# The number of marks given `⊥` (`LAppMarkCount`)

Claim [H16] of the high range (Lemma 10): in order `first`, with `f = Pr[⊥]` (`|f - p| ≤ ε`) and
`K` the number of marks of box `A`,
`f 𝔼[2^K | ⊥] ≤ (1+p)^m (2p + ε)` and `𝔼[K | ⊥] ≤ C (1 + mp)`.
The first part (`isMarkRegA`, `markNumA`, `markChannel`, `ordChannel`, `mix_as_channel`,
`mark_reweight`: [H16](1), (2)) is `Indefinite.LAppMarkCountA`, imported here; consumers import
this file only.

**Paper.**  Appendix `app:sampling` ("Following a marked input", `sections/sampling.tex`),
subsection "Transfer from a mark to an ordinary call" (`app:mark`): `f` is the probability of `⊥`
in order `first`, `|f - p| ≤ ε`; `A'` uses the same mark with probability one on path 0; the
mixture `(A + pA')/(1+p)` has ideal probability of `⊥` at most `2p`; in the expansion of the
circuit into completely positive maps a term with `K` marks gets at least `2^K/(1+p)^m` times its
original weight, so `f 𝔼[2^K | ⊥] ≤ (1+p)^m (2p + ε)`; Jensen's inequality gives
`𝔼[K | ⊥] = O(1 + mp)`, and only `mp ≤ δN` is needed afterwards.

**Plan.**  Tier C outline Part 5.8, row `LAppMarkCount` (deps `LCFamily2`,
`LCErrorTests`, `LAppChernoff`), Part 6 X4 (this module consumes the Jensen step of
`LAppChernoffA`).  lower-bound appendix outline 1.D claim [H16], its proof notes [H16](1)–(5) (FL19:
only "channel" is needed, not mixed-unitarity), and §5.4 entry `LAppMarkCount` (`mix_as_channel`,
`marks_given_bot`, `mean_marks_given_bot`).  lower-bound outline C37 (the mark count `𝒦` of
`LCMarks`, whose function `LC.markNum` is definitionally `markNumA`).  `LCFamily2` gives the
mixture box (`mixA2`, `channel_mixA2`, `mixA2_iso`); `LCErrorTests` gives the projector test with
a nonzero ideal value (`projector_norm_le`).

## Names

| paper / plan | here |
|---|---|
| `K` (marks of `A` in a history) | `markNumA ω.2.2` (`LAppMarkCountA`; equal by `rfl` to `LC.markNum`) |
| `Π_⊥` on output ⊗ reference | `botOut S` |
| `(Π_⊥ ⊗ 1) v_first` | `botPart P S p τ H Y θ` |
| `f = Pr[⊥]` in order `first` | `botProb P S p τ H Y θ` |
| conditional expectation given `⊥` | `expectGivenBot P S p τ H Y θ g` |
| `A_p = (A + pA')/(1+p)` | `LC.mixA2 S p τ H Y θ` (`LCFamily2`) |
| `A_mark`, `A_ord` | `markChannel`, `ordChannel` (`LAppMarkCountA`) |

## Main statements (this file; [H16](1)–(2) are in `LAppMarkCountA`)

* [H16](3): `boxA2_botProj`, `boxB2_botProj`, `mixA2_botProj` (pull-backs of `Π_⊥` through one
  call), `ideal_bot_boxA2` (ideal `Pr[⊥] = p` for `A`), `ideal_bot_mixA2` (ideal
  `Pr[⊥] = 2p/(1+p) ≤ 2p` for `A_p`); `bot_mass_le`, `bot_mass_ge`, `abs_botProb_sub_le`
  (`|f - p| ≤ ε`).
* [H16](4): `sum_two_pow_marks_bot_le` (sum form) and **`marks_given_bot`**:
  `f 𝔼[2^K | ⊥] ≤ (1+p)^m (2p + ε)`.
* [H16](5): `sum_marks_bot_le` (sum form), **`mean_marks_given_bot`** (`𝔼[K | ⊥] ≤ 3 (1 + mp)`
  for `ε ≤ p/2`), and the two-list `HighParams` forms `sum_marks_bot_le_high`,
  `mean_marks_given_bot_high` (`mp ≤ δN`, `N = 4^k`).
* Consumer helper for `LAppMarkScore`: `sum_mul_normSq_outRefOp_isometry` and
  `sum_mul_botPart_of_unitary` (any unitary correction on output ⊗ reference commuting with
  `botOut S`, such as `LC.markCorr S θ`, leaves the `⊥`-weight of every environment record
  unchanged).

## Deviations from the plans

* Split into `LAppMarkCountA` ([H16](1)–(2)) and `LAppMarkCount` ([H16](3)–(5)) for file length;
  consumers import `LAppMarkCount` only.
* `C = 3` in `mean_marks_given_bot`, under the hypothesis `ε ≤ p/2` of the plan's step (5)
  (`f ≥ p - ε ≥ p/2`).  Hypotheses made explicit: `p ∈ [0, 1]`, `τ ∈ [-1, 1]` (isometries),
  `[NeZero D]` (error tests), `P.countA ≤ m`.
* `|f - p| ≤ ε` is proved here (`bot_mass_le`, `bot_mass_ge`, `abs_botProb_sub_le`), not assumed.
* Added for `LAppMarkScore`: sum forms `sum_two_pow_marks_bot_le`, `sum_marks_bot_le`,
  `sum_marks_bot_le_high`, `mean_marks_given_bot_high`, and `sum_mul_botPart_of_unitary`.

## Proof routes

* `boxA2_botProj`: `TC.EnvBox.gram_insertion` with `O = S.pathProj .bot`, `Q = 1`
  (`gramWith_one`, `LC.gram_boxA2Env`); ordinary branches end on paths `0, 1` and `unused` on
  unused levels, so `Π_⊥ B_b = 0` (`LC.flipWire`, `TC.Sectors.coreOp_mul_coreOp`,
  `Matrix.single_mul_single_of_ne`, `TC.Sectors.pathProj_mul_unusedProj`); `bot` gives `Π_⊥`;
  marks end on `⊥`, so `Π_⊥ B_b = B_b`, and the mark sum equals
  `V_Aᴴ (1 ⊗ markProj k) V_A = p Π_0` (`LC.boxA2_markProj`).
* `boxB2_botProj`: same with `TC.EnvBox.gram_insertion` and `LC.gram_boxB2Env` (no marks).
* `mixA2_botProj`: `TC.sum_krausOf_conjTranspose_mul` / `TC.krausOf_kron_one_mul` splits the sum
  over `Lab2 k ⊕ Lab2 k` via `TC.EnvBox.kraus_mix_inl`, `TC.EnvBox.kraus_mix_inr` into
  `(1/(1+p)) (p Π_0 + Π_⊥) + (p/(1+p)) (Π_0 + Π_⊥)` (`boxA2_botProj` at `p` and `1`).
* `ideal_bot_boxA2`, `ideal_bot_mixA2`: factor out a private helper computing
  `(botOut S * LC.idealOut hA hB (LC.basisInput S false)).trace = q` whenever
  `V_Bᴴ (Π_⊥ ⊗ 1) V_B = Π_⊥` and `V_Aᴴ (Π_⊥ ⊗ 1) V_A = q • Π_0 + Π_⊥`: use `LC.ideal_expect`,
  `switchKrausFull` at control `0` (`LC.orderCtrl false = 0`, `B_b A_a`), `LC.basisInput_apply`,
  pull `Π_⊥` through `B` then `A`, and evaluate on `LC.targetVec S` (supported on path `0` by
  `LC.targetVec_apply`, `TC.Sectors.pathProj_apply`, `TC.Sectors.path_lvl`, norm `1` by
  `LC.targetVec_norm`).
* `bot_mass_ge`: `LC.projector_norm_le` for `Q' = 1 - botOut S` (Hermitian idempotent); its ideal
  value is `1 - p` by `Channel.tracePreserving` (`(vecMulVec ψ (star ψ)).trace = ∑ ‖ψ x‖² = 1`
  from `LC.basisInput_norm`) and `ideal_bot_boxA2`; `outRefOp Q' = 1 - outRefOp (botOut S)`
  (`LCErrorTestsAux.outRefOp_sub`, `outRefOp_one`), so `‖Q v‖² + ‖Q' v‖² = ‖v‖² = 1`
  (`LC.final_norm`).
* `sum_two_pow_marks_bot_le`: `mark_reweight` with `O = botOut S`, `LC.projector_norm_le` for
  `LC.mixA2_iso`, `ideal_bot_mixA2`, `2p/(1+p) ≤ 2p`, `(1+p)^{#A} ≤ (1+p)^m`
  (`pow_le_pow_right₀`), `TC.Protocol.ErrLE.nonneg`.
* `sum_marks_bot_le`: if `f = 0` all weights vanish.  Otherwise `p > 0` (else `ε = 0` and
  `f ≤ p + ε = 0`), `f ≥ p - ε ≥ p/2` (`bot_mass_ge`), and
  `sum_mul_le_logb_of_sum_mul_two_pow_le` (`LAppChernoffA`) with `B = (1+p)^m (2p+ε)/f`
  (`sum_two_pow_marks_bot_le`) gives `∑ K w ≤ log₂ B · f`; `(2p+ε)/f ≤ 5`,
  `log (1+p) ≤ p` (`Real.log_le_sub_one_of_pos`), `log 5 ≤ log (2^3) = 3 log 2`, and
  `1 ≤ 2 ≤ 3 log 2` (`LAppChernoffAAux.two_mul_div_two_add_le_log_one_add` at `x = 1`), so
  `log₂ B ≤ 3 (1 + mp)`.
* `sum_mul_normSq_outRefOp_isometry`: split the sum over `OmegaOut` into `(z, κ)` and `(o, r)`;
  for fixed `(z, κ)`, `(outRefOp U *ᵥ v) ((o, z), r, κ) = (U *ᵥ v_{z,κ}) (o, r)` (`LC.outRefOp_apply`)
  and `∑ o r, ‖(U *ᵥ v_{z,κ}) (o, r)‖² = ∑ o r, ‖v_{z,κ} (o, r)‖²` from `hU : Uᴴ * U = 1`
  (`LCPurifiedAux.star_dotProduct_self`).

## Use by consumers

`LAppMarkScore` ([H17](3), (4)): `sum_mul_botPart_of_unitary` transfers the `⊥`-weights from
`v_first` to `LC.markW` (`LC.markCorr S θ` is unitary and commutes with `botOut S`);
`sum_marks_bot_le_high` (`∑ K w ≤ 3(1+δN) f`) and `bot_mass_le` (`f ≤ p + ε`) then feed
Cauchy–Schwarz conditional on `⊥` and the identity-subtraction cost `O(K/N)`.
-/

set_option autoImplicit false

open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### The output `⊥` and its ideal probability ([H16](3)) -/

section Bot

variable {k D : ℕ} (S : TC.Sectors k D)

/-- `Π_⊥` on output ⊗ reference: `1_C ⊗ Π_⊥ ⊗ 1_{Ref}` (the target on path `⊥`, any control,
any reference). -/
def botOut : CMatrix ((Fin 2 × Fin D) × LC.Ref k) :=
  ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) ⊗ₖ (1 : CMatrix (LC.Ref k))

theorem botOut_isHermitian : (botOut S).IsHermitian := by
  simp only [Matrix.IsHermitian, botOut, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    TC.Sectors.conjTranspose_pathProj]

theorem botOut_mul_self : botOut S * botOut S = botOut S := by
  rw [botOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

namespace LAppMarkCountAux

private theorem pathProj_mul_flipWire_of_ne {k D : ℕ} (S : TC.Sectors k D) {z y : TC.Path}
    (hzy : z ≠ y) (x : TC.Path) (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.pathProj z * LC.flipWire S x y f R G a b = 0 := by
  rw [TC.Sectors.pathProj, LC.flipWire, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hzy,
    TC.Sectors.coreOp_zero_left]

private theorem pathProj_mul_flipWire_self {k D : ℕ} (S : TC.Sectors k D) (x y : TC.Path)
    (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.pathProj y * LC.flipWire S x y f R G a b = LC.flipWire S x y f R G a b := by
  rw [TC.Sectors.pathProj, LC.flipWire, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, one_mul, Matrix.one_mul,
    Matrix.one_mul]

private theorem pathProj_bot_mul_branchA2 {k D : ℕ} (S : TC.Sectors k D) (p : ℝ)
    (θ : LC.Theta2 k) (b : LC.Lab2 k) :
    S.pathProj .bot * LC.branchA2 S p θ b =
      match b with
      | .mark _ _ _ => LC.branchA2 S p θ b
      | .bot => S.pathProj .bot
      | _ => 0 := by
  cases b with
  | ord f u v =>
    simp only [LC.branchA2, Matrix.mul_smul, Matrix.mul_add,
      pathProj_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ .one),
      pathProj_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ .zero),
      smul_zero, add_zero]
  | mark f u v =>
    simp only [LC.branchA2, Matrix.mul_smul, pathProj_mul_flipWire_self]
  | bot =>
    simp only [LC.branchA2, TC.Sectors.pathProj_mul_pathProj_self]
  | unused =>
    simp only [LC.branchA2, TC.Sectors.pathProj_mul_unusedProj]

private theorem pathProj_bot_mul_krausOf_boxA2 {k D : ℕ} (S : TC.Sectors k D) (p τ : ℝ)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    S.pathProj .bot * TC.krausOf (LC.boxA2 S p τ H Y θ) l =
      if l.isMark = true then TC.krausOf (LC.boxA2 S p τ H Y θ) l
      else if l = .bot then S.pathProj .bot else 0 := by
  cases l with
  | mark f u v =>
    simp only [LC.Lab2.isMark, ↓reduceIte]
    rw [LC.krausOf_boxA2_mark, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Finset.mul_sum]
    simp_rw [Finset.mul_sum, Matrix.mul_smul, pathProj_bot_mul_branchA2]
  | ord f u v =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, pathProj_bot_mul_branchA2]
    simp [LC.Lab2.isMark]
  | bot =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, pathProj_bot_mul_branchA2]
    simp [LC.Lab2.isMark]
  | unused =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, pathProj_bot_mul_branchA2]
    simp [LC.Lab2.isMark]

private theorem conjTranspose_mul_kron_one {D : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (V : Matrix (Fin D × L) (Fin D) ℂ) (O : CMatrix (Fin D)) :
    Vᴴ * (O ⊗ₖ (1 : CMatrix L)) * V =
      ∑ l : L, (TC.krausOf V l)ᴴ * O * TC.krausOf V l := by
  rw [Matrix.mul_assoc, ← TC.sum_krausOf_conjTranspose_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [TC.krausOf_kron_one_mul, Matrix.mul_assoc]

private theorem star_ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private theorem outRefOp_mulVec_apply_aux {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type} [Fintype R]
    [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (O : CMatrix (Out × R)) (v : LC.OmegaOut P R LA LB → ℂ) (o : Out) (z : P.Junk) (r : R)
    (κ : TC.Env P.L (LA ⊕ LB)) :
    (LC.outRefOp P LA LB O *ᵥ v) ((o, z), r, κ) =
      ∑ o' : Out, ∑ r' : R, O (o, r) (o', r') * v ((o', z), r', κ) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_eq_single κ]
    · simp [LC.outRefOp_apply]
    · intro κ' _ hκ'
      simp [LC.outRefOp_apply, Ne.symm hκ']
    · intro h
      exact (h (Finset.mem_univ κ)).elim
  · intro z' _ hz'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [LC.outRefOp_apply, Ne.symm hz']
  · intro h
    exact (h (Finset.mem_univ z)).elim

private theorem ideal_bot_of_pullback {k D : ℕ} (S : TC.Sectors k D) {LA LB : Type} [Fintype LA]
    [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {VA : Matrix (Fin D × LA) (Fin D) ℂ} {VB : Matrix (Fin D × LB) (Fin D) ℂ}
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {q : ℂ}
    (hpullA : VAᴴ * (S.pathProj .bot ⊗ₖ (1 : CMatrix LA)) * VA =
      q • S.pathProj .zero + S.pathProj .bot)
    (hpullB : VBᴴ * (S.pathProj .bot ⊗ₖ (1 : CMatrix LB)) * VB = S.pathProj .bot) :
    (botOut S * LC.idealOut hA hB (LC.basisInput S false)).trace = q := by
  have hKA : ∑ a : LA, (TC.krausOf VA a)ᴴ * S.pathProj .bot * TC.krausOf VA a =
      q • S.pathProj .zero + S.pathProj .bot := by
    rw [← conjTranspose_mul_kron_one, hpullA]
  have hKB : ∑ b : LB, (TC.krausOf VB b)ᴴ * S.pathProj .bot * TC.krausOf VB b =
      S.pathProj .bot := by
    rw [← conjTranspose_mul_kron_one, hpullB]
  rw [LC.ideal_expect hA hB (LC.basisInput S false) (botOut S)]
  have hbranch : ∀ (a : LA) (b : LB),
      star (LC.idealBranch VA VB (LC.basisInput S false) (a, b)) ⬝ᵥ
        (botOut S *ᵥ LC.idealBranch VA VB (LC.basisInput S false) (a, b)) =
      star (LC.targetVec S) ⬝ᵥ
        ((((TC.krausOf VA a)ᴴ * ((TC.krausOf VB b)ᴴ * S.pathProj .bot * TC.krausOf VB b) *
            TC.krausOf VA a) ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ LC.targetVec S) := by
    intro a b
    let K : CMatrix (Fin D) := TC.krausOf VB b * TC.krausOf VA a
    have hval : ∀ (C : Fin 2) (i : Fin D) (c : Fin 2) (r : TC.Dat k × Fin 2),
        LC.idealBranch VA VB (LC.basisInput S false) (a, b) ((C, i), (c, r)) =
          if C = 0 ∧ c = 0 then ∑ j : Fin D, K i j * LC.targetVec S (j, r) else 0 := by
      intro C i c r
      rw [LC.idealBranch, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have href : ∀ p : Fin 2 × Fin D,
          ∑ ref : LC.Ref k,
            (switchKrausFull (TC.krausOf VA a) (TC.krausOf VB b) ⊗ₖ (1 : CMatrix (LC.Ref k)))
              ((C, i), (c, r)) (p, ref) * LC.basisInput S false (p, ref) =
          switchKrausFull (TC.krausOf VA a) (TC.krausOf VB b) (C, i) p *
            LC.basisInput S false (p, (c, r)) := by
        intro p
        rw [Finset.sum_eq_single (c, r)]
        · simp [Matrix.kroneckerMap_apply]
        · intro ref _ href
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm href)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [href]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
      · by_cases hC : C = 0 <;> by_cases hc : c = 0 <;>
          simp [hC, hc, K, switchKrausFull, LC.basisInput_apply, LC.orderCtrl]
      · intro C' _ hC'
        exact Finset.sum_eq_zero fun _ _ => by simp [LC.basisInput_apply, LC.orderCtrl, hC']
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have hbot : ∀ (C : Fin 2) (i : Fin D) (c : Fin 2) (r : TC.Dat k × Fin 2),
        (botOut S *ᵥ LC.idealBranch VA VB (LC.basisInput S false) (a, b)) ((C, i), (c, r)) =
          if C = 0 ∧ c = 0 then
            ∑ i' : Fin D, S.pathProj .bot i i' *
              ∑ j : Fin D, K i' j * LC.targetVec S (j, r)
          else 0 := by
      intro C i c r
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have href : ∀ p : Fin 2 × Fin D,
          ∑ ref : LC.Ref k, botOut S ((C, i), (c, r)) (p, ref) *
            LC.idealBranch VA VB (LC.basisInput S false) (a, b) (p, ref) =
          ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) (C, i) p *
            LC.idealBranch VA VB (LC.basisInput S false) (a, b) (p, (c, r)) := by
        intro p
        rw [Finset.sum_eq_single (c, r)]
        · simp [botOut, Matrix.kroneckerMap_apply]
        · intro ref _ href
          simp [botOut, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm href)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [href]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single C]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, hval]
        by_cases hCc : C = 0 ∧ c = 0 <;> simp [hCc]
      · intro C' _ hC'
        exact Finset.sum_eq_zero fun _ _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hC')]
      · intro h; exact (h (Finset.mem_univ C)).elim
    have hlhs : star (LC.idealBranch VA VB (LC.basisInput S false) (a, b)) ⬝ᵥ
        (botOut S *ᵥ LC.idealBranch VA VB (LC.basisInput S false) (a, b)) =
        star ((K ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ LC.targetVec S) ⬝ᵥ
          ((S.pathProj .bot ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ
            ((K ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ LC.targetVec S)) := by
      rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hC1 : ∑ i : Fin D, ∑ ref : LC.Ref k,
          star (LC.idealBranch VA VB (LC.basisInput S false) (a, b) ((1, i), ref)) *
            (botOut S *ᵥ LC.idealBranch VA VB (LC.basisInput S false) (a, b)) ((1, i), ref) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ⟨c, r⟩ _ => by
          simp [hval, hbot]
      have hc0 : ∀ i : Fin D, ∑ ref : LC.Ref k,
          star (LC.idealBranch VA VB (LC.basisInput S false) (a, b) ((0, i), ref)) *
            (botOut S *ᵥ LC.idealBranch VA VB (LC.basisInput S false) (a, b)) ((0, i), ref) =
          ∑ r : TC.Dat k × Fin 2,
            star (∑ j, K i j * LC.targetVec S (j, r)) *
              ∑ i', S.pathProj .bot i i' * ∑ j, K i' j * LC.targetVec S (j, r) := by
        intro i
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp [hval, hbot]
      simp_rw [Pi.star_apply]
      rw [hC1, add_zero, Finset.sum_congr rfl fun i _ => hc0 i, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      have hk1 : ∀ (M : CMatrix (Fin D)) (v : Fin D × (TC.Dat k × Fin 2) → ℂ) (x : Fin D)
          (s : TC.Dat k × Fin 2),
          ((M ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ v) (x, s) =
            ∑ y : Fin D, M x y * v (y, s) := by
        intro M v x s
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single s]
        · simp [Matrix.kroneckerMap_apply]
        · intro s' _ hs'; simp [Matrix.kroneckerMap_apply, Ne.symm hs']
        · intro h; exact (h (Finset.mem_univ s)).elim
      simp only [Pi.star_apply, hk1]
    rw [hlhs, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    congr 2
    simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum_mv : ∀ {ι : Type} (s : Finset ι) (F : ι → CMatrix (Fin D)),
      ∑ i ∈ s, (F i ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ LC.targetVec S =
        ((∑ i ∈ s, F i) ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ LC.targetVec S := by
    intro ι s F
    ext ⟨x, r⟩
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : LA,
      ∑ b : LB, star (LC.idealBranch VA VB (LC.basisInput S false) (a, b)) ⬝ᵥ
        (botOut S *ᵥ LC.idealBranch VA VB (LC.basisInput S false) (a, b)) =
      star (LC.targetVec S) ⬝ᵥ
        ((((TC.krausOf VA a)ᴴ * S.pathProj .bot * TC.krausOf VA a) ⊗ₖ
          (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ LC.targetVec S) := by
    intro a
    rw [Finset.sum_congr rfl fun b _ => hbranch a b, ← dotProduct_sum]
    congr 1
    refine (hsum_mv Finset.univ (fun b =>
      (TC.krausOf VA a)ᴴ * ((TC.krausOf VB b)ᴴ * S.pathProj .bot * TC.krausOf VB b) *
        TC.krausOf VA a)).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hKB]
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← dotProduct_sum]
  have h2 : ∑ a : LA,
      (((TC.krausOf VA a)ᴴ * S.pathProj .bot * TC.krausOf VA a) ⊗ₖ
        (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ LC.targetVec S =
      ((q • S.pathProj .zero + S.pathProj .bot) ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ
        LC.targetVec S := by
    refine (hsum_mv Finset.univ (fun a =>
      (TC.krausOf VA a)ᴴ * S.pathProj .bot * TC.krausOf VA a)).trans ?_
    rw [hKA]
  rw [h2]
  have hact : ((q • S.pathProj .zero + S.pathProj .bot) ⊗ₖ (1 : CMatrix (TC.Dat k × Fin 2))) *ᵥ
      LC.targetVec S = q • LC.targetVec S := by
    ext ⟨i, r⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (S.lvl .zero r.2 r.1)]
    · rw [Finset.sum_eq_single r]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, TC.Sectors.pathProj_apply, TC.Sectors.path_lvl,
          LC.targetVec_apply, ↓reduceIte]
        by_cases hi : i = S.lvl .zero r.2 r.1
        · subst hi
          simp
        · have hne : i = S.lvl .zero r.2 r.1 ∧ S.path i = some .zero ↔ False := by simp [hi]
          have hnb : i = S.lvl .zero r.2 r.1 ∧ S.path i = some .bot ↔ False := by simp [hi]
          simp [hi, hne, hnb]
      · intro r' _ hr'
        simp [Matrix.kroneckerMap_apply, Ne.symm hr']
      · intro h; exact (h (Finset.mem_univ r)).elim
    · intro j _ hj
      exact Finset.sum_eq_zero fun r' _ => by
        by_cases hr' : r = r'
        · subst hr'; simp [LC.targetVec_apply, hj]
        · simp [Matrix.kroneckerMap_apply, hr']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hact, dotProduct_smul, smul_eq_mul, LC.LCPurifiedAux.star_dotProduct_self,
    LC.targetVec_norm S, Complex.ofReal_one, mul_one]

end LAppMarkCountAux

/-- `A` sends to `⊥` its marks (from path 0, probability `p`) and what is already on `⊥`:
`V_Aᴴ (Π_⊥ ⊗ 1) V_A = p Π_0 + Π_⊥`. -/
theorem boxA2_botProj {p τ : ℝ} (hp : 0 ≤ p) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) :
    (LC.boxA2 S p τ H Y θ)ᴴ * (S.pathProj .bot ⊗ₖ (1 : CMatrix (LC.Lab2 k))) *
        LC.boxA2 S p τ H Y θ = (p : ℂ) • S.pathProj .zero + S.pathProj .bot := by
  let VA := LC.boxA2 S p τ H Y θ
  have hmark : VAᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ LC.markProj k) * VA =
      ∑ l : LC.Lab2 k, if l.isMark = true then (TC.krausOf VA l)ᴴ * TC.krausOf VA l else 0 := by
    rw [Matrix.mul_assoc, ← TC.sum_krausOf_conjTranspose_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hslice : TC.krausOf (((1 : CMatrix (Fin D)) ⊗ₖ LC.markProj k) * VA) l =
        if l.isMark = true then TC.krausOf VA l else 0 := by
      ext x y
      rw [TC.krausOf_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single l]
        · by_cases hl : l.isMark = true <;>
            simp [Matrix.kroneckerMap_apply, LC.markProj, hl, TC.krausOf_apply]
        · intro l' _ hl'
          simp [Matrix.kroneckerMap_apply, LC.markProj, Ne.symm hl']
        · intro h; exact (h (Finset.mem_univ l)).elim
      · intro x' _ hx'
        exact Finset.sum_eq_zero fun _ _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx')]
      · intro h; exact (h (Finset.mem_univ x)).elim
    rw [hslice]
    split_ifs <;> simp
  rw [LAppMarkCountAux.conjTranspose_mul_kron_one, ← LC.boxA2_markProj S hp hτ H Y θ, hmark]
  simp_rw [Matrix.mul_assoc, LAppMarkCountAux.pathProj_bot_mul_krausOf_boxA2]
  have hterm : ∀ l : LC.Lab2 k,
      (TC.krausOf VA l)ᴴ * (if l.isMark = true then TC.krausOf VA l
        else if l = .bot then S.pathProj .bot else 0) =
      (if l.isMark = true then (TC.krausOf VA l)ᴴ * TC.krausOf VA l else 0) +
        if l = .bot then S.pathProj .bot else 0 := by
    intro l
    cases l with
    | mark f u v => simp [LC.Lab2.isMark]
    | ord f u v => simp [LC.Lab2.isMark]
    | bot =>
      simp only [LC.Lab2.isMark, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl,
        show LC.branchA2 S p θ .bot = S.pathProj .bot from rfl,
        TC.Sectors.conjTranspose_pathProj, TC.Sectors.pathProj_mul_pathProj_self]
    | unused => simp [LC.Lab2.isMark]
  rw [Finset.sum_congr rfl fun l _ => hterm l]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `B` never marks: `V_Bᴴ (Π_⊥ ⊗ 1) V_B = Π_⊥`. -/
theorem boxB2_botProj (θ : LC.Theta2 k) :
    (LC.boxB2 S θ)ᴴ * (S.pathProj .bot ⊗ₖ (1 : CMatrix (LC.Lab2 k))) * LC.boxB2 S θ =
      S.pathProj .bot := by
  rw [LAppMarkCountAux.conjTranspose_mul_kron_one, LC.krausOf_boxB2]
  rw [Finset.sum_eq_single .bot]
  · simp [LC.branchB2]
  · intro l _ hl
    cases l with
    | ord f u v =>
      rw [Matrix.mul_assoc]
      simp only [LC.branchB2, Matrix.mul_smul, Matrix.mul_add,
        LAppMarkCountAux.pathProj_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ .one),
        LAppMarkCountAux.pathProj_mul_flipWire_of_ne S (by decide : TC.Path.bot ≠ .zero),
        smul_zero, add_zero, Matrix.mul_zero]
    | mark f u v => simp [LC.branchB2]
    | bot => exact (hl rfl).elim
    | unused => simp [LC.branchB2]
  · intro h; exact (h (Finset.mem_univ LC.Lab2.bot)).elim

/-- The mixture sends to `⊥` with probability `2p/(1+p)` from path 0:
`V_{A_p}ᴴ (Π_⊥ ⊗ 1) V_{A_p} = (2p/(1+p)) Π_0 + Π_⊥`. -/
theorem mixA2_botProj {p τ : ℝ} (hp : 0 ≤ p) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) :
    (LC.mixA2 S p τ H Y θ)ᴴ * (S.pathProj .bot ⊗ₖ (1 : CMatrix (LC.Lab2 k ⊕ LC.Lab2 k))) *
        LC.mixA2 S p τ H Y θ =
      ((2 * p / (1 + p) : ℝ) : ℂ) • S.pathProj .zero + S.pathProj .bot := by
  have h1p : (0 : ℝ) < 1 + p := by linarith
  rw [LAppMarkCountAux.conjTranspose_mul_kron_one, Fintype.sum_sum_type]
  have hL : ∑ l : LC.Lab2 k,
      (TC.krausOf (LC.mixA2 S p τ H Y θ) (Sum.inl l))ᴴ * S.pathProj .bot *
        TC.krausOf (LC.mixA2 S p τ H Y θ) (Sum.inl l) =
      ((1 / (1 + p) : ℝ) : ℂ) • ((p : ℂ) • S.pathProj .zero + S.pathProj .bot) := by
    have hsq : star ((Real.sqrt (1 + p))⁻¹ : ℂ) * ((Real.sqrt (1 + p))⁻¹ : ℂ) =
        ((1 / (1 + p) : ℝ) : ℂ) := by
      have : ((Real.sqrt (1 + p))⁻¹ : ℂ) = (Real.sqrt (1 / (1 + p)) : ℂ) := by
        rw [one_div, Real.sqrt_inv, Complex.ofReal_inv]
      rw [this, LAppMarkCountAux.star_ofReal_sqrt_mul_self (div_nonneg zero_le_one h1p.le)]
    simp_rw [krausOf_mixA2_inl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.ofReal_inv, hsq]
    rw [← Finset.smul_sum, ← LAppMarkCountAux.conjTranspose_mul_kron_one,
      boxA2_botProj S hp hτ H Y θ]
  have hR : ∑ l : LC.Lab2 k,
      (TC.krausOf (LC.mixA2 S p τ H Y θ) (Sum.inr l))ᴴ * S.pathProj .bot *
        TC.krausOf (LC.mixA2 S p τ H Y θ) (Sum.inr l) =
      ((p / (1 + p) : ℝ) : ℂ) • ((1 : ℂ) • S.pathProj .zero + S.pathProj .bot) := by
    have hkraus : ∀ l, TC.krausOf (LC.mixA2 S p τ H Y θ) (Sum.inr l) =
        (Real.sqrt (p / (1 + p)) : ℂ) • TC.krausOf (LC.markBoxA' S τ H Y θ) l := fun l => by
      rw [LC.mixA2, TC.EnvBox.krausOf_iso, LC.mixBoxA, TC.EnvBox.kraus_mix_inr]
      rfl
    have hsq : star (Real.sqrt (p / (1 + p)) : ℂ) * (Real.sqrt (p / (1 + p)) : ℂ) =
        ((p / (1 + p) : ℝ) : ℂ) :=
      LAppMarkCountAux.star_ofReal_sqrt_mul_self (div_nonneg hp h1p.le)
    simp_rw [hkraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    rw [← Finset.smul_sum, ← LAppMarkCountAux.conjTranspose_mul_kron_one, LC.markBoxA',
      boxA2_botProj S zero_le_one hτ H Y θ, Complex.ofReal_one]
  rw [hL, hR]
  have h0 : ((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ) + ((p / (1 + p) : ℝ) : ℂ) * 1 =
      ((2 * p / (1 + p) : ℝ) : ℂ) := by
    push_cast
    field_simp [h1p.ne']
    ring
  have h1 : ((1 / (1 + p) : ℝ) : ℂ) + ((p / (1 + p) : ℝ) : ℂ) = 1 := by
    have hne : (1 : ℂ) + (p : ℂ) ≠ 0 := by exact_mod_cast h1p.ne'
    push_cast
    field_simp [hne]
  rw [smul_add, smul_add, smul_smul, smul_smul]
  calc (((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ)) • S.pathProj .zero +
        ((1 / (1 + p) : ℝ) : ℂ) • S.pathProj .bot +
        ((((p / (1 + p) : ℝ) : ℂ) * 1) • S.pathProj .zero +
          ((p / (1 + p) : ℝ) : ℂ) • S.pathProj .bot)
      = (((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ) + ((p / (1 + p) : ℝ) : ℂ) * 1) • S.pathProj .zero +
          (((1 / (1 + p) : ℝ) : ℂ) + ((p / (1 + p) : ℝ) : ℂ)) • S.pathProj .bot := by
        rw [add_smul, add_smul]; abel
    _ = ((2 * p / (1 + p) : ℝ) : ℂ) • S.pathProj .zero + S.pathProj .bot := by
        rw [h0, h1, one_smul]

/-- The ideal probability of `⊥` in order `first` with `A` is `p`. -/
theorem ideal_bot_boxA2 {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    (botOut S * LC.idealOut (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
      (LC.basisInput S false)).trace = (p : ℂ) :=
  LAppMarkCountAux.ideal_bot_of_pullback S _ _ (boxA2_botProj S hp.1 hτ H Y θ) (boxB2_botProj S θ)

/-- **The ideal probability of `⊥` for `A_p`** ([H16](3)): `2p/(1+p) ≤ 2p` in order `first`. -/
theorem ideal_bot_mixA2 {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    (botOut S * LC.idealOut (LC.mixA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
      (LC.basisInput S false)).trace = ((2 * p / (1 + p) : ℝ) : ℂ) :=
  LAppMarkCountAux.ideal_bot_of_pullback S _ _ (mixA2_botProj S hp.1 hτ H Y θ) (boxB2_botProj S θ)

end Bot

/-! ### Marks given `⊥` in the circuit ([H16](4), (5)) -/

section Circuit

/-- An isometry on output ⊗ reference preserves the `‖·‖²` weight of every environment record
(fibrewise on `(junk, record)`). -/
theorem sum_mul_normSq_outRefOp_isometry {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out) {R LA LB : Type} [Fintype R]
    [DecidableEq R] [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    {U : CMatrix (Out × R)} (hU : Uᴴ * U = 1) (v : LC.OmegaOut P R LA LB → ℂ)
    (g : TC.Env P.L (LA ⊕ LB) → ℝ) :
    ∑ ω : LC.OmegaOut P R LA LB, g ω.2.2 * ‖(LC.outRefOp P LA LB U *ᵥ v) ω‖ ^ 2 =
      ∑ ω : LC.OmegaOut P R LA LB, g ω.2.2 * ‖v ω‖ ^ 2 := by
  have hfib : ∀ (z : P.Junk) (κ : TC.Env P.L (LA ⊕ LB)),
      ∑ o : Out, ∑ r : R, ‖(LC.outRefOp P LA LB U *ᵥ v) ((o, z), r, κ)‖ ^ 2 =
        ∑ o : Out, ∑ r : R, ‖v ((o, z), r, κ)‖ ^ 2 := by
    intro z κ
    let w : Out × R → ℂ := fun p => v ((p.1, z), p.2, κ)
    have hact : ∀ p : Out × R, (LC.outRefOp P LA LB U *ᵥ v) ((p.1, z), p.2, κ) = (U *ᵥ w) p := by
      intro ⟨o, r⟩
      rw [LAppMarkCountAux.outRefOp_mulVec_apply_aux, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
    have hnorm : ∑ p : Out × R, ‖(U *ᵥ w) p‖ ^ 2 = ∑ p : Out × R, ‖w p‖ ^ 2 := by
      have h1 : star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = star w ⬝ᵥ w := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
          Matrix.one_mulVec]
      rw [LC.LCPurifiedAux.star_dotProduct_self, LC.LCPurifiedAux.star_dotProduct_self] at h1
      exact_mod_cast h1
    simp only [Fintype.sum_prod_type] at hnorm
    exact (Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun r _ => by
      rw [hact (o, r)]).trans hnorm
  have hrew : ∀ u : LC.OmegaOut P R LA LB → ℂ,
      ∑ ω : LC.OmegaOut P R LA LB, g ω.2.2 * ‖u ω‖ ^ 2 =
        ∑ z : P.Junk, ∑ κ : TC.Env P.L (LA ⊕ LB),
          g κ * ∑ o : Out, ∑ r : R, ‖u ((o, z), r, κ)‖ ^ 2 := by
    intro u
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext oz
      rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    conv_lhs =>
      arg 2; ext o
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => by rw [Finset.mul_sum]
  rw [hrew, hrew]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun κ _ => by rw [hfib z κ]

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- The `⊥` part `(Π_⊥ ⊗ 1) v_first` of the purified output of order `first`, for the regime-2
boxes (`v_first = final P V_A V_B ψ_first`, `ψ_first = basisInput S false`). -/
def botPart (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
    LC.final P (LC.boxA2 S p τ H Y θ) (LC.boxB2 S θ) (LC.basisInput S false)

/-- **`f = Pr[⊥]`** in order `first`: `‖(Π_⊥ ⊗ 1) v_first‖²`. -/
def botProb (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : ℝ :=
  ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k), ‖botPart P S p τ H Y θ ω‖ ^ 2

/-- **`𝔼[g | ⊥]`** for a function `g` of the environment record, in order `first`: the weights
`‖(Π_⊥ ⊗ 1) v_first(ω)‖²` normalised by `f` (`0` when `f = 0`). -/
def expectGivenBot (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (g : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → ℝ) : ℝ :=
  (∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
    g ω.2.2 * ‖botPart P S p τ H Y θ ω‖ ^ 2) / botProb P S p τ H Y θ

theorem botProb_nonneg (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    0 ≤ botProb P S p τ H Y θ := by
  unfold botProb
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `f 𝔼[g | ⊥] = ∑_ω g(ω) ‖(Π_⊥ ⊗ 1) v_first(ω)‖²`, also when `f = 0`. -/
theorem botProb_mul_expectGivenBot (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (g : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → ℝ) :
    botProb P S p τ H Y θ * expectGivenBot P S p τ H Y θ g =
      ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        g ω.2.2 * ‖botPart P S p τ H Y θ ω‖ ^ 2 := by
  rcases eq_or_ne (botProb P S p τ H Y θ) 0 with h0 | h0
  · have h0' : ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        ‖botPart P S p τ H Y θ ω‖ ^ 2 = 0 := h0
    have hw : ∀ ω, ‖botPart P S p τ H Y θ ω‖ ^ 2 = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0' ω (Finset.mem_univ ω)
    rw [h0, zero_mul]
    simp [hw]
  · rw [expectGivenBot, mul_div_cancel₀ _ h0]

/-- Any unitary correction `U` on output ⊗ reference commuting with `botOut S` (such as
`LC.markCorr S θ` of `LCMarks`, which undoes `W_h` on `⊥`) preserves the weight of every
environment record on `⊥`:
`∑_ω g(ω) ‖(Π_⊥ ⊗ 1) (Uᴴ ⊗ 1) v_first(ω)‖² = ∑_ω g(ω) ‖botPart(ω)‖²`. -/
theorem sum_mul_botPart_of_unitary {U : CMatrix ((Fin 2 × Fin D) × LC.Ref k)}
    (hU : U ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × LC.Ref k) ℂ)
    (hcomm : Commute U (botOut S)) (p τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (g : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → ℝ) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k), g ω.2.2 *
        ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ
            LC.final P (LC.boxA2 S p τ H Y θ) (LC.boxB2 S θ) (LC.basisInput S false))) ω‖ ^ 2 =
      ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        g ω.2.2 * ‖botPart P S p τ H Y θ ω‖ ^ 2 := by
  have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hcomm' : botOut S * Uᴴ = Uᴴ * botOut S := by
    have h := congrArg Matrix.conjTranspose hcomm.eq
    simpa [Matrix.conjTranspose_mul, (botOut_isHermitian S).eq] using h
  have hvec : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
      ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ
        LC.final P (LC.boxA2 S p τ H Y θ) (LC.boxB2 S θ) (LC.basisInput S false)) =
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) Uᴴ *ᵥ botPart P S p τ H Y θ := by
    rw [botPart, LC.outRefOp_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      LC.outRefOp_mul, LC.outRefOp_mul, hcomm']
  rw [hvec]
  exact sum_mul_normSq_outRefOp_isometry P hU' (botPart P S p τ H Y θ) g

/-- **`f ≤ p + ε`**: the projector test of `⊥` with ideal value `p`. -/
theorem bot_mass_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    botProb P S p τ H Y θ ≤ p + ε := by
  have h := LC.projector_norm_le hP (LC.refEmb S) (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
    (LC.basisInput_norm S false) (botOut S) (botOut_isHermitian S) (botOut_mul_self S)
  rw [ideal_bot_boxA2 S hp hτ H Y θ, Complex.ofReal_re] at h
  unfold botProb botPart
  linarith

/-- **`f ≥ p - ε`**: the projector test of `1 - Π_⊥` with ideal value `1 - p`. -/
theorem bot_mass_ge [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    p - ε ≤ botProb P S p τ H Y θ := by
  let Q : CMatrix ((Fin 2 × Fin D) × LC.Ref k) := 1 - botOut S
  have hQ : Q.IsHermitian := by
    change Qᴴ = Q
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (botOut_isHermitian S).eq]
  have hQQ : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, botOut_mul_self]
    abel
  have h := LC.projector_norm_le hP (LC.refEmb S) (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
    (LC.basisInput_norm S false) Q hQ hQQ
  have htr : (LC.idealOut (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
      (LC.basisInput S false)).trace = 1 := by
    unfold LC.idealOut
    rw [Channel.tracePreserving]
    have h1 : (vecMulVec (LC.basisInput S false) (star (LC.basisInput S false))).trace =
        star (LC.basisInput S false) ⬝ᵥ LC.basisInput S false := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
        mul_comm]
    rw [h1, LC.LCPurifiedAux.star_dotProduct_self, LC.basisInput_norm S false, Complex.ofReal_one]
  have hid : (Q * LC.idealOut (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
      (LC.basisInput S false)).trace.re = 1 - p := by
    simp only [Q, sub_mul, Matrix.one_mul, Matrix.trace_sub, htr,
      ideal_bot_boxA2 S hp hτ H Y θ, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  rw [hid] at h
  -- Pythagoras for `M = outRefOp (botOut S)` and `1 - M = outRefOp Q`
  let M := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)
  let v := LC.final P (LC.boxA2 S p τ H Y θ) (LC.boxB2 S θ) (LC.basisInput S false)
  have hM : Mᴴ = M := by
    simp only [M, LC.outRefOp_conjTranspose, (botOut_isHermitian S).eq]
  have hMM : M * M = M := by
    simp only [M, LC.outRefOp_mul, botOut_mul_self]
  have hQM : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) Q = 1 - M := by
    simp only [Q, M, LC.LCErrorTestsAux.outRefOp_sub, LC.LCErrorTestsAux.outRefOp_one]
  have hpyth : botProb P S p τ H Y θ +
      ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) Q *ᵥ v) ω‖ ^ 2 = 1 := by
    have hv : ∑ ω, ‖v ω‖ ^ 2 = 1 := by
      rw [LC.final_norm P _ _ (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
        (LC.basisInput S false), LC.basisInput_norm S false]
    have h1 : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (M *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, hMM]
    have h2 : star ((1 - M) *ᵥ v) ⬝ᵥ ((1 - M) *ᵥ v) = star v ⬝ᵥ ((1 - M) *ᵥ v) := by
      have h1M : (1 - M)ᴴ = 1 - M := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM]
      have h1MM : (1 - M) * (1 - M) = 1 - M := by
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hMM]
        abel
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1M, h1MM]
    have hadd : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) + star ((1 - M) *ᵥ v) ⬝ᵥ ((1 - M) *ᵥ v) =
        star v ⬝ᵥ v := by
      rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    rw [LC.LCPurifiedAux.star_dotProduct_self, LC.LCPurifiedAux.star_dotProduct_self,
      LC.LCPurifiedAux.star_dotProduct_self, hv] at hadd
    have hreal : ∑ ω, ‖(M *ᵥ v) ω‖ ^ 2 + ∑ ω, ‖((1 - M) *ᵥ v) ω‖ ^ 2 = 1 := by
      exact_mod_cast hadd
    simpa only [botProb, botPart, hQM] using hreal
  linarith

/-- **`|f - p| ≤ ε`**: the paper's `|f - p| ≤ ε` in order `first`. -/
theorem abs_botProb_sub_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) :
    |botProb P S p τ H Y θ - p| ≤ ε :=
  abs_sub_le_iff.2 ⟨by linarith [bot_mass_le P S hP hp hτ H Y θ],
    by linarith [bot_mass_ge P S hP hp hτ H Y θ]⟩

/-- **[H16](4), sum form**: `∑_ω 2^{K(ω)} ‖(Π_⊥ ⊗ 1) v_first(ω)‖² ≤ (1+p)^m (2p + ε)`. -/
theorem sum_two_pow_marks_bot_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) {m : ℕ} (hm : P.countA ≤ m) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (2 : ℝ) ^ markNumA ω.2.2 * ‖botPart P S p τ H Y θ ω‖ ^ 2 ≤
      (1 + p) ^ m * (2 * p + ε) := by
  have h1 := mark_reweight S P hp.1 τ H Y θ (LC.basisInput S false) (botOut S)
  have h2 := LC.projector_norm_le hP (LC.refEmb S) (LC.mixA2_iso S hp hτ H Y θ)
    (LC.boxB2_iso S θ) (LC.basisInput_norm S false) (botOut S) (botOut_isHermitian S)
    (botOut_mul_self S)
  rw [ideal_bot_mixA2 S hp hτ H Y θ, Complex.ofReal_re] at h2
  have h3 : 2 * p / (1 + p) ≤ 2 * p := div_le_self (by linarith [hp.1]) (by linarith [hp.1])
  have h4 : (1 + p) ^ P.countA ≤ (1 + p) ^ m := pow_le_pow_right₀ (by linarith [hp.1]) hm
  have h5 : 0 ≤ 2 * p + ε := by linarith [hp.1, hP.nonneg]
  calc ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (2 : ℝ) ^ markNumA ω.2.2 * ‖botPart P S p τ H Y θ ω‖ ^ 2
      ≤ (1 + p) ^ P.countA * ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k),
          ‖(LC.outRefOp P (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
            LC.final P (LC.mixA2 S p τ H Y θ) (LC.boxB2 S θ) (LC.basisInput S false)) ω‖ ^ 2 := h1
    _ ≤ (1 + p) ^ P.countA * (2 * p + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith [hp.1]) _)
    _ ≤ (1 + p) ^ m * (2 * p + ε) := mul_le_mul_of_nonneg_right h4 h5

/-- **[H16](5), sum form** (Jensen): `∑_ω K(ω) ‖(Π_⊥ ⊗ 1) v_first(ω)‖² ≤ 3 (1 + mp) f` when
`ε ≤ p/2`. -/
theorem sum_marks_bot_le [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) {m : ℕ} (hm : P.countA ≤ m) (hε : ε ≤ p / 2) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (markNumA ω.2.2 : ℝ) * ‖botPart P S p τ H Y θ ω‖ ^ 2 ≤
      3 * (1 + m * p) * botProb P S p τ H Y θ := by
  let f := botProb P S p τ H Y θ
  let w : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℝ :=
    fun ω => ‖botPart P S p τ H Y θ ω‖ ^ 2
  have hw : ∀ ω ∈ (Finset.univ : Finset _), 0 ≤ w ω := fun _ _ => sq_nonneg _
  rcases (botProb_nonneg P S p τ H Y θ).eq_or_lt with hf0 | hfpos
  · have hwf : ∑ ω, w ω = 0 := hf0.symm
    have hz : ∀ ω, w ω = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg hw).1 hwf ω (Finset.mem_univ ω)
    rw [← hf0, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun ω _ => by simp [w, hz ω])
  · have hppos : 0 < p := by
      rcases hp.1.eq_or_lt with hp0 | hlt
      · exfalso
        have hε0 : ε = 0 := le_antisymm (by linarith) hP.nonneg
        have hle := bot_mass_le P S hP hp hτ H Y θ
        linarith
      · exact hlt
    have hfge : p / 2 ≤ f := by
      have hge := bot_mass_ge P S hP hp hτ H Y θ
      linarith
    let B : ℝ := (1 + p) ^ m * (2 * p + ε) / f
    have hB : ∑ ω, w ω * (2 : ℝ) ^ markNumA ω.2.2 ≤ B * ∑ ω, w ω := by
      have h := sum_two_pow_marks_bot_le P S hP hp hτ H Y θ hm
      have hmul : B * ∑ ω, w ω = (1 + p) ^ m * (2 * p + ε) :=
        div_mul_cancel₀ _ hfpos.ne'
      rw [hmul]
      simpa only [mul_comm (w _)] using h
    have hJ := sum_mul_le_logb_of_sum_mul_two_pow_le Finset.univ w (fun ω => markNumA ω.2.2) hw hB
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lb : (1 : ℝ) ≤ 3 * Real.log 2 := by
      have h := LAppChernoffAAux.two_mul_div_two_add_le_log_one_add zero_le_one
      norm_num at h
      linarith
    have hratio_pos : 0 < (2 * p + ε) / f := div_pos (by linarith [hP.nonneg]) hfpos
    have hratio_le : (2 * p + ε) / f ≤ 5 := by
      rw [div_le_iff₀ hfpos]
      linarith
    have hlog_le : Real.logb 2 B ≤ 3 * (1 + m * p) := by
      rw [Real.logb, div_le_iff₀ hlog2]
      have h1p : (0 : ℝ) < 1 + p := by linarith
      have hlogB : Real.log B = (m : ℝ) * Real.log (1 + p) + Real.log ((2 * p + ε) / f) := by
        rw [show B = (1 + p) ^ m * ((2 * p + ε) / f) by simp [B, mul_div_assoc],
          Real.log_mul (pow_pos h1p m).ne' hratio_pos.ne', Real.log_pow]
      have hlp : Real.log (1 + p) ≤ p := by
        linarith [Real.log_le_sub_one_of_pos h1p]
      have hlr : Real.log ((2 * p + ε) / f) ≤ 3 * Real.log 2 := by
        calc Real.log ((2 * p + ε) / f) ≤ Real.log 5 := Real.log_le_log hratio_pos hratio_le
          _ ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hmp : (0 : ℝ) ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hppos.le
      rw [hlogB]
      calc (m : ℝ) * Real.log (1 + p) + Real.log ((2 * p + ε) / f)
          ≤ (m : ℝ) * p + 3 * Real.log 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg m)) hlr
        _ = (m : ℝ) * p * 1 + 3 * Real.log 2 := by ring
        _ ≤ (m : ℝ) * p * (3 * Real.log 2) + 3 * Real.log 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hlog2_lb hmp) _
        _ = 3 * (1 + (m : ℝ) * p) * Real.log 2 := by ring
    calc ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
          (markNumA ω.2.2 : ℝ) * ‖botPart P S p τ H Y θ ω‖ ^ 2
        = ∑ ω, w ω * (markNumA ω.2.2 : ℝ) := Finset.sum_congr rfl fun ω _ => mul_comm _ _
      _ ≤ Real.logb 2 B * ∑ ω, w ω := hJ
      _ ≤ 3 * (1 + m * p) * ∑ ω, w ω := mul_le_mul_of_nonneg_right hlog_le hfpos.le

/-- **[H16]**: `f 𝔼[2^K | ⊥] ≤ (1+p)^m (2p + ε)`. -/
theorem marks_given_bot [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) {m : ℕ} (hm : P.countA ≤ m) :
    botProb P S p τ H Y θ * expectGivenBot P S p τ H Y θ (fun κ => (2 : ℝ) ^ markNumA κ) ≤
      (1 + p) ^ m * (2 * p + ε) := by
  rw [botProb_mul_expectGivenBot]
  exact sum_two_pow_marks_bot_le P S hP hp hτ H Y θ hm

/-- **[H16], Jensen**: `𝔼[K | ⊥] ≤ 3 (1 + mp)` when `ε ≤ p/2`. -/
theorem mean_marks_given_bot [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) {m : ℕ} (hm : P.countA ≤ m) (hε : ε ≤ p / 2) :
    expectGivenBot P S p τ H Y θ (fun κ => (markNumA κ : ℝ)) ≤ 3 * (1 + m * p) := by
  have h := sum_marks_bot_le P S hP hp hτ H Y θ hm hε
  have hC : 0 ≤ 3 * (1 + (m : ℝ) * p) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg m) hp.1))
  rw [expectGivenBot]
  rcases (botProb_nonneg P S p τ H Y θ).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact hC
  · rw [div_le_iff₀ h0]
    exact h

/-- `sum_marks_bot_le` for the two-list parameters (`p = δ/(βb)`, `mp ≤ δN`, `N = 4^k`):
`∑_ω K(ω) ‖(Π_⊥ ⊗ 1) v_first(ω)‖² ≤ 3 (1 + δN) f` (for Cauchy–Schwarz in `LAppMarkScore`). -/
theorem sum_marks_bot_le_high [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (hm : P.countA ≤ HP.m) (hε : ε ≤ HP.p / 2) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (markNumA ω.2.2 : ℝ) * ‖botPart P S HP.p τ H Y θ ω‖ ^ 2 ≤
      3 * (1 + cs.δ * 4 ^ k) * botProb P S HP.p τ H Y θ := by
  refine (sum_marks_bot_le P S hP (LC.highP_mem_Icc HP) hτ H Y θ hm hε).trans ?_
  have h1 := HP.mp_le
  have h2 : cs.δ * min HP.b (4 ^ k) ≤ cs.δ * 4 ^ k :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) cs.δ_pos.le
  exact mul_le_mul_of_nonneg_right (by linarith) (botProb_nonneg P S HP.p τ H Y θ)

/-- `mean_marks_given_bot` for the two-list parameters (`p = δ/(βb)`): only `mp ≤ δN` is used,
`𝔼[K | ⊥] ≤ 3 (1 + δN)` with `N = 4^k`. -/
theorem mean_marks_given_bot_high [NeZero D] {ε : ℝ} (hP : P.ErrLE ε) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (hm : P.countA ≤ HP.m) (hε : ε ≤ HP.p / 2) :
    expectGivenBot P S HP.p τ H Y θ (fun κ => (markNumA κ : ℝ)) ≤ 3 * (1 + cs.δ * 4 ^ k) := by
  refine (mean_marks_given_bot P S hP (LC.highP_mem_Icc HP) hτ H Y θ hm hε).trans ?_
  have h1 := HP.mp_le
  have h2 : cs.δ * min HP.b (4 ^ k) ≤ cs.δ * 4 ^ k :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) cs.δ_pos.le
  linarith

/-- **`f ≤ p + ε` (pointwise)**: same as `bot_mass_le` from the single-pair error bound on
`(boxA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem bot_mass_le_of_error [NeZero D] {ε p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (hP : P.error (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) :
    botProb P S p τ H Y θ ≤ p + ε := by
  have h := LC.projector_norm_le_of_error (LC.refEmb S) (LC.boxA2_iso S hp hτ H Y θ)
    (LC.boxB2_iso S θ) hP (LC.basisInput_norm S false) (botOut S) (botOut_isHermitian S)
    (botOut_mul_self S)
  rw [ideal_bot_boxA2 S hp hτ H Y θ, Complex.ofReal_re] at h
  unfold botProb botPart
  linarith

/-- **`f ≥ p - ε` (pointwise)**: same as `bot_mass_ge` from the single-pair error bound on
`(boxA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem bot_mass_ge_of_error [NeZero D] {ε p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (hP : P.error (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) :
    p - ε ≤ botProb P S p τ H Y θ := by
  let Q : CMatrix ((Fin 2 × Fin D) × LC.Ref k) := 1 - botOut S
  have hQ : Q.IsHermitian := by
    change Qᴴ = Q
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (botOut_isHermitian S).eq]
  have hQQ : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, botOut_mul_self]
    abel
  have h := LC.projector_norm_le_of_error (LC.refEmb S) (LC.boxA2_iso S hp hτ H Y θ)
    (LC.boxB2_iso S θ) hP (LC.basisInput_norm S false) Q hQ hQQ
  have htr : (LC.idealOut (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
      (LC.basisInput S false)).trace = 1 := by
    unfold LC.idealOut
    rw [Channel.tracePreserving]
    have h1 : (vecMulVec (LC.basisInput S false) (star (LC.basisInput S false))).trace =
        star (LC.basisInput S false) ⬝ᵥ LC.basisInput S false := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
        mul_comm]
    rw [h1, LC.LCPurifiedAux.star_dotProduct_self, LC.basisInput_norm S false, Complex.ofReal_one]
  have hid : (Q * LC.idealOut (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
      (LC.basisInput S false)).trace.re = 1 - p := by
    simp only [Q, sub_mul, Matrix.one_mul, Matrix.trace_sub, htr,
      ideal_bot_boxA2 S hp hτ H Y θ, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  rw [hid] at h
  let M := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S)
  let v := LC.final P (LC.boxA2 S p τ H Y θ) (LC.boxB2 S θ) (LC.basisInput S false)
  have hM : Mᴴ = M := by
    simp only [M, LC.outRefOp_conjTranspose, (botOut_isHermitian S).eq]
  have hMM : M * M = M := by
    simp only [M, LC.outRefOp_mul, botOut_mul_self]
  have hQM : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) Q = 1 - M := by
    simp only [Q, M, LC.LCErrorTestsAux.outRefOp_sub, LC.LCErrorTestsAux.outRefOp_one]
  have hpyth : botProb P S p τ H Y θ +
      ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) Q *ᵥ v) ω‖ ^ 2 = 1 := by
    have hv : ∑ ω, ‖v ω‖ ^ 2 = 1 := by
      rw [LC.final_norm P _ _ (LC.boxA2_iso S hp hτ H Y θ) (LC.boxB2_iso S θ)
        (LC.basisInput S false), LC.basisInput_norm S false]
    have h1 : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (M *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM, hMM]
    have h2 : star ((1 - M) *ᵥ v) ⬝ᵥ ((1 - M) *ᵥ v) = star v ⬝ᵥ ((1 - M) *ᵥ v) := by
      have h1M : (1 - M)ᴴ = 1 - M := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM]
      have h1MM : (1 - M) * (1 - M) = 1 - M := by
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hMM]
        abel
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1M, h1MM]
    have hadd : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) + star ((1 - M) *ᵥ v) ⬝ᵥ ((1 - M) *ᵥ v) =
        star v ⬝ᵥ v := by
      rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    rw [LC.LCPurifiedAux.star_dotProduct_self, LC.LCPurifiedAux.star_dotProduct_self,
      LC.LCPurifiedAux.star_dotProduct_self, hv] at hadd
    have hreal : ∑ ω, ‖(M *ᵥ v) ω‖ ^ 2 + ∑ ω, ‖((1 - M) *ᵥ v) ω‖ ^ 2 = 1 := by
      exact_mod_cast hadd
    simpa only [botProb, botPart, hQM] using hreal
  linarith

/-- **`|f - p| ≤ ε` (pointwise)**: same as `abs_botProb_sub_le` from the single-pair error bound
on `(boxA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem abs_botProb_sub_le_of_error [NeZero D] {ε p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k)
    (hP : P.error (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) :
    |botProb P S p τ H Y θ - p| ≤ ε :=
  abs_sub_le_iff.2 ⟨by linarith [bot_mass_le_of_error P S hp hτ H Y θ hP],
    by linarith [bot_mass_ge_of_error P S hp hτ H Y θ hP]⟩

/-- **[H16](4), sum form (pointwise)**: same as `sum_two_pow_marks_bot_le` from the single-pair
error bound on `(mixA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem sum_two_pow_marks_bot_le_of_error [NeZero D] {ε p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k)
    (hP : P.error (TC.krausOf (LC.mixA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    {m : ℕ} (hm : P.countA ≤ m) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (2 : ℝ) ^ markNumA ω.2.2 * ‖botPart P S p τ H Y θ ω‖ ^ 2 ≤
      (1 + p) ^ m * (2 * p + ε) := by
  have h1 := mark_reweight S P hp.1 τ H Y θ (LC.basisInput S false) (botOut S)
  have h2 := LC.projector_norm_le_of_error (LC.refEmb S) (LC.mixA2_iso S hp hτ H Y θ)
    (LC.boxB2_iso S θ) hP (LC.basisInput_norm S false) (botOut S) (botOut_isHermitian S)
    (botOut_mul_self S)
  rw [ideal_bot_mixA2 S hp hτ H Y θ, Complex.ofReal_re] at h2
  have h3 : 2 * p / (1 + p) ≤ 2 * p := div_le_self (by linarith [hp.1]) (by linarith [hp.1])
  have h4 : (1 + p) ^ P.countA ≤ (1 + p) ^ m := pow_le_pow_right₀ (by linarith [hp.1]) hm
  have h5 : 0 ≤ 2 * p + ε := by linarith [hp.1, LC.nonneg_of_error_le hP]
  calc ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (2 : ℝ) ^ markNumA ω.2.2 * ‖botPart P S p τ H Y θ ω‖ ^ 2
      ≤ (1 + p) ^ P.countA * ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k),
          ‖(LC.outRefOp P (LC.Lab2 k ⊕ LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
            LC.final P (LC.mixA2 S p τ H Y θ) (LC.boxB2 S θ) (LC.basisInput S false)) ω‖ ^ 2 := h1
    _ ≤ (1 + p) ^ P.countA * (2 * p + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith [hp.1]) _)
    _ ≤ (1 + p) ^ m * (2 * p + ε) := mul_le_mul_of_nonneg_right h4 h5

/-- **[H16](5), sum form (pointwise)**: same as `sum_marks_bot_le` from the error bounds on
`(boxA2 S p τ H Y θ, boxB2 S θ)` and `(mixA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem sum_marks_bot_le_of_error [NeZero D] {ε p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    {m : ℕ} (hm : P.countA ≤ m) (hε : ε ≤ p / 2) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (markNumA ω.2.2 : ℝ) * ‖botPart P S p τ H Y θ ω‖ ^ 2 ≤
      3 * (1 + m * p) * botProb P S p τ H Y θ := by
  let f := botProb P S p τ H Y θ
  let w : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℝ :=
    fun ω => ‖botPart P S p τ H Y θ ω‖ ^ 2
  have hw : ∀ ω ∈ (Finset.univ : Finset _), 0 ≤ w ω := fun _ _ => sq_nonneg _
  have hε0 : 0 ≤ ε := LC.nonneg_of_error_le hP_box
  rcases (botProb_nonneg P S p τ H Y θ).eq_or_lt with hf0 | hfpos
  · have hwf : ∑ ω, w ω = 0 := hf0.symm
    have hz : ∀ ω, w ω = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg hw).1 hwf ω (Finset.mem_univ ω)
    rw [← hf0, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun ω _ => by simp [w, hz ω])
  · have hppos : 0 < p := by
      rcases hp.1.eq_or_lt with hp0 | hlt
      · exfalso
        have hε_zero : ε = 0 := le_antisymm (by linarith) hε0
        have hle := bot_mass_le_of_error P S hp hτ H Y θ hP_box
        linarith
      · exact hlt
    have hfge : p / 2 ≤ f := by
      have hge := bot_mass_ge_of_error P S hp hτ H Y θ hP_box
      linarith
    let B : ℝ := (1 + p) ^ m * (2 * p + ε) / f
    have hB : ∑ ω, w ω * (2 : ℝ) ^ markNumA ω.2.2 ≤ B * ∑ ω, w ω := by
      have h := sum_two_pow_marks_bot_le_of_error P S hp hτ H Y θ hP_mix hm
      have hmul : B * ∑ ω, w ω = (1 + p) ^ m * (2 * p + ε) :=
        div_mul_cancel₀ _ hfpos.ne'
      rw [hmul]
      simpa only [mul_comm (w _)] using h
    have hJ := sum_mul_le_logb_of_sum_mul_two_pow_le Finset.univ w (fun ω => markNumA ω.2.2) hw hB
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lb : (1 : ℝ) ≤ 3 * Real.log 2 := by
      have h := LAppChernoffAAux.two_mul_div_two_add_le_log_one_add zero_le_one
      norm_num at h
      linarith
    have hratio_pos : 0 < (2 * p + ε) / f := div_pos (by linarith) hfpos
    have hratio_le : (2 * p + ε) / f ≤ 5 := by
      rw [div_le_iff₀ hfpos]
      linarith
    have hlog_le : Real.logb 2 B ≤ 3 * (1 + m * p) := by
      rw [Real.logb, div_le_iff₀ hlog2]
      have h1p : (0 : ℝ) < 1 + p := by linarith
      have hlogB : Real.log B = (m : ℝ) * Real.log (1 + p) + Real.log ((2 * p + ε) / f) := by
        rw [show B = (1 + p) ^ m * ((2 * p + ε) / f) by simp [B, mul_div_assoc],
          Real.log_mul (pow_pos h1p m).ne' hratio_pos.ne', Real.log_pow]
      have hlp : Real.log (1 + p) ≤ p := by
        linarith [Real.log_le_sub_one_of_pos h1p]
      have hlr : Real.log ((2 * p + ε) / f) ≤ 3 * Real.log 2 := by
        calc Real.log ((2 * p + ε) / f) ≤ Real.log 5 := Real.log_le_log hratio_pos hratio_le
          _ ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hmp : (0 : ℝ) ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hppos.le
      rw [hlogB]
      calc (m : ℝ) * Real.log (1 + p) + Real.log ((2 * p + ε) / f)
          ≤ (m : ℝ) * p + 3 * Real.log 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg m)) hlr
        _ = (m : ℝ) * p * 1 + 3 * Real.log 2 := by ring
        _ ≤ (m : ℝ) * p * (3 * Real.log 2) + 3 * Real.log 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hlog2_lb hmp) _
        _ = 3 * (1 + (m : ℝ) * p) * Real.log 2 := by ring
    calc ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
          (markNumA ω.2.2 : ℝ) * ‖botPart P S p τ H Y θ ω‖ ^ 2
        = ∑ ω, w ω * (markNumA ω.2.2 : ℝ) := Finset.sum_congr rfl fun ω _ => mul_comm _ _
      _ ≤ Real.logb 2 B * ∑ ω, w ω := hJ
      _ ≤ 3 * (1 + m * p) * ∑ ω, w ω := mul_le_mul_of_nonneg_right hlog_le hfpos.le

/-- **[H16] (pointwise)**: same as `marks_given_bot` from the single-pair error bound on
`(mixA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem marks_given_bot_of_error [NeZero D] {ε p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k)
    (hP : P.error (TC.krausOf (LC.mixA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    {m : ℕ} (hm : P.countA ≤ m) :
    botProb P S p τ H Y θ * expectGivenBot P S p τ H Y θ (fun κ => (2 : ℝ) ^ markNumA κ) ≤
      (1 + p) ^ m * (2 * p + ε) := by
  rw [botProb_mul_expectGivenBot]
  exact sum_two_pow_marks_bot_le_of_error P S hp hτ H Y θ hP hm

/-- **[H16], Jensen (pointwise)**: same as `mean_marks_given_bot` from the error bounds on
`(boxA2 S p τ H Y θ, boxB2 S θ)` and `(mixA2 S p τ H Y θ, boxB2 S θ)`. -/
theorem mean_marks_given_bot_of_error [NeZero D] {ε p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S hp hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    {m : ℕ} (hm : P.countA ≤ m) (hε : ε ≤ p / 2) :
    expectGivenBot P S p τ H Y θ (fun κ => (markNumA κ : ℝ)) ≤ 3 * (1 + m * p) := by
  have h := sum_marks_bot_le_of_error P S hp hτ H Y θ hP_box hP_mix hm hε
  have hC : 0 ≤ 3 * (1 + (m : ℝ) * p) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg m) hp.1))
  rw [expectGivenBot]
  rcases (botProb_nonneg P S p τ H Y θ).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact hC
  · rw [div_le_iff₀ h0]
    exact h

/-- `sum_marks_bot_le_high` (pointwise): same as `sum_marks_bot_le_high` from the error bounds on
`(boxA2 S HP.p τ H Y θ, boxB2 S θ)` and `(mixA2 S HP.p τ H Y θ, boxB2 S θ)`. -/
theorem sum_marks_bot_le_high_of_error [NeZero D] {ε : ℝ} {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hm : P.countA ≤ HP.m) (hε : ε ≤ HP.p / 2) :
    ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (markNumA ω.2.2 : ℝ) * ‖botPart P S HP.p τ H Y θ ω‖ ^ 2 ≤
      3 * (1 + cs.δ * 4 ^ k) * botProb P S HP.p τ H Y θ := by
  refine (sum_marks_bot_le_of_error P S (LC.highP_mem_Icc HP) hτ H Y θ hP_box hP_mix hm hε).trans ?_
  have h1 := HP.mp_le
  have h2 : cs.δ * min HP.b (4 ^ k) ≤ cs.δ * 4 ^ k :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) cs.δ_pos.le
  exact mul_le_mul_of_nonneg_right (by linarith) (botProb_nonneg P S HP.p τ H Y θ)

/-- `mean_marks_given_bot_high` (pointwise): same as `mean_marks_given_bot_high` from the error
bounds on `(boxA2 S HP.p τ H Y θ, boxB2 S θ)` and `(mixA2 S HP.p τ H Y θ, boxB2 S θ)`. -/
theorem mean_marks_given_bot_high_of_error [NeZero D] {ε : ℝ} {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hm : P.countA ≤ HP.m) (hε : ε ≤ HP.p / 2) :
    expectGivenBot P S HP.p τ H Y θ (fun κ => (markNumA κ : ℝ)) ≤ 3 * (1 + cs.δ * 4 ^ k) := by
  refine (mean_marks_given_bot_of_error P S (LC.highP_mem_Icc HP) hτ H Y θ hP_box hP_mix hm hε).trans ?_
  have h1 := HP.mp_le
  have h2 : cs.δ * min HP.b (4 ^ k) ≤ cs.δ * 4 ^ k :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) cs.δ_pos.le
  linarith

end Circuit

end

end Indefinite.LApp
