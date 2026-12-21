import Indefinite.LAppSampleChange
import Indefinite.LAppDerivSupply
import Indefinite.LAppCoherent

/-!
# `G` and `G†` variations, part A: sign centering, local bounds, and helpers (`LAppDerivGA`, `[H29]`)

First, self-contained part of the Tier C module `LAppDerivG` (claim `[H29]`), split at a
lemma boundary.  `Indefinite.LAppDerivG` imports and
re-exports this file; consumers (`LAppLemma10`) import only `Indefinite.LAppDerivG`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:remaining` ("The two remaining
terms from the intermediate basis", lines 598–685):
* `t < s` for `G` at `B` (`ζ_t`, `eq:samplechange`, `eq:uncorrected`, `eq:rowsign`, fresh-half
  traces of `E_{st}` on path `0` and `J_s²` on path `1`, `eq:counts`);
* `G†` at `A` (`s < i`, `i < s` on path `0` via normalized Hilbert–Schmidt Gram matrix of `D_s(L)`
  and on path `1` via matrix units `√n |j⟩⟨k|`, and `i = s` via `eq:calibration` and `eq:sumchi`).

**Plan.**  Tier C outline Part 5.8 (row `LAppDerivG`: deps `LAppSampleChange`,
`LAppDerivUV`, `LAppCoherent`; consumer `LAppLemma10`); lower-bound appendix outline claim `[H29]`
(Part 1.D, Part 2.D) and §5.4 entry `LAppDerivG`.

## Contents

1. **Box-`A` sign involution and `x_s`-orthogonality** (mirror of `LAppOutputNormsA.flipOrdB`,
   `B_sign_cancel_slot`, `sum_normSq_B_orth_eq`): `flipOrdA`, `flipOrdAReg`, `flipOrdAOpCfg`,
   `A_sign_cancel_slot`, `sum_normSq_A_orth_eq`.
2. **Path-1 `Z_h` insertion and local `G`-derivative identities**: `zetaDataOp`, `zetaInsOp`,
   `zetaSample`, `zetaSummand`, `postZetaSample`, `postZetaSummand`, `postZetaPauliSample`,
   `ordSideOp_mulVec_zetaSample_eq`, `slotOp_derivDVB_g_eq`, `slotOp_derivDVA_g_eq`,
   `postZeta_eq_ordSign_preChi`.
3. **Local trace, `Rv - 1`, and Gram bounds**: `av_Rv_sub_one`, `norm_Rv_sub_one_le`,
   `av₁_conj_bellProj_eq`, `av₂_conj_bellProj_eq`, `av₂_sampleJMat_sq_le`, `hs_gram_Ds_le`.
4. **Coherent-sum helper bounds** (all in `Indefinite.LApp.LAppDerivGAAux` so nothing clashes with
   `LAppSumChi`, which `LAppLemma10` imports alongside `LAppDerivG`):
   * `gChiDataOp`, `gChiInsOp`, `gChiSample`, `gSumChi_sq_le`: local copy of
     `LAppSumChi.sum_chi_sq_le` for arbitrary `p ∈ [0, 1]` at `K = 255`, `cs.lam ≤ 1 / 1024`
     (using only `LAppCoherent.coherent_rowsign_J` and `coherent_counts_JPlus`);
   * `uncorrected_zeta_le`: `eq:uncorrected` applied to the coherent sum
     `w r = ∑_{t < s, B, r t = none} E_{st}(r) J_s(R) o_s ζ_t(r)` via
     `LAppUncorrected.uncorrected_of_tails`, `LAppCoherent.sum_regCountProj_abs_sub_union_le`,
     and `LAppUncorrected.uncorr_martingale_tail_high`;
   * `weighted_bell_zeta_sum_le`: bounds `∑_{t ∈ B} ∑_{s > t, A} E⟨o_t J_s(R) o_s ζ_t,
     E_{st} (o_t J_s(R) o_s ζ_t)⟩` by splitting at input path `0` (fresh `v_s`) vs path `1`
     (fresh `u_s`);
   * `derivDG_A_lt_path1_bell_le`: matrix-unit change of basis `√n |a⟩⟨b|` and auxiliary protocol
     `P'` applying `LAppCoherent.coherent_counts_weighted_bell` to `∑_a w_a`.

## Conventions

* Good-sample parameter `K = 255` with `hlam : cs.lam ≤ 1 / 1024` (so `(K + 1) * cs.lam ≤ 1 / 4`,
  `K / 16 = 255 / 16 ≥ 15`, `K / 32 = 255 / 32 ≥ 7`, and `b^r * exp(-q * b) ≤ exp(-(q - r) * b)`
  for `r ≤ q` by `Real.add_one_le_exp`).  Matches `LAppMarkScore` (which requires a much smaller
  `cs.lam`) and implies `cs.lam ≤ 1 / 768`, `1 / 160`, `1 / 8`, `1 / 4`.
* No extra `n₀` threshold is required; every statement holds for all `k ≥ 2`, `p ∈ [0, 1]`, and
  arbitrary `P.CountLE HP.m HP.ℓ` (including `P.L = 0`, `P.countA = 0`, `P.countB = 0`).
* Helper declarations that could collide with `LAppSumChi` live in `Indefinite.LApp.LAppDerivGAAux`.

## Proof routes

* `flipOrdAReg_*`, `A_sign_cancel_slot`, `sum_normSq_A_orth_eq`: exact mirrors of
  `LAppOutputNormsA.flipOrdB*`, `B_sign_cancel_slot`, `sum_normSq_B_orth_eq`; in `branchA2`,
  both `(G_{h+f}ᴴ)ᴴ G_{h+f}ᴴ = 1` and `U_{h+f}ᴴ U_{h+f} = 1` cancel by unitarity, and outward vs
  return are orthogonal (`.one ≠ .zero`).
* `slotOp_derivDVB_g_eq`: expand `LC.branchB2` and `LC.rotGen`; on path `.one`,
  `G_h G_hᴴ Lᵀ G_h = Lᵀ G_h` and `∑_v (|u⟩⟨v| Lᵀ) ⊗ |v⟩ = ∑_{v'} |u⟩⟨v'| ⊗ (Lᵀ |v'⟩)`.
* `slotOp_derivDVA_g_eq`: expand `LC.branchA2` and `LC.rotGen`; on outward path `.zero → .one`,
  `∑_v (G_{h+f}ᴴ Lᵀ |v⟩⟨u|) ⊗ |v⟩ = ∑_{v'} (G_{h+f}ᴴ |v'⟩⟨u|) ⊗ (L |v'⟩)`.
* `postZeta_eq_ordSign_preChi`: use `LC.flowSign (h + f) = LC.flowSign f * LC.flowSign h`.
* `av₂_sampleJMat_sq_le`: write `X = c (1 ⊗ C) Φ (1 ⊗ C) ⪰ 0`, `Y = c N⁻¹ (1 ⊗ C²) ⪰ 0`;
  `(X - Y)² ≤ 2 X² + 2 Y² ≤ 8 c (X + Y)` (since `2 X² + 2 Y² - (X - Y)² = (X + Y)² ⪰ 0` and
  `‖X‖, ‖Y‖ ≤ 4 c`); apply `av₂_conj_bellProj_eq` and `avg (C²) ≤ ‖C‖²`.
* `hs_gram_Ds_le`: for `A = ∑_L v_L r • pauli L`, `∑_{j, d} ‖(R A R) j d‖² ≤ ‖R‖⁴ ∑_{j, d} ‖A j d‖²`
  (by `TC.sum_norm_sq_mulVec_le` on columns and then rows), plus Pauli orthonormality
  `∑_{j, d} ‖A j d‖² = 2^k ∑_L ‖v_L r‖²`.
* `gSumChi_sq_le`: mirror `LAppSumChi.sum_chi_sq_le_of_K` at `K = 255` using
  `LAppCoherent.coherent_rowsign_J`, `coherent_counts_JPlus`, and `b⁶ exp(-7 b) ≤ exp(-b)`.
* `uncorrected_zeta_le`: apply `LAppUncorrected.uncorrected_of_tails` with `K_good = 255`,
  `d = 96 * HP.T₀ + 1`, `u = 40 * HP.T₀`, `α = Real.exp (-(10 * HP.b))`; verify `hdir` via
  `LAppCoherent.sum_regCountProj_abs_sub_union_le` (`q = 1` on `{t'} ∩ uncorrMask s`),
  commuting `postOp` (norm `≤ 94`) past `unsampOut` (since `r s = none` and `r t' = none`), and
  `LAppUncorrected.uncorr_martingale_tail_high` (`u_dir = 96`); verify `hbad` via Cauchy–Schwarz
  and `bad_mass_le_exp` (`K = 255`).
* `weighted_bell_zeta_sum_le`: for each `t ∈ B` and `s > t` in `A`, split at input path `0` vs `1`
  of `s`.  On path `0`, trace out fresh `v_s` via `av₁_conj_bellProj_eq` (`≤ 25 / (4 * 4^k)`), drop
  path `0`, extend past `s`, and apply `LAppCoherent.coherent_counts_J` (`K = 255`, `q = 0`).
  On path `1`, trace out fresh `u_s` via `av₂_sampleJMat_sq_le` (`≤ 576 / 4^k`), drop path `1`,
  extend past `s`, and apply `LAppCoherent.coherent_counts_weighted_bell` (`K = 255`, `q = 0`).
* `derivDG_A_lt_path1_bell_le`: change basis `pauli L ↦ e_{a, b} = √n |a⟩⟨b|`
  (`u_{ab, L} = (√n)⁻¹ (pauli L) a b`), pull out `‖R_s‖ ≤ 5 / 2`, rewrite
  `n * ∑_a ‖∑_b ⟨b| R_s z'_{a, b}‖² = 4^k * ∑_a ⟨o_s w_a, (R_s Φ_{Y, v_s} R_s) (o_s w_a)⟩`, realize
  `|A|⁻¹ • w_a` (when `0 < P.countA`) as a single `CoherentSummand` of an auxiliary protocol `P'`
  with `In' = In × Fin P.L`, `Out' = Out × TC.Dat k`, `D' ≃ Fin D × Fin (P.L + 1) × TC.Dat k ×
  Fin P.L × Fin 3` (counter `c`, stored `b`, chosen `i`, flag `Fin 3`), and apply
  `LAppCoherent.coherent_counts_weighted_bell` (`K = 255`, `q = 0`, `Y = .out`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Box-`A` sign involution and `x_s`-orthogonality -/

section ASignCancel

/-- Flip the ordinary sign bit `f_s ↦ f_s + 1` on box-`A` labels of a single register. -/
def flipOrdA {k : ℕ} : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Option (LC.Lab2 k ⊕ LC.Lab2 k)
  | some (Sum.inl (.ord f u v)) => some (Sum.inl (.ord (f + 1) u v))
  | x => x

theorem flipOrdA_involutive (k : ℕ) : Function.Involutive (flipOrdA (k := k)) := by
  intro x
  rcases x with _ | (l | l)
  · rfl
  · cases l with
    | ord f u v =>
      simp only [flipOrdA]
      congr 3
      fin_cases f <;> decide
    | mark _ _ _ => rfl
    | bot => rfl
    | unused => rfl
  · rfl

/-- Single-register unitary Hermitian matrix implementing `flipOrdA`. -/
def flipOrdAReg (k : ℕ) : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun l' l => if l' = flipOrdA l then 1 else 0

/-- Unitary Hermitian involution flipping `f_s ↦ f_s + 1` on ordinary box-`A` labels of register
`s` in any configuration space `TC.Cfg X R L (Lab2 k ⊕ Lab2 k)`. -/
def flipOrdAOpCfg {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (s : Fin L) :
    CMatrix (TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  envRegOp (X := X) (R := R) s (flipOrdAReg k)

theorem flipOrdAReg_isHermitian (k : ℕ) : (flipOrdAReg k).IsHermitian := by
  ext l' l
  simp only [flipOrdAReg, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : l = flipOrdA l' ↔ l' = flipOrdA l :=
    ⟨fun h => by rw [h, flipOrdA_involutive], fun h => by rw [h, flipOrdA_involutive]⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

theorem flipOrdAReg_mul_self (k : ℕ) : flipOrdAReg k * flipOrdAReg k = 1 := by
  ext l' l
  simp only [flipOrdAReg, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [flipOrdA_involutive k l]

private theorem flipOrdAReg_mul_apply (k : ℕ) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (flipOrdAReg k * M) c' c = M (flipOrdA c') c := by
  simp only [Matrix.mul_apply, flipOrdAReg, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipOrdA c')]
  · rw [flipOrdA_involutive k c']; simp
  · intro x _ hx
    have hne : c' ≠ flipOrdA x := fun h => hx (by rw [h, flipOrdA_involutive k])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_flipOrdAReg_apply (k : ℕ) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (M * flipOrdAReg k) c' c = M c' (flipOrdA c) := by
  simp only [Matrix.mul_apply, flipOrdAReg, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipOrdA c)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem ordPart_flipOrdA {k : ℕ} (c : Option (LC.Lab2 k ⊕ LC.Lab2 k)) :
    ordPart (flipOrdA c) =
      match ordPart c with
      | some (false, f, u, v) => some (false, f + 1, u, v)
      | x => x := by
  rcases c with _ | (l | l)
  · rfl
  · cases l <;> rfl
  · cases l <;> rfl

private theorem ordPart_eq_some_injA {k : ℕ} {c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)}
    {p : Bool × Fin 2 × TC.Dat k × TC.Dat k}
    (h1 : ordPart c' = some p) (h2 : ordPart c = some p) : c' = c := by
  have hiff : ∀ (x : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      ordPart x = some p →
        x = some (if p.1 then Sum.inr (.ord p.2.1 p.2.2.1 p.2.2.2)
          else Sum.inl (.ord p.2.1 p.2.2.1 p.2.2.2)) := by
    intro x hx
    rcases x with _ | (l | l)
    · cases hx
    · cases l with
      | ord f u v =>
        simp only [ordPart, Option.some.injEq] at hx
        subst hx; rfl
      | mark _ _ _ => cases hx
      | bot => cases hx
      | unused => cases hx
    · cases l with
      | ord f u v =>
        simp only [ordPart, Option.some.injEq] at hx
        subst hx; rfl
      | mark _ _ _ => cases hx
      | bot => cases hx
      | unused => cases hx
  exact (hiff c' h1).trans (hiff c h2).symm

private theorem ordSignOp_mul_ordPairOp_false (k : ℕ) :
    ordSignOp k * ordPairOp false 1 =
      Matrix.diagonal fun c =>
        match ordPart c with
        | some (false, f, _, _) => (LC.flowSign f : ℂ)
        | _ => 0 := by
  ext c' c
  simp only [Matrix.mul_apply, ordSignOp, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ordPairOp_apply]
  by_cases hcc : c' = c
  · subst hcc
    simp only [if_true]
    cases ordPart c' with
    | none => simp
    | some p => rcases p with ⟨s, f, u, v⟩; cases s <;> simp
  · rw [if_neg hcc]
    cases h1 : ordPart c' with
    | none => simp
    | some p' =>
      rcases p' with ⟨s', f', u', v'⟩
      cases h2 : ordPart c with
      | none => simp
      | some p =>
        rcases p with ⟨s, f, u, v⟩
        simp only [Matrix.one_apply, Prod.mk.injEq]
        split_ifs with hcond heq
        · exfalso; apply hcc
          have hpeq : (s', f', u', v') = (s, f, u, v) := by
            rcases hcond with ⟨hs1, hs2, hf⟩; rcases heq with ⟨hu, hv⟩
            subst hs1; subst hs2; subst hf; subst hu; subst hv; rfl
          exact ordPart_eq_some_injA (hpeq ▸ h1) h2
        · simp
        · simp

theorem flipOrdAReg_conj_ordSignOp (k : ℕ) :
    flipOrdAReg k * (ordSignOp k * ordPairOp false 1) * flipOrdAReg k =
      -(ordSignOp k * ordPairOp false 1) := by
  ext c' c
  rw [mul_flipOrdAReg_apply, flipOrdAReg_mul_apply, ordSignOp_mul_ordPairOp_false,
    Matrix.neg_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  have hinj : flipOrdA c' = flipOrdA c ↔ c' = c := (flipOrdA_involutive k).injective.eq_iff
  rw [if_congr hinj rfl rfl]
  by_cases h : c' = c
  · subst h
    simp only [if_true, ordPart_flipOrdA]
    cases ordPart c' with
    | none => simp
    | some p =>
      rcases p with ⟨s, f, u, v⟩
      cases s
      · fin_cases f <;> simp [LC.flowSign]
      · simp
  · simp [h]

theorem commute_flipOrdAReg_ordPairOp_false (k : ℕ) (M : CMatrix (TC.Dat k × TC.Dat k)) :
    Commute (flipOrdAReg k) (ordPairOp false M) := by
  show flipOrdAReg k * ordPairOp false M = ordPairOp false M * flipOrdAReg k
  ext c' c
  rw [flipOrdAReg_mul_apply, mul_flipOrdAReg_apply, ordPairOp_apply, ordPairOp_apply,
    ordPart_flipOrdA, ordPart_flipOrdA]
  cases ordPart c' with
  | none => cases ordPart c <;> simp
  | some p' =>
    rcases p' with ⟨s', f', u', v'⟩
    cases ordPart c with
    | none => cases s' <;> simp
    | some p =>
      rcases p with ⟨s, f, u, v⟩
      cases s' <;> cases s <;> try simp
      fin_cases f' <;> fin_cases f <;> simp

theorem commute_flipOrdAReg_regKraus_none {k : ℕ} (des : Design (TC.Dat k)) :
    Commute (flipOrdAReg k) (regKraus des none) := by
  show flipOrdAReg k * regKraus des none = regKraus des none * flipOrdAReg k
  ext c' c
  rw [flipOrdAReg_mul_apply, mul_flipOrdAReg_apply]
  simp only [regKraus, Matrix.diagonal_apply]
  have h1 : flipOrdA c' = c ↔ c' = flipOrdA c :=
    ⟨fun h => by rw [← h, flipOrdA_involutive k], fun h => by rw [h, flipOrdA_involutive k]⟩
  have his : (ordPart (flipOrdA c)).isSome = (ordPart c).isSome := by
    rw [ordPart_flipOrdA]
    cases ordPart c with
    | none => rfl
    | some p => rcases p with ⟨s, f, u, v⟩; cases s <;> rfl
  by_cases h : c' = flipOrdA c
  · rw [if_pos (h1.2 h), if_pos h, h, flipOrdA_involutive k, his]
  · rw [if_neg (mt h1.1 h), if_neg h]

private theorem envRegOp_diagonal_eqA {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (t : Fin L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ) :
    envRegOp (X := X) (R := R) t (Matrix.diagonal d) =
      Matrix.diagonal fun c => d (c.2.2 t) := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [envRegOp_apply, Matrix.diagonal_apply]
  by_cases he : (x', r', e') = (x, r, e)
  · rcases Prod.mk.inj he with ⟨rfl, hre⟩; rcases Prod.mk.inj hre with ⟨rfl, rfl⟩; simp
  · rw [if_neg he]
    split_ifs with h1 h2
    · exfalso; apply he; rcases h1 with ⟨rfl, rfl, hupd⟩
      refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
      by_cases hj : j = t
      · subst hj; exact h2
      · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this
    · rfl
    · rfl

private theorem op1_slotIn_apply_cfg {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (t : Fin L) (A : CMatrix (TC.Dat k))
    (ω' ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotIn t) A ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = Function.update ω.2.2 t none then
        match ω'.2.2 t, ω.2.2 t with
        | some (Sum.inl (.ord f' u' v')), some (Sum.inl (.ord f u v)) =>
            if f' = f ∧ v' = v then A u' u else 0
        | some (Sum.inr (.ord f' u' v')), some (Sum.inr (.ord f u v)) =>
            if f' = f ∧ v' = v then A u' u else 0
        | some (Sum.inl (.mark f' u' v')), some (Sum.inl (.mark f u v)) =>
            if f' = f ∧ v' = v then A u' u else 0
        | some (Sum.inr (.mark f' u' v')), some (Sum.inr (.mark f u v)) =>
            if f' = f ∧ v' = v then A u' u else 0
        | _, _ => 0
      else 0 := by
  let optL := TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
  have hlink : ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens
      (.slotIn t)).link ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = Function.update ω.2.2 t none then
        optL.link (ω'.2.2 t) (ω.2.2 t)
      else none := by
    have hget : ∀ c : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens
          (.slotIn t)).get c = optL.get (c.2.2 t) := fun _ => rfl
    have hset : ∀ (c : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) (v : TC.Dat k),
        ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens
          (.slotIn t)).set c v = (c.1, c.2.1, Function.update c.2.2 t (optL.set (c.2.2 t) v)) :=
      fun _ _ => rfl
    simp only [TC.Lens.link, hget, hset]
    cases optL.get (ω'.2.2 t) <;> cases optL.get (ω.2.2 t)
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · rename_i v' v
      have hiff : ((ω'.1, ω'.2.1, Function.update ω'.2.2 t (optL.set (ω'.2.2 t) v)) = ω) ↔
          (ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
            Function.update ω'.2.2 t none = Function.update ω.2.2 t none ∧
            optL.set (ω'.2.2 t) v = ω.2.2 t) := by
        constructor
        · intro h
          refine ⟨congrArg (fun c => c.1) h, congrArg (fun c => c.2.1) h, funext fun j => ?_, ?_⟩
          · by_cases hj : j = t
            · subst hj; simp
            · have := congrFun (congrArg (fun c => c.2.2) h) j
              simpa [Function.update_of_ne hj] using this
          · have := congrFun (congrArg (fun c => c.2.2) h) t
            simpa using this
        · rintro ⟨hx, hr, hu, hs⟩
          refine Prod.ext hx (Prod.ext hr (funext fun j => ?_))
          by_cases hj : j = t
          · subst hj; simpa using hs
          · have := congrFun hu j; simpa [Function.update_of_ne hj] using this
      dsimp only
      by_cases hxr : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
          Function.update ω'.2.2 t none = Function.update ω.2.2 t none
      · rw [if_pos hxr]
        by_cases hs : optL.set (ω'.2.2 t) v = ω.2.2 t
        · rw [if_pos (hiff.2 ⟨hxr.1, hxr.2.1, hxr.2.2, hs⟩), if_pos hs]
        · rw [if_neg (fun h => hs (hiff.1 h).2.2.2), if_neg hs]
      · rw [if_neg hxr, if_neg (fun h => hxr ⟨(hiff.1 h).1, (hiff.1 h).2.1, (hiff.1 h).2.2.1⟩)]
  rw [TC.Regs.op1_apply, hlink]
  by_cases hxr : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 t none = Function.update ω.2.2 t none
  · rw [if_pos hxr, if_pos hxr]
    rcases ω'.2.2 t with _ | (l' | l') <;> rcases ω.2.2 t with _ | (l | l)
    · rfl
    · cases l <;> rfl
    · cases l <;> rfl
    · cases l' <;> rfl
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
      all_goals (split_ifs <;> simp_all)
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
    · cases l' <;> rfl
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
      all_goals (split_ifs <;> simp_all)
  · rw [if_neg hxr, if_neg hxr]; rfl

private theorem op1_slotOut_apply_cfg {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (t : Fin L) (A : CMatrix (TC.Dat k))
    (ω' ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotOut t) A ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = Function.update ω.2.2 t none then
        match ω'.2.2 t, ω.2.2 t with
        | some (Sum.inl (.ord f' u' v')), some (Sum.inl (.ord f u v)) =>
            if f' = f ∧ u' = u then A v' v else 0
        | some (Sum.inr (.ord f' u' v')), some (Sum.inr (.ord f u v)) =>
            if f' = f ∧ u' = u then A v' v else 0
        | some (Sum.inl (.mark f' u' v')), some (Sum.inl (.mark f u v)) =>
            if f' = f ∧ u' = u then A v' v else 0
        | some (Sum.inr (.mark f' u' v')), some (Sum.inr (.mark f u v)) =>
            if f' = f ∧ u' = u then A v' v else 0
        | _, _ => 0
      else 0 := by
  let optL := TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
  have hlink : ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens
      (.slotOut t)).link ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = Function.update ω.2.2 t none then
        optL.link (ω'.2.2 t) (ω.2.2 t)
      else none := by
    have hget : ∀ c : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens
          (.slotOut t)).get c = optL.get (c.2.2 t) := fun _ => rfl
    have hset : ∀ (c : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) (v : TC.Dat k),
        ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens
          (.slotOut t)).set c v = (c.1, c.2.1, Function.update c.2.2 t (optL.set (c.2.2 t) v)) :=
      fun _ _ => rfl
    simp only [TC.Lens.link, hget, hset]
    cases optL.get (ω'.2.2 t) <;> cases optL.get (ω.2.2 t)
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · rename_i v' v
      have hiff : ((ω'.1, ω'.2.1, Function.update ω'.2.2 t (optL.set (ω'.2.2 t) v)) = ω) ↔
          (ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
            Function.update ω'.2.2 t none = Function.update ω.2.2 t none ∧
            optL.set (ω'.2.2 t) v = ω.2.2 t) := by
        constructor
        · intro h
          refine ⟨congrArg (fun c => c.1) h, congrArg (fun c => c.2.1) h, funext fun j => ?_, ?_⟩
          · by_cases hj : j = t
            · subst hj; simp
            · have := congrFun (congrArg (fun c => c.2.2) h) j
              simpa [Function.update_of_ne hj] using this
          · have := congrFun (congrArg (fun c => c.2.2) h) t
            simpa using this
        · rintro ⟨hx, hr, hu, hs⟩
          refine Prod.ext hx (Prod.ext hr (funext fun j => ?_))
          by_cases hj : j = t
          · subst hj; simpa using hs
          · have := congrFun hu j; simpa [Function.update_of_ne hj] using this
      dsimp only
      by_cases hxr : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
          Function.update ω'.2.2 t none = Function.update ω.2.2 t none
      · rw [if_pos hxr]
        by_cases hs : optL.set (ω'.2.2 t) v = ω.2.2 t
        · rw [if_pos (hiff.2 ⟨hxr.1, hxr.2.1, hxr.2.2, hs⟩), if_pos hs]
        · rw [if_neg (fun h => hs (hiff.1 h).2.2.2), if_neg hs]
      · rw [if_neg hxr, if_neg (fun h => hxr ⟨(hiff.1 h).1, (hiff.1 h).2.1, (hiff.1 h).2.2.1⟩)]
  rw [TC.Regs.op1_apply, hlink]
  by_cases hxr : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
      Function.update ω'.2.2 t none = Function.update ω.2.2 t none
  · rw [if_pos hxr, if_pos hxr]
    rcases ω'.2.2 t with _ | (l' | l') <;> rcases ω.2.2 t with _ | (l | l)
    · rfl
    · cases l <;> rfl
    · cases l <;> rfl
    · cases l' <;> rfl
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
      all_goals (split_ifs <;> simp_all)
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
    · cases l' <;> rfl
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
    · cases l' <;> cases l <;>
        simp [optL, TC.Lens.link, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
      all_goals (split_ifs <;> simp_all)
  · rw [if_neg hxr, if_neg hxr]; rfl

private theorem envRegOp_commute_genSlot {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] {t s : Fin L} (hst : s ≠ t)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (F : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ)
    (S : CMatrix (TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hS : ∀ ω' ω, S ω' ω =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 s none = Function.update ω.2.2 s none
      then F (ω'.2.2 s) (ω.2.2 s) else 0) :
    Commute (envRegOp (X := X) (R := R) t M) S := by
  have hupd_iff : ∀ (e' e₁ e : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)),
      Function.update e' t none = Function.update e₁ t none →
      Function.update e₁ s none = Function.update e s none →
      e₁ = Function.update e' t (e t) := fun e' e₁ e h1 h2 => funext fun j => by
    by_cases hjt : j = t
    · rw [hjt, Function.update_self]
      have := congrFun h2 t; simpa [Function.update_of_ne hst.symm] using this
    · have := congrFun h1 j; simpa [Function.update_of_ne hjt] using this.symm
  have hupd_iff' : ∀ (e' e₁ e : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)),
      Function.update e' s none = Function.update e₁ s none →
      Function.update e₁ t none = Function.update e t none →
      e₁ = Function.update e' s (e s) := fun e' e₁ e h1 h2 => funext fun j => by
    by_cases hjs : j = s
    · rw [hjs, Function.update_self]
      have := congrFun h2 s; simpa [Function.update_of_ne hst] using this
    · have := congrFun h1 j; simpa [Function.update_of_ne hjs] using this.symm
  show envRegOp t M * S = S * envRegOp t M
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [Matrix.mul_apply, envRegOp_apply, hS]
  by_cases hx : x' = x <;> by_cases hr : r' = r
  · subst hx; subst hr
    have hL : ∑ ω1 : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if x' = ω1.1 ∧ r' = ω1.2.1 ∧ Function.update e' t none = Function.update ω1.2.2 t none
         then M (e' t) (ω1.2.2 t) else 0) *
        (if ω1.1 = x' ∧ ω1.2.1 = r' ∧ Function.update ω1.2.2 s none = Function.update e s none
         then F (ω1.2.2 s) (e s) else 0) =
        if Function.update (Function.update e' t (e t)) s none = Function.update e s none
        then M (e' t) (e t) * F (e' s) (e s) else 0 := by
      rw [Finset.sum_eq_single (x', r', Function.update e' t (e t))]
      · dsimp only
        rw [if_pos ⟨rfl, rfl, by simp [Function.update_idem]⟩,
          Function.update_self, Function.update_of_ne hst]
        by_cases hc : Function.update (Function.update e' t (e t)) s none = Function.update e s none
        · rw [if_pos ⟨rfl, rfl, hc⟩, if_pos hc]
        · rw [if_neg (fun h => hc h.2.2), if_neg hc, mul_zero]
      · intro ⟨x1, r1, e1⟩ _ hne
        by_cases h1 : x' = x1 ∧ r' = r1 ∧ Function.update e' t none = Function.update e1 t none
        · by_cases h2 : x1 = x' ∧ r1 = r' ∧ Function.update e1 s none = Function.update e s none
          · exact (hne (Prod.ext h1.1.symm (Prod.ext h1.2.1.symm (hupd_iff e' e1 e h1.2.2 h2.2.2)))).elim
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ ω1 : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if x' = ω1.1 ∧ r' = ω1.2.1 ∧ Function.update e' s none = Function.update ω1.2.2 s none
         then F (e' s) (ω1.2.2 s) else 0) *
        (if ω1.1 = x' ∧ ω1.2.1 = r' ∧ Function.update ω1.2.2 t none = Function.update e t none
         then M (ω1.2.2 t) (e t) else 0) =
        if Function.update (Function.update e' s (e s)) t none = Function.update e t none
        then F (e' s) (e s) * M (e' t) (e t) else 0 := by
      rw [Finset.sum_eq_single (x', r', Function.update e' s (e s))]
      · dsimp only
        rw [if_pos ⟨rfl, rfl, by simp [Function.update_idem]⟩,
          Function.update_self, Function.update_of_ne hst.symm]
        by_cases hc : Function.update (Function.update e' s (e s)) t none = Function.update e t none
        · rw [if_pos ⟨rfl, rfl, hc⟩, if_pos hc]
        · rw [if_neg (fun h => hc h.2.2), if_neg hc, mul_zero]
      · intro ⟨x1, r1, e1⟩ _ hne
        by_cases h1 : x' = x1 ∧ r' = r1 ∧ Function.update e' s none = Function.update e1 s none
        · by_cases h2 : x1 = x' ∧ r1 = r' ∧ Function.update e1 t none = Function.update e t none
          · exact (hne (Prod.ext h1.1.symm (Prod.ext h1.2.1.symm (hupd_iff' e' e1 e h1.2.2 h2.2.2)))).elim
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    have hcond : (Function.update (Function.update e' t (e t)) s none = Function.update e s none) ↔
        (Function.update (Function.update e' s (e s)) t none = Function.update e t none) := by
      simp only [funext_iff]; refine forall_congr' fun j => ?_
      by_cases hjt : j = t
      · subst hjt; simp [Function.update_of_ne hst.symm]
      · by_cases hjs : j = s
        · subst hjs; simp [Function.update_of_ne hst]
        · simp [Function.update_of_ne hjt, Function.update_of_ne hjs]
    by_cases h1 : Function.update (Function.update e' t (e t)) s none = Function.update e s none
    · rw [if_pos h1, if_pos (hcond.1 h1), mul_comm]
    · rw [if_neg h1, if_neg (mt hcond.2 h1)]
  · rw [Finset.sum_eq_zero fun ω1 _ => ?_, Finset.sum_eq_zero fun ω1 _ => ?_]
    · split_ifs with h1 h2 <;> [exact (hr (h1.2.1.trans h2.2.1)).elim; simp; simp; simp]
    · split_ifs with h1 h2 <;> [exact (hr (h1.2.1.trans h2.2.1)).elim; simp; simp; simp]
  · rw [Finset.sum_eq_zero fun ω1 _ => ?_, Finset.sum_eq_zero fun ω1 _ => ?_]
    · split_ifs with h1 h2 <;> [exact (hx (h1.1.trans h2.1)).elim; simp; simp; simp]
    · split_ifs with h1 h2 <;> [exact (hx (h1.1.trans h2.1)).elim; simp; simp; simp]
  · rw [Finset.sum_eq_zero fun ω1 _ => ?_, Finset.sum_eq_zero fun ω1 _ => ?_]
    · split_ifs with h1 h2 <;> [exact (hx (h1.1.trans h2.1)).elim; simp; simp; simp]
    · split_ifs with h1 h2 <;> [exact (hx (h1.1.trans h2.1)).elim; simp; simp; simp]

private theorem envRegOp_commute_cfg_op1_of_neA {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R] (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) {t : Fin L} {a : TC.Addr L}
    (ha : a ≠ .slotIn t ∧ a ≠ .slotOut t) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (A : CMatrix (TC.Dat k)) :
    Commute (envRegOp (X := X) (R := R) t M)
      ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A) := by
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  show envRegOp (X := X) (R := R) t M * ℛ.op1 a A = ℛ.op1 a A * envRegOp (X := X) (R := R) t M
  cases a with
  | out =>
    rw [show ℛ.op1 .out A = oL.op A ⊗ₖ (1 : CMatrix (R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k))) from
      TC.Regs.cfg_op1_out oL rL hoL hrL A]
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    simp only [Matrix.mul_apply, envRegOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (x', r, e)]
    · rw [Finset.sum_eq_single (x, r', e')]
      · by_cases hr : r' = r <;> by_cases hupd : Function.update e' t none = Function.update e t none <;>
          simp [hr, hupd, mul_comm]
      · intro ⟨x1, r1, e1⟩ _ hne
        have h : ¬ (x1 = x ∧ r1 = r' ∧ Function.update e1 t none = Function.update e t none ∧ r' = r1 ∧ e' = e1) := by
          rintro ⟨rfl, rfl, _, _, rfl⟩; exact hne rfl
        split_ifs <;> simp_all
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro ⟨x1, r1, e1⟩ _ hne
      have h : ¬ (x' = x1 ∧ r' = r1 ∧ Function.update e' t none = Function.update e1 t none ∧ r1 = r ∧ e1 = e) := by
        rintro ⟨rfl, _, _, rfl, rfl⟩; exact hne rfl
      split_ifs <;> simp_all
    · intro h; exact (h (Finset.mem_univ _)).elim
  | ref =>
    rw [show ℛ.op1 .ref A =
        (1 : CMatrix X) ⊗ₖ (rL.op A ⊗ₖ (1 : CMatrix (TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)))) by
      rw [TC.Regs.cfg_op1_of_ne_out oL rL hoL hrL (by simp), TC.Regs.refEnv_op1_ref]]
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    simp only [Matrix.mul_apply, envRegOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (x', r', e)]
    · rw [Finset.sum_eq_single (x', r, e')]
      · by_cases hx : x' = x <;> by_cases hupd : Function.update e' t none = Function.update e t none <;>
          simp [hx, hupd, mul_comm]
      · intro ⟨x1, r1, e1⟩ _ hne
        have h : ¬ (x' = x1 ∧ r1 = r ∧ e' = e1) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
        split_ifs <;> simp_all
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro ⟨x1, r1, e1⟩ _ hne
      have h : ¬ (x' = x1 ∧ r' = r1 ∧ e1 = e) := by
        rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
      split_ifs <;> simp_all
    · intro h; exact (h (Finset.mem_univ _)).elim
  | slotIn s =>
    have hst : s ≠ t := fun h => ha.1 (by subst h; rfl)
    refine envRegOp_commute_genSlot hst M (fun a b => match a, b with
      | some (Sum.inl (.ord f' u' v')), some (Sum.inl (.ord f u v)) =>
          if f' = f ∧ v' = v then A u' u else 0
      | some (Sum.inr (.ord f' u' v')), some (Sum.inr (.ord f u v)) =>
          if f' = f ∧ v' = v then A u' u else 0
      | some (Sum.inl (.mark f' u' v')), some (Sum.inl (.mark f u v)) =>
          if f' = f ∧ v' = v then A u' u else 0
      | some (Sum.inr (.mark f' u' v')), some (Sum.inr (.mark f u v)) =>
          if f' = f ∧ v' = v then A u' u else 0
      | _, _ => 0) (ℛ.op1 (.slotIn s) A) ?_
    intro ω' ω; exact op1_slotIn_apply_cfg oL rL hoL hrL s A ω' ω
  | slotOut s =>
    have hst : s ≠ t := fun h => ha.2 (by subst h; rfl)
    refine envRegOp_commute_genSlot hst M (fun a b => match a, b with
      | some (Sum.inl (.ord f' u' v')), some (Sum.inl (.ord f u v)) =>
          if f' = f ∧ u' = u then A v' v else 0
      | some (Sum.inr (.ord f' u' v')), some (Sum.inr (.ord f u v)) =>
          if f' = f ∧ u' = u then A v' v else 0
      | some (Sum.inl (.mark f' u' v')), some (Sum.inl (.mark f u v)) =>
          if f' = f ∧ u' = u then A v' v else 0
      | some (Sum.inr (.mark f' u' v')), some (Sum.inr (.mark f u v)) =>
          if f' = f ∧ u' = u then A v' v else 0
      | _, _ => 0) (ℛ.op1 (.slotOut s) A) ?_
    intro ω' ω; exact op1_slotOut_apply_cfg oL rL hoL hrL s A ω' ω

theorem commute_flipOrdAOpCfg_op1 {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X]
    [Fintype R] [DecidableEq R]
    (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful) (s : Fin L) (a : TC.Addr L) (A : CMatrix (TC.Dat k)) :
    Commute (flipOrdAOpCfg (k := k) (X := X) (R := R) s)
      ((TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 a A) := by
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  by_cases ha : a ≠ .slotIn s ∧ a ≠ .slotOut s
  · exact envRegOp_commute_cfg_op1_of_neA oL rL hoL hrL ha (flipOrdAReg k) A
  · show flipOrdAOpCfg s * ℛ.op1 a A = ℛ.op1 a A * flipOrdAOpCfg s
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    simp only [Matrix.mul_apply, flipOrdAOpCfg, envRegOp_apply, flipOrdAReg, Matrix.of_apply]
    have hL : ∑ ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if x' = ω.1 ∧ r' = ω.2.1 ∧ Function.update e' s none = Function.update ω.2.2 s none
         then (if e' s = flipOrdA (ω.2.2 s) then (1 : ℂ) else 0) else 0) * ℛ.op1 a A ω (x, r, e) =
        ℛ.op1 a A (x', r', Function.update e' s (flipOrdA (e' s))) (x, r, e) := by
      rw [Finset.sum_eq_single (x', r', Function.update e' s (flipOrdA (e' s)))]
      · rw [if_pos ⟨rfl, rfl, by simp [Function.update_idem]⟩,
          if_pos (by simp [flipOrdA_involutive k (e' s)]), one_mul]
      · intro ⟨x1, r1, e1⟩ _ hne
        split_ifs with h1 h2
        · exfalso; apply hne
          rcases h1 with ⟨rfl, rfl, hupd⟩
          refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
          dsimp only at h2 hupd ⊢
          by_cases hj : j = s
          · subst hj; rw [Function.update_self, h2, flipOrdA_involutive k]
          · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this.symm
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ ω : TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ.op1 a A (x', r', e') ω *
        (if ω.1 = x ∧ ω.2.1 = r ∧ Function.update ω.2.2 s none = Function.update e s none
         then (if ω.2.2 s = flipOrdA (e s) then (1 : ℂ) else 0) else 0) =
        ℛ.op1 a A (x', r', e') (x, r, Function.update e s (flipOrdA (e s))) := by
      rw [Finset.sum_eq_single (x, r, Function.update e s (flipOrdA (e s)))]
      · simp [Function.update_idem]
      · intro ⟨x1, r1, e1⟩ _ hne
        split_ifs with h1 h2
        · exfalso; apply hne
          rcases h1 with ⟨rfl, rfl, hupd⟩
          refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
          dsimp only at h2 hupd ⊢
          by_cases hj : j = s
          · subst hj; rw [Function.update_self, h2]
          · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    simp only [not_and_or, not_not] at ha
    rcases ha with rfl | rfl
    · simp only [ℛ, op1_slotIn_apply_cfg, Function.update_idem, Function.update_self]
      by_cases hxr : x' = x ∧ r' = r ∧ Function.update e' s none = Function.update e s none
      · simp only [hxr.1, hxr.2.1, hxr.2.2, and_self, ↓reduceIte]
        have hf : ∀ f' f : Fin 2, (f' + 1 = f) ↔ (f' = f + 1) := by decide
        rcases e' s with _ | (l' | l') <;> rcases e s with _ | (l | l) <;>
          try (cases l' <;> cases l <;> simp [flipOrdA, hf])
        all_goals (try rfl)
        all_goals (try (cases l <;> rfl))
        all_goals (try (cases l' <;> rfl))
      · simp only [hxr, ↓reduceIte]
    · simp only [ℛ, op1_slotOut_apply_cfg, Function.update_idem, Function.update_self]
      by_cases hxr : x' = x ∧ r' = r ∧ Function.update e' s none = Function.update e s none
      · simp only [hxr.1, hxr.2.1, hxr.2.2, and_self, ↓reduceIte]
        have hf : ∀ f' f : Fin 2, (f' + 1 = f) ↔ (f' = f + 1) := by decide
        rcases e' s with _ | (l' | l') <;> rcases e s with _ | (l | l) <;>
          try (cases l' <;> cases l <;> simp [flipOrdA, hf])
        all_goals (try rfl)
        all_goals (try (cases l <;> rfl))
        all_goals (try (cases l' <;> rfl))
      · simp only [hxr, ↓reduceIte]

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]

private theorem krausOf_boxA2_zero {k D : ℕ} (S : TC.Sectors k D) (p : ℝ)
    (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    TC.krausOf (LC.boxA2 S p 0 0 0 θ) l = LC.branchA2 S p θ l := by
  rw [LC.boxA2_tau_zero, TC.krausOf_stine]

private theorem branchA2_ord_gram_flip_aux {k D : ℕ} (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (f : Fin 2) (u₁ v₁ u₂ v₂ : TC.Dat k) :
    (LC.branchA2 S p θ (.ord (f + 1) u₁ v₁))ᴴ * LC.branchA2 S p θ (.ord (f + 1) u₂ v₂) =
      (LC.branchA2 S p θ (.ord f u₁ v₁))ᴴ * LC.branchA2 S p θ (.ord f u₂ v₂) := by
  have hfw : ∀ (x y : TC.Path) (f' : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k))
      (hR : ∀ h, (R h)ᴴ * R h = 1) (a₁ b₁ a₂ b₂ : TC.Dat k),
      (LC.flipWire S x y f' R G a₁ b₁)ᴴ * LC.flipWire S x y f' R G a₂ b₂ =
        if a₁ = a₂ then
          ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
            ((G h)ᴴ * Matrix.single b₁ b₂ 1 * G h)
        else 0 := fun x y f' R G hR a₁ b₁ a₂ b₂ => by
    simp only [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
    have hcross : ∀ h₁ h₂ : Fin 2,
        (S.coreOp (Matrix.single y x 1) (Matrix.single (h₁ + f') h₁ 1)
          (R (h₁ + f') * Matrix.single a₁ b₁ 1 * G h₁))ᴴ *
        S.coreOp (Matrix.single y x 1) (Matrix.single (h₂ + f') h₂ 1)
          (R (h₂ + f') * Matrix.single a₂ b₂ 1 * G h₂) =
        if h₁ = h₂ ∧ a₁ = a₂ then
          S.coreOp (Matrix.single x x 1) (Matrix.single h₁ h₁ 1)
            ((G h₁)ᴴ * Matrix.single b₁ b₂ 1 * G h₁)
        else 0 := fun h₁ h₂ => by
      rw [TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp]
      have hP : (Matrix.single y x (1 : ℂ))ᴴ * Matrix.single y x 1 = Matrix.single x x 1 := by
        simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
      have hQ : (Matrix.single (h₁ + f') h₁ (1 : ℂ))ᴴ * Matrix.single (h₂ + f') h₂ 1 =
          if h₁ = h₂ then Matrix.single h₁ h₁ 1 else 0 := by
        rw [Matrix.conjTranspose_single, star_one]
        by_cases h : h₁ = h₂
        · subst h; simp [Matrix.single_mul_single_same]
        · have hne : h₁ + f' ≠ h₂ + f' := fun he => h (add_right_cancel he)
          simp [h, Matrix.single_mul_single_of_ne _ _ _ _ hne]
      rw [hP, hQ]
      by_cases hh : h₁ = h₂
      · subst hh
        rw [if_pos rfl]
        have hA : (R (h₁ + f') * Matrix.single a₁ b₁ 1 * G h₁)ᴴ *
            (R (h₁ + f') * Matrix.single a₂ b₂ 1 * G h₁) =
            if a₁ = a₂ then (G h₁)ᴴ * Matrix.single b₁ b₂ 1 * G h₁ else 0 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
            Matrix.mul_assoc]
          have hmid : (R (h₁ + f'))ᴴ * (R (h₁ + f') * (Matrix.single a₂ b₂ 1 * G h₁)) =
              Matrix.single a₂ b₂ 1 * G h₁ := by
            rw [← Matrix.mul_assoc, hR (h₁ + f'), Matrix.one_mul]
          rw [hmid]
          by_cases ha : a₁ = a₂
          · subst ha
            rw [if_pos rfl, ← Matrix.mul_assoc (Matrix.single b₁ a₁ 1),
              Matrix.single_mul_single_same, one_mul]
          · rw [if_neg ha, ← Matrix.mul_assoc (Matrix.single b₁ a₁ 1),
              Matrix.single_mul_single_of_ne _ _ _ _ ha, zero_mul, mul_zero]
        rw [hA]
        by_cases ha : a₁ = a₂ <;> simp [ha, TC.Sectors.coreOp_zero_right]
      · simp [hh, TC.Sectors.coreOp_zero_mid]
    simp_rw [hcross]
    by_cases ha : a₁ = a₂
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_eq_single h₁]
      · simp [ha]
      · intro h₂ _ hne; simp [ha, hne, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [ha]
  have hcross0 : ∀ (f' : Fin 2) (a₁ b₁ a₂ b₂ : TC.Dat k),
      (LC.flipWire S .zero .one f' (fun h => (LC.gate2 θ.G h)ᴴ) 1 a₁ b₁)ᴴ *
        LC.flipWire S .one .zero f' (LC.gate2 θ.U) 1 a₂ b₂ = 0 := fun f' a₁ b₁ a₂ b₂ => by
    simp only [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
    rw [TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp,
      Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.one) ≠ .zero),
      TC.Sectors.coreOp_zero_left]
  have hcross1 : ∀ (f' : Fin 2) (a₁ b₁ a₂ b₂ : TC.Dat k),
      (LC.flipWire S .one .zero f' (LC.gate2 θ.U) 1 a₁ b₁)ᴴ *
        LC.flipWire S .zero .one f' (fun h => (LC.gate2 θ.G h)ᴴ) 1 a₂ b₂ = 0 := fun f' a₁ b₁ a₂ b₂ => by
    have h := congrArg Matrix.conjTranspose (hcross0 f' a₂ b₂ a₁ b₁)
    simpa [Matrix.conjTranspose_mul] using h
  have hgram : ∀ f' : Fin 2,
      (LC.branchA2 S p θ (.ord f' u₁ v₁))ᴴ * LC.branchA2 S p θ (.ord f' u₂ v₂) =
        (star (LC.amp2 k) * LC.amp2 k) •
          ((star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) •
              (if v₁ = v₂ then
                ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                  (Matrix.single u₁ u₂ 1)
              else 0) +
           (if u₁ = u₂ then
              ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                (Matrix.single v₁ v₂ 1)
            else 0)) := fun f' => by
    simp only [LC.branchA2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hcross0, hcross1,
      smul_zero, add_zero, zero_add]
    have h0 := hfw .zero .one f' (fun h => (LC.gate2 θ.G h)ᴴ) 1
      (fun h => by simp [LC.gate2_mul_conjTranspose]) v₁ u₁ v₂ u₂
    have h1 := hfw .one .zero f' (LC.gate2 θ.U) 1
      (fun h => LC.conjTranspose_gate2_mul θ.U h) u₁ v₁ u₂ v₂
    rw [h0, h1]
    simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      smul_add, smul_smul]
    congr 1 <;> exact congrArg (· • _) (by ring)
  rw [hgram (f + 1), hgram f]

/-- **Box-`A` sign cancellation at a single slot `s`** (mirror of
`LAppOutputNormsA.B_sign_cancel_slot`): for any `X₀` commuting with `flipOrdAOpCfg s` and
`slotSignOpCfg s`, and any vectors `h₁, h₂` blank at slot `s`, the fair flip sign `x_s` of
`LC.boxA2 S p 0 0 0 θ` kills `⟨K₀ S_s h₁, x_s o_s X₀ (K₀ S_s h₂)⟩`. -/
theorem A_sign_cancel_slot (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ)
    (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (θ : LC.Theta2 k)
    {s : Fin P.L} (hs : P.pattern s = false)
    (X₀ : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hX_flip : Commute (flipOrdAOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s)
      (liftRunRE P X₀))
    (hX_sign : Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s)
      (liftRunRE P X₀))
    {h₁ h₂ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hh₁ : ∀ ω, ω.2.2 s ≠ none → h₁ ω = 0) (hh₂ : ∀ ω, ω.2.2 s ≠ none → h₂ ω = 0) :
    let K0 := envRegOp (X := Fin D × P.Mem) (R := R) s (regKraus des none)
    let Ss := LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) VB s
    star (K0 *ᵥ (Ss *ᵥ h₁)) ⬝ᵥ
      ((slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s *
        envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp false 1) *
        liftRunRE P X₀) *ᵥ (K0 *ᵥ (Ss *ᵥ h₂))) = 0 := by
  dsimp only
  let Ss := LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) VB s
  let K0 := envRegOp (X := Fin D × P.Mem) (R := R) s (regKraus des none)
  let U := flipOrdAOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s
  let Y := slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s *
    envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp false 1)
  let M := K0ᴴ * (Y * liftRunRE P X₀) * K0
  have hU_Y : U * Y * U = -Y := by
    change envRegOp s (flipOrdAReg k) * (envRegOp s (ordSignOp k) * envRegOp s (ordPairOp false 1)) *
      envRegOp s (flipOrdAReg k) = -(envRegOp s (ordSignOp k) * envRegOp s (ordPairOp false 1))
    rw [← envRegOp_mul, ← envRegOp_mul, ← envRegOp_mul, flipOrdAReg_conj_ordSignOp,
      ← neg_one_smul ℂ, envRegOp_smul, neg_one_smul]
  have hK0d : K0 = Matrix.diagonal fun c =>
      if (ordPart (c.2.2 s)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1 :=
    envRegOp_diagonal_eqA s _
  have hK0h : K0ᴴ = K0 := by
    rw [hK0d, Matrix.diagonal_conjTranspose]; congr 1; funext c
    by_cases hc : (ordPart (c.2.2 s)).isSome
    · simp [hc]
    · simp [hc]
  have hU_K0 : Commute U K0 := by
    change envRegOp s (flipOrdAReg k) * envRegOp s (regKraus des none) =
      envRegOp s (regKraus des none) * envRegOp s (flipOrdAReg k)
    rw [← envRegOp_mul, ← envRegOp_mul, (commute_flipOrdAReg_regKraus_none des).eq]
  have hU_K0h : Commute U K0ᴴ := by rw [hK0h]; exact hU_K0
  have hU_M : U * M * U = -M := by
    calc U * (K0ᴴ * (Y * liftRunRE P X₀) * K0) * U
        = (U * K0ᴴ) * (Y * liftRunRE P X₀) * (K0 * U) := by simp only [Matrix.mul_assoc]
      _ = (K0ᴴ * U) * (Y * liftRunRE P X₀) * (U * K0) := by rw [hU_K0h.eq, hU_K0.eq]
      _ = K0ᴴ * (U * Y * liftRunRE P X₀ * U) * K0 := by simp only [Matrix.mul_assoc]
      _ = K0ᴴ * (U * Y * (U * liftRunRE P X₀)) * K0 := by
          rw [Matrix.mul_assoc (U * Y), hX_flip.symm.eq]
      _ = K0ᴴ * ((U * Y * U) * liftRunRE P X₀) * K0 := by simp only [Matrix.mul_assoc]
      _ = K0ᴴ * ((-Y) * liftRunRE P X₀) * K0 := by rw [hU_Y]
      _ = -M := by simp [M]
  have hflip_slot : ∀ (ω₁ ω₂ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)),
      ω₁.2.2 s = none → ω₂.2.2 s = none →
      (Ssᴴ * (U * M * U) * Ss) ω₁ ω₂ = (Ssᴴ * M * Ss) ω₁ ω₂ := fun ω₁ ω₂ h1 h2 => by
    have hYd : Y = Matrix.diagonal fun c =>
        match ordPart (c.2.2 s) with | some (false, f, _, _) => (LC.flowSign f : ℂ) | _ => 0 := by
      change envRegOp s (ordSignOp k) * envRegOp s (ordPairOp false 1) = _
      rw [← envRegOp_mul, ordSignOp_mul_ordPairOp_false]; exact envRegOp_diagonal_eqA s _
    have hsignd : slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s = Matrix.diagonal fun c =>
        match ordPart (c.2.2 s) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0 :=
      envRegOp_diagonal_eqA s _
    have hM_val : ∀ a' a : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        M a' a =
          (if a'.1 = a.1 then (1 : ℂ) else 0) *
          (if (ordPart (a'.2.2 s)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
          (match ordPart (a'.2.2 s) with | some (false, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
          X₀ a'.2 a.2 *
          (if (ordPart (a.2.2 s)).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) := fun a' a => by
      show (K0ᴴ * (Y * liftRunRE P X₀) * K0) a' a = _
      rw [hK0h]
      simp only [hK0d, hYd, Matrix.diagonal_mul, Matrix.mul_diagonal, liftRunRE_apply]
      by_cases hx : a'.1 = a.1 <;> simp [hx] <;> ring
    let emb₁ : Fin D × LC.Lab2 k → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
      fun q => ((q.1, ω₁.1.2), ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl q.2)))
    let emb₂ : Fin D × LC.Lab2 k → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
      fun q => ((q.1, ω₂.1.2), ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl q.2)))
    have hS_emb : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 s = none)
        (d : Fin D) (l : LC.Lab2 k),
        Ss ((d, ω.1.2), ω.2.1, Function.update ω.2.2 s (some (Sum.inl l))) ω =
          LC.branchA2 S p θ l d ω.1.1 := fun ω hω d l => by
      have hu : Function.update (Function.update ω.2.2 s (some (Sum.inl l))) s none = ω.2.2 := by
        rw [Function.update_idem, ← hω, Function.update_eq_self]
      rw [show Ss = LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) VB s from rfl, LC.slotOp_apply,
        if_pos ⟨rfl, rfl, hu⟩]
      simp only [Function.update_self, Option.elim_some, TC.Protocol.slotKraus, hs,
        TC.Protocol.boxKraus_false_inl, krausOf_boxA2_zero]
    have hS_zero : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 s = none)
        (a : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)),
        (∀ q : Fin D × LC.Lab2 k,
          a ≠ ((q.1, ω.1.2), ω.2.1, Function.update ω.2.2 s (some (Sum.inl q.2)))) →
        Ss a ω = 0 := fun ω hω a hne => by
      simp only [Ss, LC.slotOp_apply, hs, ↓reduceIte, hω]
      cases hta : a.2.2 s with
      | none => simp
      | some lab =>
        rcases lab with l | l
        · simp only [Option.elim_some]
          refine if_neg ?_
          rintro ⟨h1', h2', h3'⟩
          apply hne (a.1.1, l)
          have h3'' : a.2.2 = Function.update ω.2.2 s (some (Sum.inl l)) := by
            funext j; by_cases hj : j = s
            · subst hj; simpa using hta
            · have := congrFun h3' j; simpa [Function.update_of_ne hj] using this
          exact Prod.ext (Prod.ext rfl h1') (Prod.ext h2' h3'')
        · simp [TC.Protocol.slotKraus, hs]
    have hcol : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 s = none)
        (g : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
        (∀ a, Ss a ω = 0 → g a = 0) →
        ∑ a, g a = ∑ q : Fin D × LC.Lab2 k,
          g ((q.1, ω.1.2), ω.2.1, Function.update ω.2.2 s (some (Sum.inl q.2))) := by
      intro ω hω g hg
      let f : Fin D × LC.Lab2 k → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
        fun q => ((q.1, ω.1.2), ω.2.1, Function.update ω.2.2 s (some (Sum.inl q.2)))
      have hinj : Function.Injective f := by
        rintro ⟨d1, l1⟩ ⟨d2, l2⟩ he
        have hd : d1 = d2 := congrArg (fun c => c.1.1) he
        have hl : (some (Sum.inl l1) : Option (LC.Lab2 k ⊕ LC.Lab2 k)) = some (Sum.inl l2) := by
          simpa [f] using congrFun (congrArg (fun c => c.2.2) he) s
        exact Prod.ext hd (Sum.inl.inj (Option.some.inj hl))
      rw [← Finset.sum_image (s := Finset.univ) (f := g) (g := f) (fun _ _ _ _ h => hinj h)]
      exact (Finset.sum_subset (Finset.subset_univ _) fun a _ hna => hg a
        (hS_zero ω hω a fun q hq => hna (Finset.mem_image.2 ⟨q, Finset.mem_univ q, hq.symm⟩))).symm
    have hsum_eq : (Ssᴴ * M * Ss) ω₁ ω₂ =
        if ω₁.1.2 = ω₂.1.2 then
          ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k,
            ((LC.branchA2 S p θ l')ᴴ * LC.branchA2 S p θ l) ω₁.1.1 ω₂.1.1 *
              ((if (ordPart (some (Sum.inl l'))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
               (match ordPart (some (Sum.inl l')) with
                | some (false, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
               X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
                  (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) *
               (if (ordPart (some (Sum.inl l))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1))
        else 0 := by
      rw [show (Ssᴴ * M * Ss) ω₁ ω₂ =
          ∑ a, ∑ a', star (Ss a' ω₁) * M a' a * Ss a ω₂ by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]]
      rw [hcol ω₂ h2 _ fun a ha => by simp [ha]]
      have h1_col : ∀ q₂ : Fin D × LC.Lab2 k,
          ∑ a', star (Ss a' ω₁) * M a' (emb₂ q₂) * Ss (emb₂ q₂) ω₂ =
            ∑ q₁ : Fin D × LC.Lab2 k,
              star (Ss (emb₁ q₁) ω₁) * M (emb₁ q₁) (emb₂ q₂) * Ss (emb₂ q₂) ω₂ := fun q₂ =>
        hcol ω₁ h1 _ fun a' ha' => by simp [ha']
      change ∑ q₂ : Fin D × LC.Lab2 k,
          ∑ a', star (Ss a' ω₁) * M a' (emb₂ q₂) * Ss (emb₂ q₂) ω₂ = _
      simp_rw [h1_col]
      simp only [emb₁, emb₂, hS_emb ω₁ h1, hS_emb ω₂ h2, hM_val]
      by_cases hm : ω₁.1.2 = ω₂.1.2
      · rw [if_pos hm]
        simp_rw [Fintype.sum_prod_type]
        calc ∑ d : Fin D, ∑ l : LC.Lab2 k, ∑ d' : Fin D, ∑ l' : LC.Lab2 k, _
            = ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, ∑ d : Fin D, ∑ d' : Fin D, _ := by
                calc ∑ d, ∑ l, ∑ d', ∑ l', _
                    = ∑ d, ∑ d', ∑ l, ∑ l', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ d, ∑ d', ∑ l', ∑ l, _ := Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ d, ∑ l', ∑ d', ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ l', ∑ d, ∑ d', ∑ l, _ := Finset.sum_comm
                  _ = ∑ l', ∑ d, ∑ l, ∑ d', _ := Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ l', ∑ l, ∑ d, ∑ d', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
              simp only [emb₁, emb₂, Prod.mk.injEq, hm, and_true,
                Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Function.update_self]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_eq_single d]
              · simp only [if_true, one_mul]; ring
              · intro d' _ hne; simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hm]
        refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₁ _ => ?_
        simp [emb₁, emb₂, hm]
    rw [hU_M, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, hsum_eq]
    by_cases hm : ω₁.1.2 = ω₂.1.2
    · rw [if_pos hm]
      suffices hzero : ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k,
          ((LC.branchA2 S p θ l')ᴴ * LC.branchA2 S p θ l) ω₁.1.1 ω₂.1.1 *
            ((if (ordPart (some (Sum.inl l'))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
             (match ordPart (some (Sum.inl l')) with
              | some (false, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
             X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
                (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) *
             (if (ordPart (some (Sum.inl l))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1)) = 0 by
        rw [hzero, neg_zero]
      let fl : LC.Lab2 k → LC.Lab2 k := fun
        | .ord f u v => .ord (f + 1) u v
        | l => l
      have hfl_inv : Function.Involutive fl := fun l => by
        cases l with
        | ord f u v => change LC.Lab2.ord (f + 1 + 1) u v = .ord f u v; congr 1; fin_cases f <;> rfl
        | mark _ _ _ => rfl
        | bot => rfl
        | unused => rfl
      have hfl_sum : ∀ l : LC.Lab2 k, some (Sum.inl (fl l)) = flipOrdA (some (Sum.inl l)) :=
        fun l => by cases l <;> rfl
      have hX_fl : ∀ l' l : LC.Lab2 k,
          X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (fl l'))))
             (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (fl l)))) =
          X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
             (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) := fun l' l => by
        have hUU : U * liftRunRE P X₀ * U = liftRunRE P X₀ := by
          rw [hX_flip.eq, Matrix.mul_assoc]
          have hU2 : U * U = 1 := by
            change envRegOp s (flipOrdAReg k) * envRegOp s (flipOrdAReg k) = 1
            rw [← envRegOp_mul, flipOrdAReg_mul_self, envRegOp_one]
          rw [hU2, Matrix.mul_one]
        have he := congrFun (congrFun hUU
          (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l'))))
          (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l)))
        have hL_u : (U * liftRunRE P X₀ * U)
            (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
            (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) =
            X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (fl l'))))
               (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (fl l)))) := by
          simp only [Matrix.mul_apply, U, flipOrdAOpCfg, envRegOp_apply, flipOrdAReg, Matrix.of_apply]
          rw [Finset.sum_eq_single (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (fl l))))]
          · rw [Finset.sum_eq_single (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (fl l'))))]
            · rw [if_pos ⟨rfl, rfl, by simp [Function.update_idem]⟩,
                if_pos (by dsimp only; rw [Function.update_self, Function.update_self, hfl_sum, flipOrdA_involutive k]),
                if_pos ⟨rfl, rfl, by simp [Function.update_idem]⟩,
                if_pos (by dsimp only; rw [Function.update_self, Function.update_self, hfl_sum]), one_mul, mul_one,
                liftRunRE_apply, if_pos rfl]
            · intro ⟨x1, r1, e1⟩ _ hne
              split_ifs with h1 h2
              · exfalso; apply hne; rcases h1 with ⟨rfl, rfl, hupd⟩
                refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
                dsimp only at h2 hupd ⊢
                by_cases hj : j = s
                · subst hj
                  rw [Function.update_self] at h2 ⊢
                  rw [hfl_sum, h2, flipOrdA_involutive k]
                · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this.symm
              · simp
              · simp
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro ⟨x1, r1, e1⟩ _ hne
            split_ifs with h1 h2
            · exfalso; apply hne; rcases h1 with ⟨rfl, rfl, hupd⟩
              refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
              dsimp only at h2 hupd ⊢
              by_cases hj : j = s
              · subst hj
                rw [Function.update_self] at h2 ⊢
                rw [hfl_sum, h2]
              · have := congrFun hupd j; simpa [Function.update_of_ne hj] using this
            · simp
            · simp
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hL_u, liftRunRE_apply, if_pos rfl] at he
        exact he
      have hsign_eq : ∀ l' l : LC.Lab2 k,
          (match ordPart (some (Sum.inl l')) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) *
            X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
               (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) =
          X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
             (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) *
          (match ordPart (some (Sum.inl l)) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) :=
        fun l' l => by
          have := congrFun (congrFun hX_sign.eq
            (ω₁.1, ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l'))))
            (ω₁.1, ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l)))
          simpa [hsignd, Matrix.diagonal_mul, Matrix.mul_diagonal, liftRunRE_apply] using this
      have hneg_self : ∀ Sval : ℂ, Sval = -Sval → Sval = 0 := fun Sval h =>
        (mul_eq_zero.1 (show (2 : ℂ) * Sval = 0 by linear_combination h)).resolve_left two_ne_zero
      refine hneg_self _ ?_
      let F : LC.Lab2 k → LC.Lab2 k → ℂ := fun l' l =>
        ((LC.branchA2 S p θ l')ᴴ * LC.branchA2 S p θ l) ω₁.1.1 ω₂.1.1 *
          ((if (ordPart (some (Sum.inl l'))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) *
           (match ordPart (some (Sum.inl l')) with
            | some (false, f, _, _) => (LC.flowSign f : ℂ) | _ => 0) *
           X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
              (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) *
           (if (ordPart (some (Sum.inl l))).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1))
      change ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, F l' l = -(∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, F l' l)
      let efl : LC.Lab2 k ≃ LC.Lab2 k := Equiv.ofBijective fl hfl_inv.bijective
      calc ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, F l' l
          = ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, F (fl l') (fl l) := by
            rw [← Equiv.sum_comp efl]
            exact Finset.sum_congr rfl fun l' _ => (Equiv.sum_comp efl (fun l => F (fl l') l)).symm
        _ = ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, -(F l' l) := by
            refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
            dsimp only [F]; rw [hX_fl]
            cases l' with
            | ord f' u' v' =>
              cases l with
              | ord f u v =>
                by_cases hff : f' = f
                · subst hff
                  change ((LC.branchA2 S p θ (.ord (f' + 1) u' v'))ᴴ *
                    LC.branchA2 S p θ (.ord (f' + 1) u v)) ω₁.1.1 ω₂.1.1 * _ = _
                  rw [branchA2_ord_gram_flip_aux]
                  fin_cases f' <;> simp [fl, ordPart, LC.flowSign] <;> ring
                · have hX0 : X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                      (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord f u v)))) = 0 := by
                    have hsg := hsign_eq (.ord f' u' v') (.ord f u v)
                    simp only [ordPart] at hsg
                    fin_cases f' <;> fin_cases f <;> simp [LC.flowSign] at hsg hff ⊢
                    all_goals first
                      | exact (mul_eq_zero.1 (show (2 : ℂ) * _ = 0 by linear_combination hsg)).resolve_left two_ne_zero
                      | exact (mul_eq_zero.1 (show (2 : ℂ) * _ = 0 by linear_combination -hsg)).resolve_left two_ne_zero
                  simp [hX0]
              | mark fm um vm =>
                have hX0 := hsign_eq (.ord f' u' v') (.mark fm um vm)
                simp only [ordPart, mul_zero] at hX0
                have hf0 : (LC.flowSign f' : ℂ) ≠ 0 := by fin_cases f' <;> simp [LC.flowSign]
                simp [(mul_eq_zero.1 hX0).resolve_left hf0]
              | bot =>
                have hX0 := hsign_eq (.ord f' u' v') .bot
                simp only [ordPart, mul_zero] at hX0
                have hf0 : (LC.flowSign f' : ℂ) ≠ 0 := by fin_cases f' <;> simp [LC.flowSign]
                simp [(mul_eq_zero.1 hX0).resolve_left hf0]
              | unused =>
                have hX0 := hsign_eq (.ord f' u' v') .unused
                simp only [ordPart, mul_zero] at hX0
                have hf0 : (LC.flowSign f' : ℂ) ≠ 0 := by fin_cases f' <;> simp [LC.flowSign]
                simp [(mul_eq_zero.1 hX0).resolve_left hf0]
            | mark _ _ _ => simp [fl, ordPart]
            | bot => simp [fl, ordPart]
            | unused => simp [fl, ordPart]
        _ = -(∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k, F l' l) := by
            simp_rw [Finset.sum_neg_distrib]
    · simp [hm]
  have hS : star (K0 *ᵥ (Ss *ᵥ h₁)) ⬝ᵥ ((Y * liftRunRE P X₀) *ᵥ (K0 *ᵥ (Ss *ᵥ h₂))) =
      star h₁ ⬝ᵥ ((Ssᴴ * M * Ss) *ᵥ h₂) := by
    simp only [M, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_assoc]
  have hneg : star h₁ ⬝ᵥ ((Ssᴴ * M * Ss) *ᵥ h₂) = -(star h₁ ⬝ᵥ ((Ssᴴ * M * Ss) *ᵥ h₂)) := by
    have heq : star h₁ ⬝ᵥ ((Ssᴴ * (U * M * U) * Ss) *ᵥ h₂) =
        star h₁ ⬝ᵥ ((Ssᴴ * M * Ss) *ᵥ h₂) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
      by_cases h1 : ω₁.2.2 s = none
      · by_cases h2 : ω₂.2.2 s = none
        · rw [hflip_slot ω₁ ω₂ h1 h2]
        · simp [hh₂ ω₂ h2]
      · simp [hh₁ ω₁ h1]
    rw [hU_M] at heq
    simpa [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg] using heq.symm
  rw [hS]
  have h2z : (2 : ℂ) * (star h₁ ⬝ᵥ ((Ssᴴ * M * Ss) *ᵥ h₂)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.1 h2z).resolve_left two_ne_zero

end ASignCancel

/-! ### Path-1 `Z_h` insertion (`ζ_t`, `χ'_i`) and local `G`-derivative identities -/

section ZetaAndDerivG

variable {k D : ℕ}

/-- The data-space insertion `Π_1 Z_h` defining `ζ_t` (`sampling.tex` line 606,
`LCWeights.zetaVec`) and `∂_{G†} V_A`. -/
def zetaDataOp (S : TC.Sectors k D) : CMatrix (Fin D) :=
  S.pathProj .one * S.Zh

theorem zetaDataOp_isHermitian (S : TC.Sectors k D) : (zetaDataOp S).IsHermitian := by
  show (S.pathProj .one * S.Zh)ᴴ = S.pathProj .one * S.Zh
  rw [Matrix.conjTranspose_mul, S.conjTranspose_Zh, S.conjTranspose_pathProj,
    (S.commute_Zh_pathProj .one).eq]

theorem zetaDataOp_mul_self (S : TC.Sectors k D) :
    zetaDataOp S * zetaDataOp S = S.pathProj .one := by
  calc S.pathProj .one * S.Zh * (S.pathProj .one * S.Zh)
      = S.pathProj .one * (S.Zh * S.pathProj .one) * S.Zh := by simp only [Matrix.mul_assoc]
    _ = S.pathProj .one * (S.pathProj .one * S.Zh) * S.Zh := by
        rw [(S.commute_Zh_pathProj .one).eq]
    _ = (S.pathProj .one * S.pathProj .one) * (S.Zh * S.Zh) := by simp only [Matrix.mul_assoc]
    _ = S.pathProj .one := by simp

theorem norm_zetaDataOp_le (S : TC.Sectors k D) : ‖zetaDataOp S‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hH := (zetaDataOp_isHermitian S).eq
  have hsq := zetaDataOp_mul_self S
  have hle : S.pathProj .one ≤ (1 : CMatrix (Fin D)) := by
    rw [Matrix.le_iff]
    have hsub : (1 - S.pathProj .one)ᴴ * (1 - S.pathProj .one) = 1 - S.pathProj .one := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, S.conjTranspose_pathProj,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      have hidem : S.pathProj .one * S.pathProj .one = S.pathProj .one := by simp
      rw [hidem, sub_self, sub_zero]
    rw [← hsub]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v
  rw [TC.sum_norm_sq_mulVec_eq, hH, hsq]
  simpa using hq

variable {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- The contraction `(Π_1 Z_h) ⊗ 1_Mem` on `Fin D × P.Mem` inserted before `t` for `ζ_t` (or
after `i` for `∂_{G†} V_A`). -/
def zetaInsOp (P : TC.Protocol D In Out) (S : TC.Sectors k D) : CMatrix (Fin D × P.Mem) :=
  zetaDataOp S ⊗ₖ (1 : CMatrix P.Mem)

theorem zetaInsOp_isHermitian (P : TC.Protocol D In Out) (S : TC.Sectors k D) :
    (zetaInsOp P S).IsHermitian := by
  show (zetaDataOp S ⊗ₖ (1 : CMatrix P.Mem))ᴴ = zetaDataOp S ⊗ₖ (1 : CMatrix P.Mem)
  rw [Matrix.conjTranspose_kronecker, (zetaDataOp_isHermitian S).eq, Matrix.conjTranspose_one]

theorem zetaInsOp_mul_self (P : TC.Protocol D In Out) (S : TC.Sectors k D) :
    zetaInsOp P S * zetaInsOp P S = S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem) := by
  rw [zetaInsOp, ← Matrix.mul_kronecker_mul, zetaDataOp_mul_self, Matrix.mul_one]

theorem norm_zetaInsOp_le (P : TC.Protocol D In Out) (S : TC.Sectors k D) :
    ‖zetaInsOp P S‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hnorm : ‖zetaDataOp S‖ ≤ 1 := norm_zetaDataOp_le S
  have hle : ∑ x : Fin D × P.Mem, ‖((zetaDataOp S ⊗ₖ (1 : CMatrix P.Mem)) *ᵥ v) x‖ ^ 2 ≤
      ‖zetaDataOp S‖ ^ 2 * ∑ x : Fin D × P.Mem, ‖v x‖ ^ 2 := by
    have hmul : ∀ (m : P.Mem) (d : Fin D),
        ((zetaDataOp S ⊗ₖ (1 : CMatrix P.Mem)) *ᵥ v) (d, m) =
          (zetaDataOp S *ᵥ fun d' => v (d', m)) d := by
      intro m d
      simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d' _ => by simp
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    simpa only [hmul m] using TC.sum_norm_sq_mulVec_le (zetaDataOp S) (fun d' => v (d', m))
  refine hle.trans ?_
  have hsq : ‖zetaDataOp S‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (zetaDataOp S)]
  simpa using mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)

section SampleVecs

variable (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
  (S : TC.Sectors k D) (des : Design (TC.Dat k))

/-- Sample-projected `ζ_t` (`Π_r 𝒲 ζ_t`, inserting `Π_1 Z_h` just before slot `t`; matches
`LCWeights.zetaVec` for `t ∈ B`). -/
def zetaSample (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (t : Fin P.L) (r : SampleSeq P.L des) :
    LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  devOut P R (sampleDevice P.L des) r *ᵥ
    LC.finalWith P (preInsSlotOps P R VA VB t (zetaInsOp P S)) ψ

/-- `ζ_t` packaged as a `CoherentSummand P R des` (`badSlots = ∅`, `normBound = 1`). -/
def zetaSummand (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : Fin P.L) :
    CoherentSummand P R des :=
  CoherentSummand.ofPreIns P R des VA VB hA hB ψ hψ t (zetaInsOp P S) (norm_zetaInsOp_le P S)

@[simp] theorem zetaSummand_vec (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : Fin P.L) (r : SampleSeq P.L des) :
    (zetaSummand P R S des VA VB hA hB ψ hψ t).vec r = zetaSample P R S des VA VB ψ t r :=
  CoherentSummand.ofPreIns_vec P R des VA VB hA hB ψ hψ t (zetaInsOp P S) (norm_zetaInsOp_le P S) r

/-- Sample-projected `χ'_i` (`Π_r 𝒲 χ'_i`, inserting `Π_1 Z_h` immediately **after** slot `i`). -/
def postZetaSample (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (i : Fin P.L) (r : SampleSeq P.L des) :
    LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  devOut P R (sampleDevice P.L des) r *ᵥ
    LC.finalWith P (postInsSlotOps P R VA VB i (zetaInsOp P S)) ψ

/-- `χ'_i` packaged as a `CoherentSummand P R des` (`badSlots = ∅`, `normBound = 1`). -/
def postZetaSummand (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) :
    CoherentSummand P R des :=
  CoherentSummand.ofPostIns P R des VA VB hA hB ψ hψ i (zetaInsOp P S) (norm_zetaInsOp_le P S)

@[simp] theorem postZetaSummand_vec (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des) :
    (postZetaSummand P R S des VA VB hA hB ψ hψ i).vec r =
      postZetaSample P R S des VA VB ψ i r :=
  CoherentSummand.ofPostIns_vec P R des VA VB hA hB ψ hψ i (zetaInsOp P S)
    (norm_zetaInsOp_le P S) r

end SampleVecs

section DerivGIdentities

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- Sample-projected `χ'_{i, L}` (applying `pauli L` on `v_i` right after `Π_1 Z_h * slotOp i`,
matching `i • ∂_{G, L} v_first` at an `A`-slot `i`). -/
def postZetaPauliSample (des : Design (TC.Dat k)) (p : ℝ) (θ : LC.Theta2 k)
    (i : Fin P.L) (L : LC.PIdx k) (r : SampleSeq P.L des) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  let ℛ_run := TC.Regs.cfg (X := Fin D × P.Mem) (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
  devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.insAt P i
        (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
          (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i))
      (LC.basisInput S false)

/-- On path `.one` at a `B`-slot `t`, `boxB2` produces only ordinary box-`B` labels, so
`ordSideOp t` acts as the identity on `zetaSample`. -/
private theorem ordPairOp_one_eq_diagonal {k : ℕ} (b : Bool) :
    ordPairOp (k := k) b 1 =
      Matrix.diagonal fun c =>
        match ordPart c with
        | some (sb, _, _, _) => if sb = b then 1 else 0
        | none => 0 := by
  ext c' c
  simp only [ordPairOp_apply, Matrix.diagonal_apply]
  by_cases hcc : c' = c
  · subst hcc
    simp only [if_true]
    cases ordPart c' with
    | none => rfl
    | some p => rcases p with ⟨sb, fb, ub, vb⟩; by_cases hs : sb = b <;> simp [hs]
  · simp only [if_neg hcc]
    cases h1 : ordPart c' with
    | none => rfl
    | some p' =>
      cases h2 : ordPart c with
      | none => rfl
      | some p =>
        rcases p' with ⟨s', f', u', v'⟩; rcases p with ⟨s, f, u, v⟩
        simp only [Matrix.one_apply, Prod.mk.injEq]
        split_ifs with hcond heq
        · exfalso; apply hcc
          rcases hcond with ⟨hs1, hs2, hf⟩; rcases heq with ⟨hu, hv⟩
          have hpe : (s', f', u', v') = (s, f, u, v) := by rw [hs1, ← hs2, hf, hu, hv]
          exact ordPart_eq_some_injA (hpe ▸ h1) h2
        · rfl
        · rfl

private theorem commute_ordPairOp_regKraus {k : ℕ} (des : Design (TC.Dat k))
    (b : Bool) (x : SampleRec des) :
    Commute (ordPairOp (k := k) b 1) (regKraus des x) := by
  show ordPairOp b 1 * regKraus des x = regKraus des x * ordPairOp b 1
  rw [ordPairOp_one_eq_diagonal]
  ext c' c
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases x with
  | none =>
    simp only [regKraus, Matrix.diagonal_apply]
    by_cases hcc : c' = c
    · subst hcc; ring
    · simp [hcc]
  | some p =>
    rcases p with ⟨ku, kv⟩
    simp only [regKraus, Matrix.of_apply]
    cases h1 : ordPart c' with
    | none => simp
    | some p' =>
      cases h2 : ordPart c with
      | none => simp
      | some p =>
        rcases p' with ⟨s', f', u', v'⟩; rcases p with ⟨s, f, u, v⟩
        dsimp only
        by_cases hsf : s' = s ∧ f' = f
        · obtain ⟨rfl, rfl⟩ := hsf; ring
        · simp [hsf]

set_option maxHeartbeats 800000 in
theorem ordSideOp_mulVec_zetaSample_eq (des : Design (TC.Dat k)) (p : ℝ) (θ : LC.Theta2 k)
    {t : Fin P.L} (ht : P.pattern t = true) (r : SampleSeq P.L des) :
    ordSideOp P (LC.Ref k) k t *ᵥ
        zetaSample P (LC.Ref k) S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.basisInput S false) t r =
      zetaSample P (LC.Ref k) S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.basisInput S false) t r := by
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  let opT := envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordPairOp (k := k) true 1)
  have hord : ordSideOp P (LC.Ref k) k t = opT := by simp [ordSideOp, opT, ht]
  rw [hord, zetaSample]
  have hcomm_dev : opT * devOut P (LC.Ref k) (sampleDevice P.L des) r =
      devOut P (LC.Ref k) (sampleDevice P.L des) r * opT := by
    have hopTd : opT = Matrix.diagonal fun c : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
        match ordPart (c.2.2 t) with | some (true, _, _, _) => (1 : ℂ) | _ => 0 := by
      show envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t (ordPairOp true 1) = _
      rw [ordPairOp_one_eq_diagonal true]
      refine (envRegOp_diagonal_eqA (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t _).trans ?_
      congr 1; funext c; cases ordPart (c.2.2 t) with
      | none => rfl
      | some p => rcases p with ⟨sb, f, u, v⟩; cases sb <;> rfl
    rw [hopTd]
    ext ω' ω
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, devOut, Matrix.of_apply]
    by_cases hxr : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · simp only [hxr.1, hxr.2, and_self, if_true]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
          show (sampleDevice P.L des).kraus t r (r t) = regKraus des (r t) from rfl]
      have hentry := congrFun (congrFun
        (commute_ordPairOp_regKraus des true (r t)).eq (ω'.2.2 t)) (ω.2.2 t)
      rw [ordPairOp_one_eq_diagonal true, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      have hite_m : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
          (match ordPart c with | some (sb, _, _, _) => if sb = true then (1 : ℂ) else 0 | none => 0) =
          (match ordPart c with | some (true, _, _, _) => (1 : ℂ) | _ => 0) := fun c => by
        cases ordPart c with
        | none => rfl
        | some p => rcases p with ⟨sb, f, u, v⟩; cases sb <;> rfl
      rw [hite_m, hite_m] at hentry
      calc (match ordPart (ω'.2.2 t) with | some (true, _, _, _) => (1 : ℂ) | _ => 0) *
              (regKraus des (r t) (ω'.2.2 t) (ω.2.2 t) *
                ∏ j ∈ Finset.univ.erase t, (sampleDevice P.L des).kraus j r (r j) (ω'.2.2 j) (ω.2.2 j))
          = ((match ordPart (ω'.2.2 t) with | some (true, _, _, _) => (1 : ℂ) | _ => 0) *
              regKraus des (r t) (ω'.2.2 t) (ω.2.2 t)) *
              ∏ j ∈ Finset.univ.erase t, (sampleDevice P.L des).kraus j r (r j) (ω'.2.2 j) (ω.2.2 j) := by
            ring
        _ = (regKraus des (r t) (ω'.2.2 t) (ω.2.2 t) *
              (match ordPart (ω.2.2 t) with | some (true, _, _, _) => (1 : ℂ) | _ => 0)) *
              ∏ j ∈ Finset.univ.erase t, (sampleDevice P.L des).kraus j r (r j) (ω'.2.2 j) (ω.2.2 j) := by
            rw [hentry]
        _ = _ := by ring
    · simp only [hxr, if_false, mul_zero, zero_mul]
  rw [Matrix.mulVec_mulVec, hcomm_dev, ← Matrix.mulVec_mulVec]
  congr 1
  let opR := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1)
  have hpost : opT * LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =
      LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) * opR := by
    ext ⟨o', r', e'⟩ ⟨d, r, e⟩
    simp only [opT, opR, Matrix.mul_apply, envRegOp_apply, LC.postOp,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (o', r, e)]
    · rw [Finset.sum_eq_single (d, r', e')]
      · by_cases hr : r' = r <;> by_cases hupd : Function.update e' t none = Function.update e t none <;>
          simp [hr, hupd, mul_comm]
      · intro ⟨d1, r1, e1⟩ _ hne
        split_ifs <;> simp_all
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro ⟨o1, r1, e1⟩ _ hne
      split_ifs <;> simp_all
    · intro h; exact (h (Finset.mem_univ _)).elim
  change opT *ᵥ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
      LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB t (zetaInsOp P S)) ψ P.L) =
    LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
      LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB t (zetaInsOp P S)) ψ P.L
  rw [Matrix.mulVec_mulVec, hpost, ← Matrix.mulVec_mulVec]
  congr 1
  have hhist : ∀ m : ℕ, (t : ℕ) < m →
      opR *ᵥ LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB t (zetaInsOp P S)) ψ m =
        LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB t (zetaInsOp P S)) ψ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hlt : m < P.L
      · let j : Fin P.L := ⟨m, hlt⟩
        rw [LC.historyWith, dif_pos hlt]
        have hmid_c : Commute opR (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j) := by
          have hl : opR = liftRunRE P (envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)) :=
            (liftRun_envRegOpRE P t _).symm
          show opR * LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j =
            LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j * opR
          rw [hl]; simp [liftRunRE, LC.midOp, ← Matrix.mul_kronecker_mul]
        rw [Matrix.mulVec_mulVec, hmid_c.eq, ← Matrix.mulVec_mulVec]
        congr 1
        by_cases hmt : m = (t : ℕ)
        · have hjt : j = t := Fin.ext hmt
          subst hjt
          simp only [preInsSlotOps, ↓reduceIte]
          have hblank : ∀ ω, ω.2.2 j ≠ none →
              LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB j (zetaInsOp P S)) ψ j ω = 0 := by
            intro ω hne
            have hhist_b : ∀ m' : ℕ, m' ≤ (j : ℕ) → ∀ ω', ω'.2.2 j ≠ none →
                LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB j (zetaInsOp P S)) ψ m' ω' = 0 := by
              intro m' hm'
              induction m' with
              | zero =>
                intro ω' hne'
                rw [LC.historyWith_zero]
                simp only [LC.initVec]
                have hne_e : ω'.2.2 ≠ TC.Env.blank := fun h => hne' (by rw [h]; rfl)
                simp [hne_e]
              | succ m' ihm' =>
                intro ω' hne'
                have hlt' : m' < P.L := lt_of_lt_of_le (Nat.lt_succ_self _) (hm'.trans j.2.le)
                let j' : Fin P.L := ⟨m', hlt'⟩
                have hne_j : j' ≠ j := fun he => by
                  have hv : (j' : ℕ) = (j : ℕ) := congrArg Fin.val he; dsimp only [j'] at hv; omega
                rw [LC.historyWith, dif_pos hlt']
                simp only [Matrix.mulVec, dotProduct, LC.midOp, Matrix.kroneckerMap_apply,
                  Matrix.one_apply]
                refine Finset.sum_eq_zero fun ω1 _ => ?_
                by_cases h1 : ω'.2 = ω1.2
                · have hne1 : ω1.2.2 j ≠ none := by rw [← congrFun (congrArg Prod.snd h1) j]; exact hne'
                  have hs0 : ∑ ω2, preInsSlotOps P (LC.Ref k) VA VB j (zetaInsOp P S) j' ω1 ω2 *
                      LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB j (zetaInsOp P S)) ψ m' ω2 = 0 := by
                    simp only [preInsSlotOps, if_neg hne_j, LC.slotOp_apply]
                    refine Finset.sum_eq_zero fun ω2 _ => ?_
                    split_ifs with hcond
                    · have he2 : ω2.2.2 j = ω1.2.2 j := by
                        have := congrFun hcond.2.2 j
                        simpa [Function.update_of_ne hne_j.symm] using this.symm
                      rw [ihm' (by omega) ω2 (he2 ▸ hne1), mul_zero]
                    · simp
                  change (P.mid j' ω'.1 ω1.1 * if ω'.2 = ω1.2 then 1 else 0) *
                    (∑ ω2, preInsSlotOps P (LC.Ref k) VA VB j (zetaInsOp P S) j' ω1 ω2 *
                      LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB j (zetaInsOp P S)) ψ m' ω2) = 0
                  rw [hs0, mul_zero]
                · rw [if_neg h1, mul_zero, zero_mul]
            exact hhist_b j le_rfl ω hne
          rw [if_pos rfl]
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          have hkill : ∀ ω' ω, ω.2.2 j = none →
              (opR * (LC.slotOp P (LC.Ref k) VA VB j *
                (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))) ω' ω =
              (LC.slotOp P (LC.Ref k) VA VB j *
                (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) ω' ω := by
            intro ω' ω hω
            have hmid_eq : (LC.slotOp P (LC.Ref k) VA VB j *
                (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) ω' ω =
                if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 j none = ω.2.2 then
                  match ω'.2.2 j with
                  | some (Sum.inr l) => (LC.branchB2 S θ l * (S.pathProj .one * S.Zh)) ω'.1.1 ω.1.1
                  | _ => 0
                else 0 := by
              rw [Matrix.mul_apply]
              by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 j none = ω.2.2
              · rw [if_pos hc]
                rw [← Finset.sum_subset (Finset.subset_univ
                  (Finset.univ.image fun d₁ : Fin D => ((d₁, ω.1.2), ω.2.1, ω.2.2)))]
                · rw [Finset.sum_image fun d1 _ d2 _ h => congrArg (fun c => c.1.1) h]
                  cases hlab : ω'.2.2 j with
                  | none => simp [LC.slotOp_apply, hlab]
                  | some lab =>
                    rcases lab with l | l
                    · simp [LC.slotOp_apply, hlab, TC.Protocol.slotKraus, ht]
                    · simp only [LC.slotOp_apply, ht, ↓reduceIte, hc.1, hc.2.1, hc.2.2, and_self,
                        hlab, Option.elim_some, TC.Protocol.slotKraus, TC.Protocol.boxKraus,
                        Sum.elim_inr, LC.krausOf_boxB2, Matrix.kroneckerMap_apply, Matrix.one_apply,
                        Matrix.mul_apply, zetaInsOp, zetaDataOp, VB]
                      refine Finset.sum_congr rfl fun d₁ _ => ?_
                      simp [mul_one, one_mul]
                · intro ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ hnot
                  by_cases hm : m₁ = ω.1.2
                  · by_cases hre : (r₁, e₁) = ω.2
                    · rcases Prod.mk.inj hre with ⟨hr', he'⟩
                      exfalso; apply hnot
                      exact Finset.mem_image.2 ⟨d₁, Finset.mem_univ d₁, by subst hm; subst hr'; subst he'; rfl⟩
                    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
                  · simp [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
              · rw [if_neg hc]
                refine Finset.sum_eq_zero fun ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ => ?_
                by_cases hm : m₁ = ω.1.2
                · by_cases hre : (r₁, e₁) = ω.2
                  · rcases Prod.mk.inj hre with ⟨hr', he'⟩
                    rw [LC.slotOp_apply, if_neg (fun h => hc ⟨h.1.trans hm, h.2.1.trans hr', h.2.2.trans he'⟩),
                      zero_mul]
                  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
                · simp [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
            have hopR_d : opR = Matrix.diagonal (fun c : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                match ordPart (c.2.2 j) with | some (true, _, _, _) => (1 : ℂ) | _ => 0) := by
              rw [show opR = envRegOp j (ordPairOp (k := k) true 1) from rfl,
                ordPairOp_one_eq_diagonal (k := k) true]
              refine (envRegOp_diagonal_eqA j _).trans ?_
              congr 1; funext c; cases ordPart (c.2.2 j) with
              | none => rfl
              | some p => rcases p with ⟨sb, f, u, v⟩; cases sb <;> rfl
            rw [hopR_d, Matrix.diagonal_mul, hmid_eq]
            split_ifs with hc
            · cases ω'.2.2 j with
              | none => simp
              | some lab =>
                rcases lab with l | l
                · simp
                · cases l with
                  | ord f u v => simp [ordPart]
                  | mark _ _ _ => simp [LC.branchB2]
                  | bot =>
                    have : (S.pathProj .bot * (S.pathProj .one * S.Zh)) ω'.1.1 ω.1.1 = 0 := by
                      rw [← Matrix.mul_assoc, S.pathProj_mul_pathProj_of_ne (by decide),
                        Matrix.zero_mul, Matrix.zero_apply]
                    simp [LC.branchB2, this]
                  | unused =>
                    have : (S.unusedProj * (S.pathProj .one * S.Zh)) ω'.1.1 ω.1.1 = 0 := by
                      rw [← Matrix.mul_assoc, S.unusedProj_mul_pathProj,
                        Matrix.zero_mul, Matrix.zero_apply]
                    simp [LC.branchB2, this]
            · simp
          funext ω'
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hω : ω.2.2 j = none
          · rw [Matrix.mul_assoc, hkill ω' ω hω]
          · have hb0 : LC.historyWith P (preInsSlotOps P (LC.Ref k) VA VB j (zetaInsOp P S)) ψ m ω = 0 := by
              simpa only [hmt] using hblank ω hω
            rw [hb0, mul_zero, mul_zero]
        · have hne : j ≠ t := fun he => hmt (congrArg Fin.val he)
          have hslot_c : Commute opR (preInsSlotOps P (LC.Ref k) VA VB t (zetaInsOp P S) j) := by
            simp only [preInsSlotOps, if_neg hne]
            have hlt_env : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) t (ordPairOp (k := k) true 1))
                (LC.slotOp P (LC.Ref k) VA VB j) := by
              show envRegOp t (ordPairOp true 1) * LC.slotOp P (LC.Ref k) VA VB j =
                LC.slotOp P (LC.Ref k) VA VB j * envRegOp t (ordPairOp true 1)
              have hd := ordPairOp_one_eq_diagonal (k := k) true
              rw [hd, envRegOp_diagonal_eqA]
              ext ω' ω
              rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
              by_cases h0 : LC.slotOp P (LC.Ref k) VA VB j ω' ω = 0
              · simp [h0]
              · have hcond : Function.update ω'.2.2 j none = ω.2.2 := by
                  by_contra hc; exact h0 (by simp [LC.slotOp_apply, hc])
                have heq : ω'.2.2 t = ω.2.2 t := by
                  have := congrFun hcond t
                  simpa [Function.update_of_ne hne.symm] using this
                rw [heq, mul_comm]
            exact hlt_env
          rw [Matrix.mulVec_mulVec, hslot_c.eq, ← Matrix.mulVec_mulVec, ih (by omega)]
      · rw [LC.historyWith, dif_neg hlt]
        exact ih (by omega)
  exact hhist P.L t.2

private theorem coreOp_sum_right {k D : ℕ} (S : TC.Sectors k D) {ι : Type*}
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Finset ι) (g : ι → CMatrix (TC.Dat k)) :
    S.coreOp P Q (∑ i ∈ s, g i) = ∑ i ∈ s, S.coreOp P Q (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [TC.Sectors.coreOp_zero_right]
  | insert x s hx ih => simp [Finset.sum_insert hx, TC.Sectors.coreOp_add_right, ih]

private theorem pathProj_Zh_eq {k D : ℕ} (S : TC.Sectors k D) (z : TC.Path) :
    S.pathProj z * S.Zh = ∑ h : Fin 2, (LC.flowSign h : ℂ) •
      S.coreOp (Matrix.single z z 1) (Matrix.single h h 1) 1 := by
  ext i j
  rw [Matrix.sum_apply]
  rcases S.lvl_or_unusedLvl i with ⟨xi, hi, ui, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl j with ⟨xj, hj, uj, rfl⟩ | ⟨b, rfl⟩
  · have hmul : (S.pathProj z * S.Zh) (S.lvl xi hi ui) (S.lvl xj hj uj) =
        S.Zh (S.lvl xi hi ui) (S.lvl xj hj uj) * (if xi = z then 1 else 0) := by
      rw [TC.Sectors.pathProj, Matrix.mul_apply]
      rw [Finset.sum_eq_single (S.lvl xi hi ui)]
      · simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, eq_comm, mul_comm]
      · intro w _ hne
        rcases S.lvl_or_unusedLvl w with ⟨xw, hw, uw, rfl⟩ | ⟨c, rfl⟩
        · by_cases h : xw = xi ∧ hw = hi ∧ uw = ui
          · rcases h with ⟨rfl, rfl, rfl⟩; exact (hne rfl).elim
          · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.one_apply, Matrix.single_apply]
            by_cases hxi : xw = xi
            · by_cases hhw : hw = hi
              · by_cases huw : uw = ui
                · exact (h ⟨hxi, hhw, huw⟩).elim
                · simp [Ne.symm huw]
              · simp [Ne.symm hhw]
            · simp [hxi]; intro _ _ h1 h2; exact (hxi (h2.symm.trans h1)).elim
        · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hmul]
    fin_cases hi <;> fin_cases hj <;>
      simp [TC.Sectors.Zh, TC.Sectors.qubitOp, TC.Sectors.blockOp_apply_lvl_lvl,
        TC.Sectors.coreOp_apply_lvl_lvl, Fin.sum_univ_two, LC.flowSign, Matrix.one_apply,
        Matrix.single_apply]
    all_goals (cases z <;> cases xi <;> cases xj <;> by_cases hu : ui = uj <;>
      simp [hu, eq_comm])
  · rw [Matrix.mul_apply, Finset.sum_eq_zero fun w _ => ?_]
    · simp [TC.Sectors.coreOp_apply_unusedLvl_right, Fin.sum_univ_two]
    · rcases S.lvl_or_unusedLvl w with ⟨xw, hw, uw, rfl⟩ | ⟨c, rfl⟩
      · simp [TC.Sectors.Zh, TC.Sectors.qubitOp, TC.Sectors.blockOp]
      · simp [TC.Sectors.pathProj, TC.Sectors.coreOp_apply_unusedLvl_right]
  · simp [TC.Sectors.pathProj, Matrix.mul_apply, TC.Sectors.Zh, TC.Sectors.qubitOp, TC.Sectors.blockOp,
      TC.Sectors.coreOp_apply_unusedLvl_left, Fin.sum_univ_two]
  · simp [TC.Sectors.pathProj, Matrix.mul_apply, TC.Sectors.Zh, TC.Sectors.qubitOp, TC.Sectors.blockOp,
      TC.Sectors.coreOp_apply_unusedLvl_left, Fin.sum_univ_two]

private theorem coreOp_mul_pathProj_Zh {k D : ℕ} (S : TC.Sectors k D)
    (x y z : TC.Path) (h₁ h₂ : Fin 2) (A : CMatrix (TC.Dat k)) :
    S.coreOp (Matrix.single y x 1) (Matrix.single h₁ h₂ 1) A * (S.pathProj z * S.Zh) =
      if x = z then (LC.flowSign h₂ : ℂ) • S.coreOp (Matrix.single y x 1) (Matrix.single h₁ h₂ 1) A
      else 0 := by
  rw [pathProj_Zh_eq S z, Finset.mul_sum]
  by_cases hxz : x = z
  · subst hxz
    rw [if_pos rfl, Finset.sum_eq_single h₂]
    · rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same, mul_one, mul_one]
    · intro h _ hh
      rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hh), TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hh; exact (hh (Finset.mem_univ h₂)).elim
  · rw [if_neg hxz]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ hxz, TC.Sectors.coreOp_zero_left, smul_zero]

private theorem pathProj_Zh_mul_coreOp {k D : ℕ} (S : TC.Sectors k D)
    (x y z : TC.Path) (h₁ h₂ : Fin 2) (A : CMatrix (TC.Dat k)) :
    (S.pathProj z * S.Zh) * S.coreOp (Matrix.single y x 1) (Matrix.single h₁ h₂ 1) A =
      if z = y then (LC.flowSign h₁ : ℂ) • S.coreOp (Matrix.single y x 1) (Matrix.single h₁ h₂ 1) A
      else 0 := by
  rw [pathProj_Zh_eq S z, Finset.sum_mul]
  by_cases hzy : z = y
  · subst hzy
    rw [if_pos rfl, Finset.sum_eq_single h₁]
    · rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
        Matrix.single_mul_single_same]
      simp only [mul_one, Matrix.one_mul]
    · intro h _ hh
      rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_of_ne _ _ _ _ hh, TC.Sectors.coreOp_zero_mid, smul_zero]
    · intro hh; exact (hh (Finset.mem_univ h₁)).elim
  · rw [if_neg hzy]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
      Matrix.single_mul_single_of_ne _ _ _ _ hzy, TC.Sectors.coreOp_zero_left, smul_zero]

-- (op1_slotOut_apply_cfg defined above)

set_option maxHeartbeats 800000 in
/-- Exact action of `derivDVB_g` at a `B`-slot `t`:
`slotOp 0 (derivDVB_g L θ) t = i • op1 (.slotOut t) Lᵀ * slotOp VA VB t * (Π_1 Z_h ⊗ 1)`. -/
theorem slotOp_derivDVB_g_eq (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k)
    {t : Fin P.L} (ht : P.pattern t = true) :
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
    LC.slotOp P (LC.Ref k) 0 (derivDVB_g S L θ) t =
      Complex.I • (ℛ_run.op1 (.slotOut t) (LC.pauli L)ᵀ *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t *
        (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) := by
  intro ℛ_run
  have hbranch : ∀ l : LC.Lab2 k,
      TC.krausOf (derivDVB_g S L θ) l =
        Complex.I • ∑ l' : LC.Lab2 k,
          (match l, l' with
           | .ord f u v, .ord f' u' v' => if f = f' ∧ u = u' then (LC.pauli L)ᵀ v v' else 0
           | _, _ => 0) • (LC.branchB2 S θ l' * (S.pathProj .one * S.Zh)) := fun l => by
    have hL : TC.krausOf (derivDVB_g S L θ) l =
        LC.branchB2 S θ l * LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ := by
      ext d' d
      rw [TC.krausOf_apply, derivDVB_g, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← TC.krausOf_apply (LC.boxB2 S θ), LC.krausOf_boxB2]
    rw [hL]
    have hR_ord : ∀ (f : Fin 2) (u v : TC.Dat k),
        LC.branchB2 S θ (.ord f u v) *
          LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ =
        Complex.I • ∑ v' : TC.Dat k, (LC.pauli L)ᵀ v v' •
          (LC.branchB2 S θ (.ord f u v') * (S.pathProj .one * S.Zh)) := fun f u v => by
      have hlhs : LC.branchB2 S θ (.ord f u v) *
            LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ =
          LC.amp2 k • ∑ h : Fin 2, (Complex.I * (LC.flowSign h : ℂ)) •
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.V (h + f) * (Matrix.single u v 1 * (LC.pauli L)ᵀ) * LC.gate2 θ.G h) := by
        simp only [LC.branchB2, Matrix.smul_mul, Matrix.add_mul]
        congr 1
        have h0 : LC.flipWire S .zero .one f 1 1 v u *
            LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ = 0 := by
          rw [LC.flipWire, LC.rotGen, Finset.sum_mul]
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun h' _ => ?_
          rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
            Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.zero) ≠ .one),
            TC.Sectors.coreOp_zero_left, smul_zero]
        rw [h0, zero_add, LC.flipWire, LC.rotGen, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single h]
        · rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
            Matrix.single_mul_single_same, mul_one, Matrix.conjTranspose_conjTranspose]
          refine congrArg ((Complex.I * (LC.flowSign h : ℂ)) • ·) ?_
          refine congrArg (S.coreOp _ _) ?_
          calc LC.gate2 θ.V (h + f) * Matrix.single u v 1 * LC.gate2 θ.G h *
                ((LC.gate2 θ.G h)ᴴ * (LC.pauli L)ᵀ * LC.gate2 θ.G h)
              = LC.gate2 θ.V (h + f) * Matrix.single u v 1 *
                  ((LC.gate2 θ.G h * (LC.gate2 θ.G h)ᴴ) * (LC.pauli L)ᵀ) * LC.gate2 θ.G h := by
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [LC.gate2_mul_conjTranspose, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        · intro h' _ hh'
          rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
            Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hh'), TC.Sectors.coreOp_zero_mid,
            smul_zero]
        · intro hh; exact (hh (Finset.mem_univ h)).elim
      have hsingle : Matrix.single u v (1 : ℂ) * (LC.pauli L)ᵀ =
          ∑ v' : TC.Dat k, (LC.pauli L)ᵀ v v' • Matrix.single u v' 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single v]
        · by_cases ha : u = a
          · subst ha
            rw [Finset.sum_eq_single b]
            · simp
            · intro v' _ hv; simp [hv, Ne.symm hv]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [ha]
        · intro x _ hx
          by_cases ha : u = a <;> simp [ha, Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrhs_term : ∀ v' : TC.Dat k,
          LC.branchB2 S θ (.ord f u v') * (S.pathProj .one * S.Zh) =
          LC.amp2 k • ∑ h : Fin 2, (LC.flowSign h : ℂ) •
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.V (h + f) * Matrix.single u v' 1 * LC.gate2 θ.G h) := fun v' => by
        simp only [LC.branchB2, Matrix.smul_mul, Matrix.add_mul]
        congr 1
        simp only [LC.flipWire, Finset.sum_mul, coreOp_mul_pathProj_Zh,
          show (TC.Path.zero = .one) = False by decide, show (TC.Path.one = .one) = True by decide,
          if_false, if_true, Finset.sum_const_zero, zero_add]
      rw [hlhs]
      simp_rw [hrhs_term]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hcore_sum :
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
            (LC.gate2 θ.V (h + f) * (Matrix.single u v 1 * (LC.pauli L)ᵀ) * LC.gate2 θ.G h) =
          ∑ v' : TC.Dat k, (LC.pauli L)ᵀ v v' •
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.V (h + f) * Matrix.single u v' 1 * LC.gate2 θ.G h) := by
        rw [hsingle, Matrix.mul_sum, Finset.sum_mul, coreOp_sum_right]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, TC.Sectors.coreOp_smul_right]
      rw [hcore_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [smul_smul]
      exact congrArg (· • _) (by ring)
    cases l with
    | ord f u v =>
      rw [hR_ord, LC.Lab2.sum_univ]
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      congr 1
      symm
      rw [Finset.sum_eq_single f]
      · rw [Finset.sum_eq_single u]
        · refine Finset.sum_congr rfl fun v' _ => by simp
        · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro f' _ hf'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hf']
      · intro h; exact (h (Finset.mem_univ _)).elim
    | mark _ _ _ => simp [LC.branchB2]
    | bot =>
      simp only [LC.branchB2]
      have h0 : S.pathProj .bot * LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ = 0 := by
        rw [TC.Sectors.pathProj, LC.rotGen, Finset.mul_sum]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.bot) ≠ .one),
          TC.Sectors.coreOp_zero_left, smul_zero]
      simp [h0]
    | unused =>
      simp only [LC.branchB2]
      have h0 : S.unusedProj * LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ = 0 := by
        rw [LC.rotGen, Finset.mul_sum]
        refine Finset.sum_eq_zero fun h _ => by simp [TC.Sectors.unusedProj, TC.Sectors.coreOp]
      simp [h0]
  ext ω' ω
  simp only [LC.slotOp_apply, ht, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
    TC.Protocol.slotKraus, Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  have hmid_val : ∀ (d₁ : Fin D) (m₁ : P.Mem) (r₁ : LC.Ref k)
      (e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t *
        (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
        ((d₁, m₁), r₁, e₁) ω =
      if m₁ = ω.1.2 ∧ r₁ = ω.2.1 ∧ Function.update e₁ t none = ω.2.2 then
        match e₁ t with
        | some (Sum.inr l') => (LC.branchB2 S θ l' * (S.pathProj .one * S.Zh)) d₁ ω.1.1
        | _ => 0
      else 0 := fun d₁ m₁ r₁ e₁ => by
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, LC.slotOp_apply, ht, ↓reduceIte, Matrix.kroneckerMap_apply,
      Matrix.one_apply, zetaInsOp, zetaDataOp, Prod.mk.injEq, TC.Protocol.slotKraus,
      TC.Protocol.boxKraus, LC.krausOf_boxB2, ite_and, ite_mul, zero_mul, mul_ite, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
    by_cases hm : m₁ = ω.1.2 <;> by_cases hr : r₁ = ω.2.1 <;>
      by_cases hu : Function.update e₁ t none = ω.2.2
    · simp only [hm, hr, hu, and_self, ↓reduceIte]
      cases e₁ t with
      | none => simp
      | some lab => rcases lab with l | l <;> simp [Matrix.mul_apply]
    all_goals simp [hm, hr, hu]
  have hcollapse :
      ∑ d₁ : Fin D, ∑ m₁ : P.Mem, ∑ r₁ : LC.Ref k, ∑ e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ_run.op1 (.slotOut t) (LC.pauli L)ᵀ ω' ((d₁, m₁), r₁, e₁) *
          (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t *
            (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
            ((d₁, m₁), r₁, e₁) ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = ω.2.2 then
        match ω'.2.2 t with
        | some (Sum.inr (.ord f u v)) =>
            ∑ v' : TC.Dat k, (LC.pauli L)ᵀ v v' *
              (LC.branchB2 S θ (.ord f u v') * (S.pathProj .one * S.Zh)) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    dsimp only [ℛ_run]
    simp_rw [op1_slotOut_apply_cfg, hmid_val]
    rw [Finset.sum_eq_single ω'.1.1]
    · rw [Finset.sum_eq_single ω'.1.2]
      · rw [Finset.sum_eq_single ω'.2.1]
        · by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = ω.2.2
          · rw [if_pos hc]
            rcases hc with ⟨hm, hr, hu⟩
            cases hlab : ω'.2.2 t with
            | none =>
              refine Finset.sum_eq_zero fun e₁ _ => by split_ifs <;> simp
            | some lab =>
              rcases lab with l | l
              · refine Finset.sum_eq_zero fun e₁ _ => ?_
                by_cases h1 : Function.update ω'.2.2 t none = Function.update e₁ t none
                · cases he1 : e₁ t with
                  | none => simp [h1, hlab, he1]
                  | some lab1 => rcases lab1 with l1 | l1 <;> simp [h1, hlab, he1]
                · simp [h1]
              · cases l with
                | ord f u v =>
                  let emb : TC.Dat k → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
                    fun v' => Function.update ω'.2.2 t (some (Sum.inr (.ord f u v')))
                  have hinj : Function.Injective emb := fun v₁ v₂ he => by
                    have := congrFun he t
                    simp [emb] at this
                    exact this
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
                  · rw [Finset.sum_image fun _ _ _ _ he => hinj he]
                    refine Finset.sum_congr rfl fun v' _ => ?_
                    simp [emb, Function.update_idem, ← hm, hr, hu, hlab]
                  · intro e₁ _ hnot
                    by_cases h1 : Function.update ω'.2.2 t none = Function.update e₁ t none
                    · by_cases h2 : Function.update e₁ t none = ω.2.2
                      · cases he1 : e₁ t with
                        | none => simp [hlab, he1]
                        | some lab1 =>
                          rcases lab1 with l1 | l1
                          · simp [hlab, he1]
                          · cases l1 with
                            | ord f' u' v' =>
                              by_cases hfu : f = f' ∧ u = u'
                              · rcases hfu with ⟨rfl, rfl⟩
                                exfalso; apply hnot
                                refine Finset.mem_image.2 ⟨v', Finset.mem_univ v', ?_⟩
                                funext j; by_cases hj : j = t
                                · subst hj; simp [emb, he1]
                                · have := congrFun h1 j
                                  simpa [emb, Function.update_of_ne hj] using this
                              · simp [hlab, he1, hfu]
                            | mark _ _ _ => simp [hlab, he1]
                            | bot => simp [hlab, he1]
                            | unused => simp [hlab, he1]
                      · simp [h2]
                    · simp [h1]
                | mark _ _ _ =>
                  refine Finset.sum_eq_zero fun e₁ _ => ?_
                  cases he1 : e₁ t with
                  | none => simp [hlab, he1]
                  | some lab1 => rcases lab1 with l1 | l1 <;> (try cases l1) <;> simp [hlab, he1, LC.branchB2]
                | bot =>
                  refine Finset.sum_eq_zero fun e₁ _ => ?_
                  cases he1 : e₁ t with
                  | none => simp [hlab, he1]
                  | some lab1 => rcases lab1 with l1 | l1 <;> (try cases l1) <;> simp [hlab, he1]
                | unused =>
                  refine Finset.sum_eq_zero fun e₁ _ => ?_
                  cases he1 : e₁ t with
                  | none => simp [hlab, he1]
                  | some lab1 => rcases lab1 with l1 | l1 <;> (try cases l1) <;> simp [hlab, he1]
          · rw [if_neg hc]
            refine Finset.sum_eq_zero fun e₁ _ => ?_
            split_ifs with h1 h2
            · exact (hc ⟨h2.1, h2.2.1, h1.2.2.trans h2.2.2⟩).elim
            · simp
            · simp
            · simp
        · intro r₁ _ hr; exact Finset.sum_eq_zero fun _ _ => by
            split_ifs with h1 h2
            · exact (hr h1.2.1.symm).elim
            · simp
            · simp
            · simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m₁ _ hm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          split_ifs with h1 h2
          · exact (hm (congrArg Prod.snd h1.1).symm).elim
          · simp
          · simp
          · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro d₁ _ hd
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by
          split_ifs with h1 h2
          · exact (hd (congrArg Prod.fst h1.1).symm).elim
          · simp
          · simp
          · simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRHS : (∑ x : Fin D × P.Mem, ∑ y : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ_run.op1 (.slotOut t) (LC.pauli L)ᵀ ω' (x, y) *
          (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t *
            (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
            (x, y) ω) =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = ω.2.2 then
        match ω'.2.2 t with
        | some (Sum.inr (.ord f u v)) =>
            ∑ v' : TC.Dat k, (LC.pauli L)ᵀ v v' *
              (LC.branchB2 S θ (.ord f u v') * (S.pathProj .one * S.Zh)) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (fun y : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => _)]
    exact hcollapse
  have hgoal_sum : (∑ ω₁, ℛ_run.op1 (.slotOut t) (LC.pauli L)ᵀ ω' ω₁ *
        (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t *
          (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
          ω₁ ω) =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = ω.2.2 then
        match ω'.2.2 t with
        | some (Sum.inr (.ord f u v)) =>
            ∑ v' : TC.Dat k, (LC.pauli L)ᵀ v v' *
              (LC.branchB2 S θ (.ord f u v') * (S.pathProj .one * S.Zh)) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    rw [Fintype.sum_prod_type]; exact hRHS
  have hgoal_exp : (∑ x : Fin D, ∑ y : P.Mem, ∑ x_1 : Fin 2, ∑ x_2 : TC.Dat k,
        ∑ y_1 : Fin 2, ∑ y_2 : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ_run.op1 (.slotOut t) (LC.pauli L)ᵀ ω' ((x, y), (x_1, x_2, y_1), y_2) *
          (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) t *
            (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
            ((x, y), (x_1, x_2, y_1), y_2) ω) =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = ω.2.2 then
        match ω'.2.2 t with
        | some (Sum.inr (.ord f u v)) =>
            ∑ v' : TC.Dat k, (LC.pauli L)ᵀ v v' *
              (LC.branchB2 S θ (.ord f u v') * (S.pathProj .one * S.Zh)) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    simpa only [Fintype.sum_prod_type] using hgoal_sum
  change _ = Complex.I * ∑ x : Fin D, ∑ y : P.Mem, ∑ x_1 : Fin 2, ∑ x_2 : TC.Dat k,
      ∑ y_1 : Fin 2, ∑ y_2 : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), _
  rw [hgoal_exp]
  by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 t none = ω.2.2
  · rw [if_pos hc, if_pos hc]
    cases ω'.2.2 t with
    | none => simp
    | some lab =>
      rcases lab with l | l
      · simp
      · have hb := congrFun (congrFun (hbranch l) ω'.1.1) ω.1.1
        cases l with
        | ord f u v =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inr]
          rw [hb, LC.Lab2.sum_univ]
          simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, zero_smul,
            Matrix.zero_apply, Finset.sum_const_zero, add_zero]
          congr 1
          rw [Finset.sum_eq_single f]
          · rw [Finset.sum_eq_single u]
            · simp
            · intro u' _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro f' _ hf
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf]
          · intro h; exact (h (Finset.mem_univ _)).elim
        | mark _ _ _ =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inr, hb, LC.Lab2.sum_univ]; simp
        | bot =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inr, hb, LC.Lab2.sum_univ]; simp
        | unused =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inr, hb, LC.Lab2.sum_univ]; simp
  · rw [if_neg hc, if_neg hc, mul_zero]

set_option maxHeartbeats 800000 in
/-- Exact action of `derivDVA_g` at an `A`-slot `i`:
`slotOp (derivDVA_g L θ) 0 i = -i • op1 (.slotOut i) L * (Π_1 Z_h ⊗ 1) * slotOp VA VB i`. -/
theorem slotOp_derivDVA_g_eq (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k)
    {i : Fin P.L} (hi : P.pattern i = false) :
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
    LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) 0 i =
      (-Complex.I) • (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
        (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) := by
  intro ℛ_run
  have hbranch : ∀ l : LC.Lab2 k,
      TC.krausOf (derivDVA_g S p L θ) l =
        (-Complex.I) • ∑ l' : LC.Lab2 k,
          (match l, l' with
           | .ord f u v, .ord f' u' v' => if f = f' ∧ u = u' then LC.pauli L v v' else 0
           | _, _ => 0) • ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ l') := fun l => by
    have hL : TC.krausOf (derivDVA_g S p L θ) l =
        -(LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ * LC.branchA2 S p θ l) := by
      ext d' d
      rw [TC.krausOf_apply, derivDVA_g, Matrix.neg_mul, Matrix.neg_apply, Matrix.neg_apply,
        Matrix.mul_apply, Matrix.mul_apply]
      congr 1
      simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← TC.krausOf_apply (LC.boxA2 S p 0 0 0 θ), krausOf_boxA2_zero]
    rw [hL]
    have hR_ord : ∀ (f : Fin 2) (u v : TC.Dat k),
        -(LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ *
          LC.branchA2 S p θ (.ord f u v)) =
        (-Complex.I) • ∑ v' : TC.Dat k, LC.pauli L v v' •
          ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ (.ord f u v')) := fun f u v => by
      have hlhs : LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ *
            LC.branchA2 S p θ (.ord f u v) =
          LC.amp2 k • ((Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, (Complex.I * (LC.flowSign (h + f) : ℂ)) •
            S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
              ((LC.gate2 θ.G (h + f))ᴴ * ((LC.pauli L)ᵀ * Matrix.single v u 1))) := by
        simp only [LC.branchA2, Matrix.mul_smul, Matrix.mul_add]
        congr 1
        have h1 : LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ *
            LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 u v = 0 := by
          rw [LC.rotGen, LC.flipWire, Finset.sum_mul]
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun h' _ => ?_
          rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
            Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.one) ≠ .zero),
            TC.Sectors.coreOp_zero_left, smul_zero]
        rw [h1, add_zero]
        congr 1
        rw [LC.rotGen, LC.flipWire, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_eq_single (h + f)]
        · rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
            Matrix.single_mul_single_same, mul_one, Matrix.conjTranspose_conjTranspose]
          refine congrArg ((Complex.I * (LC.flowSign (h + f) : ℂ)) • ·) ?_
          refine congrArg (S.coreOp _ _) ?_
          calc (LC.gate2 θ.G (h + f))ᴴ * (LC.pauli L)ᵀ * LC.gate2 θ.G (h + f) *
                ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v u 1 * 1)
              = (LC.gate2 θ.G (h + f))ᴴ * (LC.pauli L)ᵀ *
                  (LC.gate2 θ.G (h + f) * (LC.gate2 θ.G (h + f))ᴴ) * Matrix.single v u 1 := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = _ := by
                rw [LC.gate2_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        · intro h' _ hh'
          rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
            Matrix.single_mul_single_of_ne _ _ _ _ hh', TC.Sectors.coreOp_zero_mid, smul_zero]
        · intro hh; exact (hh (Finset.mem_univ (h + f))).elim
      have hsingle : (LC.pauli L)ᵀ * Matrix.single v u (1 : ℂ) =
          ∑ v' : TC.Dat k, LC.pauli L v v' • Matrix.single v' u 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.transpose_apply]
        rw [Finset.sum_eq_single v]
        · by_cases hb : u = b
          · subst hb
            rw [Finset.sum_eq_single a]
            · simp
            · intro v' _ hv; simp [hv, Ne.symm hv]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [hb]
        · intro x _ hx
          by_cases hb : u = b <;> simp [hb, Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrhs_term : ∀ v' : TC.Dat k,
          (S.pathProj .one * S.Zh) * LC.branchA2 S p θ (.ord f u v') =
          LC.amp2 k • ((Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
            S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
              ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v' u 1)) := fun v' => by
        simp only [LC.branchA2, Matrix.mul_smul, Matrix.mul_add]
        congr 1
        simp only [LC.flipWire, Finset.mul_sum, pathProj_Zh_mul_coreOp,
          show (TC.Path.one = .one) = True by decide, show (TC.Path.one = .zero) = False by decide,
          if_true, if_false, Finset.sum_const_zero, add_zero, Pi.one_apply, Matrix.mul_one]
      rw [hlhs]
      simp_rw [hrhs_term]
      have hLHS_s : -(LC.amp2 k • (Real.sqrt (1 - p) : ℂ) •
            ∑ h : Fin 2, (Complex.I * (LC.flowSign (h + f) : ℂ)) •
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.G (h + f))ᴴ * ((LC.pauli L)ᵀ * Matrix.single v u 1))) =
          ∑ h : Fin 2, (-(Complex.I * (LC.flowSign (h + f) : ℂ)) *
              (Real.sqrt (1 - p) : ℂ) * LC.amp2 k) •
            S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
              ((LC.gate2 θ.G (h + f))ᴴ * ((LC.pauli L)ᵀ * Matrix.single v u 1)) := by
        rw [← neg_one_smul ℂ]
        simp only [Finset.smul_sum, smul_smul]; refine Finset.sum_congr rfl fun h _ => ?_
        congr 1; ring
      have hRHS_s : (-Complex.I) • ∑ v' : TC.Dat k, LC.pauli L v v' •
            (LC.amp2 k • (Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v' u 1)) =
          ∑ h : Fin 2, (-(Complex.I * (LC.flowSign (h + f) : ℂ)) *
              (Real.sqrt (1 - p) : ℂ) * LC.amp2 k) •
            ∑ v' : TC.Dat k, LC.pauli L v v' •
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v' u 1) := by
        simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun v' _ => ?_
        congr 1; ring
      rw [hLHS_s, hRHS_s]
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      rw [hsingle, Matrix.mul_sum, coreOp_sum_right]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Matrix.mul_smul, TC.Sectors.coreOp_smul_right]
    cases l with
    | ord f u v =>
      rw [hR_ord, LC.Lab2.sum_univ]
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      congr 1
      symm
      rw [Finset.sum_eq_single f]
      · rw [Finset.sum_eq_single u]
        · refine Finset.sum_congr rfl fun v' _ => by simp
        · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro f' _ hf'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hf']
      · intro h; exact (h (Finset.mem_univ _)).elim
    | mark f u v =>
      simp only [LC.branchA2, Matrix.mul_smul, LC.flipWire, Finset.mul_sum, Pi.one_apply,
        Matrix.mul_one]
      have h0 : ∑ h : Fin 2, LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ *
          S.coreOp (Matrix.single .bot .zero 1) (Matrix.single (h + f) h 1)
            (LC.gate2 θ.W (h + f) * Matrix.single v u 1) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [LC.rotGen, Finset.sum_mul]
        refine Finset.sum_eq_zero fun h' _ => ?_
        rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.one) ≠ .bot),
          TC.Sectors.coreOp_zero_left, smul_zero]
      rw [h0]; simp
    | bot =>
      simp only [LC.branchA2]
      have h0 : LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ * S.pathProj .bot = 0 := by
        rw [LC.rotGen, TC.Sectors.pathProj, Finset.sum_mul]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [Matrix.smul_mul, TC.Sectors.coreOp_mul_coreOp,
          Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.one) ≠ .bot),
          TC.Sectors.coreOp_zero_left, smul_zero]
      simp [h0]
    | unused =>
      simp only [LC.branchA2]
      have h0 : LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ * S.unusedProj = 0 := by
        rw [LC.rotGen, Finset.sum_mul]
        refine Finset.sum_eq_zero fun h _ => by simp [TC.Sectors.unusedProj, TC.Sectors.coreOp]
      simp [h0]
  ext ω' ω
  simp only [LC.slotOp_apply, hi, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
    TC.Protocol.slotKraus, Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  have hmid_val : ∀ (d₁ : Fin D) (m₁ : P.Mem) (r₁ : LC.Ref k)
      (e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i)
        ((d₁, m₁), r₁, e₁) ω =
      if m₁ = ω.1.2 ∧ r₁ = ω.2.1 ∧ Function.update e₁ i none = ω.2.2 then
        match e₁ i with
        | some (Sum.inl l') => ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ l') d₁ ω.1.1
        | _ => 0
      else 0 := fun d₁ m₁ r₁ e₁ => by
    rw [Matrix.mul_apply]
    by_cases hc : m₁ = ω.1.2 ∧ r₁ = ω.2.1 ∧ Function.update e₁ i none = ω.2.2
    · rw [if_pos hc]
      cases he : e₁ i with
      | none =>
        refine Finset.sum_eq_zero fun ⟨⟨d', m'⟩, r', e'⟩ _ => ?_
        by_cases hre : (r₁, e₁) = (r', e')
        · rcases Prod.mk.inj hre with ⟨hr', he'⟩
          subst hr'; subst he'
          simp [LC.slotOp_apply, he]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
      | some lab =>
        rcases lab with l | l
        · simp only [Option.elim_some]
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun d' : Fin D => ((d', m₁), r₁, e₁)))]
          · rw [Finset.sum_image fun d1 _ d2 _ h => congrArg (fun c => c.1.1) h]
            simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, if_true,
              mul_one, zetaInsOp, zetaDataOp, LC.slotOp_apply, hi, he, hc.1, hc.2.1, hc.2.2,
              and_self, Option.elim_some, TC.Protocol.slotKraus, TC.Protocol.boxKraus, Sum.elim_inl,
              krausOf_boxA2_zero, Prod.mk.injEq]
          · intro ⟨⟨d', m'⟩, r', e'⟩ _ hnot
            by_cases hm : m₁ = m'
            · by_cases hre : (r₁, e₁) = (r', e')
              · rcases Prod.mk.inj hre with ⟨hr, he'⟩
                exfalso; apply hnot
                exact Finset.mem_image.2 ⟨d', Finset.mem_univ d', by subst hm; subst hr; subst he'; rfl⟩
              · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
            · simp [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
        · refine Finset.sum_eq_zero fun ⟨⟨d', m'⟩, r', e'⟩ _ => ?_
          by_cases hre : (r₁, e₁) = (r', e')
          · rcases Prod.mk.inj hre with ⟨hr', he'⟩
            subst hr'; subst he'
            rw [LC.slotOp_apply]
            simp [he, TC.Protocol.slotKraus, hi]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ⟨⟨d', m'⟩, r', e'⟩ _ => ?_
      by_cases hm : m₁ = m'
      · by_cases hre : (r₁, e₁) = (r', e')
        · rcases Prod.mk.inj hre with ⟨hr', he'⟩
          subst hr'; subst he'
          rw [LC.slotOp_apply, if_neg (fun h => hc ⟨hm.trans h.1, h.2.1, h.2.2⟩), mul_zero]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
      · simp [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
  have hcollapse :
      ∑ d₁ : Fin D, ∑ m₁ : P.Mem, ∑ r₁ : LC.Ref k, ∑ e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ_run.op1 (.slotOut i) (LC.pauli L) ω' ((d₁, m₁), r₁, e₁) *
          ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
            LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i)
            ((d₁, m₁), r₁, e₁) ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2 then
        match ω'.2.2 i with
        | some (Sum.inl (.ord f u v)) =>
            ∑ v' : TC.Dat k, LC.pauli L v v' *
              ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ (.ord f u v')) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    dsimp only [ℛ_run]
    simp_rw [op1_slotOut_apply_cfg, hmid_val]
    rw [Finset.sum_eq_single ω'.1.1]
    · rw [Finset.sum_eq_single ω'.1.2]
      · rw [Finset.sum_eq_single ω'.2.1]
        · by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2
          · rw [if_pos hc]
            rcases hc with ⟨hm, hr, hu⟩
            cases hlab : ω'.2.2 i with
            | none =>
              refine Finset.sum_eq_zero fun e₁ _ => by split_ifs <;> simp
            | some lab =>
              rcases lab with l | l
              · cases l with
                | ord f u v =>
                  let emb : TC.Dat k → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
                    fun v' => Function.update ω'.2.2 i (some (Sum.inl (.ord f u v')))
                  have hinj : Function.Injective emb := fun v₁ v₂ he => by
                    have := congrFun he i; simp [emb] at this; exact this
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
                  · rw [Finset.sum_image fun _ _ _ _ he => hinj he]
                    refine Finset.sum_congr rfl fun v' _ => ?_
                    simp [emb, Function.update_idem, ← hm, hr, hu, hlab]
                  · intro e₁ _ hnot
                    split_ifs with h1 h2
                    · cases he1 : e₁ i with
                      | none => simp [hlab, he1]
                      | some lab1 =>
                        rcases lab1 with l1 | l1
                        · cases l1 with
                          | ord f' u' v' =>
                            by_cases hfu : f = f' ∧ u = u'
                            · rcases hfu with ⟨rfl, rfl⟩
                              exfalso; apply hnot
                              refine Finset.mem_image.2 ⟨v', Finset.mem_univ v', ?_⟩
                              funext j; by_cases hj : j = i
                              · subst hj; simp [emb, he1]
                              · have := congrFun h1.2.2 j
                                simpa [emb, Function.update_of_ne hj] using this
                            · simp [hlab, he1, hfu]
                          | mark _ _ _ => simp [hlab, he1]
                          | bot => simp [hlab, he1]
                          | unused => simp [hlab, he1]
                        · simp [hlab, he1]
                    · simp
                    · simp
                    · simp
                | mark _ _ _ =>
                  have hZ_mark : ∀ f' u' v',
                      (S.pathProj .one * S.Zh) * LC.branchA2 S p θ (.mark f' u' v') = 0 := fun f' u' v' => by
                    simp only [LC.branchA2, LC.flipWire, Matrix.mul_smul, Finset.mul_sum,
                      ← Matrix.mul_assoc, pathProj_Zh_mul_coreOp,
                      show (TC.Path.one = .bot) = False by decide, if_false, Finset.sum_const_zero, smul_zero]
                  refine Finset.sum_eq_zero fun e₁ _ => ?_
                  cases he1 : e₁ i with
                  | none => simp [hlab, he1]
                  | some lab1 =>
                    rcases lab1 with l1 | l1
                    · cases l1 with
                      | ord f' u' v' =>
                        simp [hlab, he1, hbranch, LC.branchA2, LC.flipWire, zetaInsOp, zetaDataOp,
                          Matrix.mul_smul, Finset.mul_sum,
                          ← Matrix.mul_assoc, pathProj_Zh_mul_coreOp, Matrix.single_mul_single_of_ne,
                          show (TC.Path.one = .bot) = False by decide,
                          show (TC.Path.zero = .bot) = False by decide,
                          show (TC.Path.bot = .one) = False by decide,
                          show (TC.Path.bot = .zero) = False by decide]
                      | mark f' u' v' =>
                        have hzm := hZ_mark f' u' v'
                        simp only [hlab, he1, zetaInsOp, zetaDataOp, ↓reduceIte, mul_one, one_mul,
                          TC.Protocol.slotKraus, TC.Protocol.boxKraus, Sum.elim_inl,
                          krausOf_boxA2_zero, Option.elim_some]
                        rw [show S.pathProj .one * S.Zh * LC.branchA2 S p θ (.mark f' u' v') = 0 from hzm]
                        simp
                      | bot =>
                        simp [hlab, he1, LC.branchA2, LC.flipWire, zetaInsOp, zetaDataOp,
                          Matrix.mul_smul, Finset.mul_sum,
                          ← Matrix.mul_assoc, pathProj_Zh_mul_coreOp,
                          show (TC.Path.one = .bot) = False by decide,
                          show (TC.Path.zero = .bot) = False by decide,
                          show (TC.Path.bot = .one) = False by decide,
                          show (TC.Path.bot = .zero) = False by decide]
                      | unused =>
                        simp [hlab, he1, LC.branchA2, LC.flipWire, zetaInsOp, zetaDataOp,
                          Matrix.mul_smul, Finset.mul_sum,
                          ← Matrix.mul_assoc, pathProj_Zh_mul_coreOp,
                          show (TC.Path.one = .bot) = False by decide,
                          show (TC.Path.zero = .bot) = False by decide,
                          show (TC.Path.bot = .one) = False by decide,
                          show (TC.Path.bot = .zero) = False by decide]
                    · simp [hlab, he1]
                | bot =>
                  refine Finset.sum_eq_zero fun e₁ _ => ?_
                  cases he1 : e₁ i with
                  | none => simp [hlab, he1]
                  | some lab1 => rcases lab1 with l1 | l1 <;> (try cases l1) <;> simp [hlab, he1]
                | unused =>
                  refine Finset.sum_eq_zero fun e₁ _ => ?_
                  cases he1 : e₁ i with
                  | none => simp [hlab, he1]
                  | some lab1 => rcases lab1 with l1 | l1 <;> (try cases l1) <;> simp [hlab, he1]
              · refine Finset.sum_eq_zero fun e₁ _ => ?_
                cases he1 : e₁ i with
                | none => simp [hlab, he1]
                | some lab1 => rcases lab1 with l1 | l1 <;> (try cases l1) <;> simp [hlab, he1]
          · rw [if_neg hc]
            refine Finset.sum_eq_zero fun e₁ _ => ?_
            split_ifs with h1 h2
            · exact (hc ⟨h2.1, h2.2.1, h1.2.2.trans h2.2.2⟩).elim
            · simp
            · simp
            · simp
        · intro r₁ _ hr; exact Finset.sum_eq_zero fun _ _ => by
            split_ifs with h1 h2
            · exact (hr h1.2.1.symm).elim
            · simp
            · simp
            · simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m₁ _ hm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          split_ifs with h1 h2
          · exact (hm (congrArg Prod.snd h1.1).symm).elim
          · simp
          · simp
          · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro d₁ _ hd
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by
          split_ifs with h1 h2
          · exact (hd (congrArg Prod.fst h1.1).symm).elim
          · simp
          · simp
          · simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRHS : (∑ x : Fin D × P.Mem, ∑ y : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ_run.op1 (.slotOut i) (LC.pauli L) ω' (x, y) *
          ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
            LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i)
            (x, y) ω) =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2 then
        match ω'.2.2 i with
        | some (Sum.inl (.ord f u v)) =>
            ∑ v' : TC.Dat k, LC.pauli L v v' *
              ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ (.ord f u v')) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (fun y : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => _)]
    exact hcollapse
  have hgoal_sum : (∑ ω₁, ℛ_run.op1 (.slotOut i) (LC.pauli L) ω' ω₁ *
        ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i)
          ω₁ ω) =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2 then
        match ω'.2.2 i with
        | some (Sum.inl (.ord f u v)) =>
            ∑ v' : TC.Dat k, LC.pauli L v v' *
              ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ (.ord f u v')) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    rw [Fintype.sum_prod_type]; exact hRHS
  have hgoal_exp : (∑ x : Fin D, ∑ y : P.Mem, ∑ x_1 : Fin 2, ∑ x_2 : TC.Dat k,
        ∑ y_1 : Fin 2, ∑ y_2 : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        ℛ_run.op1 (.slotOut i) (LC.pauli L) ω' ((x, y), (x_1, x_2, y_1), y_2) *
          ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
            LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i)
            ((x, y), (x_1, x_2, y_1), y_2) ω) =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2 then
        match ω'.2.2 i with
        | some (Sum.inl (.ord f u v)) =>
            ∑ v' : TC.Dat k, LC.pauli L v v' *
              ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ (.ord f u v')) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    simpa only [Fintype.sum_prod_type] using hgoal_sum
  change _ = -Complex.I * ∑ x : Fin D, ∑ y : P.Mem, ∑ x_1 : Fin 2, ∑ x_2 : TC.Dat k,
      ∑ y_1 : Fin 2, ∑ y_2 : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), _
  rw [hgoal_exp]
  by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2
  · rw [if_pos hc, if_pos hc]
    cases ω'.2.2 i with
    | none => simp
    | some lab =>
      rcases lab with l | l
      · have hb := congrFun (congrFun (hbranch l) ω'.1.1) ω.1.1
        cases l with
        | ord f u v =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inl]
          rw [hb, LC.Lab2.sum_univ]
          simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, zero_smul,
            Matrix.zero_apply, Finset.sum_const_zero, add_zero]
          congr 1
          rw [Finset.sum_eq_single f]
          · rw [Finset.sum_eq_single u]
            · simp
            · intro u' _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro f' _ hf
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf]
          · intro h; exact (h (Finset.mem_univ _)).elim
        | mark _ _ _ =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inl, hb, LC.Lab2.sum_univ]; simp
        | bot =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inl, hb, LC.Lab2.sum_univ]; simp
        | unused =>
          simp only [Option.elim_some, TC.Protocol.boxKraus, Sum.elim_inl, hb, LC.Lab2.sum_univ]; simp
      · simp
  · rw [if_neg hc, if_neg hc, mul_zero]

/-- At an `A`-slot `s`, pushing `Π_1 Z_h` back across `boxA2` produces the flip sign `x_s` times
`Π_0 Z_h` (using `LC.flowSign (h + f) = LC.flowSign f * LC.flowSign h`). -/
theorem postZeta_eq_ordSign_preChi (p : ℝ) (θ : LC.Theta2 k)
    {s : Fin P.L} (hs : P.pattern s = false) :
    (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s =
      slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) s *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s *
        (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
  have hbranch : ∀ l : LC.Lab2 k,
      (S.pathProj .one * S.Zh) * LC.branchA2 S p θ l =
        (match l with | .ord f _ _ => (LC.flowSign f : ℂ) | _ => 0) •
          (LC.branchA2 S p θ l * (S.pathProj .zero * S.Zh)) := fun l => by
    cases l with
    | ord f u v =>
      simp only [LC.branchA2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        LC.flipWire, Finset.mul_sum, Finset.sum_mul, pathProj_Zh_mul_coreOp, coreOp_mul_pathProj_Zh,
        show (TC.Path.one = .one) = True by decide, show (TC.Path.one = .zero) = False by decide,
        show (TC.Path.zero = .zero) = True by decide,
        if_true, if_false, Finset.sum_const_zero, add_zero, smul_zero, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      fin_cases h <;> fin_cases f <;> simp [LC.flowSign] <;> ring
    | mark f u v =>
      simp only [LC.branchA2, Matrix.mul_smul, Matrix.smul_mul, LC.flipWire, Finset.mul_sum,
        Finset.sum_mul, pathProj_Zh_mul_coreOp, coreOp_mul_pathProj_Zh,
        show (TC.Path.one = .bot) = False by decide,
        show (TC.Path.zero = .zero) = True by decide,
        if_true, if_false, Finset.sum_const_zero, smul_zero, zero_smul]
    | bot =>
      simp only [LC.branchA2]
      have h1 : S.pathProj .one * S.Zh * S.pathProj .bot = 0 := by
        rw [Matrix.mul_assoc, (S.commute_Zh_pathProj .bot).eq, ← Matrix.mul_assoc,
          S.pathProj_mul_pathProj_of_ne (by decide), Matrix.zero_mul]
      have h2 : S.pathProj .bot * (S.pathProj .zero * S.Zh) = 0 := by
        rw [← Matrix.mul_assoc, S.pathProj_mul_pathProj_of_ne (by decide), Matrix.zero_mul]
      rw [h1, h2, smul_zero]
    | unused =>
      simp only [LC.branchA2]
      have h1 : S.pathProj .one * S.Zh * S.unusedProj = 0 := by
        rw [Matrix.mul_assoc, TC.Sectors.Zh, (S.commute_qubitOp_unusedProj _).eq,
          ← Matrix.mul_assoc, S.pathProj_mul_unusedProj, Matrix.zero_mul]
      have h2 : S.unusedProj * (S.pathProj .zero * S.Zh) = 0 := by
        rw [← Matrix.mul_assoc, S.unusedProj_mul_pathProj, Matrix.zero_mul]
      rw [h1, h2, smul_zero]
  have hsignd : slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) s =
      Matrix.diagonal fun c =>
        match ordPart (c.2.2 s) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0 :=
    envRegOp_diagonal_eqA s _
  ext ω' ω
  have hL : ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s) ω' ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 s none = ω.2.2 then
        match ω'.2.2 s with
        | some (Sum.inl l) => ((S.pathProj .one * S.Zh) * LC.branchA2 S p θ l) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    rw [Matrix.mul_apply]
    by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 s none = ω.2.2
    · rw [if_pos hc]
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun d₁ : Fin D => ((d₁, ω'.1.2), ω'.2.1, ω'.2.2)))]
      · rw [Finset.sum_image fun d1 _ d2 _ h => congrArg (fun c => c.1.1) h]
        cases hlab : ω'.2.2 s with
        | none => simp [LC.slotOp_apply, hlab]
        | some lab =>
          rcases lab with l | l
          · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, mul_one, zetaInsOp,
              zetaDataOp, LC.slotOp_apply, hc.1, hc.2.1, hc.2.2, and_self, hlab, Option.elim_some,
              TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus_false_inl, krausOf_boxA2_zero,
              Matrix.mul_apply, Prod.mk.injEq]
            have h2eq : ω'.2 = (ω.2.1, ω'.2.2) := Prod.ext hc.2.1 rfl
            rw [h2eq]; simp
          · simp [LC.slotOp_apply, hlab, TC.Protocol.slotKraus, hs]
      · intro ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ hnot
        by_cases hm : ω'.1.2 = m₁
        · by_cases hre : ω'.2 = (r₁, e₁)
          · rcases Prod.mk.inj hre with ⟨hr, he'⟩
            exfalso; apply hnot
            exact Finset.mem_image.2 ⟨d₁, Finset.mem_univ d₁, by subst hm; subst hr; subst he'; rfl⟩
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
        · simp [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ => ?_
      by_cases hm : ω'.1.2 = m₁
      · by_cases hre : ω'.2 = (r₁, e₁)
        · rcases Prod.mk.inj hre with ⟨hr', he'⟩
          rw [LC.slotOp_apply, if_neg (fun h => hc ⟨hm.trans h.1, hr'.trans h.2.1, he'.symm ▸ h.2.2⟩), mul_zero]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
      · simp [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
  have hR : (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := LC.Ref k) s *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s *
        (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) ω' ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 s none = ω.2.2 then
        match ω'.2.2 s with
        | some (Sum.inl l) =>
            (match l with | .ord f _ _ => (LC.flowSign f : ℂ) | _ => 0) *
              (LC.branchA2 S p θ l * (S.pathProj .zero * S.Zh)) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := by
    rw [Matrix.mul_assoc, hsignd, Matrix.diagonal_mul, Matrix.mul_apply]
    by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 s none = ω.2.2
    · rw [if_pos hc]
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun d₁ : Fin D => ((d₁, ω.1.2), ω.2.1, ω.2.2)))]
      · rw [Finset.sum_image fun d1 _ d2 _ h => congrArg (fun c => c.1.1) h]
        cases hlab : ω'.2.2 s with
        | none => simp [LC.slotOp_apply, hlab]
        | some lab =>
          rcases lab with l | l
          · have hsgn : (match ordPart (some (Sum.inl l)) with
                | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) =
                match l with | .ord f _ _ => (LC.flowSign f : ℂ) | _ => 0 := by cases l <;> rfl
            simp only [hlab, hsgn, Matrix.kroneckerMap_apply, Matrix.one_apply,
              LC.slotOp_apply, hc.1, hc.2.1, hc.2.2, and_self, Option.elim_some,
              TC.Protocol.slotKraus, hs, TC.Protocol.boxKraus_false_inl, krausOf_boxA2_zero,
              Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => by
              rcases ω with ⟨⟨d0, m0⟩, r0, e0⟩
              cases l with
              | ord f u v =>
                simp only [Matrix.mul_apply, if_true, mul_one, Finset.sum_mul, Finset.mul_sum]
              | mark _ _ _ => simp only [Matrix.mul_apply, if_true, mul_one, zero_mul, mul_zero, Finset.sum_const_zero]
              | bot => simp only [Matrix.mul_apply, if_true, mul_one, zero_mul, mul_zero, Finset.sum_const_zero]
              | unused => simp only [Matrix.mul_apply, if_true, mul_one, zero_mul, mul_zero, Finset.sum_const_zero]
          · cases l <;> simp [ordPart, LC.slotOp_apply, hlab, TC.Protocol.slotKraus, hs]
      · intro ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ hnot
        by_cases hm : m₁ = ω.1.2
        · by_cases hre : (r₁, e₁) = ω.2
          · rcases Prod.mk.inj hre with ⟨hr, he'⟩
            exfalso; apply hnot
            exact Finset.mem_image.2 ⟨d₁, Finset.mem_univ d₁, by subst hm; subst hr; subst he'; rfl⟩
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
    · rw [if_neg hc]
      have h0 : ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s ω' ω₁ *
          (((S.pathProj .zero * S.Zh) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
            (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) ω₁ ω = 0 :=
        Finset.sum_eq_zero fun ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ => by
          by_cases hm : m₁ = ω.1.2
          · by_cases hre : (r₁, e₁) = ω.2
            · rcases Prod.mk.inj hre with ⟨hr', he'⟩
              rw [LC.slotOp_apply, if_neg (fun h => hc ⟨h.1.trans hm, h.2.1.trans hr', h.2.2.trans he'⟩), zero_mul]
            · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
      rw [h0, mul_zero]
  rw [hL, hR]
  by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 s none = ω.2.2
  · rw [if_pos hc, if_pos hc]
    cases ω'.2.2 s with
    | none => rfl
    | some lab =>
      rcases lab with l | l
      · simpa only [Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun (hbranch l) ω'.1.1) ω.1.1
      · rfl
  · rw [if_neg hc, if_neg hc]

end DerivGIdentities

end ZetaAndDerivG

/-! ### Local trace, `Rv - 1`, and Hilbert–Schmidt Gram bounds -/

section LocalBounds

variable {k L : ℕ}

/-- `av (R_C - 1) = 0` for every positive-definite `C`. -/
theorem av_normWeight_sub_one {C : CMatrix (TC.Dat k)} (hC : C.PosDef) :
    avg (normWeight C - 1) = 0 := by
  rw [avg_sub, avg_one, show normWeight C = sampleNorm C from rfl, avg_sampleNorm hC, sub_self]

/-- Operator-norm bound `‖R_s - 1‖ ≤ 7 / 2` (for `lam ≤ 1 / 8`, `a L ≤ 2 lam n`). -/
theorem norm_Rv_sub_one_le (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (s : Fin L) (r : SampleSeq L des) :
    ‖Rv des pat a s r - 1‖ ≤ 7 / 2 := by
  calc ‖Rv des pat a s r - 1‖
      ≤ ‖Rv des pat a s r‖ + ‖(1 : CMatrix (TC.Dat k))‖ := norm_sub_le _ _
    _ ≤ 2 * (1 + 2 * lam) + 1 := add_le_add (norm_Rv_le des pat a ha hlam0 hbd s r) TC.norm_one_le
    _ ≤ 7 / 2 := by linarith

/-- Normalized partial trace over the first factor of `(R ⊗ 1) Φ (R ⊗ 1)` equals
`(4^k)⁻¹ • (R * R)ᵀ` (fresh-`v_s` bound for `E_{st}` on path `0`). -/
theorem av₁_conj_bellProj_eq (R : CMatrix (TC.Dat k)) :
    Matrix.of (fun b' b : TC.Dat k =>
      ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ a : TC.Dat k,
        ((R ⊗ₖ (1 : CMatrix (TC.Dat k))) * LC.bellProj (TC.Dat k) *
          (R ⊗ₖ (1 : CMatrix (TC.Dat k)))) (a, b') (a, b)) =
      ((4 ^ k : ℂ)⁻¹) • (R * R)ᵀ := by
  ext b' b
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  have hentry : ∀ a : TC.Dat k,
      ((R ⊗ₖ (1 : CMatrix (TC.Dat k))) * LC.bellProj (TC.Dat k) *
        (R ⊗ₖ (1 : CMatrix (TC.Dat k)))) (a, b') (a, b) =
      ((2 : ℝ) ^ k : ℂ)⁻¹ * (R a b' * R b a) := fun a => by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · have hinner : ∑ x : TC.Dat k, ∑ y : TC.Dat k,
            R a x * (if b' = y then 1 else 0) * (if x = y then ((2 : ℂ) ^ k)⁻¹ else 0) =
            R a b' * ((2 : ℂ) ^ k)⁻¹ := by
          simp [mul_ite, ite_mul]
        have hstep : ∑ x : TC.Dat k, ∑ y : TC.Dat k,
            R a x * (if b' = y then (1 : ℂ) else 0) *
              (if x = y ∧ b = b then ((2 : ℂ) ^ k)⁻¹ else 0) =
            R a b' * ((2 : ℂ) ^ k)⁻¹ := by
          simpa using hinner
        rw [if_pos rfl, mul_one, hstep]; push_cast; ring
      · intro b1 _ hb1; simp [Ne.symm hb1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b2 _ hb2
      refine Finset.sum_eq_zero fun b1 _ => ?_
      by_cases h1 : b1 = b <;> simp [h1, hb2, Ne.symm hb2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hentry, ← Finset.mul_sum]
  have hsum : ∑ a : TC.Dat k, R a b' * R b a = (R * R) b b' := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hsum, ← mul_assoc]
  congr 1
  rw [← mul_inv, ← mul_pow]
  norm_num

theorem av₂_conj_bellProj_eq (C : CMatrix (TC.Dat k)) :
    Matrix.of (fun a' a : TC.Dat k =>
      ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ b : TC.Dat k,
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) * LC.bellProj (TC.Dat k) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)) (a', b) (a, b)) =
      ((4 ^ k : ℂ)⁻¹) • (C * C)ᵀ := by
  ext a' a
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  have hentry : ∀ b : TC.Dat k,
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) * LC.bellProj (TC.Dat k) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)) (a', b) (a, b) =
      ((2 : ℝ) ^ k : ℂ)⁻¹ * (C b a' * C a b) := fun b => by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_eq_single a]
    · simp only [if_true, one_mul]
      rw [Finset.sum_eq_single a]
      · simp only [if_true, one_mul]
        rw [Finset.sum_eq_single a']
        · simp only [and_true, mul_ite, mul_zero, if_true]
          rw [Finset.sum_eq_single a']
          · simp only [if_true]; push_cast; ring
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b1 _ hb1; simp [Ne.symm hb1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a1 _ ha1; exact Finset.sum_eq_zero fun _ _ => by simp [ha1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hentry, ← Finset.mul_sum]
  have hsum : ∑ b : TC.Dat k, C b a' * C a b = (C * C) a a' := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [hsum, ← mul_assoc]
  congr 1
  rw [← mul_inv, ← mul_pow]
  norm_num

private theorem psd_sq_le_norm_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι} (hA : A.PosSemidef) {M : ℝ} (hM : ‖A‖ ≤ M) :
    A * A ≤ (M : ℂ) • A := by
  have hH : A.IsHermitian := hA.isHermitian
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · exact (hH.smul (show IsSelfAdjoint (M : ℂ) by simp [IsSelfAdjoint])).sub
      (by simpa [hH.eq] using Matrix.isHermitian_conjTranspose_mul_self A)
  · have hM0 : 0 ≤ M := (norm_nonneg A).trans hM
    -- Use spectral theorem: `A = U * diagonal λ * Uᴴ` with `0 ≤ λ i ≤ ‖A‖ ≤ M`.
    let ev : ι → ℝ := hH.eigenvalues
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    let w : ι → ℂ := Uᴴ *ᵥ v
    have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    have hA_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hAA_eq : A * A =
        U * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      calc A * A
          = (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) *
              (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) :=
            congrArg₂ (· * ·) hA_eq hA_eq
        _ = U * (Matrix.diagonal (RCLike.ofReal ∘ ev) *
              (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ ev)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; funext i; simp [sq]
    have hquad : star v ⬝ᵥ (((M : ℂ) • A - A * A) *ᵥ v) =
        ∑ i : ι, ((ev i * (M - ev i) : ℝ) : ℂ) * (star (w i) * w i) := by
      have hdiff : (M : ℂ) • A - A * A =
          U * Matrix.diagonal (fun i => ((ev i * (M - ev i) : ℝ) : ℂ)) * Uᴴ := by
        calc (M : ℂ) • A - A * A
            = (M : ℂ) • (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) -
                U * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [hAA_eq]; exact congrArg (· - _) (congrArg ((M : ℂ) • ·) hA_eq)
          _ = U * ((M : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ ev) -
                Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
          _ = _ := by
              congr 2; ext i j
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
                Function.comp_apply]
              split_ifs
              · change (M : ℂ) * (ev i : ℂ) - ((ev i ^ 2 : ℝ) : ℂ) = ((ev i * (M - ev i) : ℝ) : ℂ)
                push_cast; ring
              · simp
      rw [hdiff, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show star v ⬝ᵥ (U *ᵥ (Matrix.diagonal _ *ᵥ w)) =
            star (Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal _ *ᵥ w) by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]]
      simp only [w, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    refine Complex.nonneg_iff.2 ⟨?_, ?_⟩
    · rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hlam0 : 0 ≤ ev i := hA.eigenvalues_nonneg i
      have hlamM : ev i ≤ M := by
        let ei : ι → ℂ := Pi.single i 1
        have hvec : A *ᵥ (U *ᵥ ei) = ((ev i : ℝ) : ℂ) • (U *ᵥ ei) := by
          calc A *ᵥ (U *ᵥ ei)
              = (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) *ᵥ (U *ᵥ ei) :=
                congrArg (· *ᵥ _) hA_eq
            _ = U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ ev) *ᵥ ((Uᴴ * U) *ᵥ ei)) := by
                simp only [← Matrix.mulVec_mulVec]
            _ = ((ev i : ℝ) : ℂ) • (U *ᵥ ei) := by
                rw [hU_mul, Matrix.one_mulVec]
                have hd : Matrix.diagonal (RCLike.ofReal ∘ ev) *ᵥ ei = ((ev i : ℝ) : ℂ) • ei := by
                  funext j; simp [ei, Pi.single_apply, Matrix.mulVec_diagonal]
                  split_ifs with hj <;> [subst hj; simp]
                  simp
                rw [hd, Matrix.mulVec_smul]
        have hnorm1 : ∑ j, ‖(U *ᵥ ei) j‖ ^ 2 = 1 := by
          rw [TC.sum_norm_sq_mulVec_eq, hU_mul, Matrix.one_mulVec]
          simp [ei, Pi.single_apply]
        have hle := TC.sum_norm_sq_mulVec_le A (U *ᵥ ei)
        rw [hvec, hnorm1, mul_one] at hle
        have hlsq : ∑ j, ‖(((ev i : ℝ) : ℂ) • (U *ᵥ ei)) j‖ ^ 2 = ev i ^ 2 := by
          simp_rw [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, hnorm1, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hlam0]
        rw [hlsq] at hle
        have habs := sq_le_sq.1 hle
        rw [abs_of_nonneg hlam0, abs_of_nonneg (norm_nonneg A)] at habs
        exact habs.trans hM
      rw [Complex.re_ofReal_mul]
      have hww : 0 ≤ (star (w i) * w i).re := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      exact mul_nonneg (mul_nonneg hlam0 (sub_nonneg.2 hlamM)) hww
    · rw [Complex.im_sum]
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      rw [Complex.im_ofReal_mul, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_im, mul_zero]

theorem av₂_sampleJMat_sq_le {C : CMatrix (TC.Dat k)} (hC : C.IsHermitian) (hCn : ‖C‖ ≤ 2)
    (hc0 : 0 ≤ calibScalar C) (hc3 : calibScalar C ≤ 3) :
    let J := (calibScalar C : ℂ) • (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
      (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C))
    Matrix.of (fun a' a : TC.Dat k =>
      ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ b : TC.Dat k, (J * J) (a', b) (a, b)) ≤
      ((576 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
  intro J
  let c : ℝ := calibScalar C
  let K : CMatrix (TC.Dat k × TC.Dat k) := (1 : CMatrix (TC.Dat k)) ⊗ₖ C
  let X : CMatrix (TC.Dat k × TC.Dat k) := (c : ℂ) • (K * LC.bellProj (TC.Dat k) * K)
  let Y : CMatrix (TC.Dat k × TC.Dat k) := ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • (K * K)
  have hKH : Kᴴ = K := by
    show ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hC.eq]
  have hKnorm : ‖K‖ ≤ 2 := by
    refine TC.norm_le_of_sum_norm_sq_le (by norm_num) fun v => ?_
    have hmul : ∀ (a b : TC.Dat k), (K *ᵥ v) (a, b) = (C *ᵥ fun b' => v (a, b')) b := fun a b => by
      simp only [K, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ite_mul, zero_mul, one_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp_rw [hmul a]
    exact (TC.sum_norm_sq_mulVec_le C _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg C) hCn 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hJ_eq : J = X - Y := by
    simp only [J, X, Y, c, K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_sub, smul_smul]
    congr 1; congr 1; push_cast; ring
  have hX_psd : X.PosSemidef := by
    have hΦ : (LC.bellProj (TC.Dat k)).PosSemidef := by
      have heq : LC.bellProj (TC.Dat k) = (LC.bellProj (TC.Dat k))ᴴ * LC.bellProj (TC.Dat k) := by
        rw [LC.bellProj_isHermitian.eq, LC.bellProj_mul_self]
      rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have := (hΦ.conjTranspose_mul_mul_same K).smul (Complex.zero_le_real.2 hc0)
    rwa [hKH] at this
  have hY_psd : Y.PosSemidef := by
    have : K * K = Kᴴ * K := by rw [hKH]
    rw [show Y = ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • (Kᴴ * K) by rw [← this]]
    exact (Matrix.posSemidef_conjTranspose_mul_self K).smul (Complex.zero_le_real.2 (by positivity))
  have hX_norm : ‖X‖ ≤ 12 := by
    rw [show X = (c : ℂ) • (K * LC.bellProj (TC.Dat k) * K) from rfl, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hc0]
    have hΦ1 : ‖LC.bellProj (TC.Dat k)‖ ≤ 1 := by
      refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
      rw [TC.sum_norm_sq_mulVec_eq, LC.bellProj_isHermitian.eq, LC.bellProj_mul_self]
      have hle : LC.bellProj (TC.Dat k) ≤ 1 := by
        rw [Matrix.le_iff]
        have h : (1 : CMatrix (TC.Dat k × TC.Dat k)) - LC.bellProj (TC.Dat k) =
            (1 - LC.bellProj (TC.Dat k))ᴴ * (1 - LC.bellProj (TC.Dat k)) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, LC.bellProj_isHermitian.eq,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, LC.bellProj_mul_self]
          abel
        rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _
      simpa using TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v
    calc c * ‖K * LC.bellProj (TC.Dat k) * K‖
        ≤ c * (‖K * LC.bellProj (TC.Dat k)‖ * ‖K‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc0
      _ ≤ c * (‖K‖ * ‖LC.bellProj (TC.Dat k)‖ * ‖K‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) hc0
      _ ≤ 3 * (2 * 1 * 2) := by gcongr
      _ = 12 := by norm_num
  have hY_norm : ‖Y‖ ≤ 12 := by
    rw [show Y = ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • (K * K) from rfl, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc c / (4 : ℝ) ^ k * ‖K * K‖
        ≤ c * (‖K‖ * ‖K‖) :=
          mul_le_mul (div_le_self hc0 h4) (norm_mul_le _ _) (norm_nonneg _) hc0
      _ ≤ 3 * (2 * 2) := by gcongr
      _ = 12 := by norm_num
  have hJJ_le : J * J ≤ (24 : ℂ) • (X + Y) := by
    have h1 : (X - Y) * (X - Y) ≤ (2 : ℂ) • (X * X) + (2 : ℂ) • (Y * Y) := by
      rw [Matrix.le_iff]
      have hsq : (2 : ℂ) • (X * X) + (2 : ℂ) • (Y * Y) - (X - Y) * (X - Y) =
          (X + Y)ᴴ * (X + Y) := by
        rw [Matrix.conjTranspose_add, hX_psd.isHermitian.eq, hY_psd.isHermitian.eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, two_smul]
        abel
      rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have h2 : (2 : ℂ) • (X * X) + (2 : ℂ) • (Y * Y) ≤ (24 : ℂ) • (X + Y) := by
      have hx := psd_sq_le_norm_smul hX_psd hX_norm
      have hy := psd_sq_le_norm_smul hY_psd hY_norm
      rw [Matrix.le_iff] at hx hy ⊢
      have heq : (24 : ℂ) • (X + Y) - ((2 : ℂ) • (X * X) + (2 : ℂ) • (Y * Y)) =
          (2 : ℂ) • ((12 : ℂ) • X - X * X) + (2 : ℂ) • ((12 : ℂ) • Y - Y * Y) := by
        simp only [smul_add, smul_sub, smul_smul]; norm_num; abel
      rw [heq]
      exact (hx.smul (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 2))).add
        (hy.smul (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 2)))
    rw [hJ_eq]; exact h1.trans h2
  let av₂ : CMatrix (TC.Dat k × TC.Dat k) → CMatrix (TC.Dat k) := fun M =>
    Matrix.of fun a' a => ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ b : TC.Dat k, M (a', b) (a, b)
  have hav₂_mono : ∀ {A B : CMatrix (TC.Dat k × TC.Dat k)}, A ≤ B → av₂ A ≤ av₂ B := by
    intro A B hAB
    have hpsd := Matrix.le_iff.1 hAB
    have hsub : av₂ B - av₂ A = av₂ (B - A) := by
      ext a' a; simp only [av₂, Matrix.sub_apply, Matrix.of_apply, ← Finset.sum_sub_distrib,
        ← mul_sub]
    have hH : (av₂ (B - A)).IsHermitian := by
      ext a' a; simp only [av₂, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_sum,
        star_inv₀, Complex.star_def, map_pow, Complex.conj_ofReal]
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hpsd.isHermitian.eq (a', b)) (a, b)
    rw [Matrix.le_iff, hsub]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun w => ?_
    have hquad : star w ⬝ᵥ (av₂ (B - A) *ᵥ w) =
        ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ b : TC.Dat k,
          star (fun p : TC.Dat k × TC.Dat k => if p.2 = b then w p.1 else 0) ⬝ᵥ
            ((B - A) *ᵥ (fun p : TC.Dat k × TC.Dat k => if p.2 = b then w p.1 else 0)) := by
      have hR_eq : ∑ b : TC.Dat k,
            star (fun p : TC.Dat k × TC.Dat k => if p.2 = b then w p.1 else 0) ⬝ᵥ
              ((B - A) *ᵥ (fun p : TC.Dat k × TC.Dat k => if p.2 = b then w p.1 else 0)) =
          ∑ b : TC.Dat k, ∑ a' : TC.Dat k, ∑ a : TC.Dat k,
            star (w a') * ((B - A) (a', b) (a, b) * w a) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [if_true, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b' _ hb'; simp [hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hR_eq]
      simp only [av₂, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      calc ∑ a' : TC.Dat k, ∑ a : TC.Dat k, ∑ b : TC.Dat k,
              star (w a') * (((2 : ℝ) ^ k : ℂ)⁻¹ * (B - A) (a', b) (a, b) * w a)
          = ∑ a' : TC.Dat k, ∑ b : TC.Dat k, ∑ a : TC.Dat k,
              star (w a') * (((2 : ℝ) ^ k : ℂ)⁻¹ * (B - A) (a', b) (a, b) * w a) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b : TC.Dat k, ∑ a' : TC.Dat k, ∑ a : TC.Dat k,
              star (w a') * (((2 : ℝ) ^ k : ℂ)⁻¹ * (B - A) (a', b) (a, b) * w a) :=
            Finset.sum_comm
        _ = ∑ b : TC.Dat k, ∑ a' : TC.Dat k, ∑ a : TC.Dat k,
              ((2 : ℝ) ^ k : ℂ)⁻¹ * (star (w a') * ((B - A) (a', b) (a, b) * w a)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
    rw [hquad]
    have hnn : 0 ≤ ∑ b : TC.Dat k,
        star (fun p : TC.Dat k × TC.Dat k => if p.2 = b then w p.1 else 0) ⬝ᵥ
          ((B - A) *ᵥ (fun p : TC.Dat k × TC.Dat k => if p.2 = b then w p.1 else 0)) :=
      Finset.sum_nonneg fun b _ => hpsd.dotProduct_mulVec_nonneg _
    have hpos : (0 : ℂ) ≤ ((2 : ℝ) ^ k : ℂ)⁻¹ := by
      have : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
      simpa using Complex.zero_le_real.2 this
    exact mul_nonneg hpos hnn
  have h1 := hav₂_mono hJJ_le
  have hX_av : av₂ X = ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • (C * C)ᵀ := by
    have := av₂_conj_bellProj_eq C
    ext a' a
    have he := congrFun (congrFun this a') a
    simp only [av₂, X, K, c, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ← Finset.mul_sum]
    rw [show ((c : ℂ) * ∑ b : TC.Dat k,
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) * LC.bellProj (TC.Dat k) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)) (a', b) (a, b)) =
        (c : ℂ) * ∑ b, _ from rfl]
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at he
    rw [show ((2 : ℝ) ^ k : ℂ)⁻¹ * ((c : ℂ) * ∑ b : TC.Dat k,
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) * LC.bellProj (TC.Dat k) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)) (a', b) (a, b)) =
        (c : ℂ) * (((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ b : TC.Dat k,
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) * LC.bellProj (TC.Dat k) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)) (a', b) (a, b)) by ring, he]
    push_cast; ring
  have hY_av : av₂ Y = ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • (avg (C * C) • (1 : CMatrix (TC.Dat k))) := by
    ext a' a
    simp only [av₂, Y, K, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kroneckerMap_apply, Matrix.one_apply,
      avg, TC.card_dat, Matrix.trace, Matrix.diag_apply]
    by_cases ha : a' = a
    · subst ha; simp only [if_true, one_mul, mul_one, ← Finset.mul_sum]; push_cast; ring
    · simp [ha]
  have hCC_le : (C * C)ᵀ ≤ (4 : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have hnorm : ‖C * C‖ ≤ 4 := (norm_mul_le C C).trans (by nlinarith [norm_nonneg C])
    have hCC_psd : (C * C).PosSemidef := by
      have : C * C = Cᴴ * C := by rw [hC.eq]
      rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self C
    have hle : C * C ≤ (4 : ℂ) • (1 : CMatrix (TC.Dat k)) := by
      rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
      · exact (Matrix.isHermitian_one.smul (show IsSelfAdjoint (4 : ℂ) by simp [IsSelfAdjoint])).sub
          hCC_psd.isHermitian
      · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        have hre : 0 ≤ ((4 : ℂ) * (star v ⬝ᵥ v) - star v ⬝ᵥ ((C * C) *ᵥ v)).re := by
          rw [Complex.sub_re, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
          have hself : (star v ⬝ᵥ v).re = ∑ x, ‖v x‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => by
              rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          have hq : (star v ⬝ᵥ ((C * C) *ᵥ v)).re = ∑ x, ‖(C *ᵥ v) x‖ ^ 2 := by
            rw [TC.sum_norm_sq_mulVec_eq, hC.eq]
          rw [hself, hq]
          have := TC.sum_norm_sq_mulVec_le C v
          have hsq : ‖C‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg C]
          nlinarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖v x‖]
        refine Complex.nonneg_iff.2 ⟨hre, ?_⟩
        have him := ((Matrix.isHermitian_one.smul
          (show IsSelfAdjoint (4 : ℂ) by simp [IsSelfAdjoint])).sub
          hCC_psd.isHermitian).im_star_dotProduct_mulVec_self v
        rw [RCLike.im_to_complex, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at him
        exact him.symm
    rw [Matrix.le_iff] at hle ⊢
    rw [show (4 : ℂ) • (1 : CMatrix (TC.Dat k)) - (C * C)ᵀ =
        ((4 : ℂ) • (1 : CMatrix (TC.Dat k)) - C * C)ᵀ by
      simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]]
    exact hle.transpose
  have havg_le : avg (C * C) ≤ (4 : ℂ) := by
    have hre : (avg (C * C)).re ≤ 4 := by
      haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
      rw [avg, TC.card_dat, Complex.div_natCast_re, Matrix.trace, Complex.re_sum]
      have hterm : ∀ x : TC.Dat k, ((C * C) x x).re ≤ 4 := fun x => by
        let ex : TC.Dat k → ℂ := Pi.single x 1
        have hq : (star ex ⬝ᵥ ((C * C) *ᵥ ex)).re = ((C * C) x x).re := by
          simp [ex, dotProduct, Matrix.mulVec, Pi.single_apply]
        have hsq : (star ex ⬝ᵥ ((C * C) *ᵥ ex)).re = ∑ y, ‖(C *ᵥ ex) y‖ ^ 2 := by
          rw [TC.sum_norm_sq_mulVec_eq, hC.eq]
        rw [← hq, hsq]
        refine (TC.sum_norm_sq_mulVec_le C ex).trans ?_
        have he1 : ∑ y, ‖ex y‖ ^ 2 = 1 := by
          simp [ex, Pi.single_apply, apply_ite norm]
        rw [he1, mul_one]; nlinarith [norm_nonneg C]
      have hsum : ∑ x : TC.Dat k, ((C * C) x x).re ≤ 4 * (2 : ℝ) ^ k := by
        calc ∑ x : TC.Dat k, ((C * C) x x).re ≤ ∑ _x : TC.Dat k, (4 : ℝ) :=
              Finset.sum_le_sum fun x _ => hterm x
          _ = 4 * (2 : ℝ) ^ k := by
              rw [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul]; push_cast; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ hpos]; exact hsum
    have him : (avg (C * C)).im = 0 := by
      have hCC_psd : (C * C).PosSemidef := by
        have : C * C = Cᴴ * C := by rw [hC.eq]
        rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self C
      rw [avg, TC.card_dat, Complex.div_natCast_im, Matrix.trace, Complex.im_sum]
      refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun x _ => ?_))
      have hx := hCC_psd.isHermitian.im_star_dotProduct_mulVec_self (Pi.single x 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply, RCLike.im_to_complex] using hx
    exact Complex.le_def.2 ⟨by simpa using hre, by simpa using him⟩
  have hRHS : av₂ ((24 : ℂ) • (X + Y)) ≤ ((576 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
    have hlin : av₂ ((24 : ℂ) • (X + Y)) = (24 : ℂ) • (av₂ X + av₂ Y) := by
      ext a' a; simp only [av₂, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hlin, hX_av, hY_av]
    have hsc : (0 : ℂ) ≤ ((c / (4 : ℝ) ^ k : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
    have hsum_le : av₂ X + av₂ Y ≤ ((24 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
      have h1' : ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • (C * C)ᵀ ≤
          ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • ((4 : ℂ) • (1 : CMatrix (TC.Dat k))) := by
        rw [Matrix.le_iff] at hCC_le ⊢
        rw [← smul_sub]; exact hCC_le.smul hsc
      have h2' : ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • (avg (C * C) • (1 : CMatrix (TC.Dat k))) ≤
          ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • ((4 : ℂ) • (1 : CMatrix (TC.Dat k))) := by
        rw [Matrix.le_iff, ← smul_sub, ← sub_smul]
        exact (Matrix.PosSemidef.one.smul (sub_nonneg.2 havg_le)).smul hsc
      have hc_le : 8 * c / (4 : ℝ) ^ k ≤ 24 / (4 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h3' : ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • ((4 : ℂ) • (1 : CMatrix (TC.Dat k))) +
            ((c / (4 : ℝ) ^ k : ℝ) : ℂ) • ((4 : ℂ) • (1 : CMatrix (TC.Dat k))) ≤
          ((24 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
        rw [Matrix.le_iff, smul_smul, ← add_smul, ← sub_smul]
        refine Matrix.PosSemidef.one.smul ?_
        have : ((24 / (4 : ℝ) ^ k : ℝ) : ℂ) -
            (((c / (4 : ℝ) ^ k : ℝ) : ℂ) * 4 + ((c / (4 : ℝ) ^ k : ℝ) : ℂ) * 4) =
            ((24 / (4 : ℝ) ^ k - 8 * c / (4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact Complex.zero_le_real.2 (sub_nonneg.2 hc_le)
      have heq_add := add_le_add h1' h2'
      rw [hX_av, hY_av]
      exact heq_add.trans h3'
    rw [← hX_av, ← hY_av]
    have hmul : (24 : ℂ) • (av₂ X + av₂ Y) ≤
        (24 : ℂ) • (((24 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))) := by
      rw [Matrix.le_iff] at hsum_le ⊢
      rw [← smul_sub]
      exact hsum_le.smul (Complex.zero_le_real.2 (by norm_num : (0 : ℝ) ≤ 24))
    refine hmul.trans_eq ?_
    rw [smul_smul]; congr 1; push_cast; ring
  exact h1.trans hRHS

private theorem sum_norm_sq_pauli_sum {k : ℕ} (v : LC.PIdx k → ℂ) :
    let A : CMatrix (TC.Dat k) := ∑ L : LC.PIdx k, v L • LC.pauli L
    ∑ p : TC.Dat k × TC.Dat k, ‖A p.1 p.2‖ ^ 2 = (2 : ℝ) ^ k * ∑ L : LC.PIdx k, ‖v L‖ ^ 2 := by
  intro A
  have htr : ∑ p : TC.Dat k × TC.Dat k, ‖A p.1 p.2‖ ^ 2 = ((Aᴴ * A).trace).re := by
    rw [Fintype.sum_prod_type_right, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [htr]
  simp only [A, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]
  rw [Complex.re_sum]
  have hterm : ∀ L₂ : LC.PIdx k,
      (∑ L₁ : LC.PIdx k, v L₂ * (star (v L₁) * ((LC.pauli L₁)ᴴ * LC.pauli L₂).trace)).re =
        (2 : ℝ) ^ k * ‖v L₂‖ ^ 2 := fun L₂ => by
    rw [Finset.sum_eq_single L₂]
    · rw [(LC.pauli_isHermitian L₂).eq, LC.trace_pauli_mul, if_pos rfl,
        show v L₂ * (star (v L₂) * (2 ^ k : ℂ)) = (2 ^ k : ℂ) * (v L₂ * star (v L₂)) by ring,
        show (2 ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    · intro L₁ _ hne
      rw [(LC.pauli_isHermitian L₁).eq, LC.trace_pauli_mul, if_neg hne, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun L₂ _ => hterm L₂, ← Finset.mul_sum]

private theorem sum_norm_sq_entry_mul_left {k : ℕ} (R M : CMatrix (TC.Dat k)) :
    ∑ p : TC.Dat k × TC.Dat k, ‖(R * M) p.1 p.2‖ ^ 2 ≤
      ‖R‖ ^ 2 * ∑ p : TC.Dat k × TC.Dat k, ‖M p.1 p.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := TC.sum_norm_sq_mulVec_le R (fun i => M i j)
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

private theorem sum_norm_sq_entry_conj {k : ℕ} (N : CMatrix (TC.Dat k)) :
    ∑ p : TC.Dat k × TC.Dat k, ‖N p.1 p.2‖ ^ 2 =
      ∑ p : TC.Dat k × TC.Dat k, ‖Nᴴ p.1 p.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [Matrix.conjTranspose_apply]

private theorem sum_norm_sq_entry_mul_right_of_bound {k : ℕ} (M R : CMatrix (TC.Dat k))
    {C : ℝ} (hC0 : 0 ≤ C) (hR : ∀ w : TC.Dat k → ℂ, ∑ i, ‖(R *ᵥ w) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖w i‖ ^ 2) :
    ∑ p : TC.Dat k × TC.Dat k, ‖(M * R) p.1 p.2‖ ^ 2 ≤
      C ^ 2 * ∑ p : TC.Dat k × TC.Dat k, ‖M p.1 p.2‖ ^ 2 := by
  have hcol_adj : ∀ w : TC.Dat k → ℂ, ∑ i, ‖(Rᴴ *ᵥ w) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖w i‖ ^ 2 := fun w => by
    let x : TC.Dat k → ℂ := Rᴴ *ᵥ w
    let Sx : ℝ := ∑ i, ‖x i‖ ^ 2
    let Sw : ℝ := ∑ i, ‖w i‖ ^ 2
    have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSw : 0 ≤ Sw := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : star x ⬝ᵥ x = star (R *ᵥ x) ⬝ᵥ w := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, x, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => by ring
    have heq : Sx = (star (R *ᵥ x) ⬝ᵥ w).re := by
      have hself : Sx = (star x ⬝ᵥ x).re := by
        simp only [Sx, dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hself, h1]
    have hcs : Sx ≤ Real.sqrt (∑ i, ‖(R *ᵥ x) i‖ ^ 2) * Real.sqrt Sw := by
      rw [heq]
      calc (star (R *ᵥ x) ⬝ᵥ w).re
          ≤ ‖star (R *ᵥ x) ⬝ᵥ w‖ := Complex.re_le_norm _
        _ ≤ ∑ i, ‖star ((R *ᵥ x) i) * w i‖ := norm_sum_le _ _
        _ = ∑ i, ‖(R *ᵥ x) i‖ * ‖w i‖ := Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ i, ‖(R *ᵥ x) i‖ ^ 2) * Real.sqrt Sw :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    have hRx : Real.sqrt (∑ i, ‖(R *ᵥ x) i‖ ^ 2) ≤ C * Real.sqrt Sx := by
      rw [← Real.sqrt_sq hC0, ← Real.sqrt_mul (sq_nonneg C)]
      exact Real.sqrt_le_sqrt (hR x)
    have hprod : Sx ≤ C * Real.sqrt Sx * Real.sqrt Sw :=
      hcs.trans (mul_le_mul_of_nonneg_right hRx (Real.sqrt_nonneg _))
    by_cases hz : Sx = 0
    · change Sx ≤ C ^ 2 * Sw; rw [hz]; positivity
    · have hpos : 0 < Real.sqrt Sx := Real.sqrt_pos.2 (lt_of_le_of_ne hSx (Ne.symm hz))
      have hrt : Real.sqrt Sx ≤ C * Real.sqrt Sw := by
        have hsq : Real.sqrt Sx * Real.sqrt Sx = Sx := Real.mul_self_sqrt hSx
        nlinarith
      have hsq := pow_le_pow_left₀ hpos.le hrt 2
      rw [Real.sq_sqrt hSx, mul_pow, Real.sq_sqrt hSw] at hsq
      exact hsq
  rw [sum_norm_sq_entry_conj (M * R), sum_norm_sq_entry_conj M, Matrix.conjTranspose_mul,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcol_adj (fun i => Mᴴ i j)

private theorem sum_norm_sq_entry_mul_left_of_bound {k : ℕ} (R M : CMatrix (TC.Dat k))
    {C : ℝ} (hR : ∀ w : TC.Dat k → ℂ, ∑ i, ‖(R *ᵥ w) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖w i‖ ^ 2) :
    ∑ p : TC.Dat k × TC.Dat k, ‖(R * M) p.1 p.2‖ ^ 2 ≤
      C ^ 2 * ∑ p : TC.Dat k × TC.Dat k, ‖M p.1 p.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hR (fun i => M i j)

set_option maxHeartbeats 800000 in
private theorem hs_gram_Ds_le_aux {k : ℕ} {α : Type*} [Fintype α] (R : CMatrix (TC.Dat k))
    (v : LC.PIdx k → α → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hR : ∀ w : TC.Dat k → ℂ, ∑ i, ‖(R *ᵥ w) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖w i‖ ^ 2) :
    ((2 : ℝ) ^ k)⁻¹ * ∑ p : TC.Dat k × TC.Dat k, ∑ r : α,
        ‖∑ L : LC.PIdx k, (R * LC.pauli L * R) p.1 p.2 * v L r‖ ^ 2 ≤
      C ^ 4 * ∑ L : LC.PIdx k, ∑ r : α, ‖v L r‖ ^ 2 := by
  have hL : ∑ p : TC.Dat k × TC.Dat k, ∑ r : α,
        ‖∑ L : LC.PIdx k, (R * LC.pauli L * R) p.1 p.2 * v L r‖ ^ 2 =
      ∑ r : α, ∑ p : TC.Dat k × TC.Dat k,
        ‖∑ L : LC.PIdx k, (R * LC.pauli L * R) p.1 p.2 * v L r‖ ^ 2 := Finset.sum_comm
  have hR' : ∑ L : LC.PIdx k, ∑ r : α, ‖v L r‖ ^ 2 =
      ∑ r : α, ∑ L : LC.PIdx k, ‖v L r‖ ^ 2 := Finset.sum_comm
  rw [hL, hR', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hstep : ∀ (A : CMatrix (TC.Dat k)),
      ∑ p : TC.Dat k × TC.Dat k, ‖(R * A * R) p.1 p.2‖ ^ 2 ≤
        C ^ 4 * ∑ p : TC.Dat k × TC.Dat k, ‖A p.1 p.2‖ ^ 2 := fun A => by
    have h1 := sum_norm_sq_entry_mul_left_of_bound R (A * R) hR
    have h2 := sum_norm_sq_entry_mul_right_of_bound A R hC0 hR
    have hassoc : R * A * R = R * (A * R) := Matrix.mul_assoc R A R
    rw [hassoc]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg C)).trans_eq (by ring))
  have hRAR : ∀ (f : LC.PIdx k → ℂ) (p : TC.Dat k × TC.Dat k),
      ∑ L : LC.PIdx k, (R * LC.pauli L * R) p.1 p.2 * f L =
        (R * (∑ L : LC.PIdx k, f L • LC.pauli L) * R) p.1 p.2 := fun f p => by
    have hm1 : R * (∑ L : LC.PIdx k, f L • LC.pauli L) =
        ∑ L : LC.PIdx k, f L • (R * LC.pauli L) := by
      rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun L _ => Matrix.mul_smul R (f L) (LC.pauli L)
    have hm2 : (∑ L : LC.PIdx k, f L • (R * LC.pauli L)) * R =
        ∑ L : LC.PIdx k, f L • (R * LC.pauli L * R) := by
      rw [Matrix.sum_mul]; exact Finset.sum_congr rfl fun L _ => Matrix.smul_mul (f L) (R * LC.pauli L) R
    rw [hm1, hm2, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun L _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hsum_eq : ∑ p : TC.Dat k × TC.Dat k,
        ‖∑ L : LC.PIdx k, (R * LC.pauli L * R) p.1 p.2 * v L r‖ ^ 2 =
      ∑ p : TC.Dat k × TC.Dat k, ‖(R * (∑ L : LC.PIdx k, v L r • LC.pauli L) * R) p.1 p.2‖ ^ 2 :=
    Finset.sum_congr rfl fun p _ => by rw [hRAR (fun L => v L r) p]
  let M : CMatrix (TC.Dat k) := ∑ L : LC.PIdx k, v L r • LC.pauli L
  have hhs : ∑ p : TC.Dat k × TC.Dat k, ‖M p.1 p.2‖ ^ 2 = (2 : ℝ) ^ k * ∑ L : LC.PIdx k, ‖v L r‖ ^ 2 :=
    sum_norm_sq_pauli_sum (fun L => v L r)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [hsum_eq]
  have hstepM : ∑ p : TC.Dat k × TC.Dat k, ‖(R * M * R) p.1 p.2‖ ^ 2 ≤
      C ^ 4 * ((2 : ℝ) ^ k * ∑ L : LC.PIdx k, ‖v L r‖ ^ 2) :=
    (hstep M).trans_eq (by rw [hhs])
  exact (mul_le_mul_of_nonneg_left hstepM (inv_nonneg.2 h2pos.le)).trans_eq (by
    rw [show ((2 : ℝ) ^ k)⁻¹ * (C ^ 4 * ((2 : ℝ) ^ k * ∑ L, ‖v L r‖ ^ 2)) =
      (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k) * (C ^ 4 * ∑ L, ‖v L r‖ ^ 2) by ring,
      inv_mul_cancel₀ h2pos.ne', one_mul])

theorem hs_gram_Ds_le {α : Type*} [Fintype α] (R : CMatrix (TC.Dat k))
    (v : LC.PIdx k → α → ℂ) :
    ((2 : ℝ) ^ k)⁻¹ * ∑ p : TC.Dat k × TC.Dat k, ∑ r : α,
        ‖∑ L : LC.PIdx k, (R * LC.pauli L * R) p.1 p.2 * v L r‖ ^ 2 ≤
      ‖R‖ ^ 4 * ∑ L : LC.PIdx k, ∑ r : α, ‖v L r‖ ^ 2 :=
  hs_gram_Ds_le_aux R v (norm_nonneg R) (TC.sum_norm_sq_mulVec_le R)

end LocalBounds

/-! ### Self-contained coherent-sum helper bounds (`LAppDerivGAAux`, no clash with `LAppSumChi`) -/

namespace LAppDerivGAAux

variable {k D : ℕ}

/-! #### Shared tail-cancellation, support, and `A`-sign-orthogonality helpers -/

section SharedHelpers

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

theorem liftRunRE_commute_midOp (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) (j : Fin P.L) :
    Commute (liftRunRE P X) (LC.midOp P R LA LB j) := by
  show liftRunRE P X * LC.midOp P R LA LB j = LC.midOp P R LA LB j * liftRunRE P X
  simp [liftRunRE, LC.midOp, ← Matrix.mul_kronecker_mul]

theorem liftRE_mul_postOp (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P X * LC.postOp P R LA LB = LC.postOp P R LA LB * liftRunRE P X := by
  simp [liftRE, liftRunRE, LC.postOp, ← Matrix.mul_kronecker_mul]

theorem liftRE_mul_eq {R : Type} [Fintype R] {LA LB : Type} [Fintype LA] [Fintype LB]
    (P : TC.Protocol D In Out) (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (X * Y) = liftRE P X * liftRE P Y := by
  simp [liftRE, ← Matrix.mul_kronecker_mul]

theorem liftRunRE_mul_eq {R : Type} [Fintype R] {LA LB : Type} [Fintype LA] [Fintype LB]
    (P : TC.Protocol D In Out) (X Y : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRunRE P (X * Y) = liftRunRE P X * liftRunRE P Y := by
  simp [liftRunRE, ← Matrix.mul_kronecker_mul]

theorem liftRE_one_eq {R : Type} [DecidableEq R] {LA LB : Type} [DecidableEq LA] [DecidableEq LB]
    (P : TC.Protocol D In Out) :
    liftRE P (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 1 := by
  simp [liftRE]

theorem liftRunRE_one_eq {R : Type} [DecidableEq R] {LA LB : Type} [DecidableEq LA] [DecidableEq LB]
    (P : TC.Protocol D In Out) :
    liftRunRE P (1 : CMatrix (R × TC.Env P.L (LA ⊕ LB))) = 1 := by
  simp [liftRunRE]

theorem liftRE_smul_eq {R : Type} {LA LB : Type}
    (P : TC.Protocol D In Out) (c : ℂ) (X : CMatrix (R × TC.Env P.L (LA ⊕ LB))) :
    liftRE P (c • X) = c • liftRE P X := by
  simp [liftRE, Matrix.kronecker_smul]

theorem suppLERE_mono {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab]
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t₁ X) :
    SuppLERE t₂ X := fun r r' κ κ' => by
  rw [hX r r' κ κ']
  by_cases h₂ : ∀ j : Fin L, t₂ + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos h₂]
    conv_rhs => rw [hX]
    by_cases h₁ : ∀ j : Fin L, t₁ + 1 ≤ (j : ℕ) → κ j = κ' j
    · rw [if_pos h₁, if_pos]
      · congr 1
        · refine Prod.ext rfl (funext fun j => ?_)
          by_cases hj : (j : ℕ) < t₁ + 1
          · simp [hj, Nat.lt_of_lt_of_le hj (Nat.add_le_add_right h 1)]
          · simp [hj]
        · refine Prod.ext rfl (funext fun j => ?_)
          by_cases hj : (j : ℕ) < t₁ + 1
          · simp [hj, Nat.lt_of_lt_of_le hj (Nat.add_le_add_right h 1)]
          · simp [hj]
      · intro j hj
        by_cases hj2 : (j : ℕ) < t₂ + 1
        · simp [hj2, h₁ j hj]
        · simp [hj2]
    · rw [if_neg h₁, if_neg]
      intro hall; apply h₁; intro j hj
      by_cases hj2 : (j : ℕ) < t₂ + 1
      · simpa [hj2] using hall j hj
      · exact h₂ j (Nat.le_of_not_lt hj2)
  · rw [if_neg h₂, if_neg]
    intro hall; apply h₂; intro j hj
    exact hall j (le_trans (Nat.add_le_add_right h 1) hj)

private theorem envRegOpRE_conjTranspose {L k : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (j : Fin L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    (envRegOpRE (R := R) j M)ᴴ = envRegOpRE j Mᴴ := by
  ext ⟨r', e'⟩ ⟨r, e⟩
  simp only [Matrix.conjTranspose_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases hr : r' = r
  · subst hr
    by_cases he : Function.update e' j none = Function.update e j none
    · rw [if_pos rfl, if_pos he.symm, one_mul, one_mul, if_pos he]
    · rw [if_pos rfl, if_neg (fun h => he h.symm), one_mul, one_mul, if_neg he, star_zero]
  · rw [if_neg (Ne.symm hr), if_neg hr, zero_mul, zero_mul, star_zero]

theorem suppLERE_envRegOpRE {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type} [DecidableEq Lab]
    (t : Fin L) (M : CMatrix (Option Lab)) :
    SuppLERE (t : ℕ) (envRegOpRE (R := R) t M) := fun r r' κ κ' => by
  simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  have ht_lt : (t : ℕ) < (t : ℕ) + 1 := Nat.lt_succ_self _
  by_cases hgt : ∀ j : Fin L, (t : ℕ) + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt]
    simp only [if_pos ht_lt]
    congr 1; refine if_congr ?_ rfl rfl
    simp only [funext_iff]
    constructor
    · intro hall j
      by_cases hjt : j = t
      · subst hjt; simp
      · by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_pos hlt, if_pos hlt]
          simpa [Function.update_of_ne hjt] using hall j
        · rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_neg hlt, if_neg hlt]
    · intro hall j
      by_cases hjt : j = t
      · subst hjt; simp
      · by_cases hlt : (j : ℕ) < (t : ℕ) + 1
        · have hj := hall j
          rw [Function.update_of_ne hjt, Function.update_of_ne hjt, if_pos hlt, if_pos hlt] at hj
          rw [Function.update_of_ne hjt, Function.update_of_ne hjt]; exact hj
        · simpa [Function.update_of_ne hjt] using hgt j (Nat.le_of_not_lt hlt)
  · rw [if_neg hgt]
    by_cases hrr : r = r'
    · subst hrr; simp only [if_true, one_mul]
      refine if_neg fun hall => hgt fun j hj => ?_
      have hjt : j ≠ t := fun he => by subst he; omega
      simpa [Function.update_of_ne hjt] using congrFun hall j
    · simp [hrr]

theorem suppLERE_one {R : Type} [DecidableEq R] {L : ℕ} {Lab : Type} [DecidableEq Lab] (t : ℕ) :
    SuppLERE t (1 : CMatrix (R × TC.Env L Lab)) := fun r r' κ κ' => by
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hgt : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    constructor
    · intro he; funext j; by_cases hj : (j : ℕ) < t + 1 <;> simp [hj, he]
    · intro he; funext j
      by_cases hj : (j : ℕ) < t + 1
      · simpa [hj] using congrFun he j
      · exact hgt j (Nat.le_of_not_lt hj)
  · rw [if_neg hgt, if_neg]
    rintro ⟨_, he⟩; exact hgt fun j _ => congrFun he j

theorem suppLERE_mul {R : Type} [Fintype R] {L : ℕ} {Lab : Type} [Fintype Lab]
    [DecidableEq Lab] {t : ℕ} {X Y : CMatrix (R × TC.Env L Lab)}
    (hX : SuppLERE t X) (hY : SuppLERE t Y) : SuppLERE t (X * Y) := fun r r' κ κ' => by
  let split : (R × TC.Env L Lab) ≃
      (R × ({j : Fin L // (j : ℕ) < t + 1} → Option Lab)) ×
        ({j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab) :=
    { toFun := fun p => ((p.1, fun j => p.2 j.1), fun j => p.2 j.1)
      invFun := fun q => (q.1.1, fun j =>
        if h : (j : ℕ) < t + 1 then q.1.2 ⟨j, h⟩ else q.2 ⟨j, Nat.le_of_not_lt h⟩)
      left_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun j => by
        by_cases h : (j : ℕ) < t + 1 <;> simp [h])
      right_inv := fun ⟨⟨a, f₁⟩, f₂⟩ =>
        Prod.ext (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [hj]))
          (funext fun ⟨j, hj⟩ => by simp [Nat.not_lt_of_ge hj]) }
  let trunc : TC.Env L Lab → TC.Env L Lab := fun e j => if (j : ℕ) < t + 1 then e j else none
  have hL : (X * Y) (r, κ) (r', κ') =
      ∑ a : R × ({j : Fin L // (j : ℕ) < t + 1} → Option Lab),
        ∑ b : {j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab,
          X (r, κ) (split.symm (a, b)) * Y (split.symm (a, b)) (r', κ') := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
  have hR : (X * Y) (r, trunc κ) (r', trunc κ') =
      ∑ a : R × ({j : Fin L // (j : ℕ) < t + 1} → Option Lab),
        ∑ b : {j : Fin L // t + 1 ≤ (j : ℕ)} → Option Lab,
          X (r, trunc κ) (split.symm (a, b)) * Y (split.symm (a, b)) (r', trunc κ') := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
  have htrunc_symm : ∀ a b, trunc (split.symm (a, b)).2 = trunc (split.symm (a, fun _ => none)).2 :=
    fun a b => funext fun j => by
      dsimp only [trunc, split, Equiv.coe_fn_symm_mk]
      by_cases hj : (j : ℕ) < t + 1 <;> simp [hj]
  by_cases hgt : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt, hL, hR]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (fun j : {j : Fin L // t + 1 ≤ (j : ℕ)} => κ j.1)]
    · rw [Finset.sum_eq_single (fun _ : {j : Fin L // t + 1 ≤ (j : ℕ)} => none)]
      · have hs1 : ∀ b, split.symm (a, b) = (a.1, (split.symm (a, b)).2) := fun _ => rfl
        rw [hs1, hs1, hX r a.1 κ _, hY a.1 r' _ κ', hX r a.1 (trunc κ) _, hY a.1 r' _ (trunc κ')]
        have h1 : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = (split.symm (a, fun j => κ j.1)).2 j :=
          fun j hj => by
            dsimp only [split, Equiv.coe_fn_symm_mk]
            rw [dif_neg (Nat.not_lt_of_ge hj)]
        have h2 : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (split.symm (a, fun j => κ j.1)).2 j = κ' j :=
          fun j hj => (h1 j hj).symm.trans (hgt j hj)
        have h3 : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → trunc κ j = (split.symm (a, fun _ => none)).2 j :=
          fun j hj => by
            dsimp only [trunc, split, Equiv.coe_fn_symm_mk]
            rw [if_neg (Nat.not_lt_of_ge hj), dif_neg (Nat.not_lt_of_ge hj)]
        have h4 : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (split.symm (a, fun _ => none)).2 j = trunc κ' j :=
          fun j hj => by
            dsimp only [trunc, split, Equiv.coe_fn_symm_mk]
            rw [dif_neg (Nat.not_lt_of_ge hj), if_neg (Nat.not_lt_of_ge hj)]
        have ht1 : (fun j : Fin L => if (j : ℕ) < t + 1 then trunc κ j else none) = trunc κ :=
          funext fun j => by dsimp only [trunc]; split_ifs <;> rfl
        have ht2 : (fun j : Fin L => if (j : ℕ) < t + 1 then trunc κ' j else none) = trunc κ' :=
          funext fun j => by dsimp only [trunc]; split_ifs <;> rfl
        have hmid_eq : (fun j : Fin L => if (j : ℕ) < t + 1 then (split.symm (a, fun j => κ j.1)).2 j else none) =
            (split.symm (a, fun _ => none)).2 :=
          funext fun j => by
            dsimp only [split, Equiv.coe_fn_symm_mk]
            by_cases hj : (j : ℕ) < t + 1 <;> simp [hj]
        have hmid_t : (fun j : Fin L => if (j : ℕ) < t + 1 then (split.symm (a, fun _ => none)).2 j else none) =
            (split.symm (a, fun _ => none)).2 :=
          funext fun j => by
            dsimp only [split, Equiv.coe_fn_symm_mk]
            by_cases hj : (j : ℕ) < t + 1 <;> simp [hj]
        have hL_eq : (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = (split.symm (a, fun j => κ j.1)).2 j then
              X (r, trunc κ) (a.1, fun j => if (j : ℕ) < t + 1 then (split.symm (a, fun j => κ j.1)).2 j else none) else 0) *
            (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (split.symm (a, fun j => κ j.1)).2 j = κ' j then
              Y (a.1, fun j => if (j : ℕ) < t + 1 then (split.symm (a, fun j => κ j.1)).2 j else none) (r', trunc κ') else 0) =
            X (r, trunc κ) (a.1, (split.symm (a, fun _ => none)).2) *
              Y (a.1, (split.symm (a, fun _ => none)).2) (r', trunc κ') := by
          rw [if_pos h1, if_pos h2, hmid_eq]
        have hR_eq : (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → trunc κ j = (split.symm (a, fun _ => none)).2 j then
              X (r, fun j => if (j : ℕ) < t + 1 then trunc κ j else none)
                (a.1, fun j => if (j : ℕ) < t + 1 then (split.symm (a, fun _ => none)).2 j else none) else 0) *
            (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (split.symm (a, fun _ => none)).2 j = trunc κ' j then
              Y (a.1, fun j => if (j : ℕ) < t + 1 then (split.symm (a, fun _ => none)).2 j else none)
                (r', fun j => if (j : ℕ) < t + 1 then trunc κ' j else none) else 0) =
            X (r, trunc κ) (a.1, (split.symm (a, fun _ => none)).2) *
              Y (a.1, (split.symm (a, fun _ => none)).2) (r', trunc κ') := by
          rw [if_pos h3, if_pos h4, ht1, ht2, hmid_t]
        have hL_eq' : (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = (split.symm (a, fun j => κ j.1)).2 j then
              X (r, trunc κ) (a.1, (split.symm (a, fun _ => none)).2) else 0) *
            (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (split.symm (a, fun j => κ j.1)).2 j = κ' j then
              Y (a.1, (split.symm (a, fun _ => none)).2) (r', trunc κ') else 0) =
            X (r, trunc κ) (a.1, (split.symm (a, fun _ => none)).2) *
              Y (a.1, (split.symm (a, fun _ => none)).2) (r', trunc κ') := by
          rw [if_pos h1, if_pos h2]
        have hR_eq' : (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → trunc κ j = (split.symm (a, fun _ => none)).2 j then
              X (r, trunc κ) (a.1, (split.symm (a, fun _ => none)).2) else 0) *
            (if ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (split.symm (a, fun _ => none)).2 j = trunc κ' j then
              Y (a.1, (split.symm (a, fun _ => none)).2) (r', trunc κ') else 0) =
            X (r, trunc κ) (a.1, (split.symm (a, fun _ => none)).2) *
              Y (a.1, (split.symm (a, fun _ => none)).2) (r', trunc κ') := by
          rw [if_pos h3, if_pos h4]
        have h1' : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = (a.1, (split.symm (a, fun j => κ j.1)).2).2 j := h1
        have h2' : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (a.1, (split.symm (a, fun j => κ j.1)).2).2 j = κ' j := h2
        have h1t : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → trunc κ j =
            if (j : ℕ) < t + 1 then (a.1, (split.symm (a, fun j => κ j.1)).2).2 j else none := by
          intro j hj; dsimp only [trunc]; rw [if_neg (Nat.not_lt_of_ge hj), if_neg (Nat.not_lt_of_ge hj)]
        have h2t : ∀ j : Fin L, t + 1 ≤ (j : ℕ) →
            (if (j : ℕ) < t + 1 then (a.1, (split.symm (a, fun j => κ j.1)).2).2 j else none) = trunc κ' j := by
          intro j hj; dsimp only [trunc]; rw [if_neg (Nat.not_lt_of_ge hj), if_neg (Nat.not_lt_of_ge hj)]
        have h3t : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → trunc κ j = (a.1, (split.symm (a, fun _ => none)).2).2 j := h3
        have h4t : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → (a.1, (split.symm (a, fun _ => none)).2).2 j = trunc κ' j := h4
        have hmid2 : (fun j : Fin L => if (j : ℕ) < t + 1 then
            (if (j : ℕ) < t + 1 then (a.1, (split.symm (a, fun j => κ j.1)).2).2 j else none) else none) =
            (split.symm (a, fun _ => none)).2 := by
          funext j; dsimp only [split, Equiv.coe_fn_symm_mk]
          by_cases hj : (j : ℕ) < t + 1 <;> simp [hj]
        have hsplit_eta : split.symm (a, fun _ => none) = (a.1, (split.symm (a, fun _ => none)).2) := rfl
        have hL_f' := hX r a.1 κ (split.symm (a, fun j => κ j.1)).2
        have hY_f' := hY a.1 r' (split.symm (a, fun j => κ j.1)).2 κ'
        simp only [if_pos h1', if_pos h2', if_pos h1t, if_pos h2t, if_pos h3t, if_pos h4t,
          ht1, ht2, hmid2, hmid_t]
        rfl
      · intro b _ hb
        have hne : ¬ (∀ j : Fin L, t + 1 ≤ (j : ℕ) → trunc κ j = (split.symm (a, b)).2 j) := by
          intro hall; apply hb; funext ⟨j, hj⟩
          have := hall j hj
          dsimp only [trunc, split, Equiv.coe_fn_symm_mk] at this
          rw [if_neg (Nat.not_lt_of_ge hj), dif_neg (Nat.not_lt_of_ge hj)] at this
          exact this.symm
        change X (r, trunc κ) (a.1, (split.symm (a, b)).2) * _ = 0
        rw [hX r a.1 (trunc κ) _, if_neg hne, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      have hne : ¬ (∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = (split.symm (a, b)).2 j) := by
        intro hall; apply hb; funext ⟨j, hj⟩
        have := hall j hj; dsimp only [split, Equiv.coe_fn_symm_mk] at this
        rw [dif_neg (Nat.not_lt_of_ge hj)] at this; exact this.symm
      change X (r, κ) (a.1, (split.symm (a, b)).2) * _ = 0
      rw [hX r a.1 κ _, if_neg hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hgt, hL]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    change X (r, κ) (a.1, (split.symm (a, b)).2) * Y (a.1, (split.symm (a, b)).2) (r', κ') = 0
    rw [hX r a.1 κ _, hY a.1 r' _ κ']
    by_cases h1 : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = (split.symm (a, b)).2 j
    · rw [if_pos h1, if_neg (fun h2 => hgt fun j hj => (h1 j hj).trans (h2 j hj)), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem suppLERE_sum {ι : Type*} {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    (s : Finset ι) {f : ι → CMatrix (R × TC.Env L Lab)}
    (hf : ∀ i ∈ s, SuppLERE t (f i)) : SuppLERE t (∑ i ∈ s, f i) := fun r r' κ κ' => by
  classical
  simp only [Matrix.sum_apply]
  by_cases hgt : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt]
    exact Finset.sum_congr rfl fun i hi => by rw [hf i hi r r' κ κ', if_pos hgt]
  · rw [if_neg hgt]
    exact Finset.sum_eq_zero fun i hi => by rw [hf i hi r r' κ κ', if_neg hgt]

theorem suppLERE_smul {R : Type} {L : ℕ} {Lab : Type} [DecidableEq Lab] {t : ℕ}
    (c : ℂ) {X : CMatrix (R × TC.Env L Lab)} (hX : SuppLERE t X) : SuppLERE t (c • X) :=
  fun r r' κ κ' => by
    simp only [Matrix.smul_apply, smul_eq_mul, hX r r' κ κ']
    split_ifs <;> simp

theorem suppLERE_commute_envRegOp_gt (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R] {t : ℕ} {j : Fin P.L} (hj : t < (j : ℕ))
    {X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : SuppLERE t X)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (liftRunRE P X) (envRegOp (X := Fin D × P.Mem) (R := R) j M) := by
  have hjt : t + 1 ≤ (j : ℕ) := hj
  let trunc : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
    fun e i => if (i : ℕ) < t + 1 then e i else none
  have htrunc_upd : ∀ e c, trunc (Function.update e j c) = trunc e := fun e c => funext fun i => by
    by_cases hij : i = j
    · subst hij; dsimp only [trunc]; rw [Function.update_self, if_neg (Nat.not_lt_of_ge hjt),
        if_neg (Nat.not_lt_of_ge hjt)]
    · dsimp only [trunc]; rw [Function.update_of_ne hij]
  show liftRunRE P X * envRegOp j M = envRegOp j M * liftRunRE P X
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [Matrix.mul_apply, liftRunRE_apply, envRegOp_apply]
  by_cases hx : x' = x
  · subst hx
    have hL : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        (if x' = ω1.1 then X (r', e') ω1.2 else 0) *
        (if ω1.1 = x' ∧ ω1.2.1 = r ∧ Function.update ω1.2.2 j none = Function.update e j none
         then M (ω1.2.2 j) (e j) else 0) =
        if ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i then
          X (r', trunc e') (r, trunc e) * M (e' j) (e j)
        else 0 := by
      rw [Finset.sum_eq_single (x', r, Function.update e j (e' j))]
      · dsimp only
        rw [if_pos rfl, if_pos ⟨rfl, rfl, by rw [Function.update_idem]⟩, Function.update_self,
          hX r' r e' (Function.update e j (e' j))]
        by_cases hgt : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i
        · have hall : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e' i = Function.update e j (e' j) i :=
            fun i hi => by
              by_cases hij : i = j
              · rw [hij, Function.update_self]
              · rw [Function.update_of_ne hij]; exact hgt i hi hij
          rw [if_pos hall, if_pos hgt]
          exact congrArg (· * _) (congrArg (fun a => X (r', trunc e') (r, a)) (htrunc_upd e (e' j)))
        · have hne : ¬ (∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e' i = Function.update e j (e' j) i) :=
            fun hall => hgt fun i hi hij => by
              simpa [Function.update_of_ne hij] using hall i hi
          rw [if_neg hne, if_neg hgt, zero_mul]
      · intro ⟨x1, r1, e1⟩ _ hne
        split_ifs with h1 h2
        · subst h1; rcases h2 with ⟨_, rfl, hu1⟩
          by_cases hgt : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e' i = e1 i
          · exfalso; apply hne
            refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
            by_cases hij : i = j
            · subst hij; dsimp only; rw [Function.update_self]; exact (hgt i hjt).symm
            · dsimp only; rw [Function.update_of_ne hij]
              have := congrFun hu1 i; simpa [Function.update_of_ne hij] using this
          · rw [hX r' r1 e' e1, if_neg hgt, zero_mul]
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        (if x' = ω1.1 ∧ r' = ω1.2.1 ∧ Function.update e' j none = Function.update ω1.2.2 j none
         then M (e' j) (ω1.2.2 j) else 0) *
        (if ω1.1 = x' then X ω1.2 (r, e) else 0) =
        if ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i then
          M (e' j) (e j) * X (r', trunc e') (r, trunc e)
        else 0 := by
      rw [Finset.sum_eq_single (x', r', Function.update e' j (e j))]
      · dsimp only
        rw [if_pos ⟨rfl, rfl, by rw [Function.update_idem]⟩, if_pos rfl, Function.update_self,
          hX r' r (Function.update e' j (e j)) e]
        by_cases hgt : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i
        · have hall : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → Function.update e' j (e j) i = e i :=
            fun i hi => by
              by_cases hij : i = j
              · rw [hij, Function.update_self]
              · rw [Function.update_of_ne hij]; exact hgt i hi hij
          rw [if_pos hall, if_pos hgt]
          exact congrArg (_ * ·) (congrArg (fun a => X (r', a) (r, trunc e)) (htrunc_upd e' (e j)))
        · have hne : ¬ (∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → Function.update e' j (e j) i = e i) :=
            fun hall => hgt fun i hi hij => by
              simpa [Function.update_of_ne hij] using hall i hi
          rw [if_neg hne, if_neg hgt, mul_zero]
      · intro ⟨x1, r1, e1⟩ _ hne
        split_ifs with h1 h2
        · subst h2; rcases h1 with ⟨_, rfl, hu1⟩
          by_cases hgt : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e1 i = e i
          · exfalso; apply hne
            refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
            by_cases hij : i = j
            · subst hij; dsimp only; rw [Function.update_self]; exact hgt i hjt
            · dsimp only; rw [Function.update_of_ne hij]
              have := congrFun hu1 i; simpa [Function.update_of_ne hij] using this.symm
          · rw [hX r' r e1 e, if_neg hgt, mul_zero]
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    split_ifs <;> ring
  · rw [Finset.sum_eq_zero fun ω1 _ => ?_, Finset.sum_eq_zero fun ω1 _ => ?_]
    · split_ifs with h1 h2
      · exact (hx (h1.1.trans h2)).elim
      · simp
      · simp
      · simp
    · split_ifs with h1 h2
      · exact (hx (h1.trans h2.1)).elim
      · simp
      · simp
      · simp

theorem suppLERE_commute_slotOp_gt (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R]
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {t : ℕ} {j : Fin P.L} (hj : t < (j : ℕ))
    {X : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))} (hX : SuppLERE t X) :
    Commute (liftRunRE P X) (LC.slotOp P R VA VB j) := by
  have hjt : t + 1 ≤ (j : ℕ) := hj
  let trunc : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) :=
    fun e i => if (i : ℕ) < t + 1 then e i else none
  have htrunc_upd : ∀ e c, trunc (Function.update e j c) = trunc e := fun e c => funext fun i => by
    by_cases hij : i = j
    · subst hij; dsimp only [trunc]; rw [Function.update_self, if_neg (Nat.not_lt_of_ge hjt),
        if_neg (Nat.not_lt_of_ge hjt)]
    · dsimp only [trunc]; rw [Function.update_of_ne hij]
  show liftRunRE P X * LC.slotOp P R VA VB j = LC.slotOp P R VA VB j * liftRunRE P X
  ext ⟨⟨d', m'⟩, r', e'⟩ ⟨⟨d, m⟩, r, e⟩
  simp only [Matrix.mul_apply, liftRunRE_apply, LC.slotOp_apply]
  by_cases hm : m' = m
  · subst hm
    have hL : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        (if (d', m') = ω1.1 then X (r', e') ω1.2 else 0) *
        (if ω1.1.2 = m' ∧ ω1.2.1 = r ∧ Function.update ω1.2.2 j none = e
         then (ω1.2.2 j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l ω1.1.1 d)
         else 0) =
        if e j = none ∧ ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i then
          X (r', trunc e') (r, trunc e) *
            (e' j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l d' d)
        else 0 := by
      rw [Finset.sum_eq_single ((d', m'), r, Function.update e j (e' j))]
      · simp only [if_true, Function.update_idem, Function.update_self, true_and]
        by_cases hej : e j = none
        · have hupd : Function.update e j none = e := by rw [← hej, Function.update_eq_self]
          rw [if_pos hupd, hX r' r e' _]
          by_cases hgt : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i
          · have hall : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e' i = Function.update e j (e' j) i :=
              fun i hi => by
                by_cases hij : i = j
                · rw [hij, Function.update_self]
                · rw [Function.update_of_ne hij]; exact hgt i hi hij
            rw [if_pos hall, if_pos ⟨hej, hgt⟩]
            exact congrArg (· * _) (congrArg (fun a => X (r', trunc e') (r, a)) (htrunc_upd e (e' j)))
          · rw [if_neg (fun hall => hgt fun i hi hij => by
              simpa [Function.update_of_ne hij] using hall i hi),
              if_neg (fun h => hgt h.2), zero_mul]
        · rw [if_neg (fun hu => hej (by rw [← hu, Function.update_self])),
            if_neg (fun h => hej h.1), mul_zero]
      · intro ⟨⟨d1, m1⟩, r1, e1⟩ _ hne
        by_cases hx1 : (d', m') = (d1, m1)
        · rcases Prod.mk.inj hx1 with ⟨rfl, rfl⟩
          by_cases hc : m' = m' ∧ r1 = r ∧ Function.update e1 j none = e
          · rcases hc with ⟨_, rfl, hu⟩
            rw [if_pos rfl, if_pos ⟨rfl, rfl, hu⟩, hX r' r1 e' e1]
            by_cases hgt : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → e' i = e1 i
            · exfalso; apply hne
              refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
              by_cases hij : i = j
              · subst hij; dsimp only; rw [Function.update_self]; exact (hgt i hjt).symm
              · dsimp only; rw [Function.update_of_ne hij]
                have := congrFun hu i; simpa [Function.update_of_ne hij] using this
            · rw [if_neg hgt, zero_mul]
          · rw [if_neg hc, mul_zero]
        · rw [if_neg hx1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        (if m' = ω1.1.2 ∧ r' = ω1.2.1 ∧ Function.update e' j none = ω1.2.2
         then (e' j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l d' ω1.1.1)
         else 0) *
        (if ω1.1 = (d, m') then X ω1.2 (r, e) else 0) =
        if e j = none ∧ ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i then
          (e' j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l d' d) *
            X (r', trunc e') (r, trunc e)
        else 0 := by
      rw [Finset.sum_eq_single ((d, m'), r', Function.update e' j none)]
      · simp only [true_and, if_true, hX r' r _ e]
        by_cases hcond : e j = none ∧ ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → i ≠ j → e' i = e i
        · have hall : ∀ i : Fin P.L, t + 1 ≤ (i : ℕ) → Function.update e' j none i = e i :=
            fun i hi => by
              by_cases hij : i = j
              · rw [hij, Function.update_self, hcond.1]
              · rw [Function.update_of_ne hij]; exact hcond.2 i hi hij
          rw [if_pos hall, if_pos hcond]
          exact congrArg (_ * ·) (congrArg (fun a => X (r', a) (r, trunc e)) (htrunc_upd e' none))
        · rw [if_neg (fun hall => hcond ⟨by simpa using (hall j hjt).symm,
            fun i hi hij => by simpa [Function.update_of_ne hij] using hall i hi⟩),
            if_neg hcond, mul_zero]
      · intro ⟨⟨d1, m1⟩, r1, e1⟩ _ hne
        by_cases hx1 : (d1, m1) = (d, m')
        · rcases Prod.mk.inj hx1 with ⟨rfl, hm1⟩
          by_cases hc : m' = m1 ∧ r' = r1 ∧ Function.update e' j none = e1
          · rcases hc with ⟨hm2, rfl, rfl⟩; exact (hne (by subst hm1; rfl)).elim
          · rw [if_neg hc, zero_mul]
        · rw [if_neg hx1, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    split_ifs <;> ring
  · rw [Finset.sum_eq_zero fun ω1 _ => ?_, Finset.sum_eq_zero fun ω1 _ => ?_]
    · split_ifs with h1 h2
      · exact (hm (h1.1.trans (congrArg Prod.snd h2))).elim
      · simp
      · simp
      · simp
    · split_ifs with h1 h2
      · exact (hm ((congrArg Prod.snd h1).trans h2.1)).elim
      · simp
      · simp
      · simp

theorem suppLERE_op1_slotOut_le (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful) {j : Fin P.L} {t : ℕ} (hjt : (j : ℕ) ≤ t)
    (A : CMatrix (TC.Dat k)) :
    SuppLERE t ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1
      (.slotOut j) A) := by
  refine suppLERE_mono hjt ?_
  have heq : (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (.slotOut j) A =
      envRegOpRE (R := R) j
        ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op A) := by
    let optL : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k) :=
      TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
    ext ⟨r', e'⟩ ⟨r, e⟩
    rw [TC.Regs.op1_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, TC.Lens.op_apply]
    have hlink : ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens
        (.slotOut j)).link (r', e') (r, e) =
        if r' = r ∧ Function.update e' j none = Function.update e j none then
          optL.link (e' j) (e j)
        else none := by
      have hget : ∀ (rr : R) (ee : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
          ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens (.slotOut j)).get (rr, ee) =
            optL.get (ee j) := fun _ _ => rfl
      have hset : ∀ (rr : R) (ee : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k),
          ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens (.slotOut j)).set (rr, ee) w =
            (rr, Function.update ee j (optL.set (ee j) w)) := fun _ _ _ => rfl
      simp only [TC.Lens.link, hget, hset]
      cases hg1 : optL.get (e' j) with
      | none => simp
      | some w1 =>
        cases hg2 : optL.get (e j) with
        | none => simp
        | some w2 =>
          have hiff : ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) ↔
              (r' = r ∧ Function.update e' j none = Function.update e j none ∧
                optL.set (e' j) w2 = e j) := by
            constructor
            · intro h
              refine ⟨congrArg Prod.fst h, funext fun i => ?_, ?_⟩
              · by_cases hij : i = j
                · subst hij; simp
                · have := congrFun (congrArg Prod.snd h) i
                  simpa [Function.update_of_ne hij] using this
              · simpa using congrFun (congrArg Prod.snd h) j
            · rintro ⟨hr, hu, hs⟩
              refine Prod.ext hr (funext fun i => ?_)
              by_cases hij : i = j
              · subst hij; simpa using hs
              · have := congrFun hu i; simpa [Function.update_of_ne hij] using this
          by_cases hre : r' = r ∧ Function.update e' j none = Function.update e j none
          · by_cases hs : optL.set (e' j) w2 = e j
            · have hL' : ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) :=
                hiff.2 ⟨hre.1, hre.2, hs⟩
              simp only [if_pos hre, if_pos hs, if_pos hL']
            · have hL' : ¬ ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) :=
                fun h => hs (hiff.1 h).2.2
              simp only [if_pos hre, if_neg hs, if_neg hL']
          · have hL' : ¬ ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) :=
              fun h => hre ⟨(hiff.1 h).1, (hiff.1 h).2.1⟩
            simp only [if_neg hre, if_neg hL']
    change Option.elim (((TC.Regs.refEnv rL hrL).lens (.slotOut j)).link (r', e') (r, e)) 0 _ = _
    rw [hlink]
    by_cases hr : r' = r <;> by_cases hu : Function.update e' j none = Function.update e j none <;>
      simp only [hr, hu, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul, Option.elim_none]
    rfl
  rw [heq]; exact suppLERE_envRegOpRE j _

theorem suppLERE_op1_slotIn_le (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful) {j : Fin P.L} {t : ℕ} (hjt : (j : ℕ) ≤ t)
    (A : CMatrix (TC.Dat k)) :
    SuppLERE t ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1
      (.slotIn j) A) := by
  refine suppLERE_mono hjt ?_
  have heq : (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (.slotIn j) A =
      envRegOpRE (R := R) j
        ((TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op A) := by
    let optL : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k) :=
      TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
    ext ⟨r', e'⟩ ⟨r, e⟩
    rw [TC.Regs.op1_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, TC.Lens.op_apply]
    have hlink : ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens
        (.slotIn j)).link (r', e') (r, e) =
        if r' = r ∧ Function.update e' j none = Function.update e j none then
          optL.link (e' j) (e j)
        else none := by
      have hget : ∀ (rr : R) (ee : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
          ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens (.slotIn j)).get (rr, ee) =
            optL.get (ee j) := fun _ _ => rfl
      have hset : ∀ (rr : R) (ee : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) (w : TC.Dat k),
          ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).lens (.slotIn j)).set (rr, ee) w =
            (rr, Function.update ee j (optL.set (ee j) w)) := fun _ _ _ => rfl
      simp only [TC.Lens.link, hget, hset]
      cases hg1 : optL.get (e' j) with
      | none => simp
      | some w1 =>
        cases hg2 : optL.get (e j) with
        | none => simp
        | some w2 =>
          have hiff : ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) ↔
              (r' = r ∧ Function.update e' j none = Function.update e j none ∧
                optL.set (e' j) w2 = e j) := by
            constructor
            · intro h
              refine ⟨congrArg Prod.fst h, funext fun i => ?_, ?_⟩
              · by_cases hij : i = j
                · subst hij; simp
                · have := congrFun (congrArg Prod.snd h) i
                  simpa [Function.update_of_ne hij] using this
              · simpa using congrFun (congrArg Prod.snd h) j
            · rintro ⟨hr, hu, hs⟩
              refine Prod.ext hr (funext fun i => ?_)
              by_cases hij : i = j
              · subst hij; simpa using hs
              · have := congrFun hu i; simpa [Function.update_of_ne hij] using this
          by_cases hre : r' = r ∧ Function.update e' j none = Function.update e j none
          · by_cases hs : optL.set (e' j) w2 = e j
            · have hL' : ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) :=
                hiff.2 ⟨hre.1, hre.2, hs⟩
              simp only [if_pos hre, if_pos hs, if_pos hL']
            · have hL' : ¬ ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) :=
                fun h => hs (hiff.1 h).2.2
              simp only [if_pos hre, if_neg hs, if_neg hL']
          · have hL' : ¬ ((r', Function.update e' j (optL.set (e' j) w2)) = (r, e)) :=
              fun h => hre ⟨(hiff.1 h).1, (hiff.1 h).2.1⟩
            simp only [if_neg hre, if_neg hL']
    change Option.elim (((TC.Regs.refEnv rL hrL).lens (.slotIn j)).link (r', e') (r, e)) 0 _ = _
    rw [hlink]
    by_cases hr : r' = r <;> by_cases hu : Function.update e' j none = Function.update e j none <;>
      simp only [hr, hu, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul, Option.elim_none]
    rfl
  rw [heq]; exact suppLERE_envRegOpRE j _

theorem suppLERE_op1_ref (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful) (t : ℕ) (A : CMatrix (TC.Dat k)) :
    SuppLERE t ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 .ref A) := by
  rw [TC.Regs.refEnv_op1_ref]
  intro r r' κ κ'
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hgt : ∀ j : Fin P.L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos hgt]
    by_cases he : κ = κ'
    · subst he; simp
    · have hlt : ∃ j : Fin P.L, (j : ℕ) < t + 1 ∧ κ j ≠ κ' j := by
        by_contra h; push Not at h
        apply he; funext j
        by_cases hj : (j : ℕ) < t + 1
        · exact h j hj
        · exact hgt j (Nat.le_of_not_lt hj)
      rcases hlt with ⟨j, hj, hne⟩
      have hne' : (fun j : Fin P.L => if (j : ℕ) ≤ t then κ j else none) ≠
          (fun j : Fin P.L => if (j : ℕ) ≤ t then κ' j else none) := fun h =>
        hne (by simpa [Nat.le_of_lt_succ hj] using congrFun h j)
      simp [he, hne']
  · rw [if_neg hgt]
    have hne : κ ≠ κ' := fun h => hgt fun j _ => congrFun h j
    simp [hne]

theorem suppLERE_EstSample (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    {s t m : Fin P.L} (hst : s ≠ t) (hsm : (s : ℕ) ≤ m) (htm : (t : ℕ) ≤ m)
    (r : SampleSeq P.L des) :
    SuppLERE (m : ℕ) (EstSample (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL)
      des pat a s t r) := by
  rw [EstSample_eq_pauli_sum _ des pat a hst r]
  refine suppLERE_smul _ (suppLERE_sum _ fun L _ => suppLERE_mul ?_ ?_)
  · exact suppLERE_op1_slotOut_le P rL hrL hsm _
  · exact suppLERE_op1_slotOut_le P rL hrL htm _

theorem suppLERE_Ji (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin P.L → Bool) (a : ℝ)
    {s m : Fin P.L} (hsm : (s : ℕ) ≤ m) (r : SampleSeq P.L des) :
    SuppLERE (m : ℕ) (Ji (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL)
      des pat a s r .ref) := by
  rw [Ji_eq_pauli_sum _ des pat a s r (by simp)]
  refine suppLERE_smul _ (suppLERE_sum _ fun H _ => suppLERE_mul ?_ ?_)
  · exact suppLERE_op1_ref P rL hrL m _
  · exact suppLERE_op1_slotIn_le P rL hrL hsm _

theorem commute_flipOrdAReg_regKraus (des : Design (TC.Dat k)) (x : SampleRec des) :
    Commute (flipOrdAReg k) (regKraus des x) := by
  cases x with
  | none => exact commute_flipOrdAReg_regKraus_none des
  | some p =>
    rcases p with ⟨ku, kv⟩
    show flipOrdAReg k * regKraus des (some (ku, kv)) = regKraus des (some (ku, kv)) * flipOrdAReg k
    ext c' c
    rw [flipOrdAReg_mul_apply, mul_flipOrdAReg_apply]
    simp only [regKraus, Matrix.of_apply, ordPart_flipOrdA]
    cases ordPart c' with
    | none => simp
    | some p' =>
      rcases p' with ⟨s', f', u', v'⟩
      cases ordPart c with
      | none => cases s' <;> simp
      | some p =>
        rcases p with ⟨s, f, u, v⟩
        cases s' <;> cases s <;> try simp
        fin_cases f' <;> fin_cases f <;> simp

/-- Propagate `u` from slot `start` through slot `m` using `devSlot` (with `sampleDevice`). -/
def tailProp (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (r : SampleSeq P.L des) (start : ℕ)
    (u : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ℕ → LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ
  | 0 => u
  | m + 1 =>
    if h : start ≤ m ∧ m < P.L then
      let j : Fin P.L := ⟨m, h.2⟩
      LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ
        (envRegOp j (regKraus des (r j)) *ᵥ
          (LC.slotOp P R VA VB j *ᵥ tailProp P des VA VB r start u m))
    else tailProp P des VA VB r start u m

theorem tailProp_of_le (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (r : SampleSeq P.L des) (start : ℕ)
    (u : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) {m : ℕ} (hm : m ≤ start) :
    tailProp P des VA VB r start u m = u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tailProp, dif_neg (by omega), ih (by omega)]

theorem tailProp_succ (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (r : SampleSeq P.L des) {start m : ℕ} (h1 : start ≤ m) (h2 : m < P.L)
    (u : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    tailProp P des VA VB r start u (m + 1) =
      LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨m, h2⟩ *ᵥ
        (envRegOp ⟨m, h2⟩ (regKraus des (r ⟨m, h2⟩)) *ᵥ
          (LC.slotOp P R VA VB ⟨m, h2⟩ *ᵥ tailProp P des VA VB r start u m)) := by
  rw [tailProp, dif_pos ⟨h1, h2⟩]

theorem tailProp_blank (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (r : SampleSeq P.L des) (start : ℕ)
    {u : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hu : ∀ j : Fin P.L, start ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → u ω = 0)
    (m : ℕ) :
    ∀ j : Fin P.L, max start m ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none →
      tailProp P des VA VB r start u m ω = 0 := by
  induction m with
  | zero => intro j hj; exact hu j (by omega)
  | succ m ih =>
    intro j hj ω hω
    by_cases h : start ≤ m ∧ m < P.L
    · rw [tailProp_succ P des VA VB r h.1 h.2]
      have hjm : (⟨m, h.2⟩ : Fin P.L) ≠ j := fun he => by
        have hv : m = (j : ℕ) := congrArg Fin.val he; omega
      obtain ⟨y, rf, κ⟩ := ω
      rw [LC.midOp_mulVec_apply]
      refine Finset.sum_eq_zero fun y' _ => ?_
      have hstep : (envRegOp ⟨m, h.2⟩ (regKraus des (r ⟨m, h.2⟩)) *ᵥ
          (LC.slotOp P R VA VB ⟨m, h.2⟩ *ᵥ tailProp P des VA VB r start u m)) (y', rf, κ) = 0 := by
        simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
        refine Finset.sum_eq_zero fun ω1 _ => ?_
        split_ifs with hcond
        · have hκ1 : ω1.2.2 j = κ j := by
            have := congrFun hcond.2.2 j; simpa [Function.update_of_ne hjm.symm] using this.symm
          have hs0 : ∑ ω2, LC.slotOp P R VA VB ⟨m, h.2⟩ ω1 ω2 *
              tailProp P des VA VB r start u m ω2 = 0 := by
            simp only [LC.slotOp_apply]
            refine Finset.sum_eq_zero fun ω2 _ => ?_
            split_ifs with hc2
            · have hκ2 : ω2.2.2 j = ω1.2.2 j := by
                have := congrFun hc2.2.2 j; simpa [Function.update_of_ne hjm.symm] using this.symm
              rw [ih j (by omega) ω2 (by rw [hκ2, hκ1]; exact hω), mul_zero]
            · simp
          rw [hs0, mul_zero]
        · simp
      rw [hstep, mul_zero]
    · rw [tailProp, dif_neg h]; exact ih j (by omega) ω hω

theorem tailProp_congr (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    {r₁ r₂ : SampleSeq P.L des} (start : ℕ)
    (u : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) (m : ℕ)
    (hr : ∀ j : Fin P.L, start ≤ (j : ℕ) → (j : ℕ) < m → r₁ j = r₂ j) :
    tailProp P des VA VB r₁ start u m = tailProp P des VA VB r₂ start u m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : start ≤ m ∧ m < P.L
    · rw [tailProp_succ P des VA VB r₁ h.1 h.2, tailProp_succ P des VA VB r₂ h.1 h.2,
        hr ⟨m, h.2⟩ h.1 (Nat.lt_succ_self m),
        ih fun j h1 h2 => hr j h1 (Nat.lt_succ_of_lt h2)]
    · rw [tailProp, dif_neg h, tailProp, dif_neg h,
        ih fun j h1 h2 => hr j h1 (Nat.lt_succ_of_lt h2)]

private def envPrefRunAux {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R] (des : Design (TC.Dat k)) (r : SampleSeq P.L des) :
    ℕ → CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k))
  | 0 => 1
  | m + 1 =>
    if h : m < P.L then envRegOp ⟨m, h⟩ (regKraus des (r ⟨m, h⟩)) * envPrefRunAux P des r m
    else envPrefRunAux P des r m

theorem devOut_finalWith_eq (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k))
    (ops : Fin P.L → CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
    (hcomm_ops : ∀ (j i : Fin P.L), (i : ℕ) < (j : ℕ) → ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (envRegOp (X := Fin D × P.Mem) (R := R) i M) (ops j))
    (ψ : In × R → ℂ) (r : SampleSeq P.L des) :
    devOut P R (sampleDevice P.L des) r *ᵥ LC.finalWith P ops ψ =
      LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ P.L := by
  let envPrefRun := envPrefRunAux P (R := R) des r
  have hpref_entry : ∀ (m : ℕ) (ω' ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)),
      envPrefRun m ω' ω =
        if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then
          ∏ j : Fin P.L, (if (j : ℕ) < m then regKraus des (r j) else 1) (ω'.2.2 j) (ω.2.2 j)
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro ⟨x', r', e'⟩ ⟨x, r, e⟩
      simp only [envPrefRun, envPrefRunAux, Matrix.one_apply, Nat.not_lt_zero, ↓reduceIte, Prod.mk.injEq]
      by_cases h1 : x' = x ∧ r' = r
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [true_and, if_true]
        by_cases he : e' = e
        · subst he; simp
        · rw [if_neg he]
          obtain ⟨j, hj⟩ : ∃ j : Fin P.L, e' j ≠ e j := by
            by_contra hall; push Not at hall; exact he (funext hall)
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
      · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
    | succ m ih =>
      intro ω' ω
      by_cases hm : m < P.L
      · let j₀ : Fin P.L := ⟨m, hm⟩
        simp only [envPrefRun, envPrefRunAux, dif_pos hm, Matrix.mul_apply, envRegOp_apply, ih]
        rw [Finset.sum_eq_single (ω'.1, ω'.2.1, Function.update ω'.2.2 j₀ (ω.2.2 j₀))]
        · by_cases hxr : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
          · rw [if_pos ⟨rfl, rfl, by rw [Function.update_idem]⟩, if_pos hxr, if_pos hxr]
            dsimp only
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
            have h0 : (if (j₀ : ℕ) < m then regKraus des (r j₀) else 1) (ω.2.2 j₀) (ω.2.2 j₀) = 1 := by
              have : ¬ (j₀ : ℕ) < m := by dsimp only [j₀]; omega
              simp [this]
            have h1 : (if (j₀ : ℕ) < m + 1 then regKraus des (r j₀) else 1) (ω'.2.2 j₀) (ω.2.2 j₀) =
                regKraus des (r j₀) (ω'.2.2 j₀) (ω.2.2 j₀) := by
              have : (j₀ : ℕ) < m + 1 := by dsimp only [j₀]; omega
              simp [this]
            rw [Function.update_self, h0, one_mul, h1]
            congr 1
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            have hiff : (j : ℕ) < m ↔ (j : ℕ) < m + 1 := by
              have : (j : ℕ) ≠ m := fun he => hne (Fin.ext he); omega
            rw [Function.update_of_ne hne, if_congr hiff rfl rfl]
          · rw [if_neg hxr, if_neg hxr, mul_zero]
        · intro ω₁ _ hne
          by_cases h1 : ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧
              Function.update ω'.2.2 j₀ none = Function.update ω₁.2.2 j₀ none
          · by_cases h2 : ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1
            · rw [if_pos h1, if_pos h2]
              by_cases hj0 : ω₁.2.2 j₀ = ω.2.2 j₀
              · exfalso; apply hne
                refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm (funext fun j => ?_))
                by_cases hj : j = j₀
                · subst hj; simpa using hj0
                · have := congrFun h1.2.2 j; simpa [Function.update_of_ne hj] using this.symm
              · rw [Finset.prod_eq_zero (Finset.mem_univ j₀), mul_zero]
                have : ¬ (j₀ : ℕ) < m := by dsimp only [j₀]; omega
                simp [this, hj0]
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [envPrefRun, envPrefRunAux, dif_neg hm, ih]
        refine if_congr Iff.rfl (Finset.prod_congr rfl fun j _ => ?_) rfl
        have hiff : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := by omega
        rw [if_congr hiff rfl rfl]
  have hpref_post : devOut P R (sampleDevice P.L des) r * LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) =
      LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) * envPrefRun P.L := by
    ext ⟨o', r', e'⟩ ⟨d, r₀, e⟩
    simp only [Matrix.mul_apply, devOut, sampleDevice, hpref_entry, LC.postOp,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    have hprod_eq : ∏ j : Fin P.L, regKraus des (r j) (e' j) (e j) =
        ∏ j : Fin P.L, (if (j : ℕ) < P.L then regKraus des (r j) else 1) (e' j) (e j) :=
      Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    rw [Finset.sum_eq_single (o', r₀, e)]
    · rw [Finset.sum_eq_single (d, r', e')]
      · by_cases hr : r' = r₀ <;> simp [hr, hprod_eq, mul_comm]
      · intro ⟨d1, r1, e1⟩ _ hne
        split_ifs with h1 h2
        · exfalso; rcases Prod.mk.inj h1 with ⟨hr1, he1⟩
          exact hne (Prod.ext h2.1 (Prod.ext hr1.symm he1.symm))
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro ⟨o1, r1, e1⟩ _ hne
      split_ifs with h1 h2
      · exfalso; rcases Prod.mk.inj h2 with ⟨hr2, he2⟩
        exact hne (Prod.ext h1.1.symm (Prod.ext hr2 he2))
      · simp
      · simp
      · simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpref_mid : ∀ m (j : Fin P.L),
      Commute (envPrefRun m) (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j) := by
    intro m j
    induction m with
    | zero => exact Commute.one_left _
    | succ m ih =>
      by_cases hm : m < P.L
      · simp only [envPrefRun, envPrefRunAux, dif_pos hm]
        refine Commute.mul_left ?_ ih
        show envRegOp ⟨m, hm⟩ _ * LC.midOp P R _ _ j = LC.midOp P R _ _ j * envRegOp ⟨m, hm⟩ _
        rw [← liftRun_envRegOpRE]
        exact (liftRunRE_commute_midOp P _ j).eq
      · simp only [envPrefRun, envPrefRunAux, dif_neg hm]; exact ih
  have hpref_ops : ∀ (m : ℕ) (j : Fin P.L), m ≤ (j : ℕ) → Commute (envPrefRun m) (ops j) := by
    intro m j hmj
    induction m with
    | zero => exact Commute.one_left _
    | succ m ih =>
      by_cases hm : m < P.L
      · simp only [envPrefRun, envPrefRunAux, dif_pos hm]
        exact (hcomm_ops j ⟨m, hm⟩ (show m < (j : ℕ) by omega) _).mul_left (ih (by omega))
      · simp only [envPrefRun, envPrefRunAux, dif_neg hm]; exact ih (by omega)
  have hhist : ∀ m : ℕ, m ≤ P.L →
      envPrefRun m *ᵥ LC.historyWith P ops ψ m =
        LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ m := by
    intro m hm
    induction m with
    | zero => simp [envPrefRun, envPrefRunAux, LC.historyWith_zero]
    | succ m ih =>
      have hlt : m < P.L := hm
      let j₀ : Fin P.L := ⟨m, hlt⟩
      rw [LC.historyWith, dif_pos hlt, LC.historyWith, dif_pos hlt]
      show envPrefRun (m + 1) *ᵥ (LC.midOp P R _ _ j₀ *ᵥ (ops j₀ *ᵥ LC.historyWith P ops ψ m)) =
        LC.midOp P R _ _ j₀ *ᵥ ((envRegOp j₀ (regKraus des (r j₀)) * ops j₀) *ᵥ
          LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ m)
      have hcm := (hpref_mid (m + 1) j₀).eq
      simp only [envPrefRun, envPrefRunAux, dif_pos hlt] at hcm ⊢
      rw [Matrix.mulVec_mulVec, hcm, ← Matrix.mulVec_mulVec]
      congr 1
      change (envRegOp j₀ (regKraus des (r j₀)) * envPrefRun m) *ᵥ
          (ops j₀ *ᵥ LC.historyWith P ops ψ m) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, (hpref_ops m j₀ le_rfl).eq,
        ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ih (by omega)]
  rw [LC.finalWith_def, Matrix.mulVec_mulVec, hpref_post, ← Matrix.mulVec_mulVec, hhist P.L le_rfl]

theorem sum_fiber_tail_inner (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (r₀ : SampleSeq P.L des)
    (start : ℕ) (hstart : start ≤ P.L)
    (u₁ u₂ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hu₁ : ∀ j : Fin P.L, start ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → u₁ ω = 0)
    (hu₂ : ∀ j : Fin P.L, start ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → u₂ ω = 0)
    (Z₁ Z₂ : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hZ₁ : ∀ t, start = t + 1 → SuppLERE t Z₁)
    (hZ₂ : ∀ t, start = t + 1 → SuppLERE t Z₂)
    (hZ₁_env : ∀ j : Fin P.L, start ≤ (j : ℕ) → ∀ M,
      Commute (liftRunRE P Z₁) (envRegOp (X := Fin D × P.Mem) (R := R) j M))
    (hZ₂_env : ∀ j : Fin P.L, start ≤ (j : ℕ) → ∀ M,
      Commute (liftRunRE P Z₂) (envRegOp (X := Fin D × P.Mem) (R := R) j M))
    (hZ₁_slot : ∀ j : Fin P.L, start ≤ (j : ℕ) →
      Commute (liftRunRE P Z₁) (LC.slotOp P R VA VB j))
    (hZ₂_slot : ∀ j : Fin P.L, start ≤ (j : ℕ) →
      Commute (liftRunRE P Z₂) (LC.slotOp P R VA VB j)) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < start → r j = r₀ j),
      star (liftRE P Z₁ *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r start u₁ P.L)) ⬝ᵥ
        (liftRE P Z₂ *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r start u₂ P.L)) =
      star (liftRunRE P Z₁ *ᵥ u₁) ⬝ᵥ (liftRunRE P Z₂ *ᵥ u₂) := by
  classical
  have hpost : ∀ (r : SampleSeq P.L des),
      star (liftRE P Z₁ *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r start u₁ P.L)) ⬝ᵥ
        (liftRE P Z₂ *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r start u₂ P.L)) =
      star (liftRunRE P Z₁ *ᵥ tailProp P des VA VB r start u₁ P.L) ⬝ᵥ
        (liftRunRE P Z₂ *ᵥ tailProp P des VA VB r start u₂ P.L) := fun r => by
    rw [Matrix.mulVec_mulVec, liftRE_mul_postOp P, Matrix.mulVec_mulVec, liftRE_mul_postOp P,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      LC.postOp_isometry, Matrix.vecMul_one]
  simp_rw [hpost]
  have hind : ∀ (d m : ℕ), d = P.L - m → start ≤ m → m ≤ P.L → ∀ r' : SampleSeq P.L des,
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < m → r j = r' j),
        star (liftRunRE P Z₁ *ᵥ tailProp P des VA VB r start u₁ P.L) ⬝ᵥ
          (liftRunRE P Z₂ *ᵥ tailProp P des VA VB r start u₂ P.L) =
      star (liftRunRE P Z₁ *ᵥ tailProp P des VA VB r' start u₁ m) ⬝ᵥ
        (liftRunRE P Z₂ *ᵥ tailProp P des VA VB r' start u₂ m) := by
    intro d
    induction d with
    | zero =>
      intro m hd hsm hmL r'
      have hm : m = P.L := by omega
      subst hm
      have hflt : Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < P.L → r j = r' j) = {r'} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext fun j => h j j.isLt, fun h j _ => congrFun h j⟩
      rw [hflt, Finset.sum_singleton]
    | succ d ih =>
      intro m hd hsm hmL r'
      have hlt : m < P.L := by omega
      let j₀ : Fin P.L := ⟨m, hlt⟩
      have hpart : Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < m → r j = r' j) =
          Finset.univ.biUnion fun x : SampleRec des =>
            Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < m + 1 → r j = Function.update r' j₀ x j) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h
          refine ⟨r j₀, fun j hj => ?_⟩
          by_cases hjm : j = j₀
          · subst hjm; simp
          · have hlt' : (j : ℕ) < m := by
              have : (j : ℕ) ≠ m := fun he => hjm (Fin.ext he)
              omega
            rw [Function.update_of_ne hjm]; exact h j hlt'
        · rintro ⟨x, h⟩ j hj
          have hjm : j ≠ j₀ := fun he => by
            have hv : (j : ℕ) = m := congrArg Fin.val he; omega
          simpa [Function.update_of_ne hjm] using h j (Nat.lt_succ_of_lt hj)
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (SampleRec des)) : Set (SampleRec des)) fun x =>
          Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < m + 1 → r j = Function.update r' j₀ x j) := by
        intro x₁ _ x₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (by simpa using (h1 j₀ (Nat.lt_succ_self m)).symm.trans (h2 j₀ (Nat.lt_succ_self m)))
      rw [hpart, Finset.sum_biUnion hdisj]
      calc ∑ x : SampleRec des,
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              ∀ j : Fin P.L, (j : ℕ) < m + 1 → r j = Function.update r' j₀ x j),
              star (liftRunRE P Z₁ *ᵥ tailProp P des VA VB r start u₁ P.L) ⬝ᵥ
                (liftRunRE P Z₂ *ᵥ tailProp P des VA VB r start u₂ P.L)
          = ∑ x : SampleRec des,
              star (liftRunRE P Z₁ *ᵥ tailProp P des VA VB (Function.update r' j₀ x) start u₁ (m + 1)) ⬝ᵥ
                (liftRunRE P Z₂ *ᵥ tailProp P des VA VB (Function.update r' j₀ x) start u₂ (m + 1)) :=
            Finset.sum_congr rfl fun x _ => ih (m + 1) (by omega) (by omega) (by omega) _
        _ = star (liftRunRE P Z₁ *ᵥ tailProp P des VA VB r' start u₁ m) ⬝ᵥ
              (liftRunRE P Z₂ *ᵥ tailProp P des VA VB r' start u₂ m) := by
            let v₁ := tailProp P des VA VB r' start u₁ m
            let v₂ := tailProp P des VA VB r' start u₂ m
            have hstep : ∀ x : SampleRec des,
                liftRunRE P Z₁ *ᵥ tailProp P des VA VB (Function.update r' j₀ x) start u₁ (m + 1) =
                LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                  (envRegOp j₀ (regKraus des x) *ᵥ
                    (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₁ *ᵥ v₁))) := fun x => by
              rw [tailProp_succ P des VA VB _ hsm hlt, Function.update_self]
              have htc := tailProp_congr P des VA VB (r₁ := Function.update r' j₀ x) (r₂ := r')
                start u₁ m fun j _ hjm =>
                  Function.update_of_ne (fun he => by
                    have hv : (j : ℕ) = m := congrArg Fin.val he; omega) _ _
              rw [htc,
                Matrix.mulVec_mulVec _ (liftRunRE P Z₁), (liftRunRE_commute_midOp P Z₁ j₀).eq,
                ← Matrix.mulVec_mulVec _ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀)]
              congr 1
              rw [Matrix.mulVec_mulVec _ (liftRunRE P Z₁), (hZ₁_env j₀ hsm (regKraus des x)).eq,
                ← Matrix.mulVec_mulVec _ (envRegOp j₀ (regKraus des x))]
              congr 1
              rw [Matrix.mulVec_mulVec _ (liftRunRE P Z₁), (hZ₁_slot j₀ hsm).eq,
                ← Matrix.mulVec_mulVec _ (LC.slotOp P R VA VB j₀)]
            have hstep₂ : ∀ x : SampleRec des,
                liftRunRE P Z₂ *ᵥ tailProp P des VA VB (Function.update r' j₀ x) start u₂ (m + 1) =
                LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                  (envRegOp j₀ (regKraus des x) *ᵥ
                    (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₂ *ᵥ v₂))) := fun x => by
              rw [tailProp_succ P des VA VB _ hsm hlt, Function.update_self]
              have htc := tailProp_congr P des VA VB (r₁ := Function.update r' j₀ x) (r₂ := r')
                start u₂ m fun j _ hjm =>
                  Function.update_of_ne (fun he => by
                    have hv : (j : ℕ) = m := congrArg Fin.val he; omega) _ _
              rw [htc,
                Matrix.mulVec_mulVec _ (liftRunRE P Z₂), (liftRunRE_commute_midOp P Z₂ j₀).eq,
                ← Matrix.mulVec_mulVec _ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀)]
              congr 1
              rw [Matrix.mulVec_mulVec _ (liftRunRE P Z₂), (hZ₂_env j₀ hsm (regKraus des x)).eq,
                ← Matrix.mulVec_mulVec _ (envRegOp j₀ (regKraus des x))]
              congr 1
              rw [Matrix.mulVec_mulVec _ (liftRunRE P Z₂), (hZ₂_slot j₀ hsm).eq,
                ← Matrix.mulVec_mulVec _ (LC.slotOp P R VA VB j₀)]
            simp_rw [hstep, hstep₂]
            have hmid : ∀ x : SampleRec des,
                star (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                    (envRegOp j₀ (regKraus des x) *ᵥ
                      (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₁ *ᵥ v₁)))) ⬝ᵥ
                  (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ
                    (envRegOp j₀ (regKraus des x) *ᵥ
                      (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₂ *ᵥ v₂)))) =
                star (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₁ *ᵥ v₁)) ⬝ᵥ
                  (envRegOp j₀ ((regKraus des x)ᴴ * regKraus des x) *ᵥ
                    (LC.slotOp P R VA VB j₀ *ᵥ (liftRunRE P Z₂ *ᵥ v₂))) := fun x => by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                LC.midOp_isometry, Matrix.vecMul_one,
                Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                envRegOp_conjTranspose, ← envRegOp_mul, ← Matrix.dotProduct_mulVec]
            simp_rw [hmid, ← dotProduct_sum, ← Matrix.sum_mulVec]
            have hsum_k : ∑ x : SampleRec des,
                envRegOp (X := Fin D × P.Mem) (R := R) j₀ ((regKraus des x)ᴴ * regKraus des x) = 1 := by
              have henv_sum : ∀ (s : Finset (SampleRec des))
                  (f : SampleRec des → CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                  ∑ x ∈ s, envRegOp (X := Fin D × P.Mem) (R := R) j₀ (f x) =
                    envRegOp j₀ (∑ x ∈ s, f x) := fun s f => by
                ext ω' ω; simp only [Matrix.sum_apply, envRegOp_apply]
                split_ifs <;> simp
              rw [henv_sum, regKraus_complete des, envRegOp_one]
            rw [hsum_k, Matrix.one_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
            have hbl_z : ∀ (Z : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
                (v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
                (∀ ω, ω.2.2 j₀ ≠ none → v ω = 0) →
                Commute (liftRunRE P Z) (envRegOp j₀ (Matrix.diagonal fun c =>
                  if c = none then (1 : ℂ) else 0)) →
                ∀ ω, ω.2.2 j₀ ≠ none → (liftRunRE P Z *ᵥ v) ω = 0 := by
              intro Z v hv hcomm ω hω
              let d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun c => if c = none then 1 else 0
              have hd : envRegOp (X := Fin D × P.Mem) (R := R) j₀ (Matrix.diagonal d) =
                  Matrix.diagonal fun c => d (c.2.2 j₀) := envRegOp_diagonal_eqA j₀ d
              have hfv : envRegOp (X := Fin D × P.Mem) (R := R) j₀ (Matrix.diagonal d) *ᵥ v = v := by
                rw [hd]; funext ω'; rw [Matrix.mulVec_diagonal]; dsimp only [d]
                by_cases h' : ω'.2.2 j₀ = none <;> [simp [h']; simp [h', hv ω' h']]
              have hres : envRegOp (X := Fin D × P.Mem) (R := R) j₀ (Matrix.diagonal d) *ᵥ
                  (liftRunRE P Z *ᵥ v) = liftRunRE P Z *ᵥ v := by
                rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hfv]
              have h0 := congrFun hres ω
              rw [hd, Matrix.mulVec_diagonal] at h0
              dsimp only [d] at h0
              rw [if_neg hω, zero_mul] at h0
              exact h0.symm
            have hbl₁ : ∀ ω, ω.2.2 j₀ ≠ none → (liftRunRE P Z₁ *ᵥ v₁) ω = 0 :=
              hbl_z Z₁ v₁ (tailProp_blank P des VA VB r' start hu₁ m j₀ (show max start m ≤ (j₀ : ℕ) by dsimp only [j₀]; omega))
                (hZ₁_env j₀ hsm _)
            have hbl₂ : ∀ ω, ω.2.2 j₀ ≠ none → (liftRunRE P Z₂ *ᵥ v₂) ω = 0 :=
              hbl_z Z₂ v₂ (tailProp_blank P des VA VB r' start hu₂ m j₀ (show max start m ≤ (j₀ : ℕ) by dsimp only [j₀]; omega))
                (hZ₂_env j₀ hsm _)
            have hslot_iso : (LC.slotOp P R VA VB j₀)ᴴ * LC.slotOp P R VA VB j₀ =
                LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j₀ :=
              LC.slotOp_adj_mul (P := P) (R := R) VA VB hA hB j₀
            rw [hslot_iso]
            have hb₂ : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) j₀ *ᵥ (liftRunRE P Z₂ *ᵥ v₂) =
                liftRunRE P Z₂ *ᵥ v₂ := by
              funext ω; rw [LC.blankProj_mulVec_apply]
              split_ifs with hω <;> [rfl; exact (hbl₂ ω hω).symm]
            rw [hb₂]
  have h0 := hind (P.L - start) start rfl le_rfl hstart r₀
  rwa [tailProp_of_le P des VA VB r₀ start u₁ le_rfl,
    tailProp_of_le P des VA VB r₀ start u₂ le_rfl] at h0

theorem historyWith_eq_tailProp (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (des : Design (TC.Dat k)) (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ops : Fin P.L → CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
    (ψ : In × R → ℂ) (r : SampleSeq P.L des) (start : ℕ)
    (htail : ∀ j : Fin P.L, start ≤ (j : ℕ) → ops j = LC.slotOp P R VA VB j)
    (m : ℕ) (hm : start ≤ m) :
    LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ m =
      tailProp P des VA VB r start
        (LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ start) m := by
  induction m with
  | zero =>
    have hs : start = 0 := by omega
    subst hs; rfl
  | succ m ih =>
    by_cases hsm : start ≤ m
    · by_cases hlt : m < P.L
      · rw [LC.historyWith, dif_pos hlt, tailProp_succ P des VA VB r hsm hlt, ih hsm,
          htail ⟨m, hlt⟩ hsm, ← Matrix.mulVec_mulVec]
      · rw [LC.historyWith, dif_neg hlt, tailProp, dif_neg (by omega), ih hsm]
    · have heq : m + 1 = start := by omega
      rw [heq, tailProp_of_le P des VA VB r start _ le_rfl]

theorem historyWith_blank (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (ops : Fin P.L → CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
    (hbl : ∀ (j i : Fin P.L), (j : ℕ) < (i : ℕ) → ∀ ω' ω,
      ops j ω' ω ≠ 0 → ω'.2.2 i = ω.2.2 i)
    (ψ : In × R → ℂ) (m : ℕ) :
    ∀ i : Fin P.L, m ≤ (i : ℕ) → ∀ ω, ω.2.2 i ≠ none → LC.historyWith P ops ψ m ω = 0 := by
  induction m with
  | zero =>
    intro i _ ω hω
    rw [LC.historyWith_zero]
    simp only [LC.initVec]
    have hne : ω.2.2 ≠ TC.Env.blank := fun h => hω (by rw [h]; rfl)
    simp [hne]
  | succ m ih =>
    intro i hi ω hω
    by_cases hlt : m < P.L
    · obtain ⟨y, rf, κ⟩ := ω
      rw [LC.historyWith, dif_pos hlt, LC.midOp_mulVec_apply]
      refine Finset.sum_eq_zero fun y' _ => ?_
      have hs0 : (ops ⟨m, hlt⟩ *ᵥ LC.historyWith P ops ψ m) (y', rf, κ) = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun ω' _ => ?_
        by_cases h0 : ops ⟨m, hlt⟩ (y', rf, κ) ω' = 0
        · rw [h0, zero_mul]
        · have heq := hbl ⟨m, hlt⟩ i (show m < (i : ℕ) by omega) (y', rf, κ) ω' h0
          rw [ih i (by omega) ω' (by dsimp only at heq; rw [← heq]; exact hω), mul_zero]
      rw [hs0, mul_zero]
    · rw [LC.historyWith, dif_neg hlt]; exact ih i (by omega) ω hω

theorem comm_envRegOp_slotOp_ne (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) {i j : Fin P.L} (hij : i ≠ j)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (envRegOp (X := Fin D × P.Mem) (R := R) i M) (LC.slotOp P R VA VB j) := by
  show envRegOp i M * LC.slotOp P R VA VB j = LC.slotOp P R VA VB j * envRegOp i M
  ext ⟨⟨d', m'⟩, r', e'⟩ ⟨⟨d, m⟩, r, e⟩
  simp only [Matrix.mul_apply, envRegOp_apply, LC.slotOp_apply]
  by_cases hxr : m' = m ∧ r' = r
  · rcases hxr with ⟨rfl, rfl⟩
    have hL : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        (if (d', m') = ω1.1 ∧ r' = ω1.2.1 ∧ Function.update e' i none = Function.update ω1.2.2 i none
         then M (e' i) (ω1.2.2 i) else 0) *
        (if ω1.1.2 = m' ∧ ω1.2.1 = r' ∧ Function.update ω1.2.2 j none = e
         then (ω1.2.2 j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l ω1.1.1 d)
         else 0) =
        if Function.update (Function.update e' j none) i none = Function.update e i none then
          M (e' i) (e i) * (e' j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l d' d)
        else 0 := by
      rw [Finset.sum_eq_single ((d', m'), r', Function.update e' i (e i))]
      · simp only [true_and, Function.update_idem, Function.update_self,
          Function.update_of_ne hij.symm]
        have hcond : (Function.update (Function.update e' i (e i)) j none = e) ↔
            (Function.update (Function.update e' j none) i none = Function.update e i none) := by
          simp only [funext_iff]; refine forall_congr' fun l => ?_
          by_cases hli : l = i
          · subst hli; simp [Function.update_of_ne hij]
          · by_cases hlj : l = j
            · subst hlj; simp [Function.update_of_ne hij.symm, eq_comm]
            · simp [Function.update_of_ne hli, Function.update_of_ne hlj]
        by_cases hc : Function.update (Function.update e' j none) i none = Function.update e i none
        · rw [if_pos (hcond.2 hc), if_pos hc]; simp [Function.update_of_ne hij.symm]
        · rw [if_neg (mt hcond.1 hc), if_neg hc, mul_zero]
      · intro ⟨⟨d1, m1⟩, r1, e1⟩ _ hne
        by_cases h1 : (d', m') = (d1, m1) ∧ r' = r1 ∧
            Function.update e' i none = Function.update e1 i none
        · by_cases h2 : m1 = m' ∧ r1 = r' ∧ Function.update e1 j none = e
          · exfalso; apply hne
            rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
            rcases h1 with ⟨_, rfl, hu1⟩
            refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
            by_cases hli : l = i
            · subst hli
              have := congrFun h2.2.2 l
              rw [Function.update_of_ne hij] at this; simpa using this
            · have := congrFun hu1 l; simpa [Function.update_of_ne hli] using this.symm
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        (if m' = ω1.1.2 ∧ r' = ω1.2.1 ∧ Function.update e' j none = ω1.2.2
         then (e' j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l d' ω1.1.1)
         else 0) *
        (if ω1.1 = (d, m') ∧ ω1.2.1 = r' ∧ Function.update ω1.2.2 i none = Function.update e i none
         then M (ω1.2.2 i) (e i) else 0) =
        if Function.update (Function.update e' j none) i none = Function.update e i none then
          (e' j).elim 0 (fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) j l d' d) * M (e' i) (e i)
        else 0 := by
      rw [Finset.sum_eq_single ((d, m'), r', Function.update e' j none)]
      · simp only [true_and, Function.update_of_ne hij]
        by_cases hc : Function.update (Function.update e' j none) i none = Function.update e i none
        · rw [if_pos hc, if_pos hc]; simp
        · rw [if_neg hc, if_neg hc, mul_zero]
      · intro ⟨⟨d1, m1⟩, r1, e1⟩ _ hne
        by_cases h1 : m' = m1 ∧ r' = r1 ∧ Function.update e' j none = e1
        · by_cases h2 : (d1, m1) = (d, m') ∧ r1 = r' ∧
              Function.update e1 i none = Function.update e i none
          · exfalso; apply hne
            rcases Prod.mk.inj h2.1 with ⟨rfl, rfl⟩
            exact Prod.ext rfl (Prod.ext h1.2.1.symm h1.2.2.symm)
          · dsimp only; rw [if_neg h2, mul_zero]
        · dsimp only; rw [if_neg h1, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    by_cases hc : Function.update (Function.update e' j none) i none = Function.update e i none
    · simp only [hc, ↓reduceIte]; ring
    · simp only [hc, ↓reduceIte]
  · rw [Finset.sum_eq_zero fun ω1 _ => ?_, Finset.sum_eq_zero fun ω1 _ => ?_]
    · rcases ω1 with ⟨⟨d1, m1⟩, r1, e1⟩
      dsimp only
      split_ifs with h1 h2
      · exfalso
        exact hxr ⟨h1.1.trans (congrArg Prod.snd h2.1), h1.2.1.trans h2.2.1⟩
      · simp
      · simp
      · simp
    · rcases ω1 with ⟨⟨d1, m1⟩, r1, e1⟩
      dsimp only
      split_ifs with h1 h2
      · exfalso; exact hxr ⟨(congrArg Prod.snd h1.1).trans h2.1, h1.2.1.trans h2.2.1⟩
      · simp
      · simp
      · simp

set_option maxHeartbeats 800000 in
/-- Corrected version of `sum_normSq_A_orth_eq` with `SuppLERE (s : ℕ)` (supported on `≤ s`). -/
theorem sum_normSq_A_orth_eq_of_suppLE (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1) (θ : LC.Theta2 k)
    (ψ : In × R → ℂ)
    (A₀ : Fin P.L → SampleSeq P.L des → CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hdep : ∀ s : Fin P.L, P.pattern s = false → Records.DependsBefore s (A₀ s))
    (hsupp : ∀ s r, P.pattern s = false → SuppLERE (s : ℕ) (A₀ s r))
    (hflip : ∀ s r, P.pattern s = false →
      Commute (flipOrdAOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s) (liftRunRE P (A₀ s r)))
    (hsign : ∀ s r, P.pattern s = false →
      Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s) (liftRunRE P (A₀ s r)))
    (hord : ∀ s r, P.pattern s = false →
      Commute (envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp false 1))
        (liftRunRE P (A₀ s r))) :
    let v := LC.final P (LC.boxA2 S p 0 0 0 θ) VB ψ
    ∑ r : SampleSeq P.L des, ∑ ω,
        ‖((∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            liftRE P (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) * A₀ s r)) *ᵥ
          (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖((liftRE P (envRegOpRE s (ordPairOp false 1) * A₀ s r)) *ᵥ
            (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 := by
  dsimp only
  let VA := LC.boxA2 S p 0 0 0 θ
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  let v := LC.final P VA VB ψ
  let B₀ (s : Fin P.L) (r : SampleSeq P.L des) : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) * A₀ s r
  have hB_supp : ∀ s r, P.pattern s = false → SuppLERE (s : ℕ) (B₀ s r) := fun s r hs =>
    suppLERE_mul (suppLERE_mul (suppLERE_envRegOpRE s _) (suppLERE_envRegOpRE s _)) (hsupp s r hs)
  have hcross : ∀ s₁ s₂ : Fin P.L, P.pattern s₁ = false → P.pattern s₂ = false → s₁ < s₂ →
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
        star (liftRE P (B₀ s₁ r) *ᵥ (devOut P R (sampleDevice P.L des) r *ᵥ v)) ⬝ᵥ
          (liftRE P (B₀ s₂ r) *ᵥ (devOut P R (sampleDevice P.L des) r *ᵥ v)) = 0 := by
    intro s₁ s₂ hs₁ hs₂ hlt
    let Pset := Finset.univ.filter (fun r₀ : SampleSeq P.L des =>
      r₀ s₁ = none ∧ r₀ s₂ = none ∧ ∀ j : Fin P.L, s₂ < j → r₀ j = none)
    have hpart : Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none) =
        Pset.biUnion fun r₀ => Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pset]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨fun j => if (j : ℕ) < (s₂ : ℕ) + 1 then r j else none,
          ⟨by simp [Nat.lt_succ_of_lt hlt, h1], by simp [h2],
            fun j hj => by dsimp only; rw [if_neg (by omega)]⟩,
          fun j hj => by simp [hj]⟩
      · rintro ⟨r₀, ⟨h1, h2, _⟩, h⟩
        exact ⟨(h s₁ (Nat.lt_succ_of_lt hlt)).trans h1, (h s₂ (Nat.lt_succ_self _)).trans h2⟩
    have hdisj : Set.PairwiseDisjoint (Pset : Set (SampleSeq P.L des)) fun r₀ =>
        Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j) := by
      intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_coe, Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂ hr1 hr2
      apply hne; funext j
      by_cases hj : (j : ℕ) < (s₂ : ℕ) + 1
      · exact (hr1 j hj).symm.trans (hr2 j hj)
      · have hgt : s₂ < j := by omega
        exact (hr₁.2.2 j hgt).trans (hr₂.2.2 j hgt).symm
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_eq_zero fun r₀ hr₀ => ?_
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
    let rf (r : SampleSeq P.L des) := devOut P R (sampleDevice P.L des) r *ᵥ v
    have hrf_eq : ∀ r : SampleSeq P.L des,
        (∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j) →
        rf r = LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r ((s₂ : ℕ) + 1)
            (recHistory P des VA VB ψ r₀ ((s₂ : ℕ) + 1)) P.L := fun r hr => by
      have h1 := devOut_finalWith_eq P des (LC.slotOp P R VA VB)
        (fun j i hij M => comm_envRegOp_slotOp_ne P VA VB (fun he => by
          have := congrArg Fin.val he; omega) M) ψ r
      rw [show rf r = devOut P R (sampleDevice P.L des) r *ᵥ LC.finalWith P (LC.slotOp P R VA VB) ψ from rfl, h1]
      congr 1
      rw [historyWith_eq_tailProp P des VA VB (LC.slotOp P R VA VB) ψ r ((s₂ : ℕ) + 1) (fun _ _ => rfl) P.L (by omega)]
      congr 1
      exact devHistory_congr P (sampleDevice P.L des) VA VB ψ fun j hj => hr j hj
    have hcongr_sum : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j),
        star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r) =
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          ∀ j : Fin P.L, (j : ℕ) < (s₂ : ℕ) + 1 → r j = r₀ j),
        star (liftRE P (B₀ s₁ r₀) *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            tailProp P des VA VB r ((s₂ : ℕ) + 1) (recHistory P des VA VB ψ r₀ ((s₂ : ℕ) + 1)) P.L)) ⬝ᵥ
          (liftRE P (B₀ s₂ r₀) *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            tailProp P des VA VB r ((s₂ : ℕ) + 1) (recHistory P des VA VB ψ r₀ ((s₂ : ℕ) + 1)) P.L)) :=
      Finset.sum_congr rfl fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [hrf_eq r hr]
        have h1 : A₀ s₁ r = A₀ s₁ r₀ := hdep s₁ hs₁ r r₀ fun j hj => hr j (by omega)
        have h2 : A₀ s₂ r = A₀ s₂ r₀ := hdep s₂ hs₂ r r₀ fun j hj => hr j (by omega)
        simp only [B₀, h1, h2]
    rw [hcongr_sum]
    have hB1_s := suppLERE_mono (by omega : (s₁ : ℕ) ≤ (s₂ : ℕ)) (hB_supp s₁ r₀ hs₁)
    have hB2_s := hB_supp s₂ r₀ hs₂
    have hbl : ∀ j : Fin P.L, (s₂ : ℕ) + 1 ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none →
        recHistory P des VA VB ψ r₀ ((s₂ : ℕ) + 1) ω = 0 :=
      historyWith_blank P _ (fun j i hji ω' ω h0 => by
        have hne : i ≠ j := fun he => by have := congrArg Fin.val he; omega
        by_contra hneq
        have hz : ((envRegOp (X := Fin D × P.Mem) (R := R) j (regKraus des (r₀ j)) *
            LC.slotOp P R VA VB j) ω' ω) = 0 := by
          simp only [Matrix.mul_apply, envRegOp_apply, LC.slotOp_apply]
          refine Finset.sum_eq_zero fun ω1 _ => ?_
          split_ifs with h1 h2
          · have he1 : ω'.2.2 i = ω1.2.2 i := by
              have := congrFun h1.2.2 i; simpa [Function.update_of_ne hne] using this
            have he2 : ω1.2.2 i = ω.2.2 i := by
              have := congrFun h2.2.2 i; simpa [Function.update_of_ne hne] using this
            exact (hneq (he1.trans he2)).elim
          · simp
          · simp
          · simp
        exact h0 hz) ψ ((s₂ : ℕ) + 1)
    have htail := sum_fiber_tail_inner P des VA VB hA hB r₀ ((s₂ : ℕ) + 1) s₂.isLt
      _ _ hbl hbl (B₀ s₁ r₀) (B₀ s₂ r₀)
      (fun t ht => suppLERE_mono (by omega) hB1_s)
      (fun t ht => suppLERE_mono (by omega) hB2_s)
      (fun j hj M => suppLERE_commute_envRegOp_gt P (by omega) hB1_s M)
      (fun j hj M => suppLERE_commute_envRegOp_gt P (by omega) hB2_s M)
      (fun j hj => suppLERE_commute_slotOp_gt P VA VB (by omega) hB1_s)
      (fun j hj => suppLERE_commute_slotOp_gt P VA VB (by omega) hB2_s)
    rw [htail]
    have hhist_step : recHistory P des VA VB ψ r₀ ((s₂ : ℕ) + 1) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
          (envRegOp s₂ (regKraus des none) *ᵥ
            (LC.slotOp P R VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂)) := by
      show LC.historyWith P (devSlot P R (sampleDevice P.L des) VA VB r₀) ψ ((s₂ : ℕ) + 1) = _
      rw [LC.historyWith, dif_pos s₂.2]
      dsimp only [devSlot, sampleDevice]; rw [hr₀.2.1]
      exact congrArg (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ ·)
        (Matrix.mulVec_mulVec _ _ _).symm
    rw [hhist_step]
    have hpull_mid : ∀ Z, liftRunRE P Z *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
          (envRegOp s₂ (regKraus des none) *ᵥ
            (LC.slotOp P R VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂))) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) s₂ *ᵥ
          (liftRunRE P Z *ᵥ (envRegOp s₂ (regKraus des none) *ᵥ
            (LC.slotOp P R VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂))) := fun Z => by
      rw [Matrix.mulVec_mulVec, (liftRunRE_commute_midOp P Z s₂).eq]
      exact (Matrix.mulVec_mulVec _ _ _).symm
    rw [hpull_mid, hpull_mid, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      LC.midOp_isometry, Matrix.vecMul_one]
    have hB1_env := suppLERE_commute_envRegOp_gt P (j := s₂) (by omega) (hB_supp s₁ r₀ hs₁)
    have hB1_slot := suppLERE_commute_slotOp_gt P VA VB (j := s₂) (by omega) (hB_supp s₁ r₀ hs₁)
    have hpull_1 : liftRunRE P (B₀ s₁ r₀) *ᵥ (envRegOp s₂ (regKraus des none) *ᵥ
          (LC.slotOp P R VA VB s₂ *ᵥ recHistory P des VA VB ψ r₀ s₂)) =
        envRegOp s₂ (regKraus des none) *ᵥ (LC.slotOp P R VA VB s₂ *ᵥ
          (liftRunRE P (B₀ s₁ r₀) *ᵥ recHistory P des VA VB ψ r₀ s₂)) := by
      rw [Matrix.mulVec_mulVec, (hB1_env (regKraus des none)).eq, ← Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.mulVec_mulVec, hB1_slot.eq, ← Matrix.mulVec_mulVec]
    rw [hpull_1]
    have hh1 : ∀ ω, ω.2.2 s₂ ≠ none →
        (liftRunRE P (B₀ s₁ r₀) *ᵥ recHistory P des VA VB ψ r₀ s₂) ω = 0 := by
      intro ⟨x, rf, e⟩ hne
      simp only [Matrix.mulVec, dotProduct, liftRunRE_apply]
      refine Finset.sum_eq_zero fun ⟨x', rf', e'⟩ _ => ?_
      split_ifs with hx
      · rw [hB_supp s₁ r₀ hs₁ rf rf' e e']
        split_ifs with hgt
        · have he' : e' s₂ = e s₂ := (hgt s₂ (by omega)).symm
          rw [recHistory_blank P des VA VB ψ r₀ s₂ (x', rf', e')
            (by dsimp only; rwa [he']), mul_zero]
        · simp
      · simp
    have hB2_eq : liftRunRE P (B₀ s₂ r₀) =
        slotSignOpCfg s₂ * envRegOp s₂ (ordPairOp false 1) * liftRunRE P (A₀ s₂ r₀) := by
      simp only [B₀, slotSignOpCfg, liftRunRE_mul_eq, liftRun_envRegOpRE]
    rw [hB2_eq]
    exact A_sign_cancel_slot P S des p VB θ hs₂ (A₀ s₂ r₀) (hflip s₂ r₀ hs₂) (hsign s₂ r₀ hs₂)
      hh1 (recHistory_blank P des VA VB ψ r₀ s₂)
  by_cases hne_run : Nonempty (Fin D × P.Mem)
  swap
  · have hrf0 : ∀ r, devOut P R (sampleDevice P.L des) r *ᵥ v = 0 := fun r => by
      funext ω
      have hv0 : v = 0 := by
        funext ω'
        show (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ LC.historyWith P (LC.slotOp P R VA VB) ψ P.L) ω' = 0
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun ω'' _ => (hne_run ⟨ω''.1⟩).elim
      simp [hv0]
    have hL0 : ∑ r : SampleSeq P.L des, ∑ ω,
        ‖((∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          liftRE P (B₀ s r)) *ᵥ (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ω _ => by
        rw [hrf0 r, Matrix.mulVec_zero]; simp
    have hR0 : ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), ∑ ω,
          ‖(liftRE P (envRegOpRE s (ordPairOp false 1) * A₀ s r) *ᵥ
            (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ω _ => by
        rw [hrf0 r, Matrix.mulVec_zero]; simp
    dsimp only [B₀, v] at hL0 hR0
    rw [hL0, hR0]
  have hdiag : ∀ r s, P.pattern s = false →
      ∑ ω, ‖(liftRE P (B₀ s r) *ᵥ (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 =
        ∑ ω, ‖(liftRE P (envRegOpRE s (ordPairOp false 1) * A₀ s r) *ᵥ
          (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 := fun r s hs => by
    let rf := devOut P R (sampleDevice P.L des) r *ᵥ v
    have hsq : ∀ w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ∑ ω, ‖w ω‖ ^ 2 = (star w ⬝ᵥ w).re := fun w => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, hsq]; congr 1
    rw [show liftRE P (B₀ s r) =
        (envRegOp (X := Out × P.Junk) (R := R) s (ordSignOp k) *
          envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false 1)) * liftRE P (A₀ s r) by
        simp only [B₀, liftRE_mul_eq, lift_envRegOpRE],
      ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    have hproj : (envRegOp (X := Out × P.Junk) (R := R) s (ordSignOp k) *
          envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false 1))ᴴ *
        (envRegOp (X := Out × P.Junk) (R := R) s (ordSignOp k) *
          envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false 1)) =
        (envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false 1))ᴴ *
          envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp false 1) := by
      simp only [← envRegOp_mul, envRegOp_conjTranspose]
      congr 1
      have hsign_h : (ordSignOp k)ᴴ = ordSignOp k := by
        rw [ordSignOp, Matrix.diagonal_conjTranspose]; congr 1; funext c
        rw [Pi.star_apply]
        cases ordPart c with
        | none => simp
        | some q => rcases q with ⟨_, f, _, _⟩; fin_cases f <;> simp [LC.flowSign]
      have hpair_h : (ordPairOp (k := k) false 1)ᴴ = ordPairOp false 1 := by
        ext c' c; rw [Matrix.conjTranspose_apply, ordPairOp_apply, ordPairOp_apply]
        cases ordPart c' with
        | none => cases ordPart c <;> simp
        | some p' =>
          cases ordPart c with
          | none => rcases p' with ⟨s', _, _, _⟩; cases s' <;> simp
          | some p =>
            rcases p' with ⟨s', f', u', v'⟩; rcases p with ⟨s, f, u, v⟩
            cases s' <;> cases s <;> simp [Matrix.one_apply, eq_comm]
            fin_cases f' <;> fin_cases f <;> simp [and_comm]
      have hsq_s : ordSignOp k * ordSignOp k = ordProj k := by
        ext c' c; simp only [ordSignOp, ordProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases h : c' = c
        · subst h; cases ordPart c' with
          | none => simp
          | some q => rcases q with ⟨_, f, _, _⟩; fin_cases f <;> simp [LC.flowSign]
        · simp [h]
      have habs : ordPairOp (k := k) false 1 * ordProj k = ordPairOp false 1 := by
        ext c' c; simp only [Matrix.mul_apply, ordProj, Matrix.diagonal_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ordPairOp_apply]
        cases ordPart c' <;> cases ordPart c <;> simp
      rw [Matrix.conjTranspose_mul, hpair_h, hsign_h, Matrix.mul_assoc, ← Matrix.mul_assoc (ordSignOp k),
        hsq_s, ← Matrix.mul_assoc, habs]
    rw [hproj, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      Matrix.mulVec_mulVec, ← lift_envRegOpRE, ← liftRE_mul_eq]
  let rf (r : SampleSeq P.L des) := devOut P R (sampleDevice P.L des) r *ᵥ v
  have hexp : ∀ r : SampleSeq P.L des,
      ∑ ω, ‖((∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          liftRE P (B₀ s r)) *ᵥ rf r) ω‖ ^ 2 =
      (∑ s₁ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
        ∑ s₂ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r)).re := fun r => by
    have hsq : ∀ w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ∑ ω, ‖w ω‖ ^ 2 = (star w ⬝ᵥ w).re := fun w => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, Matrix.sum_mulVec, star_sum, sum_dotProduct]
    simp_rw [dotProduct_sum]
  rw [Finset.sum_congr rfl fun r _ => hexp r, ← Complex.re_sum]
  have hswap : ∑ r : SampleSeq P.L des,
      ∑ s₁ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
        ∑ s₂ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r) =
      ∑ s₁ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
        ∑ s₂ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
          ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
            star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r) := by
    simp_rw [Finset.sum_filter]
    have h1 : ∀ r, ∑ s₁ : Fin P.L, (if P.pattern s₁ = false ∧ r s₁ = none then
          ∑ s₂ : Fin P.L, (if P.pattern s₂ = false ∧ r s₂ = none then
            star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r) else 0) else 0) =
        ∑ s₁ : Fin P.L, ∑ s₂ : Fin P.L,
          if P.pattern s₁ = false ∧ P.pattern s₂ = false ∧ r s₁ = none ∧ r s₂ = none
          then star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r) else 0 :=
      fun r => Finset.sum_congr rfl fun s₁ _ => by
        by_cases h1' : P.pattern s₁ = false ∧ r s₁ = none
        · rw [if_pos h1']; refine Finset.sum_congr rfl fun s₂ _ => by
            by_cases h2' : P.pattern s₂ = false ∧ r s₂ = none <;> simp [h1', h2']
        · rw [if_neg h1']; symm; exact Finset.sum_eq_zero fun s₂ _ =>
            if_neg fun h => h1' ⟨h.1, h.2.2.1⟩
    rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_comm]
    by_cases hs₁ : P.pattern s₁ = false
    · rw [if_pos hs₁]; refine Finset.sum_congr rfl fun s₂ _ => ?_
      by_cases hs₂ : P.pattern s₂ = false
      · rw [if_pos hs₂]; exact Finset.sum_congr rfl fun r _ => by simp [hs₁, hs₂]
      · rw [if_neg hs₂]; exact Finset.sum_eq_zero fun r _ => by simp [hs₂]
    · rw [if_neg hs₁]; exact Finset.sum_eq_zero fun s₂ _ => Finset.sum_eq_zero fun r _ => by simp [hs₁]
  rw [hswap]
  have hoff : ∑ s₁ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
      ∑ s₂ ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none),
          star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          star (liftRE P (B₀ s r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s r) *ᵥ rf r) := by
    refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
    rw [Finset.sum_eq_single s₁]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp
    · intro s₂ hs₂ hne
      rcases lt_or_gt_of_ne hne with hgt | hlt
      · have hc := hcross s₂ s₁ (Finset.mem_filter.mp hs₂).2 (Finset.mem_filter.mp hs₁).2 hgt
        have hswap_r : Finset.univ.filter (fun r : SampleSeq P.L des => r s₁ = none ∧ r s₂ = none) =
            Finset.univ.filter (fun r : SampleSeq P.L des => r s₂ = none ∧ r s₁ = none) := by
          ext r; simp [and_comm]
        rw [hswap_r]
        have hconj : ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₂ = none ∧ r s₁ = none),
              star (liftRE P (B₀ s₁ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₂ r) *ᵥ rf r) =
            star (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s₂ = none ∧ r s₁ = none),
              star (liftRE P (B₀ s₂ r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s₁ r) *ᵥ rf r)) := by
          rw [star_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [star_dotProduct]
        rw [hconj, hc, star_zero]
      · exact hcross s₁ s₂ (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2 hlt
    · intro h; exact (h hs₁).elim
  rw [hoff, Complex.re_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (star (liftRE P (B₀ s r) *ᵥ rf r) ⬝ᵥ (liftRE P (B₀ s r) *ᵥ rf r)).re =
      ∑ ω, ‖(liftRE P (B₀ s r) *ᵥ rf r) ω‖ ^ 2 by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]]
  exact hdiag r s (Finset.mem_filter.mp hs).2

/-- Local mirror of `LAppSumChi.chiDataOp` (`Π_0 Z_h`). -/
def gChiDataOp (S : TC.Sectors k D) : CMatrix (Fin D) :=
  S.pathProj .zero * S.Zh

/-- Local mirror of `LAppSumChi.chiInsOp` (`(Π_0 Z_h) ⊗ 1_Mem`). -/
def gChiInsOp (P : TC.Protocol D In Out) (S : TC.Sectors k D) : CMatrix (Fin D × P.Mem) :=
  gChiDataOp S ⊗ₖ (1 : CMatrix P.Mem)

/-- Local mirror of `LAppSumChi.chiSample`. -/
def gChiSample (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) (des : Design (TC.Dat k))
    (VA VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (ψ : In × R → ℂ)
    (s : Fin P.L) (r : SampleSeq P.L des) :
    LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  devOut P R (sampleDevice P.L des) r *ᵥ
    LC.finalWith P (preInsSlotOps P R VA VB s (gChiInsOp P S)) ψ

set_option maxHeartbeats 800000 in
/-- At an `A`-slot `s` with `p ∈ [0, 1]`, pulling back `o_s * M * o_s` where `M` acts as `1` on
`Fin D × Mem` and preserves `f_s` and `v_s` yields a matrix commuting with `gChiInsOp`. -/
theorem commute_gChiQ_pullback_slotA (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R] (S : TC.Sectors k D)
    {p : ℝ} (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    {s : Fin P.L} (hs : P.pattern s = false)
    (X₀ : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hX_diag : ∀ (r' r : R) (e' e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
        (f' f : Fin 2) (u' u v' v : TC.Dat k),
      e' s = some (Sum.inl (.ord f' u' v')) →
      e s = some (Sum.inl (.ord f u v)) →
      X₀ (r', e') (r, e) ≠ 0 → f' = f ∧ v' = v) :
    let S_s := LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) VB s
    let o_run := envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp false 1)
    let Q := gChiDataOp S ⊗ₖ (1 : CMatrix P.Mem) ⊗ₖ
      (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let A := LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s *
      (S_sᴴ * (o_runᴴ * liftRunRE P X₀ * o_run) * S_s) *
      LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) s
    Commute Q A := by
  intro S_s o_run Q A
  have hQ_apply : ∀ ω' ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      Q ω' ω = if ω'.1.2 = ω.1.2 ∧ ω'.2 = ω.2 then gChiDataOp S ω'.1.1 ω.1.1 else 0 :=
    fun ⟨⟨d', m'⟩, re'⟩ ⟨⟨d, m⟩, re⟩ => by
      simp only [Q, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hm : m' = m <;> by_cases hre : re' = re <;> simp [hm, hre]
  have hbranch_comm : ∀ (f : Fin 2) (u' u v : TC.Dat k),
      Commute (gChiDataOp S)
        ((LC.branchA2 S p θ (.ord f u' v))ᴴ * LC.branchA2 S p θ (.ord f u v)) := by
    intro f u' u v
    have hfw : ∀ (x y : TC.Path) (R G : Fin 2 → CMatrix (TC.Dat k))
        (hR : ∀ h, (R h)ᴴ * R h = 1) (a₁ b₁ a₂ b₂ : TC.Dat k),
        (LC.flipWire S x y f R G a₁ b₁)ᴴ * LC.flipWire S x y f R G a₂ b₂ =
          if a₁ = a₂ then
            ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1)
              ((G h)ᴴ * Matrix.single b₁ b₂ 1 * G h)
          else 0 := fun x y R G hR a₁ b₁ a₂ b₂ => by
      simp only [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
      have hcross : ∀ h₁ h₂ : Fin 2,
          (S.coreOp (Matrix.single y x 1) (Matrix.single (h₁ + f) h₁ 1)
            (R (h₁ + f) * Matrix.single a₁ b₁ 1 * G h₁))ᴴ *
          S.coreOp (Matrix.single y x 1) (Matrix.single (h₂ + f) h₂ 1)
            (R (h₂ + f) * Matrix.single a₂ b₂ 1 * G h₂) =
          if h₁ = h₂ ∧ a₁ = a₂ then
            S.coreOp (Matrix.single x x 1) (Matrix.single h₁ h₁ 1)
              ((G h₁)ᴴ * Matrix.single b₁ b₂ 1 * G h₁)
          else 0 := fun h₁ h₂ => by
        rw [TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp]
        have hP : (Matrix.single y x (1 : ℂ))ᴴ * Matrix.single y x 1 = Matrix.single x x 1 := by
          simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
        rw [hP]
        by_cases hh : h₁ = h₂
        · subst hh
          have hQ : (Matrix.single (h₁ + f) h₁ (1 : ℂ))ᴴ * Matrix.single (h₁ + f) h₁ 1 =
              Matrix.single h₁ h₁ 1 := by
            simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
          rw [hQ]
          have hD : (R (h₁ + f) * Matrix.single a₁ b₁ 1 * G h₁)ᴴ *
              (R (h₁ + f) * Matrix.single a₂ b₂ 1 * G h₁) =
              if a₁ = a₂ then (G h₁)ᴴ * Matrix.single b₁ b₂ 1 * G h₁ else 0 := by
            calc _ = (G h₁)ᴴ * (Matrix.single a₁ b₁ 1)ᴴ * ((R (h₁ + f))ᴴ * R (h₁ + f)) *
                    Matrix.single a₂ b₂ 1 * G h₁ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = (G h₁)ᴴ * (Matrix.single b₁ a₁ 1 * Matrix.single a₂ b₂ 1) * G h₁ := by
                  rw [hR, Matrix.mul_one, Matrix.conjTranspose_single, star_one]
                  simp only [Matrix.mul_assoc]
              _ = _ := by
                  by_cases ha : a₁ = a₂
                  · subst ha; simp [Matrix.single_mul_single_same]
                  · simp [ha, Matrix.single_mul_single_of_ne _ _ _ _ ha]
          rw [hD]; by_cases ha : a₁ = a₂ <;> simp [ha, TC.Sectors.coreOp_zero_right]
        · have hne : h₁ + f ≠ h₂ + f := fun he => hh (add_right_cancel he)
          have hQ : (Matrix.single (h₁ + f) h₁ (1 : ℂ))ᴴ * Matrix.single (h₂ + f) h₂ 1 = 0 := by
            simp [Matrix.conjTranspose_single, Matrix.single_mul_single_of_ne _ _ _ _ hne]
          rw [hQ, TC.Sectors.coreOp_zero_mid]; simp [hh]
      simp_rw [hcross]
      by_cases ha : a₁ = a₂
      · rw [if_pos ha]; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_eq_single h₁]
        · simp [ha]
        · intro h₂ _ hne; simp [ha, hne, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [ha]
    have hcross0 : ∀ a₁ b₁ a₂ b₂ : TC.Dat k,
        (LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 a₁ b₁)ᴴ *
          LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 a₂ b₂ = 0 := fun a₁ b₁ a₂ b₂ => by
      simp only [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      rw [TC.Sectors.conjTranspose_coreOp, TC.Sectors.coreOp_mul_coreOp,
        Matrix.conjTranspose_single, star_one,
        Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ .zero),
        TC.Sectors.coreOp_zero_left]
    have hcross1 : ∀ a₁ b₁ a₂ b₂ : TC.Dat k,
        (LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 a₁ b₁)ᴴ *
          LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 a₂ b₂ = 0 := fun a₁ b₁ a₂ b₂ => by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (hcross0 a₂ b₂ a₁ b₁)
    have hgram : (LC.branchA2 S p θ (.ord f u' v))ᴴ * LC.branchA2 S p θ (.ord f u v) =
        (star (LC.amp2 k) * LC.amp2 k) •
          ((star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) •
              ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                (Matrix.single u' u 1) +
           (if u' = u then
              ∑ h : Fin 2, S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                (Matrix.single v v 1)
            else 0)) := by
      simp only [LC.branchA2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hcross0, hcross1,
        smul_zero, add_zero, zero_add]
      rw [hfw .zero .one (fun h => (LC.gate2 θ.G h)ᴴ) 1
          (fun h => by simp [LC.gate2_mul_conjTranspose]) v u' v u,
        hfw .one .zero (LC.gate2 θ.U) 1
          (fun h => LC.conjTranspose_gate2_mul θ.U h) u' v u v]
      simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        if_true, smul_add, smul_smul]
      congr 1 <;> exact congrArg (· • _) (by ring)
    rw [hgram]
    have hcore_c : ∀ (x : TC.Path) (h : Fin 2) (B : CMatrix (TC.Dat k)),
        Commute (gChiDataOp S) (S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) B) :=
      fun x h B => by
        show (S.pathProj .zero * S.Zh) * _ = _ * (S.pathProj .zero * S.Zh)
        rw [pathProj_Zh_mul_coreOp, coreOp_mul_pathProj_Zh]
        by_cases hx : x = .zero <;> simp [hx, eq_comm]
    refine (Commute.add_right ((Commute.sum_right _ _ _ fun h _ => hcore_c .zero h _).smul_right _)
      ?_).smul_right _
    split_ifs
    · exact Commute.sum_right _ _ _ fun h _ => hcore_c .one h _
    · exact Commute.zero_right _
  have hA_val : ∀ ω₁ ω₂ : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      A ω₁ ω₂ =
        if ω₁.2.2 s = none ∧ ω₂.2.2 s = none ∧ ω₁.1.2 = ω₂.1.2 then
          ∑ f : Fin 2, ∑ u' : TC.Dat k, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            ((LC.branchA2 S p θ (.ord f u' v))ᴴ * LC.branchA2 S p θ (.ord f u v)) ω₁.1.1 ω₂.1.1 *
              X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f u' v))))
                 (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord f u v))))
        else 0 := fun ω₁ ω₂ => by
    simp only [A, LC.blankProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hbl : ω₁.2.2 s = none ∧ ω₂.2.2 s = none
    · rw [if_pos hbl.1, if_pos hbl.2, one_mul, mul_one]
      let emb (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (q : Fin D × LC.Lab2 k) :=
        ((q.1, ω.1.2), ω.2.1, Function.update ω.2.2 s (some (Sum.inl q.2)))
      have hS_emb : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 s = none)
          (d : Fin D) (l : LC.Lab2 k),
          S_s (emb ω (d, l)) ω = LC.branchA2 S p θ l d ω.1.1 := fun ω hω d l => by
        have hu : Function.update (Function.update ω.2.2 s (some (Sum.inl l))) s none = ω.2.2 := by
          rw [Function.update_idem, ← hω, Function.update_eq_self]
        rw [show S_s = LC.slotOp P R (LC.boxA2 S p 0 0 0 θ) VB s from rfl, LC.slotOp_apply,
          if_pos ⟨rfl, rfl, hu⟩]
        simp only [emb, Function.update_self, Option.elim_some, TC.Protocol.slotKraus, hs,
          TC.Protocol.boxKraus_false_inl, krausOf_boxA2_zero]
      have hS_zero : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 s = none)
          (a : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)),
          (∀ q : Fin D × LC.Lab2 k, a ≠ emb ω q) → S_s a ω = 0 := fun ω hω a hne => by
        simp only [S_s, LC.slotOp_apply, hs, ↓reduceIte, hω]
        cases hta : a.2.2 s with
        | none => simp
        | some lab =>
          rcases lab with l | l
          · simp only [Option.elim_some]; refine if_neg ?_
            rintro ⟨h1', h2', h3'⟩; apply hne (a.1.1, l)
            refine Prod.ext (Prod.ext rfl h1') (Prod.ext h2' (funext fun j => ?_))
            by_cases hj : j = s
            · subst hj; simpa [emb] using hta
            · have := congrFun h3' j; simpa [emb, Function.update_of_ne hj] using this
          · simp [TC.Protocol.slotKraus, hs]
      have hcol : ∀ (ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 s = none)
          (g : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ),
          (∀ a, S_s a ω = 0 → g a = 0) →
          ∑ a, g a = ∑ q : Fin D × LC.Lab2 k, g (emb ω q) := fun ω hω g hg => by
        have hinj : Function.Injective (emb ω) := by
          rintro ⟨d1, l1⟩ ⟨d2, l2⟩ he
          have hd : d1 = d2 := congrArg (fun c => c.1.1) he
          have hl := congrFun (congrArg (fun c => c.2.2) he) s
          simp [emb] at hl; exact Prod.ext hd hl
        rw [← Finset.sum_image (s := Finset.univ) (f := g) (g := emb ω) fun _ _ _ _ h => hinj h]
        exact (Finset.sum_subset (Finset.subset_univ _) fun a _ hna => hg a
          (hS_zero ω hω a fun q hq => hna (Finset.mem_image.2 ⟨q, Finset.mem_univ q, hq.symm⟩))).symm
      have hM_d : o_runᴴ * liftRunRE P X₀ * o_run =
          Matrix.diagonal (fun c => match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) *
          liftRunRE P X₀ *
          Matrix.diagonal (fun c => match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) := by
        have hod : o_run = Matrix.diagonal fun c : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) =>
            match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0 := by
          show envRegOp s (ordPairOp false 1) = _
          rw [ordPairOp_one_eq_diagonal false]
          refine (envRegOp_diagonal_eqA s _).trans ?_
          congr 1; funext c; cases ordPart (c.2.2 s) with
          | none => rfl | some q => rcases q with ⟨sb, _, _, _⟩; cases sb <;> rfl
        have hod_h : o_runᴴ = o_run := by
          rw [hod, Matrix.diagonal_conjTranspose]; congr 1; funext c
          rw [Pi.star_apply]
          cases ordPart (c.2.2 s) with
          | none => simp | some q => rcases q with ⟨sb, _, _, _⟩; cases sb <;> simp
        rw [hod_h, hod]
      rw [show (S_sᴴ * (o_runᴴ * liftRunRE P X₀ * o_run) * S_s) ω₁ ω₂ =
          ∑ a, ∑ a', star (S_s a' ω₁) * (o_runᴴ * liftRunRE P X₀ * o_run) a' a * S_s a ω₂ by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]]
      rw [hcol ω₂ hbl.2 _ fun a ha => by simp [ha]]
      have hcol1 : ∀ q₂, ∑ a', star (S_s a' ω₁) * (o_runᴴ * liftRunRE P X₀ * o_run) a' (emb ω₂ q₂) *
          S_s (emb ω₂ q₂) ω₂ =
          ∑ q₁ : Fin D × LC.Lab2 k, star (S_s (emb ω₁ q₁) ω₁) *
            (o_runᴴ * liftRunRE P X₀ * o_run) (emb ω₁ q₁) (emb ω₂ q₂) * S_s (emb ω₂ q₂) ω₂ :=
        fun q₂ => hcol ω₁ hbl.1 _ fun a' ha' => by simp [ha']
      simp_rw [hcol1]
      simp only [hS_emb ω₁ hbl.1, hS_emb ω₂ hbl.2, hM_d, Matrix.mul_diagonal,
        Matrix.diagonal_mul, liftRunRE_apply]
      by_cases hm : ω₁.1.2 = ω₂.1.2
      · rw [if_pos ⟨hbl.1, hbl.2, hm⟩]
        have hstep : ∑ q₂ : Fin D × LC.Lab2 k, ∑ q₁ : Fin D × LC.Lab2 k,
            star (LC.branchA2 S p θ q₁.2 q₁.1 ω₁.1.1) *
              ((match ordPart ((emb ω₁ q₁).2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) *
               (if (emb ω₁ q₁).1 = (emb ω₂ q₂).1 then X₀ (emb ω₁ q₁).2 (emb ω₂ q₂).2 else 0) *
               (match ordPart ((emb ω₂ q₂).2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0)) *
              LC.branchA2 S p θ q₂.2 q₂.1 ω₂.1.1 =
            ∑ l' : LC.Lab2 k, ∑ l : LC.Lab2 k,
              ((LC.branchA2 S p θ l')ᴴ * LC.branchA2 S p θ l) ω₁.1.1 ω₂.1.1 *
                ((match ordPart (some (Sum.inl l')) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) *
                 X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl l')))
                    (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) *
                 (match ordPart (some (Sum.inl l)) with | some (false, _, _, _) => (1 : ℂ) | _ => 0)) := by
          simp_rw [Fintype.sum_prod_type]
          calc ∑ d, ∑ l, ∑ d', ∑ l', _
              = ∑ l', ∑ l, ∑ d, ∑ d', _ := by
                  calc ∑ d, ∑ l, ∑ d', ∑ l', _
                      = ∑ d, ∑ d', ∑ l, ∑ l', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ d, ∑ d', ∑ l', ∑ l, _ := Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ d, ∑ l', ∑ d', ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ l', ∑ d, ∑ d', ∑ l, _ := Finset.sum_comm
                    _ = ∑ l', ∑ d, ∑ l, ∑ d', _ := Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ l', ∑ l, ∑ d, ∑ d', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
                simp only [emb, Prod.mk.injEq, hm, and_true, Function.update_self,
                  Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_eq_single d]
                · simp only [if_true]; ring
                · intro d' _ hne; simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hstep, LC.Lab2.sum_univ]
        simp only [ordPart, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, one_mul, mul_one]
        refine Finset.sum_congr rfl fun f' _ => ?_
        have hf_sum : ∀ u' v', ∑ l : LC.Lab2 k,
            ((LC.branchA2 S p θ (.ord f' u' v'))ᴴ * LC.branchA2 S p θ l) ω₁.1.1 ω₂.1.1 *
              ((match ordPart (some (Sum.inl l)) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) *
                X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                   (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l)))) =
            ∑ u : TC.Dat k,
              ((LC.branchA2 S p θ (.ord f' u' v'))ᴴ * LC.branchA2 S p θ (.ord f' u v')) ω₁.1.1 ω₂.1.1 *
                X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                   (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord f' u v')))) := by
          intro u' v'
          rw [LC.Lab2.sum_univ]
          simp only [ordPart, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, one_mul]
          rw [Finset.sum_eq_single f']
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single v']
            · intro v _ hv
              by_cases h0 : X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                  (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord f' u v)))) = 0
              · simp [h0]
              · exact absurd (hX_diag _ _ _ _ f' f' u' u v' v (by simp) (by simp) h0).2.symm hv
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro f _ hf
            refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
            by_cases h0 : X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord f u v)))) = 0
            · simp [h0]
            · exact absurd (hX_diag _ _ _ _ f' f u' u v' v (by simp) (by simp) h0).1.symm hf
          · intro h; exact (h (Finset.mem_univ _)).elim
        calc ∑ u' : TC.Dat k, ∑ v' : TC.Dat k, ∑ l : LC.Lab2 k,
              ((LC.branchA2 S p θ (.ord f' u' v'))ᴴ * LC.branchA2 S p θ l) ω₁.1.1 ω₂.1.1 *
                (X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                    (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l))) *
                  (match ordPart (some (Sum.inl l)) with | some (false, _, _, _) => (1 : ℂ) | _ => 0))
            = ∑ u' : TC.Dat k, ∑ v' : TC.Dat k, ∑ l : LC.Lab2 k,
                ((LC.branchA2 S p θ (.ord f' u' v'))ᴴ * LC.branchA2 S p θ l) ω₁.1.1 ω₂.1.1 *
                  ((match ordPart (some (Sum.inl l)) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) *
                    X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                       (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl l)))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [mul_comm (X₀ _ _)]
          _ = ∑ u' : TC.Dat k, ∑ v' : TC.Dat k, ∑ u : TC.Dat k,
                ((LC.branchA2 S p θ (.ord f' u' v'))ᴴ * LC.branchA2 S p θ (.ord f' u v')) ω₁.1.1 ω₂.1.1 *
                  X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                     (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord f' u v')))) :=
              Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => hf_sum u' v'
          _ = ∑ u' : TC.Dat k, ∑ u : TC.Dat k, ∑ v' : TC.Dat k,
                ((LC.branchA2 S p θ (.ord f' u' v'))ᴴ * LC.branchA2 S p θ (.ord f' u v')) ω₁.1.1 ω₂.1.1 *
                  X₀ (ω₁.2.1, Function.update ω₁.2.2 s (some (Sum.inl (.ord f' u' v'))))
                     (ω₂.2.1, Function.update ω₂.2.2 s (some (Sum.inl (.ord f' u v')))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [if_neg (fun h => hm h.2.2)]
        refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₁ _ => ?_
        simp [emb, hm, Prod.mk.injEq]
    · by_cases h1 : ω₁.2.2 s = none
      · have h2 : ω₂.2.2 s ≠ none := fun h => hbl ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  show Q * A = A * Q
  ext ⟨⟨d', m'⟩, r', e'⟩ ⟨⟨d, m⟩, r, e⟩
  simp only [Matrix.mul_apply, hQ_apply]
  have hL : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      (if m' = ω1.1.2 ∧ (r', e') = ω1.2 then gChiDataOp S d' ω1.1.1 else 0) * A ω1 ((d, m), r, e) =
      ∑ d1 : Fin D, gChiDataOp S d' d1 * A ((d1, m'), r', e') ((d, m), r, e) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun d1 : Fin D => ((d1, m'), r', e')))]
    · rw [Finset.sum_image fun _ _ _ _ h => congrArg (fun c => c.1.1) h]
      refine Finset.sum_congr rfl fun d1 _ => by simp
    · intro ⟨⟨d1, m1⟩, r1, e1⟩ _ hnot
      split_ifs with h
      · exfalso; apply hnot; exact Finset.mem_image.2 ⟨d1, Finset.mem_univ _, by
          rcases h with ⟨rfl, hre⟩; rcases Prod.mk.inj hre with ⟨rfl, rfl⟩; rfl⟩
      · simp
  have hR : ∑ ω1 : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      A ((d', m'), r', e') ω1 *
        (if ω1.1.2 = m ∧ ω1.2 = (r, e) then gChiDataOp S ω1.1.1 d else 0) =
      ∑ d1 : Fin D, A ((d', m'), r', e') ((d1, m), r, e) * gChiDataOp S d1 d := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun d1 : Fin D => ((d1, m), r, e)))]
    · rw [Finset.sum_image fun _ _ _ _ h => congrArg (fun c => c.1.1) h]
      refine Finset.sum_congr rfl fun d1 _ => by simp
    · intro ⟨⟨d1, m1⟩, r1, e1⟩ _ hnot
      split_ifs with h
      · exfalso; apply hnot; exact Finset.mem_image.2 ⟨d1, Finset.mem_univ _, by
          rcases h with ⟨rfl, hre⟩; rcases Prod.mk.inj hre with ⟨rfl, rfl⟩; rfl⟩
      · simp
  rw [hL, hR]
  simp_rw [hA_val]
  by_cases hc : e' s = none ∧ e s = none ∧ m' = m
  · simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    have hswap5 : ∀ (G : Fin D → Fin 2 → TC.Dat k → TC.Dat k → TC.Dat k → ℂ),
        (∑ d1, ∑ f, ∑ u', ∑ u, ∑ v, G d1 f u' u v) =
          ∑ f, ∑ u', ∑ u, ∑ v, ∑ d1, G d1 f u' u v := fun G => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.sum_comm
    calc ∑ d1, ∑ f, ∑ u', ∑ u, ∑ v,
            gChiDataOp S d' d1 * (((LC.branchA2 S p θ (.ord f u' v))ᴴ *
              LC.branchA2 S p θ (.ord f u v)) d1 d *
              X₀ (r', Function.update e' s (some (Sum.inl (.ord f u' v))))
                 (r, Function.update e s (some (Sum.inl (.ord f u v)))))
        = ∑ f, ∑ u', ∑ u, ∑ v, (gChiDataOp S *
            ((LC.branchA2 S p θ (.ord f u' v))ᴴ * LC.branchA2 S p θ (.ord f u v))) d' d *
            X₀ (r', Function.update e' s (some (Sum.inl (.ord f u' v))))
               (r, Function.update e s (some (Sum.inl (.ord f u v)))) := by
            rw [hswap5]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u' _ =>
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun d1 _ => (mul_assoc _ _ _).symm
      _ = ∑ f, ∑ u', ∑ u, ∑ v, (((LC.branchA2 S p θ (.ord f u' v))ᴴ *
            LC.branchA2 S p θ (.ord f u v)) * gChiDataOp S) d' d *
            X₀ (r', Function.update e' s (some (Sum.inl (.ord f u' v))))
               (r, Function.update e s (some (Sum.inl (.ord f u v)))) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u' _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              rw [(hbranch_comm f u' u v).eq]
      _ = _ := by
            rw [hswap5]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u' _ =>
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d1 _ => ?_
            ring
  · simp [hc]

end SharedHelpers

set_option maxHeartbeats 2000000 in
private theorem gSumChi_JPlus_dom (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k) :
    let ℛ := uvOutRegs P S
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let ψ := LC.basisInput S false
    let mask : Fin P.L → Bool := fun s => !P.pattern s
    ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
        (star (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r))).re ≤
      ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
        (star (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ recFinal P des VA VB ψ r))).re := by
  intro ℛ VA VB ψ mask
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hswap : ∀ (F : SampleSeq P.L des → Fin P.L → ℝ),
      ∑ r : SampleSeq P.L des,
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none), F r s =
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), F r s := fun F => by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by by_cases hm : mask s = true <;> simp [hm]
  rw [hswap, hswap]
  refine Finset.sum_le_sum fun s hs => ?_
  have hsA : P.pattern s = false := by simpa [mask] using (Finset.mem_filter.mp hs).2
  let pref (r : SampleSeq P.L des) : SampleSeq P.L des :=
    fun j => if (j : ℕ) < s then r j else none
  have hpart : ∀ (F : SampleSeq P.L des → ℝ),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), F r =
      ∑ r₀ ∈ (Finset.univ.filter (fun r : SampleSeq P.L des => r s = none)).image pref,
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j), F r := fun F => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (fun r hr => Finset.mem_image_of_mem pref hr)]
    refine Finset.sum_congr rfl fun r₀ hr₀ => Finset.sum_congr ?_ (fun _ _ => rfl)
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hr₀
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrs, hpr⟩ j hj
      by_cases hlt : (j : ℕ) < s
      · have := congrFun hpr j
        dsimp only [pref] at this ⊢
        simp only [if_pos hlt] at this ⊢; exact this
      · have he : j = s := Fin.ext (by omega)
        subst he; simp [pref, hrs]
    · intro h
      refine ⟨by simpa [pref] using h s (Nat.lt_succ_self _), funext fun j => ?_⟩
      by_cases hlt : (j : ℕ) < s
      · have hj := h j (Nat.lt_succ_of_lt hlt)
        dsimp only [pref] at hj ⊢
        simp only [if_pos hlt] at hj ⊢; exact hj
      · dsimp only [pref]; rw [if_neg hlt, if_neg hlt]
  rw [hpart, hpart]
  refine Finset.sum_le_sum fun r₀ hr₀_mem => ?_
  have hr₀ : r₀ s = none := by
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hr₀_mem; simp [pref]
  let ℛ_re := uvRefEnvRegs P.L k
  let C_w := Cu des P.pattern HP.a s r₀
  let C_B : CMatrix (TC.Dat k × TC.Dat k) :=
    ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w) *
      (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)
  let X₀ : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    envRegOpRE s (ordPairOp false 1) * ℛ_re.op2 .ref (.slotIn s) C_B *
      envRegOpRE s (ordPairOp false 1)
  have hX_supp : SuppLERE (s : ℕ) X₀ := by
    have h2_eq : ℛ_re.op2 .ref (.slotIn s) C_B =
        (4 ^ k : ℂ)⁻¹ • ∑ H : LC.PIdx k,
          ℛ_re.op1 .ref (LC.pauli H) * ℛ_re.op1 (.slotIn s) (C_w * (LC.pauli H)ᵀ * C_w) +
        (4 ^ k : ℂ)⁻¹ • (ℛ_re.op1 .ref 1 * ℛ_re.op1 (.slotIn s) (C_w * C_w)) := by
      have hkron : ∀ (A B : CMatrix (TC.Dat k)),
          ℛ_re.op2 .ref (.slotIn s) (A ⊗ₖ B) = ℛ_re.op1 .ref A * ℛ_re.op1 (.slotIn s) B := fun A B => by
        have hne : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn s := by simp
        exact (TC.Regs.op1_mul_op1 ℛ_re hne A B).symm
      dsimp only [C_B]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        TC.Regs.op2_add, TC.Regs.op2_smul (a := .ref) (b := .slotIn s), LC.bell_expansion k,
        Matrix.mul_smul, Matrix.smul_mul, TC.Regs.op2_smul (a := .ref) (b := .slotIn s)]
      congr 1
      · rw [Matrix.mul_sum, Matrix.sum_mul]
        have hsum_op2 : ∀ (t : Finset (LC.PIdx k)),
            ℛ_re.op2 .ref (.slotIn s)
              (∑ H ∈ t, ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w) *
                (LC.pauli H ⊗ₖ (LC.pauli H)ᵀ) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)) =
            ∑ H ∈ t, ℛ_re.op1 .ref (LC.pauli H) *
              ℛ_re.op1 (.slotIn s) (C_w * (LC.pauli H)ᵀ * C_w) := fun t => by
          induction t using Finset.induction_on with
          | empty => simp [TC.Regs.op2_zero]
          | insert H t hH ih =>
            rw [Finset.sum_insert hH, Finset.sum_insert hH, TC.Regs.op2_add, ih,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
              Matrix.mul_one, hkron]
        rw [hsum_op2]
      · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hkron]
    refine suppLERE_mul (suppLERE_mul (suppLERE_envRegOpRE s _) ?_) (suppLERE_envRegOpRE s _)
    rw [h2_eq]
    have hs1 : SuppLERE (s : ℕ) ((4 ^ k : ℂ)⁻¹ • ∑ H : LC.PIdx k,
          ℛ_re.op1 .ref (LC.pauli H) * ℛ_re.op1 (.slotIn s) (C_w * (LC.pauli H)ᵀ * C_w)) :=
      suppLERE_smul _ (suppLERE_sum _ fun H _ =>
        suppLERE_mul (suppLERE_op1_ref P _ _ s _) (suppLERE_op1_slotIn_le P _ _ le_rfl _))
    have hs2 : SuppLERE (s : ℕ) ((4 ^ k : ℂ)⁻¹ • (ℛ_re.op1 .ref 1 * ℛ_re.op1 (.slotIn s) (C_w * C_w))) :=
      suppLERE_smul _ (suppLERE_mul (suppLERE_op1_ref P _ _ s _) (suppLERE_op1_slotIn_le P _ _ le_rfl _))
    intro r r' κ κ'
    rw [Matrix.add_apply, hs1 r r' κ κ', hs2 r r' κ κ']
    split_ifs <;> simp
  have hX_lift : ∀ r, (∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) →
      ordSideOp P (LC.Ref k) k s * JiPlus ℛ des P.pattern HP.a s r .ref *
        ordSideOp P (LC.Ref k) k s =
      (calibScalar C_w : ℂ) • liftRE P X₀ := fun r hr => by
    have hdep : JiPlus ℛ des P.pattern HP.a s r .ref = JiPlus ℛ des P.pattern HP.a s r₀ .ref :=
      JiPlus_dependsBefore ℛ des P.pattern HP.a s .ref r r₀ fun j hj => hr j (by omega)
    rw [hdep]
    show ordSideOp P (LC.Ref k) k s * ((calibScalar C_w : ℂ) • ℛ.op2 .ref (.slotIn s) C_B) *
        ordSideOp P (LC.Ref k) k s = (calibScalar C_w : ℂ) • liftRE P X₀
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hop2_lift : ℛ.op2 .ref (.slotIn s) C_B = liftRE P (ℛ_re.op2 .ref (.slotIn s) C_B) := by
      simpa [ℛ, uvOutRegs, ℛ_re, uvRefEnvRegs, liftRE] using
        TC.Regs.cfg_op2_of_ne_out (uvOutDataLens S) (uvRefDataLens k)
          S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd
          (a := .ref) (b := .slotIn s) (by simp) (by simp) C_B
    rw [hop2_lift, ordSideOp, hsA, ← lift_envRegOpRE, ← liftRE_mul_eq, ← liftRE_mul_eq]
  have hfiber_eval : ∀ (C_ins : CMatrix (Fin D × P.Mem)),
      (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
            ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
        (star (ordSideOp P (LC.Ref k) k s *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
              LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s C_ins) ψ)) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s C_ins) ψ)))).re) =
      2⁻¹ * calibScalar C_w *
        (star (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
            ((C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
              recHistory P des VA VB ψ r₀ s)) ⬝ᵥ
          (liftRunRE P X₀ *ᵥ
            (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
              ((C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
                recHistory P des VA VB ψ r₀ s)))).re := fun C_ins => by
    let ops := preInsSlotOps P (LC.Ref k) VA VB s C_ins
    have hcomm_ops : ∀ (j i : Fin P.L), (i : ℕ) < (j : ℕ) → ∀ M,
        Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) i M) (ops j) := fun j i hij M => by
      have hne : i ≠ j := fun he => by have := congrArg Fin.val he; omega
      dsimp only [ops, preInsSlotOps]
      split_ifs
      · refine (comm_envRegOp_slotOp_ne P VA VB hne M).mul_right ?_
        show envRegOp i M * (C_ins ⊗ₖ 1) = (C_ins ⊗ₖ 1) * envRegOp i M
        rw [← liftRun_envRegOpRE]
        simp [liftRunRE, ← Matrix.mul_kronecker_mul]
      · exact comm_envRegOp_slotOp_ne P VA VB hne M
    let u := LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
      (envRegOp s (regKraus des none) *ᵥ
        (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
          ((C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
            recHistory P des VA VB ψ r₀ s)))
    have hvec_eq : ∀ r, (∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) →
        devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.finalWith P ops ψ =
          LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            tailProp P des VA VB r ((s : ℕ) + 1) u P.L := fun r hr => by
      rw [devOut_finalWith_eq P des ops hcomm_ops ψ r]
      congr 1
      rw [historyWith_eq_tailProp P des VA VB ops ψ r ((s : ℕ) + 1)
        (fun j hj => by simp [ops, preInsSlotOps, show j ≠ s from fun he => by
          have := congrArg Fin.val he; omega]) P.L s.isLt]
      congr 1
      rw [LC.historyWith, dif_pos s.isLt]
      have hpref_h : LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ s =
          recHistory P des VA VB ψ r₀ s := by
        have : ∀ m : ℕ, m ≤ (s : ℕ) →
            LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ m =
              recHistory P des VA VB ψ r₀ m := fun m hm => by
          induction m with
          | zero => simp [LC.historyWith_zero, recHistory, devHistory]
          | succ m ih =>
            have hlt : m < P.L := by omega
            rw [LC.historyWith, dif_pos hlt]
            dsimp only [recHistory, devHistory]
            rw [LC.historyWith, dif_pos hlt]
            congr 1
            rw [ih (by omega), hr ⟨m, hlt⟩ (by dsimp only; omega)]
            simp only [ops, preInsSlotOps, show (⟨m, hlt⟩ : Fin P.L) ≠ s from fun he => by
              have := congrArg Fin.val he; dsimp only at this; omega, ↓reduceIte,
              devSlot, sampleDevice]
            rfl
        exact this s le_rfl
      rw [hpref_h, hr s (Nat.lt_succ_self _), hr₀]
      dsimp only [ops, preInsSlotOps, u]
      simp only [↓reduceIte, Fin.eta, Matrix.mulVec_mulVec]
    have hterm_eq : ∀ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
        (star (ordSideOp P (LC.Ref k) k s *ᵥ
            (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.finalWith P ops ψ)) ⬝ᵥ
          (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ LC.finalWith P ops ψ)))).re =
        calibScalar C_w *
          (star (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              tailProp P des VA VB r ((s : ℕ) + 1) u P.L) ⬝ᵥ
            (liftRE P X₀ *ᵥ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
              tailProp P des VA VB r ((s : ℕ) + 1) u P.L))).re := fun r hr => by
      have hr' := (Finset.mem_filter.mp hr).2
      rw [hvec_eq r hr',
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        (ordSideOp_isHermitian P (LC.Ref k) k s).eq,
        show (star _ ᵥ* (ordSideOp P (LC.Ref k) k s * JiPlus ℛ des P.pattern HP.a s r .ref)) ⬝ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ _) =
          star _ ⬝ᵥ ((ordSideOp P (LC.Ref k) k s * JiPlus ℛ des P.pattern HP.a s r .ref *
            ordSideOp P (LC.Ref k) k s) *ᵥ _) by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec],
        hX_lift r hr', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← Complex.re_sum]
    have hbl_u : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → u ω = 0 := by
      intro j hj ⟨y, rf, κ⟩ hω
      have hne : j ≠ s := fun he => by have := congrArg Fin.val he; omega
      dsimp only [u]; rw [LC.midOp_mulVec_apply]
      refine Finset.sum_eq_zero fun y' _ => ?_
      have h1 : (envRegOp s (regKraus des none) *ᵥ
          (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
            ((C_ins ⊗ₖ 1) *ᵥ recHistory P des VA VB ψ r₀ s))) (y', rf, κ) = 0 := by
        simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
        refine Finset.sum_eq_zero fun ω1 _ => ?_
        split_ifs with hcond
        · have hκ1 : ω1.2.2 j = κ j := by
            have := congrFun hcond.2.2 j; simpa [Function.update_of_ne hne] using this.symm
          have h2 : (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
              ((C_ins ⊗ₖ 1) *ᵥ recHistory P des VA VB ψ r₀ s)) ω1 = 0 := by
            simp only [Matrix.mulVec, dotProduct, LC.slotOp_apply]
            refine Finset.sum_eq_zero fun ω2 _ => ?_
            split_ifs with hc2
            · have hκ2 : ω2.2.2 j = ω1.2.2 j := by
                have := congrFun hc2.2.2 j; simpa [Function.update_of_ne hne] using this.symm
              have h3 : ((C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
                  recHistory P des VA VB ψ r₀ s) ω2 = 0 := by
                simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
                refine Finset.sum_eq_zero fun ω3 _ => ?_
                split_ifs with hre
                · have hbl_s : recHistory P des VA VB ψ r₀ s ω3 = 0 := by
                    refine historyWith_blank P _ (fun j₁ i₁ hji ω' ω h0 => ?_) ψ s j (by omega) ω3
                      (by rw [← congrArg Prod.snd hre, hκ2, hκ1]; exact hω)
                    have hne1 : i₁ ≠ j₁ := fun he => by have := congrArg Fin.val he; omega
                    by_contra hneq
                    apply h0
                    simp only [devSlot, sampleDevice, Matrix.mul_apply, envRegOp_apply, LC.slotOp_apply]
                    refine Finset.sum_eq_zero fun ωa _ => ?_
                    by_cases h1 : ω'.1 = ωa.1 ∧ ω'.2.1 = ωa.2.1 ∧
                        Function.update ω'.2.2 j₁ none = Function.update ωa.2.2 j₁ none
                    · by_cases h2 : ωa.1.2 = ω.1.2 ∧ ωa.2.1 = ω.2.1 ∧ Function.update ωa.2.2 j₁ none = ω.2.2
                      · have he1 : ω'.2.2 i₁ = ωa.2.2 i₁ := by
                          have := congrFun h1.2.2 i₁; simpa [Function.update_of_ne hne1] using this
                        have he2 : ωa.2.2 i₁ = ω.2.2 i₁ := by
                          have := congrFun h2.2.2 i₁; simpa [Function.update_of_ne hne1] using this
                        exact (hneq (he1.trans he2)).elim
                      · rw [if_neg h2, mul_zero]
                    · rw [if_neg h1, zero_mul]
                  rw [hbl_s, mul_zero]
                · simp
              rw [show (∑ x, (C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) ω2 x *
                  recHistory P des VA VB ψ r₀ s x) =
                  ((C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
                    recHistory P des VA VB ψ r₀ s) ω2 from rfl, h3, mul_zero]
            · simp
          rw [show (∑ x, LC.slotOp P (LC.Ref k) VA VB s ω1 x *
              ∑ x_1, (C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) x x_1 *
                recHistory P des VA VB ψ r₀ s x_1) =
              (LC.slotOp P (LC.Ref k) VA VB s *ᵥ
                ((C_ins ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
                  recHistory P des VA VB ψ r₀ s)) ω1 from rfl, h2, mul_zero]
        · simp
      rw [h1, mul_zero]
    have htail := sum_fiber_tail_inner P des VA VB hA hB r₀ ((s : ℕ) + 1) s.isLt
      u u hbl_u hbl_u 1 X₀
      (fun t _ => suppLERE_one t)
      (fun t ht => suppLERE_mono (by omega) hX_supp)
      (fun j _ M => by rw [liftRunRE_one_eq]; exact Commute.one_left _)
      (fun j hj M => suppLERE_commute_envRegOp_gt P (by omega) hX_supp M)
      (fun j _ => by rw [liftRunRE_one_eq]; exact Commute.one_left _)
      (fun j hj => suppLERE_commute_slotOp_gt P VA VB (by omega) hX_supp)
    simp only [liftRE_one_eq, liftRunRE_one_eq, Matrix.one_mulVec] at htail
    rw [htail]
    dsimp only [u]
    have hmid_conj : (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ * liftRunRE P X₀ *
          LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s = liftRunRE P X₀ := by
      rw [Matrix.mul_assoc, (liftRunRE_commute_midOp P X₀ s).eq, ← Matrix.mul_assoc,
        LC.midOp_isometry, Matrix.one_mul]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec _ ((LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ * liftRunRE P X₀),
      hmid_conj]
    have hX_reg : (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none))ᴴ *
        liftRunRE P X₀ * envRegOp s (regKraus des none) = (2 : ℂ)⁻¹ • liftRunRE P X₀ := by
      have hdiag_o : ordPairOp (k := k) false 1 * regKraus des none =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp false 1 := by
        ext c' c; simp only [regKraus, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
          ordPairOp_apply]
        cases ordPart c' <;> cases ordPart c <;> simp [mul_comm]
      have hdiag_lo : (regKraus des none)ᴴ * ordPairOp (k := k) false 1 =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp false 1 := by
        ext c' c; simp only [regKraus, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
          Matrix.smul_apply, smul_eq_mul, ordPairOp_apply, Pi.star_apply]
        cases ordPart c' <;> cases ordPart c <;> simp [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have h2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      simp only [X₀, liftRunRE_mul_eq, liftRun_envRegOpRE, ← Matrix.mul_assoc,
        ← envRegOp_mul, envRegOp_conjTranspose]
      rw [Matrix.mul_assoc (envRegOp s ((regKraus des none)ᴴ * ordPairOp false 1) *
          liftRunRE P (ℛ_re.op2 .ref (.slotIn s) C_B)), ← envRegOp_mul, hdiag_o,
        envRegOp_smul, Matrix.mul_smul,
        show (regKraus des none)ᴴ * ordPairOp (k := k) false 1 =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp false 1 from hdiag_lo,
        envRegOp_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, h2inv]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none))ᴴ * liftRunRE P X₀ *
          envRegOp s (regKraus des none) = (2 : ℂ)⁻¹ • liftRunRE P X₀ from hX_reg,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    ring
  have hgoal_rw1 := hfiber_eval (gChiInsOp P S)
  have hgoal_rw2 := hfiber_eval (1 : CMatrix (Fin D × P.Mem))
  simp only [gChiSample] at *
  have hpre1 : ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
      (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *ᵥ
      recHistory P des VA VB ψ r₀ s = recHistory P des VA VB ψ r₀ s := by
    simp [Matrix.one_kronecker_one]
  have hpre_ops : preInsSlotOps P (LC.Ref k) VA VB s 1 = LC.slotOp P (LC.Ref k) VA VB := by
    funext j; dsimp only [preInsSlotOps]; split_ifs
    · rw [Matrix.one_kronecker_one, Matrix.mul_one]
    · rfl
  have hrec_eq : ∀ r, devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
      LC.finalWith P (preInsSlotOps P (LC.Ref k) VA VB s 1) ψ = recFinal P des VA VB ψ r := by
    intro r; rw [hpre_ops, recFinal, devFinal_eq]; rfl
  rw [hpre1] at hgoal_rw2
  simp_rw [hrec_eq] at hgoal_rw2
  rw [hgoal_rw1]; refine le_trans ?_ hgoal_rw2.ge
  have hcal_nn : 0 ≤ calibScalar C_w := calibScalar_nonneg (Cu_posDef des P.pattern HP.a s r₀).posSemidef
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hcal_nn)
  -- Apply `commute_gChiQ_pullback_slotA`!
  let Q := gChiDataOp S ⊗ₖ (1 : CMatrix P.Mem) ⊗ₖ
    (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
  let S_s := LC.slotOp P (LC.Ref k) VA VB s
  let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp (k := k) false 1)
  let M_re := ℛ_re.op2 .ref (.slotIn s) C_B
  have hX_diag : ∀ (r' r : LC.Ref k) (e' e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
      (f' f : Fin 2) (u' u v' v : TC.Dat k),
      e' s = some (Sum.inl (.ord f' u' v')) →
      e s = some (Sum.inl (.ord f u v)) →
      M_re (r', e') (r, e) ≠ 0 → f' = f ∧ v' = v := by
    intro r' r e' e f' f u' u v' v he' he hne
    have hlink := TC.Regs.op2_apply ℛ_re .ref (.slotIn s) C_B (r', e') (r, e)
    dsimp only [M_re] at hne
    rw [hlink] at hne
    have hpair_ne : ((ℛ_re.lens .ref).pair (ℛ_re.lens (.slotIn s))).link (r', e') (r, e) ≠ none := by
      intro h0; apply hne; rw [h0]; rfl
    have heq_s : Function.update e' s (some (Sum.inl (.ord f' u v'))) = e := by
      have hg_s' : (ℛ_re.lens (.slotIn s)).get (r', e') = some u' := by
        show (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get (e' s) = some u'
        rw [he']; rfl
      have hg_s : (ℛ_re.lens (.slotIn s)).get (r, e) = some u := by
        show (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get (e s) = some u
        rw [he]; rfl
      simp only [TC.Lens.link, TC.Lens.pair, hg_s', hg_s, Option.bind_some, ne_eq] at hpair_ne
      cases hg_r' : (ℛ_re.lens .ref).get (r', e') with
      | none => simp [hg_r'] at hpair_ne
      | some a' =>
        cases hg_r : (ℛ_re.lens .ref).get (r, e) with
        | none => simp [hg_r', hg_r] at hpair_ne
        | some a =>
          simp only [hg_r', hg_r, Option.map_some, Option.isSome_some, and_self, ↓reduceIte,
            Option.getD_some, Option.bind_some] at hpair_ne
          have hcond : (ℛ_re.lens .ref).set ((ℛ_re.lens (.slotIn s)).set (r', e') u) a = (r, e) := by
            by_contra hc; rw [if_neg hc] at hpair_ne; exact hpair_ne rfl
          have hsnd := congrArg Prod.snd hcond
          have hset_snd : ((ℛ_re.lens .ref).set ((ℛ_re.lens (.slotIn s)).set (r', e') u) a).2 =
              Function.update e' s (some (Sum.inl (.ord f' u v'))) := by
            show Function.update e' s ((TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).set (e' s) u) = _
            rw [he']; rfl
          exact hset_snd.symm.trans hsnd
    have heq_s := congrFun heq_s s
    simp only [Function.update_self, he, Option.some.injEq, Sum.inl.injEq,
      LC.Lab2.ord.injEq] at heq_s
    exact ⟨heq_s.1, heq_s.2.2⟩
  have hcomm_QA := commute_gChiQ_pullback_slotA P S (p := p) θ VB hsA M_re hX_diag
  dsimp only at hcomm_QA
  let A_mat := LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *
    (S_sᴴ * (o_runᴴ * liftRunRE P M_re * o_run) * S_s) *
    LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s
  have hA_psd : A_mat.PosSemidef := by
    have hCB_psd : C_B.PosSemidef := by
      have hK : (((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)ᴴ) = (1 : CMatrix (TC.Dat k)) ⊗ₖ C_w := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (Cu_posDef des P.pattern HP.a s r₀).isHermitian.eq]
      have hmid_psd : (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • (1 : CMatrix (TC.Dat k × TC.Dat k))).PosSemidef := by
        have hBp0 : (LC.bellProj (TC.Dat k)).PosSemidef := by
          rw [show LC.bellProj (TC.Dat k) = (LC.bellProj (TC.Dat k))ᴴ * LC.bellProj (TC.Dat k) by
            rw [LC.bellProj_isHermitian.eq, LC.bellProj_mul_self]]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        have hsm : ((4 ^ k : ℂ)⁻¹ • (1 : CMatrix (TC.Dat k × TC.Dat k))).PosSemidef := by
          rw [show (4 ^ k : ℂ)⁻¹ • (1 : CMatrix (TC.Dat k × TC.Dat k)) =
              (((4 : ℝ) ^ k)⁻¹ : ℝ) • (1 : CMatrix (TC.Dat k × TC.Dat k)) by
            ext i j; simp [Complex.real_smul]]
          exact Matrix.PosSemidef.one.smul (inv_nonneg.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k))
        exact hBp0.add hsm
      rw [show C_B = ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)ᴴ * _ * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w) by rw [hK]]
      exact hmid_psd.conjTranspose_mul_mul_same _
    have hM_psd : (liftRunRE P M_re).PosSemidef := by
      have hne_rs : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn s := by simp
      have h1 : M_re.PosSemidef := by
        have hKw : ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)ᴴ = (1 : CMatrix (TC.Dat k)) ⊗ₖ C_w := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            (Cu_posDef des P.pattern HP.a s r₀).isHermitian.eq]
        have hB_eq : C_B = ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w)ᴴ *
            (LC.bellProj (TC.Dat k) + (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w) := by
          rw [hKw]
        have hM_eq : M_re = (ℛ_re.op2 .ref (.slotIn s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w))ᴴ *
            (ℛ_re.op2 .ref (.slotIn s) (LC.bellProj (TC.Dat k)) +
              (4 ^ k : ℂ)⁻¹ • ℛ_re.op2 .ref (.slotIn s) 1) *
            ℛ_re.op2 .ref (.slotIn s) ((1 : CMatrix (TC.Dat k)) ⊗ₖ C_w) := by
          dsimp only [M_re]; rw [hB_eq, TC.Regs.op2_mul ℛ_re hne_rs, TC.Regs.op2_mul ℛ_re hne_rs,
            TC.Regs.op2_conjTranspose ℛ_re hne_rs, TC.Regs.op2_add, TC.Regs.op2_smul]
        have hBp : (ℛ_re.op2 .ref (.slotIn s) (LC.bellProj (TC.Dat k))).PosSemidef := by
          rw [show ℛ_re.op2 .ref (.slotIn s) (LC.bellProj (TC.Dat k)) =
              (ℛ_re.op2 .ref (.slotIn s) (LC.bellProj (TC.Dat k)))ᴴ *
              ℛ_re.op2 .ref (.slotIn s) (LC.bellProj (TC.Dat k)) by
            rw [TC.Regs.op2_conjTranspose ℛ_re hne_rs, ← TC.Regs.op2_mul ℛ_re hne_rs,
              LC.bellProj_isHermitian.eq, LC.bellProj_mul_self]]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        have h1p : (ℛ_re.op2 .ref (.slotIn s) (1 : CMatrix (TC.Dat k × TC.Dat k))).PosSemidef := by
          rw [show ℛ_re.op2 .ref (.slotIn s) (1 : CMatrix (TC.Dat k × TC.Dat k)) =
              (ℛ_re.op2 .ref (.slotIn s) (1 : CMatrix (TC.Dat k × TC.Dat k)))ᴴ *
              ℛ_re.op2 .ref (.slotIn s) (1 : CMatrix (TC.Dat k × TC.Dat k)) by
            rw [TC.Regs.op2_conjTranspose ℛ_re hne_rs, ← TC.Regs.op2_mul ℛ_re hne_rs,
              Matrix.conjTranspose_one, Matrix.mul_one]]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        rw [hM_eq]
        have hsm : ((4 ^ k : ℂ)⁻¹ • ℛ_re.op2 .ref (.slotIn s) (1 : CMatrix (TC.Dat k × TC.Dat k))).PosSemidef := by
          rw [show (4 ^ k : ℂ)⁻¹ • ℛ_re.op2 .ref (.slotIn s) (1 : CMatrix (TC.Dat k × TC.Dat k)) =
              (((4 : ℝ) ^ k)⁻¹ : ℝ) • ℛ_re.op2 .ref (.slotIn s) (1 : CMatrix (TC.Dat k × TC.Dat k)) by
            ext i j; simp [Complex.real_smul]]
          exact h1p.smul (inv_nonneg.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k))
        exact (hBp.add hsm).conjTranspose_mul_mul_same _
      exact Matrix.PosSemidef.kronecker Matrix.PosSemidef.one h1
    have hinner := (hM_psd.conjTranspose_mul_mul_same o_run).conjTranspose_mul_mul_same
      (S_s * LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)
    simpa only [A_mat, Matrix.conjTranspose_mul, LC.blankProj_conjTranspose, Matrix.mul_assoc] using hinner
  have hQ_herm : Qᴴ = Q := by
    show (gChiDataOp S ⊗ₖ (1 : CMatrix P.Mem) ⊗ₖ _)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one,
      show (gChiDataOp S)ᴴ = gChiDataOp S by
        show (S.pathProj .zero * S.Zh)ᴴ = S.pathProj .zero * S.Zh
        rw [Matrix.conjTranspose_mul, S.conjTranspose_Zh, S.conjTranspose_pathProj,
          (S.commute_Zh_pathProj .zero).eq]]
  have hQ_sq : Q * Q = (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
      (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
    simp only [Q, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 2
    calc S.pathProj .zero * S.Zh * (S.pathProj .zero * S.Zh)
        = S.pathProj .zero * (S.Zh * S.pathProj .zero) * S.Zh := by simp only [Matrix.mul_assoc]
      _ = S.pathProj .zero * (S.pathProj .zero * S.Zh) * S.Zh := by
          rw [(S.commute_Zh_pathProj .zero).eq]
      _ = (S.pathProj .zero * S.pathProj .zero) * (S.Zh * S.Zh) := by simp only [Matrix.mul_assoc]
      _ = S.pathProj .zero := by simp
  have hPc_eq : A_mat - Qᴴ * A_mat * Q = (1 - Q * Q)ᴴ * A_mat * (1 - Q * Q) := by
    have hQ2h : (Q * Q)ᴴ = Q * Q := by rw [Matrix.conjTranspose_mul, hQ_herm]
    have hQ2i : (Q * Q) * (Q * Q) = Q * Q := by
      simp only [hQ_sq, ← Matrix.mul_kronecker_mul, S.pathProj_mul_pathProj_self, Matrix.mul_one]
    have hPc_h : (1 - Q * Q)ᴴ = 1 - Q * Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ2h]
    have hPc_i : (1 - Q * Q) * (1 - Q * Q) = 1 - Q * Q := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ2i,
        sub_self, sub_zero]
    have hPc_c : Commute (1 - Q * Q) A_mat :=
      (Commute.one_left _).sub_left (hcomm_QA.mul_left hcomm_QA)
    calc A_mat - Qᴴ * A_mat * Q
        = A_mat - A_mat * (Q * Q) := by rw [hQ_herm, hcomm_QA.eq, Matrix.mul_assoc]
      _ = A_mat * (1 - Q * Q) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = A_mat * ((1 - Q * Q) * (1 - Q * Q)) := by rw [hPc_i]
      _ = (1 - Q * Q)ᴴ * A_mat * (1 - Q * Q) := by
          rw [hPc_h, ← Matrix.mul_assoc, ← hPc_c.eq]
  have hdiff := (Complex.nonneg_iff.1
    ((hA_psd.conjTranspose_mul_mul_same (1 - Q * Q)).dotProduct_mulVec_nonneg
      (recHistory P des VA VB ψ r₀ s))).1
  rw [← hPc_eq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff
  have hbl_h : LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
      recHistory P des VA VB ψ r₀ s = recHistory P des VA VB ψ r₀ s := by
    funext ω; rw [LC.blankProj_mulVec_apply]
    split_ifs with hω <;> [rfl; exact (recHistory_blank P des VA VB ψ r₀ s ω hω).symm]
  have hbl_Qh : LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
      (Q *ᵥ recHistory P des VA VB ψ r₀ s) = Q *ᵥ recHistory P des VA VB ψ r₀ s := by
    funext ω; rw [LC.blankProj_mulVec_apply]
    split_ifs with hω
    · rfl
    · symm; simp only [Matrix.mulVec, dotProduct, Q, Matrix.kroneckerMap_apply, Matrix.one_apply]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      split_ifs with h1 h2
      · rw [recHistory_blank P des VA VB ψ r₀ s ω' (by rw [← congrFun (congrArg Prod.snd h2) s]; exact hω), mul_zero]
      all_goals simp only [mul_zero, zero_mul]
  have hquad : ∀ u, LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ u = u →
      star (S_s *ᵥ u) ⬝ᵥ (liftRunRE P X₀ *ᵥ (S_s *ᵥ u)) = star u ⬝ᵥ (A_mat *ᵥ u) := fun u hu => by
    have hX0_lift : liftRunRE P X₀ = o_runᴴ * liftRunRE P M_re * o_run := by
      have hoh : o_runᴴ = o_run := by
        dsimp only [o_run]; rw [envRegOp_conjTranspose]; congr 1
        ext c' c; rw [Matrix.conjTranspose_apply, ordPairOp_apply, ordPairOp_apply]
        cases ordPart c' with
        | none => cases ordPart c <;> simp
        | some p' => cases ordPart c with
          | none => rcases p' with ⟨s', _, _, _⟩; cases s' <;> simp
          | some p =>
            rcases p' with ⟨s', f', u', v'⟩; rcases p with ⟨s₁, f₁, u₁, v₁⟩
            cases s' <;> cases s₁ <;> simp [Matrix.one_apply, eq_comm]
            fin_cases f' <;> fin_cases f₁ <;> simp [and_comm]
      simp only [X₀, M_re, liftRunRE_mul_eq, liftRun_envRegOpRE, o_run, hoh]
    rw [hX0_lift]
    conv_lhs => rw [← hu]
    simp only [A_mat, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.conjTranspose_mul, LC.blankProj_conjTranspose, Matrix.mul_assoc]
  have hL_q := congrArg Complex.re (hquad (Q *ᵥ recHistory P des VA VB ψ r₀ s) hbl_Qh)
  have hR_q := congrArg Complex.re (hquad (recHistory P des VA VB ψ r₀ s) hbl_h)
  have hQ_move : star (Q *ᵥ recHistory P des VA VB ψ r₀ s) ⬝ᵥ
        (A_mat *ᵥ (Q *ᵥ recHistory P des VA VB ψ r₀ s)) =
      star (recHistory P des VA VB ψ r₀ s) ⬝ᵥ
        ((Qᴴ * A_mat * Q) *ᵥ recHistory P des VA VB ψ r₀ s) := by
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_assoc]
  rw [hQ_move] at hL_q
  change (star (S_s *ᵥ (Q *ᵥ _)) ⬝ᵥ (liftRunRE P X₀ *ᵥ (S_s *ᵥ (Q *ᵥ _)))).re ≤
    (star (S_s *ᵥ _) ⬝ᵥ (liftRunRE P X₀ *ᵥ (S_s *ᵥ _))).re
  linarith

set_option maxHeartbeats 4000000 in
/-- Local copy of `LAppSumChi.sum_chi_sq_le` for arbitrary `p ∈ [0, 1]` at `K = 255`,
`cs.lam ≤ 1 / 1024` (proved from `LAppCoherent.coherent_rowsign_J` and `coherent_counts_JPlus`). -/
theorem gSumChi_sq_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 1024)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k) :
    let ℛ := uvOutRegs P S
    ∑ r, ∑ ω,
        ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            (2 : ℂ) • (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ
                gChiSample P (LC.Ref k) S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
                  (LC.basisInput S false) s r))) ω‖ ^ 2 ≤
      (2 * (10 : ℝ) ^ 7 / cs.lam ^ 2) * HP.b ^ 2 := by
  intro ℛ
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
    have h := LC.basisInput_norm S false
    simpa [ψ] using h
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  have hKlam : (255 : ℝ) * cs.lam ≤ 1 / 4 := by linarith
  have hchi_norm : ‖gChiInsOp P S‖ ≤ 1 := by
    have hd : ‖gChiDataOp S‖ ≤ 1 := norm_zetaDataOp_le S |>.trans_eq rfl |> fun _ => by
      refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
      have hH : (gChiDataOp S)ᴴ = gChiDataOp S := by
        show (S.pathProj .zero * S.Zh)ᴴ = S.pathProj .zero * S.Zh
        rw [Matrix.conjTranspose_mul, S.conjTranspose_Zh, S.conjTranspose_pathProj,
          (S.commute_Zh_pathProj .zero).eq]
      have hsq : gChiDataOp S * gChiDataOp S = S.pathProj .zero := by
        calc S.pathProj .zero * S.Zh * (S.pathProj .zero * S.Zh)
            = S.pathProj .zero * (S.Zh * S.pathProj .zero) * S.Zh := by simp only [Matrix.mul_assoc]
          _ = S.pathProj .zero * (S.pathProj .zero * S.Zh) * S.Zh := by
              rw [(S.commute_Zh_pathProj .zero).eq]
          _ = (S.pathProj .zero * S.pathProj .zero) * (S.Zh * S.Zh) := by simp only [Matrix.mul_assoc]
          _ = S.pathProj .zero := by simp
      have hle : S.pathProj .zero ≤ (1 : CMatrix (Fin D)) := by
        rw [Matrix.le_iff]
        have hsub : (1 - S.pathProj .zero)ᴴ * (1 - S.pathProj .zero) = 1 - S.pathProj .zero := by
          simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, S.conjTranspose_pathProj,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            S.pathProj_mul_pathProj_self, sub_self, sub_zero]
        rw [← hsub]; exact Matrix.posSemidef_conjTranspose_mul_self _
      rw [TC.sum_norm_sq_mulVec_eq, hH, hsq]
      simpa using TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v
    exact (TC.norm_kronecker_one_le (gChiDataOp S)).trans hd
  let mask : Fin P.L → Bool := fun s => !P.pattern s
  let I := Finset.univ.filter fun s : Fin P.L => mask s = true
  let w (r : SampleSeq P.L des) :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
      Ji ℛ des P.pattern HP.a s r .ref *ᵥ
        (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r)
  have hflt_eq : ∀ r : SampleSeq P.L des,
      Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none) =
      Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none) := fun r => by
    ext s; simp [mask]
  have hpull4 : ∑ r, ∑ ω,
      ‖(∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          (2 : ℂ) • (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r))) ω‖ ^ 2 =
      4 * ∑ r, ∑ ω, ‖w r ω‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [hflt_eq r, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.smul_sum]
    change ‖((2 : ℂ) • w r) ω‖ ^ 2 = 4 * ‖w r ω‖ ^ 2
    simp [Pi.smul_apply, mul_pow]; norm_num
  rw [hpull4]
  let z (s : Fin P.L) : CoherentSummand P (LC.Ref k) des :=
    CoherentSummand.ofPreIns P (LC.Ref k) des VA VB hA hB ψ hψ s (gChiInsOp P S) hchi_norm
  have hz_vec : ∀ s r, (z s).vec r = gChiSample P (LC.Ref k) S des VA VB ψ s r := fun s r =>
    CoherentSummand.ofPreIns_vec P (LC.Ref k) des VA VB hA hB ψ hψ s (gChiInsOp P S) hchi_norm r
  have h1 := coherent_rowsign_J P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
    TC.Lens.Lawful.whole.fst.snd des HP hL (K := 255) (by norm_num) hKlam mask
    (Y := .ref) (fun j _ => by simp) z (q := 0) (fun s _ => by simp [z, CoherentSummand.ofPreIns])
  dsimp only at h1
  have hz_nb : ∀ s, (z s).normBound = 1 := fun _ => rfl
  simp only [Nat.cast_zero, mul_zero, add_zero, hz_vec, hz_nb,
    one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← sq] at h1
  have h1_c : ∑ r, ∑ ω, ‖w r ω‖ ^ 2 ≤
      (384 / cs.lam + 1248 * (255 : ℝ) + 145776) * HP.b *
        ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r))).re +
        1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b) := h1
  have h2 := gSumChi_JPlus_dom P S des HP hp θ
  -- Step 3: `coherent_counts_JPlus` at `K = 255`, `q = 0`, single plain summand.
  let ξ (_ : PUnit.{1}) : CoherentSummand P (LC.Ref k) des :=
    CoherentSummand.ofPlain P (LC.Ref k) des VA VB hA hB ψ hψ
  have h3 := coherent_counts_JPlus P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
    TC.Lens.Lawful.whole.fst.snd des HP hL (K := 255) (by norm_num) hKlam mask
    (Y := .ref) (fun j _ => by simp) ({PUnit.unit} : Finset PUnit.{1}) ξ (q := 0)
    (fun _ _ => by simp [ξ, CoherentSummand.ofPlain])
  dsimp only at h3
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
    Nat.cast_zero, mul_zero, add_zero, ξ, CoherentSummand.ofPlain_vec] at h3
  have hnorm1 : ∑ r : SampleSeq P.L des, ∑ ω, ‖recFinal P des VA VB ψ r ω‖ ^ 2 = 1 := by
    change ∑ r, devMass P (sampleDevice P.L des) VA VB ψ r = 1
    rw [devMass_sum P (sampleDevice P.L des) VA VB hA hB ψ, hψ]
  have hnb1 : (CoherentSummand.ofPlain P (LC.Ref k) des VA VB hA hB ψ hψ).normBound = 1 := rfl
  rw [hnorm1, hnb1, mul_one, one_pow, mul_one] at h3
  -- Combine constants at `K = 255`, `cs.lam ≤ 1 / 1024`.
  set A_K : ℝ := 384 / cs.lam + 1248 * 255 + 145776
  set B_K : ℝ := 192 / cs.lam + 624 * 255 + 72504
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hb0 : 0 < HP.b := HP.b_pos
  have hA_le : A_K ≤ 900 / cs.lam := by
    dsimp only [A_K]; rw [le_div_iff₀ hlam0, add_mul, add_mul, div_mul_cancel₀ _ hlam0.ne']; linarith
  have hB_le : B_K ≤ 450 / cs.lam := by
    dsimp only [B_K]; rw [le_div_iff₀ hlam0, add_mul, add_mul, div_mul_cancel₀ _ hlam0.ne']; linarith
  have hA0 : 0 ≤ A_K := by dsimp only [A_K]; positivity
  have hB0 : 0 ≤ B_K := by dsimp only [B_K]; positivity
  have hexp : Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ (64 * HP.b ^ 6)⁻¹ := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 6 * HP.b) (by positivity) 7
    have hterm : (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) ≤
        ∑ i ∈ Finset.range 7, (6 * HP.b) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (6 * HP.b) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.2 (by decide))
    have h64 : 64 * HP.b ^ 6 ≤ (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) := by
      have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [this]; nlinarith [pow_nonneg hb0.le 6]
    have hle6 : Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ Real.exp (-(6 * HP.b)) :=
      Real.exp_le_exp.2 (by linarith)
    refine hle6.trans ?_
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (h64.trans (hterm.trans hsum))
  have hcard_sq : (I.card : ℝ) ^ 2 ≤ 4 * HP.b ^ 6 := by
    have hc1 : (I.card : ℝ) ≤ 2 * HP.b ^ 3 := by
      calc (I.card : ℝ) ≤ (P.L : ℝ) := by
            exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin P.L)) _).trans (by simp)
        _ ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ ≤ 2 * HP.b ^ 3 := by linarith [HP.m_le_b_cube]
    nlinarith [sq_nonneg (I.card : ℝ), pow_nonneg hb0.le 3]
  have h1' : ∑ r, ∑ ω, ‖w r ω‖ ^ 2 ≤
      A_K * HP.b * ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r) ⬝ᵥ
            (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r))).re +
        1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b) := by
    exact h1_c
  have hmain : ∑ r, ∑ ω, ‖w r ω‖ ^ 2 ≤
      A_K * B_K * HP.b ^ 2 +
        (A_K * 5856 * HP.b + 1317600 * (I.card : ℝ) ^ 2) * Real.exp (-(255 / 32 : ℝ) * HP.b) := by
    calc ∑ r, ∑ ω, ‖w r ω‖ ^ 2
        ≤ A_K * HP.b * ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
            (star (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r) ⬝ᵥ
              (JiPlus ℛ des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ gChiSample P (LC.Ref k) S des VA VB ψ s r))).re +
          1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b) := h1'
      _ ≤ A_K * HP.b * (B_K * HP.b + 5856 * Real.exp (-(255 / 32 : ℝ) * HP.b)) +
          1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b) :=
            add_le_add (mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hA0 hb0.le)) le_rfl
      _ = _ := by ring
  have hAB : A_K * B_K * HP.b ^ 2 ≤ (405000 / cs.lam ^ 2) * HP.b ^ 2 := by
    calc A_K * B_K * HP.b ^ 2 ≤ (900 / cs.lam) * (450 / cs.lam) * HP.b ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA_le hB_le hB0 (by positivity)) (by positivity)
      _ = (405000 / cs.lam ^ 2) * HP.b ^ 2 := by ring
  have ht1 : A_K * 5856 * HP.b * Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ (108 / cs.lam ^ 2) * HP.b ^ 2 := by
    have hb7 : 1 ≤ HP.b ^ 7 := one_le_pow₀ hb1
    calc A_K * 5856 * HP.b * Real.exp (-(255 / 32 : ℝ) * HP.b)
        ≤ (900 / cs.lam) * 5856 * HP.b * (64 * HP.b ^ 6)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hb0.le) hexp (Real.exp_pos _).le (by positivity)
      _ = (82350 / cs.lam) * (HP.b ^ 2 / HP.b ^ 7) := by field_simp [hb0.ne', hlam0.ne']; ring
      _ ≤ (82350 / cs.lam) * HP.b ^ 2 := by gcongr; exact div_le_self (by positivity) hb7
      _ ≤ (108 / cs.lam ^ 2) * HP.b ^ 2 := by
          have : 82350 / cs.lam ≤ 108 / cs.lam ^ 2 := by
            rw [div_le_div_iff₀ hlam0 (by positivity)]; nlinarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have ht2 : 1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ (1 / cs.lam ^ 2) * HP.b ^ 2 := by
    have hb2 : 1 ≤ HP.b ^ 2 := one_le_pow₀ hb1
    calc 1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b)
        ≤ 1317600 * (4 * HP.b ^ 6) * (64 * HP.b ^ 6)⁻¹ :=
          mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
      _ = 82350 := by field_simp [hb0.ne']; ring
      _ ≤ 1 / cs.lam ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      _ ≤ (1 / cs.lam ^ 2) * HP.b ^ 2 := le_mul_of_one_le_right (by positivity) hb2
  have hfac : 0 ≤ HP.b ^ 2 / cs.lam ^ 2 := by positivity
  calc 4 * ∑ r, ∑ ω, ‖w r ω‖ ^ 2
      ≤ 4 * (A_K * B_K * HP.b ^ 2 +
          (A_K * 5856 * HP.b * Real.exp (-(255 / 32 : ℝ) * HP.b) +
            1317600 * (I.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b))) := by
        linarith
    _ ≤ 4 * ((405000 / cs.lam ^ 2) * HP.b ^ 2 +
          ((108 / cs.lam ^ 2) * HP.b ^ 2 + (1 / cs.lam ^ 2) * HP.b ^ 2)) := by linarith
    _ = 4 * 405109 * (HP.b ^ 2 / cs.lam ^ 2) := by ring
    _ ≤ 2 * (10 : ℝ) ^ 7 * (HP.b ^ 2 / cs.lam ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hfac
    _ = (2 * (10 : ℝ) ^ 7 / cs.lam ^ 2) * HP.b ^ 2 := by ring

set_option maxHeartbeats 2000000 in
open scoped Classical in
private theorem zetaSample_bad_mass_le
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k)
    (t' : Fin P.L) :
    ∑ r ∈ Finset.univ.filter (fun r => r ∉ Good des P.pattern HP.T₀ 255),
        ∑ ω, ‖zetaSample P (LC.Ref k) S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
          (LC.basisInput S false) t' r ω‖ ^ 2 ≤
      10 * Real.exp (-(15 * HP.b)) := by
  classical
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := LC.basisInput_norm S false
  let zs := zetaSummand P (LC.Ref k) S des VA VB hA hB ψ hψ t'
  let P' := zs.sched.toProtocol
  have hb_exp := bad_mass_le_exp P' des zs.VA zs.VB zs.hA zs.hB zs.ψ zs.hψ
    HP hL (K := 255) (by norm_num)
  have hstep1 : ∑ r ∈ Finset.univ.filter (fun r => r ∉ Good des P.pattern HP.T₀ 255),
        ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t' r ω‖ ^ 2 ≤
      ∑ r ∈ Finset.univ.filter (fun r => r ∉ Good des P.pattern HP.T₀ 255),
        ∑ ω, ‖recFinal P' des zs.VA zs.VB zs.ψ r ω‖ ^ 2 := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hv : zetaSample P (LC.Ref k) S des VA VB ψ t' r =
        junkMap (Out := Fin 2 × Fin D) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (J₁ := P.Junk) (J₂ := zs.sched.Junk) (L := P.L) zs.junkOp *ᵥ
          recFinal P' des zs.VA zs.VB zs.ψ r := by
      rw [← zetaSummand_vec P (LC.Ref k) S des VA VB hA hB ψ hψ t' r]
      change (1 : CMatrix _) *ᵥ (junkMap zs.junkOp *ᵥ recFinal P' des zs.VA zs.VB zs.ψ r) = _
      exact Matrix.one_mulVec _
    rw [hv]
    exact junkMap_mulVec_normSq_le (Out := Fin 2 × Fin D) (R := LC.Ref k)
      (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (J₁ := P.Junk) (J₂ := zs.sched.Junk) (L := P.L)
      zs.hjunk (recFinal P' des zs.VA zs.VB zs.ψ r)
  have hto : ∑ r ∈ Finset.univ.filter (fun r => r ∉ Good des P.pattern HP.T₀ 255),
        ∑ ω, ‖recFinal P' des zs.VA zs.VB zs.ψ r ω‖ ^ 2 =
      ((recordLaw P' des zs.VA zs.VB zs.hA zs.hB zs.ψ zs.hψ).law.toOuterMeasure
        (Good des P.pattern HP.T₀ 255)ᶜ).toReal := by
    rw [Records.toOuterMeasure_eq_ofReal_expect, ENNReal.toReal_ofReal (by
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (Records.mass_nonneg _ _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _))]
    unfold Records.expect
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ Good des P.pattern HP.T₀ 255
    · rw [if_neg (not_not.2 hr), Set.indicator_of_notMem (by simp [hr]), mul_zero]
    · rw [if_pos hr, Set.indicator_of_mem (Set.mem_compl hr), mul_one]; dsimp only [recordLaw]; rw [devLaw_mass, devMass]
  have h2 : ∑ r ∈ Finset.univ.filter (fun r => r ∉ Good des P.pattern HP.T₀ 255),
        ∑ ω, ‖recFinal P' des zs.VA zs.VB zs.ψ r ω‖ ^ 2 ≤
      10 * Real.exp (-(1 / 16 : ℝ) * 255 * HP.b) := by
    rw [hto]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb_exp
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  exact hstep1.trans (h2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith [HP.b_pos])) (by norm_num)))

set_option maxHeartbeats 2500000 in
/-- **`eq:uncorrected` for the coherent `ζ_t` sum** (`sampling.tex` line 642): for any fixed
`A`-slot `s`, applying `LAppUncorrected.uncorrected_of_tails` with `K_good = 255`,
`d = 96 * HP.T₀ + 1`, `u = 40 * HP.T₀`, `α = exp(-10 * HP.b)` and slack `q = 1` at `t'` gives
`∑_r ∑_{t < s, B, r t = none} ⟨o_t w r, E_{st}(r) (o_t w r)⟩ ≤ (10⁴ / λ) b ‖w‖² + 10⁷ exp(-3 b)`. -/
theorem uncorrected_zeta_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 1024)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k)
    {s : Fin P.L} (hs : P.pattern s = false) :
    let ℛ := uvOutRegs P S
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let ψ := LC.basisInput S false
    let w (r : SampleSeq P.L des) : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
      ∑ t' ∈ Finset.univ.filter (fun t' : Fin P.L =>
          uncorrMask P.pattern s t' = true ∧ r t' = none ∧ r s = none),
        EstSample ℛ des P.pattern HP.a s t' r *ᵥ
          (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ
              (ordSideOp P (LC.Ref k) k t' *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r)))
    ∑ r, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L =>
        uncorrMask P.pattern s t = true ∧ r t = none),
        (star (ordSideOp P (LC.Ref k) k t *ᵥ w r) ⬝ᵥ
          (EstSample ℛ des P.pattern HP.a s t r *ᵥ (ordSideOp P (LC.Ref k) k t *ᵥ w r))).re ≤
      ((10 : ℝ) ^ 4 / cs.lam) * HP.b * (∑ r, ∑ ω, ‖w r ω‖ ^ 2) +
        (10 : ℝ) ^ 7 * Real.exp (-(3 * HP.b)) := by
  intro ℛ VA VB ψ w
  classical
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := LC.basisInput_norm S false
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le
    omega
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  have hKlam : (255 : ℝ) * cs.lam ≤ 1 / 4 := by linarith
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
  let b : ℝ := HP.b
  let n : ℝ := (2 : ℝ) ^ k
  have hb1 : 1 ≤ b := HP.one_le_b
  have hb0 : 0 < b := HP.b_pos
  have hn1 : 1 ≤ n := one_le_pow₀ (by norm_num)
  have hn0 : 0 < n := by positivity
  have hnb : n ≤ b := HP.n_le_b
  have hmb3 : (HP.m : ℝ) ≤ b ^ 3 := HP.m_le_b_cube
  let mask := uncorrMask P.pattern s
  let I : Finset (Fin P.L) := Finset.univ.filter fun t' => mask t' = true
  let B (t' : Fin P.L) (r : SampleSeq P.L des) :
      CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
    if mask t' = true ∧ r t' = none ∧ r s = none then
      EstSample ℛ des P.pattern HP.a s t' r *
        Ji ℛ des P.pattern HP.a s r .ref *
        ordSideOp P (LC.Ref k) k s *
        ordSideOp P (LC.Ref k) k t'
    else 0
  have hw_eq : ∀ r, w r = ∑ t' ∈ I, B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r := fun r => by
    dsimp only [w, B, I]
    rw [Finset.sum_filter]
    have h1 : ∀ t' ∈ Finset.univ.filter (fun t' : Fin P.L => uncorrMask P.pattern s t' = true),
        (if mask t' = true ∧ r t' = none ∧ r s = none then
          EstSample ℛ des P.pattern HP.a s t' r *
            Ji ℛ des P.pattern HP.a s r .ref *
            ordSideOp P (LC.Ref k) k s *
            ordSideOp P (LC.Ref k) k t'
        else 0) *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r =
        if uncorrMask P.pattern s t' = true ∧ r t' = none ∧ r s = none then
          EstSample ℛ des P.pattern HP.a s t' r *ᵥ
            (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ
                (ordSideOp P (LC.Ref k) k t' *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r)))
        else 0 := fun t' _ => by
      dsimp only [mask]; split_ifs <;> simp only [Matrix.mulVec_mulVec, Matrix.zero_mulVec, Matrix.mul_assoc]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun t' _ => by
      by_cases ht' : uncorrMask P.pattern s t' = true
      · have h2 := h1 t' (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩)
        dsimp only [mask]; rw [if_pos ht', h2]
      · dsimp only [mask]; simp [ht']
  have hB_norm : ∀ t' r, ‖B t' r‖ ≤ 94 := fun t' r => by
    dsimp only [B]
    split_ifs with h
    · have hst : s ≠ t' := fun he => by
        subst he; have := ((uncorrMask_eq_true P.pattern s s).1 h.1).1; omega
      have h1 : ‖EstSample ℛ des P.pattern HP.a s t' r‖ ≤ 25 / 4 :=
        norm_EstSample_le_quarter ℛ des P.pattern HP.a HP.a_pos.le cs.lam_pos.le hlam8 hbd hst r
      have h2 : ‖Ji ℛ des P.pattern HP.a s r .ref‖ ≤ 15 :=
        norm_Ji_le_fifteen ℛ des P.pattern HP.a HP.a_pos.le cs.lam_pos.le hlam8 hbd s r (by simp)
      have h3 : ‖ordSideOp P (LC.Ref k) k s‖ ≤ 1 := norm_ordSideOp_le P (LC.Ref k) s
      have h4 : ‖ordSideOp P (LC.Ref k) k t'‖ ≤ 1 := norm_ordSideOp_le P (LC.Ref k) t'
      calc ‖EstSample ℛ des P.pattern HP.a s t' r * Ji ℛ des P.pattern HP.a s r .ref *
              ordSideOp P (LC.Ref k) k s * ordSideOp P (LC.Ref k) k t'‖
          ≤ ‖EstSample ℛ des P.pattern HP.a s t' r * Ji ℛ des P.pattern HP.a s r .ref *
              ordSideOp P (LC.Ref k) k s‖ * ‖ordSideOp P (LC.Ref k) k t'‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖EstSample ℛ des P.pattern HP.a s t' r * Ji ℛ des P.pattern HP.a s r .ref‖ *
              ‖ordSideOp P (LC.Ref k) k s‖ * ‖ordSideOp P (LC.Ref k) k t'‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (‖EstSample ℛ des P.pattern HP.a s t' r‖ * ‖Ji ℛ des P.pattern HP.a s r .ref‖) *
              ‖ordSideOp P (LC.Ref k) k s‖ * ‖ordSideOp P (LC.Ref k) k t'‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ (25 / 4 * 15) * 1 * 1 := by gcongr
        _ ≤ 94 := by norm_num
    · rw [norm_zero]; norm_num
  have hB_comm : ∀ t' r j, mask j = true → j ≠ t' → ∀ M,
      Commute (B t' r) (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j M) := by
    intro t' r j hj hjt M
    dsimp only [B]; split_ifs with h
    · have hjs : s ≠ j := fun he => by
        subst he; have := ((uncorrMask_eq_true P.pattern s s).1 hj).1; omega
      have hst : s ≠ t' := fun he => by
        subst he; have := ((uncorrMask_eq_true P.pattern s s).1 h.1).1; omega
      exact (((commute_EstSample_envRegOp_of_ne P _ _ S.lens_lawful.snd.fst _
            des P.pattern HP.a hst hjs hjt.symm r M).mul_left
          (commute_Ji_envRegOp_of_ne P _ _ S.lens_lawful.snd.fst _
            des P.pattern HP.a hjs (by simp) ⟨by simp, by simp⟩ r M)).mul_left
        (envRegOp_commute hjs _ M)).mul_left
        (envRegOp_commute hjt.symm _ M)
    · exact Commute.zero_left _
  have hB_unsamp : ∀ t' rs,
      unsampOut P (LC.Ref k) des mask rs * B t' (fun i => (rs i).sample) =
        B t' (fun i => (rs i).sample) * unsampOut P (LC.Ref k) des mask rs := by
    intro t' rs
    -- For `r t' = none`, either `rs t' = .survive` (gives `ordPairOp true 1`, commuting with `B t'`),
    -- or `rs t' = .discard` (gives `1 - ordPairOp true 1`, killing `ordSideOp t'`).
    let r := fun i => (rs i).sample
    dsimp only [B]
    split_ifs with h
    · have hmt' : mask t' = true := h.1
      have hpt' : P.pattern t' = true := ((uncorrMask_eq_true P.pattern s t').1 hmt').2
      have hst : s ≠ t' := fun he => by
        subst he; have := ((uncorrMask_eq_true P.pattern s s).1 hmt').1; omega
      have hcomm_t' : Commute (unsampStepKraus des P.pattern mask t' (rs t'))
          (ordPairOp (k := k) true 1) := by
        cases hrs : rs t' with
        | sampled _ _ => simp [unsampStepKraus]
        | discard =>
          simp only [unsampStepKraus, if_pos hmt', hpt']
          exact (Commute.one_left _).sub_left (Commute.refl _)
        | survive =>
          simp only [unsampStepKraus, if_pos hmt', hpt']; exact Commute.refl _
      have hU_eq : unsampOut P (LC.Ref k) des mask rs =
          envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t'
            (unsampStepKraus des P.pattern mask t' (rs t')) *
          Matrix.of (fun ω' ω =>
            if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ω'.2.2 t' = ω.2.2 t' then
              ∏ j ∈ Finset.univ.erase t',
                unsampStepKraus des P.pattern mask j (rs j) (ω'.2.2 j) (ω.2.2 j)
            else 0) := by
        ext ω' ω
        simp only [unsampOut, envTensorOut, Matrix.mul_apply, envRegOp_apply, Matrix.of_apply]
        let ω₀ := (ω'.1, ω'.2.1, Function.update ω'.2.2 t' (ω.2.2 t'))
        rw [Finset.sum_eq_single ω₀]
        · have hiff : (ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1) ↔
              ((ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧ Function.update ω'.2.2 t' none = Function.update ω₀.2.2 t' none) ∧
               (ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧ ω₀.2.2 t' = ω.2.2 t')) := by
            simp [ω₀, Function.update_idem]
          by_cases hxr : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
          · rw [if_pos hxr, if_pos (hiff.1 hxr).1, if_pos (hiff.1 hxr).2,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t')]
            refine congrArg₂ (· * ·) (by simp [ω₀]) (Finset.prod_congr rfl fun j hj => ?_)
            have hne : j ≠ t' := (Finset.mem_erase.mp hj).1
            dsimp only [ω₀]; rw [Function.update_of_ne hne]
          · rw [if_neg hxr]
            split_ifs with h1 h2
            · exact (hxr (hiff.2 ⟨h1, h2⟩)).elim
            · simp
            · simp
            · simp
        · intro ω₁ _ hne
          split_ifs with h1 h2
          · exfalso; apply hne
            refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm (funext fun j => ?_))
            by_cases hj : j = t'
            · subst hj; simpa [ω₀] using h2.2.2
            · have := congrFun h1.2.2 j; simpa [ω₀, Function.update_of_ne hj] using this.symm
          · simp
          · simp
          · simp
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have hcomm_rest : Commute (EstSample ℛ des P.pattern HP.a s t' r *
            Ji ℛ des P.pattern HP.a s r .ref *
            ordSideOp P (LC.Ref k) k s *
            ordSideOp P (LC.Ref k) k t')
          (Matrix.of (fun ω' ω =>
            if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ω'.2.2 t' = ω.2.2 t' then
              ∏ j ∈ Finset.univ.erase t',
                unsampStepKraus des P.pattern mask j (rs j) (ω'.2.2 j) (ω.2.2 j)
            else 0)) := by
        have hfac : ∀ (T : Finset (Fin P.L)), t' ∉ T →
            Commute (EstSample ℛ des P.pattern HP.a s t' r *
              Ji ℛ des P.pattern HP.a s r .ref *
              ordSideOp P (LC.Ref k) k s *
              ordSideOp P (LC.Ref k) k t')
              (Matrix.of fun ω' ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ j, j ∉ T → ω'.2.2 j = ω.2.2 j then
                  ∏ j ∈ T, unsampStepKraus des P.pattern mask j (rs j) (ω'.2.2 j) (ω.2.2 j)
                else 0) := by
          intro T htT
          induction T using Finset.induction_on with
          | empty =>
            have h1 : Matrix.of (fun ω' ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ j, j ∉ (∅ : Finset (Fin P.L)) → ω'.2.2 j = ω.2.2 j then
                  ∏ j ∈ (∅ : Finset (Fin P.L)), unsampStepKraus des P.pattern mask j (rs j) (ω'.2.2 j) (ω.2.2 j)
                else 0) = 1 := by
              ext ⟨x', r', e'⟩ ⟨x, r₁, e⟩
              simp only [Matrix.of_apply, Finset.notMem_empty, not_false_eq_true, forall_const,
                Finset.prod_empty, Matrix.one_apply, Prod.mk.injEq]
              by_cases h1 : x' = x ∧ r' = r₁ ∧ e' = e
              · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
              · rw [if_neg h1, if_neg (fun h' => h1 ⟨h'.1, h'.2.1, funext h'.2.2⟩)]
            rw [h1]; exact Commute.one_right _
          | @insert j T hjT ih =>
            have hjt' : j ≠ t' := fun he => htT (he ▸ Finset.mem_insert_self j T)
            have hins : Matrix.of (fun ω' ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                  if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ insert j T → ω'.2.2 i = ω.2.2 i then
                    ∏ i ∈ insert j T, unsampStepKraus des P.pattern mask i (rs i) (ω'.2.2 i) (ω.2.2 i)
                  else 0) =
                envRegOp j (unsampStepKraus des P.pattern mask j (rs j)) *
                Matrix.of (fun ω' ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                  if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ T → ω'.2.2 i = ω.2.2 i then
                    ∏ i ∈ T, unsampStepKraus des P.pattern mask i (rs i) (ω'.2.2 i) (ω.2.2 i)
                  else 0) := by
              ext ω' ω
              simp only [Matrix.of_apply, Matrix.mul_apply, envRegOp_apply, Finset.prod_insert hjT]
              let ω₀ := (ω'.1, ω'.2.1, Function.update ω'.2.2 j (ω.2.2 j))
              rw [Finset.sum_eq_single ω₀]
              · have hc : (ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ insert j T → ω'.2.2 i = ω.2.2 i) ↔
                    ((ω'.1 = ω₀.1 ∧ ω'.2.1 = ω₀.2.1 ∧ Function.update ω'.2.2 j none = Function.update ω₀.2.2 j none) ∧
                     (ω₀.1 = ω.1 ∧ ω₀.2.1 = ω.2.1 ∧ ∀ i, i ∉ T → ω₀.2.2 i = ω.2.2 i)) := by
                  simp only [ω₀, Function.update_idem, true_and, Finset.mem_insert, not_or]
                  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => by
                      by_cases hij : i = j <;> [subst hij; rw [Function.update_of_ne hij]] <;>
                        [simp; exact h3 i ⟨hij, hi⟩]⟩,
                    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i ⟨hij, hi⟩ => by
                      simpa [Function.update_of_ne hij] using h3 i hi⟩⟩
                by_cases h0 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧ ∀ i, i ∉ insert j T → ω'.2.2 i = ω.2.2 i
                · rw [if_pos h0, if_pos (hc.1 h0).1, if_pos (hc.1 h0).2]
                  refine congrArg₂ (· * ·) (by simp [ω₀]) (Finset.prod_congr rfl fun i hi => ?_)
                  have hne : i ≠ j := fun he => hjT (he ▸ hi)
                  dsimp only [ω₀]; rw [Function.update_of_ne hne]
                · rw [if_neg h0]; split_ifs with h1 h2
                  · exact (h0 (hc.2 ⟨h1, h2⟩)).elim
                  · simp
                  · simp
                  · simp
              · intro ω₁ _ hne
                split_ifs with h1 h2
                · exfalso; apply hne
                  refine Prod.ext h1.1.symm (Prod.ext h1.2.1.symm (funext fun i => ?_))
                  by_cases hij : i = j
                  · subst hij; simpa [ω₀] using h2.2.2 i hjT
                  · have := congrFun h1.2.2 i; simpa [ω₀, Function.update_of_ne hij] using this.symm
                · simp
                · simp
                · simp
              · intro h'; exact (h' (Finset.mem_univ _)).elim
            rw [hins]
            have hcj : Commute (EstSample ℛ des P.pattern HP.a s t' r *
                  Ji ℛ des P.pattern HP.a s r .ref *
                  ordSideOp P (LC.Ref k) k s *
                  ordSideOp P (LC.Ref k) k t')
                (envRegOp j (unsampStepKraus des P.pattern mask j (rs j))) := by
              by_cases hmj : mask j = true
              · have hc := hB_comm t' r j hmj hjt' (unsampStepKraus des P.pattern mask j (rs j))
                dsimp only [B] at hc; rw [if_pos h] at hc; exact hc
              · have hzero_env : envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) = 0 := by
                  ext; simp [envRegOp_apply]
                cases rs j <;> simp only [unsampStepKraus, hmj, ↓reduceIte, Bool.false_eq_true,
                  envRegOp_one, hzero_env]
                · exact Commute.one_right _
                · exact Commute.one_right _
                · exact Commute.zero_right _
            exact hcj.mul_right (ih (fun ht => htT (Finset.mem_insert_of_mem ht)))
        have hS := hfac (Finset.univ.erase t') (Finset.notMem_erase _ _)
        convert hS using 2; ext ω' ω
        refine if_congr (and_congr_right fun _ => and_congr_right fun _ => ?_) rfl rfl
        simp
      have hcomm_t'_B : Commute
          (envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t'
            (unsampStepKraus des P.pattern mask t' (rs t')))
          (EstSample ℛ des P.pattern HP.a s t' r *
            Ji ℛ des P.pattern HP.a s r .ref *
            ordSideOp P (LC.Ref k) k s *
            ordSideOp P (LC.Ref k) k t') := by
        cases hrs : rs t' with
        | sampled _ _ =>
          simp [unsampStepKraus, envRegOp_one]
        | discard =>
          have hz : unsampStepKraus des P.pattern mask t' .discard * ordPairOp (k := k) true 1 = 0 := by
            simp only [unsampStepKraus, if_pos hmt', hpt', Matrix.sub_mul, Matrix.one_mul,
              ordPairOp_one_mul, sub_self]
          have hzr : ordPairOp (k := k) true 1 * unsampStepKraus des P.pattern mask t' .discard = 0 := by
            simp only [unsampStepKraus, if_pos hmt', hpt', Matrix.mul_sub, Matrix.mul_one,
              ordPairOp_one_mul, sub_self]
          have ho : ordSideOp P (LC.Ref k) k t' = envRegOp t' (ordPairOp true 1) := by
            simp [ordSideOp, hpt']
          have hcoE : Commute (ordSideOp P (LC.Ref k) k t') (EstSample ℛ des P.pattern HP.a s t' r) :=
            commute_ordSideOp_EstSample P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
              TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a t' hst r
          have h1 : envRegOp t' (unsampStepKraus des P.pattern mask t' .discard) *
              (EstSample ℛ des P.pattern HP.a s t' r * Ji ℛ des P.pattern HP.a s r .ref *
                ordSideOp P (LC.Ref k) k s * ordSideOp P (LC.Ref k) k t') = 0 := by
            have hcoJ : Commute (ordSideOp P (LC.Ref k) k t') (Ji ℛ des P.pattern HP.a s r .ref) := by
              rw [ho]; exact (commute_Ji_envRegOp_of_ne P _ _ S.lens_lawful.snd.fst _
                des P.pattern HP.a hst (by simp) ⟨by simp, by simp⟩ r _).symm
            have hcoS : Commute (ordSideOp P (LC.Ref k) k t') (ordSideOp P (LC.Ref k) k s) :=
              envRegOp_commute hst.symm _ _
            have hmove : EstSample ℛ des P.pattern HP.a s t' r * (Ji ℛ des P.pattern HP.a s r .ref *
                (ordSideOp P (LC.Ref k) k s * ordSideOp P (LC.Ref k) k t')) =
                ordSideOp P (LC.Ref k) k t' * (EstSample ℛ des P.pattern HP.a s t' r *
                  Ji ℛ des P.pattern HP.a s r .ref * ordSideOp P (LC.Ref k) k s) := by
              calc _ = EstSample ℛ des P.pattern HP.a s t' r * (Ji ℛ des P.pattern HP.a s r .ref *
                      (ordSideOp P (LC.Ref k) k t' * ordSideOp P (LC.Ref k) k s)) := by rw [← hcoS.eq]
                _ = EstSample ℛ des P.pattern HP.a s t' r * ((Ji ℛ des P.pattern HP.a s r .ref *
                      ordSideOp P (LC.Ref k) k t') * ordSideOp P (LC.Ref k) k s) := by simp only [Matrix.mul_assoc]
                _ = EstSample ℛ des P.pattern HP.a s t' r * ((ordSideOp P (LC.Ref k) k t' *
                      Ji ℛ des P.pattern HP.a s r .ref) * ordSideOp P (LC.Ref k) k s) := by rw [← hcoJ.eq]
                _ = (EstSample ℛ des P.pattern HP.a s t' r * ordSideOp P (LC.Ref k) k t') *
                      Ji ℛ des P.pattern HP.a s r .ref * ordSideOp P (LC.Ref k) k s := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [← hcoE.eq]; simp only [Matrix.mul_assoc]
            simp only [Matrix.mul_assoc]
            rw [hmove, ← Matrix.mul_assoc, ho, ← envRegOp_mul, hz,
              show envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t' 0 = 0 by
                ext; simp [envRegOp_apply], Matrix.zero_mul]
          have h2 : (EstSample ℛ des P.pattern HP.a s t' r * Ji ℛ des P.pattern HP.a s r .ref *
              ordSideOp P (LC.Ref k) k s * ordSideOp P (LC.Ref k) k t') *
              envRegOp t' (unsampStepKraus des P.pattern mask t' .discard) = 0 := by
            rw [Matrix.mul_assoc, ho, ← envRegOp_mul, hzr,
              show envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t' 0 = 0 by
                ext; simp [envRegOp_apply], Matrix.mul_zero]
          show _ = _; rw [h1, h2]
        | survive =>
          have ho : envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) t'
              (unsampStepKraus des P.pattern mask t' .survive) = ordSideOp P (LC.Ref k) k t' := by
            simp [unsampStepKraus, hmt', hpt', ordSideOp]
          rw [ho]
          exact (((commute_ordSideOp_EstSample P _ _ S.lens_lawful.snd.fst _
              des P.pattern HP.a t' hst r).mul_right
            (by simp only [ordSideOp, hpt']; exact (commute_Ji_envRegOp_of_ne P _ _ S.lens_lawful.snd.fst _
              des P.pattern HP.a hst (by simp) ⟨by simp, by simp⟩ r _).symm)).mul_right
            (envRegOp_commute hst.symm _ _)).mul_right (Commute.refl _)
      rw [hU_eq]
      exact hcomm_t'_B.mul_left hcomm_rest.symm
    · simp
  -- Instantiate `uncorrected_of_tails` with `K_good = 255`, `d = 96 * T₀ + 1`, `u = 40 * T₀`, `α = exp(-10 b)`.
  let G : Finset (SampleSeq P.L des) := Finset.univ.filter fun r => r ∈ Good des P.pattern HP.T₀ 255
  let d : ℝ := 96 * HP.T₀ + 1
  let u : ℝ := 40 * HP.T₀
  let α : ℝ := Real.exp (-(10 * b))
  have hI_card : (I.card : ℝ) ≤ 2 * b ^ 3 := by
    calc (I.card : ℝ) ≤ (P.L : ℝ) := by
          exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin P.L)) _).trans (by simp)
      _ ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
      _ ≤ 2 * b ^ 3 := by linarith
  have hdir : ∀ z ∈ sphereNet (TC.Dat k),
      ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
        ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
            (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
          (star (unsampOut P (LC.Ref k) des mask rs *ᵥ w (fun j => (rs j).sample)) ⬝ᵥ
            (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P (LC.Ref k) des mask rs *ᵥ w (fun j => (rs j).sample)))).re ≤
      8836 * (I.card : ℝ) ^ 2 * (2 * Real.exp (-(23 * b))) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := norm_of_mem_sphereNet hz
    have hz_star : star (star (WithLp.ofLp z)) ⬝ᵥ star (WithLp.ofLp z) = 1 :=
      LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hz1)
    have hsingle : ∀ t' ∈ I,
        ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
          ∑ K ∈ (Finset.range (((maskedSurvAddrs .v mask rs).erase (.slotOut t')).card + 1)).filter
              (fun K : ℕ => 96 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
            (star (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ ((maskedSurvAddrs .v mask rs).erase (.slotOut t')) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)))).re ≤
        2 * Real.exp (-(23 * b)) := by
      intro t' _
      let zs := zetaSummand P (LC.Ref k) S des VA VB hA hB ψ hψ t'
      let P' := zs.sched.toProtocol
      have hL' : P'.L ≤ 2 * HP.m := hL
      have hvec : ∀ r, zetaSample P (LC.Ref k) S des VA VB ψ t' r =
          junkMap (Out := Fin 2 × Fin D) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) zs.junkOp *ᵥ
            recFinal P' des zs.VA zs.VB zs.ψ r := fun r => by
        rw [← zetaSummand_vec P (LC.Ref k) S des VA VB hA hB ψ hψ t' r]
        change zs.postOp r *ᵥ _ = _
        have hp1 : zs.postOp r = 1 := rfl
        rw [hp1, Matrix.one_mulVec]
      let ℛ' := TC.Regs.cfg (X := (Fin 2 × Fin D) × P'.Junk) (L := P'.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
      have hpull_j : ∀ rs K,
          (star (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)) ⬝ᵥ
            (regCountProj ℛ ((maskedSurvAddrs .v mask rs).erase (.slotOut t')) (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)))).re ≤
          (star (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)) ⬝ᵥ
            (regCountProj ℛ' ((maskedSurvAddrs .v mask rs).erase (.slotOut t')) (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)))).re := by
        intro rs K
        rw [hvec]
        let JM := junkMap (Out := Fin 2 × Fin D) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) zs.junkOp
        have hu_j : unsampOut P (LC.Ref k) des mask rs * JM = JM * unsampOut P' (LC.Ref k) des mask rs := by
          ext ⟨⟨o', j'⟩, r', e'⟩ ⟨⟨o, j⟩, r₁, e⟩
          simp only [Matrix.mul_apply, unsampOut, envTensorOut, JM, junkMap,
            Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single ((o', j'), r', e)]
          · rw [Finset.sum_eq_single ((o', j), r', e')]
            · by_cases ho : o' = o <;> by_cases hr : r' = r₁
              · subst ho hr; simp only [↓reduceIte, one_mul, mul_one]; ring
              · simp [ho, hr]
              · simp [ho, hr]
              · simp [ho, hr]
            · intro ⟨⟨o1, j1⟩, r1, e1⟩ _ hne
              by_cases h1 : o' = o1 ∧ r' = r1 ∧ e' = e1
              · rcases h1 with ⟨rfl, rfl, rfl⟩
                by_cases h2 : j1 = j
                · subst h2; exact (hne rfl).elim
                · simp [h2]
              · simp only [Prod.mk.injEq] at h1 ⊢
                by_cases h_o : o' = o1
                · by_cases h_r : r' = r1
                  · have h_e : e' ≠ e1 := fun he => h1 ⟨h_o, h_r, he⟩
                    simp [h_e]
                  · simp [h_r, Ne.symm h_r]
                · simp [h_o, Ne.symm h_o]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro ⟨⟨o1, j1⟩, r1, e1⟩ _ hne
            by_cases h1 : o' = o1 ∧ j' = j1 ∧ r' = r1
            · rcases h1 with ⟨rfl, rfl, rfl⟩
              by_cases h2 : e1 = e
              · subst h2; exact (hne rfl).elim
              · simp [h2]
            · rw [if_neg (fun h => by
                simp only [Prod.mk.injEq] at h
                exact h1 ⟨h.1.1, h.1.2, h.2⟩), zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hq_j : regCountProj ℛ ((maskedSurvAddrs .v mask rs).erase (.slotOut t')) (star (WithLp.ofLp z)) K * JM =
            JM * regCountProj ℛ' ((maskedSurvAddrs .v mask rs).erase (.slotOut t')) (star (WithLp.ofLp z)) K := by
          have hno_out : ∀ a ∈ (maskedSurvAddrs .v mask rs).erase (.slotOut t'), a ≠ .out := fun a ha => by
            rcases Finset.mem_image.1 (Finset.mem_erase.mp ha).2 with ⟨i, _, rfl⟩; simp [listAddr]
          unfold regCountProj
          rw [Matrix.sum_mul, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          unfold regDirWord
          have h1 : ∀ (a : TC.Addr P.L), a ≠ .out → ∀ M,
              ℛ.op1 a M * JM = JM * ℛ'.op1 a M := fun a ha M => by
            rw [show ℛ.op1 a M = (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
                  (TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).op1 a M from
                TC.Regs.cfg_op1_of_ne_out (uvOutDataLens S) (uvRefDataLens k)
                  S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd ha M,
              show ℛ'.op1 a M = (1 : CMatrix ((Fin 2 × Fin D) × zs.sched.Junk)) ⊗ₖ
                  (TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).op1 a M from by
                have hcong : ∀ (d₁ d₂ : DecidableEq (TC.Cfg ((Fin 2 × Fin D) × zs.sched.Junk) (LC.Ref k) P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                    @TC.Regs.op1 (TC.Cfg ((Fin 2 × Fin D) × zs.sched.Junk) (LC.Ref k) P.L (LC.Lab2 k ⊕ LC.Lab2 k)) d₁ P.L k
                      (TC.Regs.cfg TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd) a M =
                    @TC.Regs.op1 (TC.Cfg ((Fin 2 × Fin D) × zs.sched.Junk) (LC.Ref k) P.L (LC.Lab2 k ⊕ LC.Lab2 k)) d₂ P.L k
                      (TC.Regs.cfg TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd) a M :=
                  fun d₁ d₂ => by cases Subsingleton.elim d₁ d₂; rfl
                exact (hcong _ (fun x y => instDecidableEqProd x y)).trans
                  (TC.Regs.cfg_op1_of_ne_out
                    (TC.Lens.empty (α := (Fin 2 × Fin D) × zs.sched.Junk))
                    (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd ha M)]
            simp only [JM, junkMap, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          have hcomm_r : ∀ (T : Finset (TC.Addr P.L)) (f : TC.Addr P.L → CMatrix (TC.Dat k)),
              Set.Pairwise (T : Set (TC.Addr P.L)) (fun a b => Commute (ℛ.op1 a (f a)) (ℛ.op1 b (f b))) :=
            fun _ _ _ _ _ _ hab => TC.Regs.op1_commute ℛ hab _ _
          have hcomm_r' : ∀ (T : Finset (TC.Addr P.L)) (f : TC.Addr P.L → CMatrix (TC.Dat k)),
              Set.Pairwise (T : Set (TC.Addr P.L)) (fun a b => Commute (ℛ'.op1 a (f a)) (ℛ'.op1 b (f b))) :=
            fun _ _ _ _ _ _ hab => TC.Regs.op1_commute ℛ' hab _ _
          have hind : ∀ (T : Finset (TC.Addr P.L)), (∀ a ∈ T, a ≠ .out) →
              ∀ (f : TC.Addr P.L → CMatrix (TC.Dat k)),
              (T.noncommProd (fun a => ℛ.op1 a (f a)) (hcomm_r T f)) * JM =
              JM * (T.noncommProd (fun a => ℛ'.op1 a (f a)) (hcomm_r' T f)) := by
            intro T hT f
            induction T using Finset.induction_on with
            | empty => simp
            | @insert a T ha ih =>
              rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
                Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
                Matrix.mul_assoc, ih fun b hb => hT b (Finset.mem_insert_of_mem hb),
                ← Matrix.mul_assoc, h1 a (hT a (Finset.mem_insert_self a T)), Matrix.mul_assoc]
          exact hind _ hno_out _
        let Sadd := (maskedSurvAddrs .v mask rs).erase (.slotOut t')
        have hQh := regCountProj_isHermitian ℛ Sadd (star (WithLp.ofLp z)) K
        have hQp : regCountProj ℛ Sadd (star (WithLp.ofLp z)) K * regCountProj ℛ Sadd (star (WithLp.ofLp z)) K =
            regCountProj ℛ Sadd (star (WithLp.ofLp z)) K := by
          simpa using regCountProj_mul_regCountProj ℛ Sadd hz_star K K
        have hQh' := regCountProj_isHermitian ℛ' Sadd (star (WithLp.ofLp z)) K
        have hQp' : regCountProj ℛ' Sadd (star (WithLp.ofLp z)) K * regCountProj ℛ' Sadd (star (WithLp.ofLp z)) K =
            regCountProj ℛ' Sadd (star (WithLp.ofLp z)) K := by
          simpa using regCountProj_mul_regCountProj ℛ' Sadd hz_star K K
        have hre_proj : ∀ {M : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))}
            (hMh : M.IsHermitian) (hMp : M * M = M) (v : _ → ℂ),
            (star v ⬝ᵥ (M *ᵥ v)).re = ∑ ω, ‖(M *ᵥ v) ω‖ ^ 2 := fun hMh hMp v => by
          rw [TC.sum_norm_sq_mulVec_eq, hMh.eq, hMp]
        have hre_proj' : ∀ {M : CMatrix (LC.OmegaOut P' (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))}
            (hMh : M.IsHermitian) (hMp : M * M = M) (v : _ → ℂ),
            (star v ⬝ᵥ (M *ᵥ v)).re = ∑ ω, ‖(M *ᵥ v) ω‖ ^ 2 := fun hMh hMp v => by
          rw [TC.sum_norm_sq_mulVec_eq, hMh.eq, hMp]
        rw [hre_proj hQh hQp, hre_proj' hQh' hQp']
        have hpull : ∀ v, regCountProj ℛ Sadd (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P (LC.Ref k) des mask rs *ᵥ (JM *ᵥ v)) =
            JM *ᵥ (regCountProj ℛ' Sadd (star (WithLp.ofLp z)) K *ᵥ
              (unsampOut P' (LC.Ref k) des mask rs *ᵥ v)) := fun v => by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hu_j,
            ← Matrix.mul_assoc, hq_j, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hpull]
        refine (TC.sum_norm_sq_mulVec_le JM _).trans ?_
        have hJM : ‖JM‖ ≤ 1 := by
          refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
          rw [one_pow, one_mul]
          have h1 : ∀ (o : Fin 2 × Fin D) (j : P.Junk) (re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
              (JM *ᵥ v) ((o, j), re) = (zs.junkOp *ᵥ fun j' => v ((o, j'), re)) j := fun o j re => by
            simp only [JM, junkMap, Matrix.mulVec, dotProduct,
              Matrix.kroneckerMap_apply, Matrix.one_apply]
            rw [Fintype.sum_prod_type]
            trans ∑ oj' : (Fin 2 × Fin D) × zs.sched.Junk,
                (if o = oj'.1 then (1 : ℂ) else 0) * zs.junkOp j oj'.2 * v (oj', re)
            · refine Finset.sum_congr rfl fun oj' _ => ?_
              rw [Finset.sum_eq_single re]
              · simp
              · intro re' _ hne; simp [Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
              · simp
              · intro o' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
          calc ∑ ω, ‖(JM *ᵥ v) ω‖ ^ 2
              = ∑ o : Fin 2 × Fin D, ∑ j : P.Junk, ∑ re, ‖(JM *ᵥ v) ((o, j), re)‖ ^ 2 := by
                  rw [Fintype.sum_prod_type]
                  exact Fintype.sum_prod_type (fun oj : (Fin 2 × Fin D) × P.Junk =>
                    ∑ re, ‖(JM *ᵥ v) (oj, re)‖ ^ 2)
            _ = ∑ o : Fin 2 × Fin D, ∑ re, ∑ j : P.Junk,
                  ‖(zs.junkOp *ᵥ fun j' => v ((o, j'), re)) j‖ ^ 2 := by
                refine Finset.sum_congr rfl fun o _ => Finset.sum_comm.trans ?_
                refine Finset.sum_congr rfl fun re _ => Finset.sum_congr rfl fun j _ => ?_
                rw [h1 o j re]
            _ ≤ ∑ o : Fin 2 × Fin D, ∑ re, ‖zs.junkOp‖ ^ 2 * ∑ j' : zs.sched.Junk, ‖v ((o, j'), re)‖ ^ 2 :=
                Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun re _ =>
                  TC.sum_norm_sq_mulVec_le zs.junkOp _
            _ ≤ ∑ o : Fin 2 × Fin D, ∑ re, 1 * ∑ j' : zs.sched.Junk, ‖v ((o, j'), re)‖ ^ 2 :=
                Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun re _ =>
                  mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg zs.junkOp, zs.hjunk])
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = ∑ o : Fin 2 × Fin D, ∑ j' : zs.sched.Junk, ∑ re, ‖v ((o, j'), re)‖ ^ 2 := by
                simp only [one_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ ω, ‖v ω‖ ^ 2 := by
                symm; rw [Fintype.sum_prod_type]
                exact Fintype.sum_prod_type (fun oj : (Fin 2 × Fin D) × zs.sched.Junk =>
                  ∑ re, ‖v (oj, re)‖ ^ 2)
        have hnn : 0 ≤ ∑ ω, ‖(regCountProj ℛ' Sadd (star (WithLp.ofLp z)) K *ᵥ
            (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample))) ω‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact (mul_le_mul_of_nonneg_right (show ‖JM‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg JM, hJM]) hnn).trans_eq (one_mul _)
      -- Now use `regCountProj_unsampOut_eq_sum_dirTestOut` on `P'` and compare `hitCount` with `mask`!
      let hZ : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).PosSemidef :=
        Matrix.posSemidef_vecMulVec_self_star _
      let hZtr : (Matrix.vecMulVec (WithLp.ofLp z) (star (WithLp.ofLp z))).trace.re ≤ 1 := by
        rw [Matrix.trace_vecMulVec, dotProduct_comm,
          LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one hz1, Complex.one_re]
      let dev := unsampDirDevice des P'.pattern .v mask hZ hZtr
      let Q := devLaw P' dev zs.VA zs.VB zs.hA zs.hB zs.ψ zs.hψ
      have htail := uncorr_martingale_tail_high P' des zs.VA zs.VB zs.hA zs.hB zs.ψ zs.hψ
        HP hL' s hz1 (u := 95) (by norm_num)
      have hstep_rs : ∀ rs : Fin P.L → SurvRec des,
          ∑ K ∈ (Finset.range (((maskedSurvAddrs .v mask rs).erase (.slotOut t')).card + 1)).filter
              (fun K : ℕ => 96 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
            (star (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ' ((maskedSurvAddrs .v mask rs).erase (.slotOut t')) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)))).re ≤
          ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
              (fun K : ℕ => 95 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
            (star (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ' (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)))).re := by
        intro rs
        let Sfull := maskedSurvAddrs .v mask rs
        let Srem := Sfull.erase (.slotOut t')
        let Sbad := Sfull.filter (fun a => a = .slotOut t')
        have hun : Srem ∪ Sbad = Sfull := by
          ext a; simp only [Srem, Sbad, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
          by_cases ha : a = .slotOut t' <;> tauto
        have hdisj : Disjoint Srem Sbad := by
          rw [Finset.disjoint_left]; intro a h1 h2
          exact (Finset.mem_erase.mp h1).1 (Finset.mem_filter.mp h2).2
        have hbad_card : Sbad.card ≤ 1 :=
          (Finset.card_le_card fun a ha => Finset.mem_singleton.2 (Finset.mem_filter.mp ha).2).trans (by simp)
        -- Decompose `regCountProj Srem` into `regCountProj (Srem ∪ Sbad)`: if `c₁ ∈ Srem` and `c₂ ∈ Sbad`,
        -- then `c₂ ≤ 1 ≤ T₀`, so `|c₁ - r| > 96 T₀ → |(c₁ + c₂) - r| > 95 T₀`.
        have hT1 : (1 : ℝ) ≤ HP.T₀ := by
          rw [TC.HighParams.T₀]
          exact one_le_mul_of_one_le_of_one_le hb1 hn1
        let v := unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)
        have hsplit_eq : ∀ c₁,
            (star v ⬝ᵥ (regCountProj ℛ' Srem (star (WithLp.ofLp z)) c₁ *ᵥ v)).re =
              ∑ c₂ ∈ Finset.range (Sbad.card + 1),
                (star v ⬝ᵥ ((regCountProj ℛ' Srem (star (WithLp.ofLp z)) c₁ *
                  regCountProj ℛ' Sbad (star (WithLp.ofLp z)) c₂) *ᵥ v)).re := fun c₁ => by
          symm
          rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, ← Matrix.mul_sum]
          rw [sum_regCountProj ℛ' Sbad (star (WithLp.ofLp z))]
          have hpres : regPresProj ℛ' Sbad *ᵥ v = v := by
            have h1 : regPresProj ℛ' Sfull *ᵥ v = v := by
              have hdec : (inferInstance : DecidableEq (TC.Cfg ((Fin 2 × Fin D) × P'.Junk) (LC.Ref k) P'.L (LC.Lab2 k ⊕ LC.Lab2 k))) =
                  (fun a b => LC.LCErrorTestsAux.instDecidableEqOmegaOut P' (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) a b) :=
                Subsingleton.elim _ _
              convert regPresProj_mulVec_unsampOut P' (LC.Ref k) TC.Lens.empty (uvRefDataLens k)
                TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des .v mask rs
                (recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample))
            have hreg_union_gen : ∀ (A B : Finset (TC.Addr P.L)), Disjoint A B →
                regPresProj ℛ' (A ∪ B) = regPresProj ℛ' A * regPresProj ℛ' B := fun A B hAB => by
              unfold regPresProj
              induction A using Finset.induction_on with
              | empty => simp
              | @insert a T ha ih =>
                rw [Finset.insert_union,
                  Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [ha, Finset.disjoint_left.1 hAB (Finset.mem_insert_self a T)]),
                  Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
                  ih (hAB.mono_left (Finset.subset_insert a T)), Matrix.mul_assoc]
            have hreg_union := hreg_union_gen Sbad Srem hdisj.symm
            rw [← hun] at h1
            have : regPresProj ℛ' Sbad * regPresProj ℛ' (Srem ∪ Sbad) = regPresProj ℛ' (Srem ∪ Sbad) := by
              rw [Finset.union_comm Srem Sbad, hreg_union, ← Matrix.mul_assoc,
                regPresProj_mul_self ℛ' Sbad]
            rw [← h1, Matrix.mulVec_mulVec, this]
          rw [← Matrix.mulVec_mulVec, hpres]
        conv_lhs => arg 2; ext c₁; rw [hsplit_eq c₁]
        -- Reindex `(c₁, c₂) ↦ c₁ + c₂` using `regCountProj_union`.
        have hrhs : ∀ c, regCountProj ℛ' Sfull (star (WithLp.ofLp z)) c =
            ∑ c₁ ∈ Finset.range (Srem.card + 1),
              ∑ c₂ ∈ Finset.range (Sbad.card + 1),
                if c₁ + c₂ = c then
                  regCountProj ℛ' Srem (star (WithLp.ofLp z)) c₁ *
                  regCountProj ℛ' Sbad (star (WithLp.ofLp z)) c₂
                else 0 := fun c => by
          rw [← hun, regCountProj_union_eq_sum ℛ' hdisj (star (WithLp.ofLp z)) c,
            Finset.sum_filter, Finset.sum_product]
        have hpsd_prod : ∀ c₁ c₂, 0 ≤ (star v ⬝ᵥ ((regCountProj ℛ' Srem (star (WithLp.ofLp z)) c₁ *
            regCountProj ℛ' Sbad (star (WithLp.ofLp z)) c₂) *ᵥ v)).re := fun c₁ c₂ => by
          let Q₁ := regCountProj ℛ' Srem (star (WithLp.ofLp z)) c₁
          let Q₂ := regCountProj ℛ' Sbad (star (WithLp.ofLp z)) c₂
          have hcm : Commute Q₁ Q₂ := regCountProj_commute_of_disjoint ℛ' hdisj (star (WithLp.ofLp z)) c₁ c₂
          have h1h := regCountProj_isHermitian ℛ' Srem (star (WithLp.ofLp z)) c₁
          have h2h := regCountProj_isHermitian ℛ' Sbad (star (WithLp.ofLp z)) c₂
          have h1s : Q₁ * Q₁ = Q₁ := by simpa using regCountProj_mul_regCountProj ℛ' Srem hz_star c₁ c₁
          have h2s : Q₂ * Q₂ = Q₂ := by simpa using regCountProj_mul_regCountProj ℛ' Sbad hz_star c₂ c₂
          have hsq : Q₁ * Q₂ = (Q₁ * Q₂)ᴴ * (Q₁ * Q₂) := by
            symm
            calc (Q₁ * Q₂)ᴴ * (Q₁ * Q₂)
                = Q₂ * (Q₁ * Q₁) * Q₂ := by
                    rw [Matrix.conjTranspose_mul, h1h.eq, h2h.eq,
                      Matrix.mul_assoc Q₂ Q₁ (Q₁ * Q₂), ← Matrix.mul_assoc Q₁ Q₁ Q₂,
                      ← Matrix.mul_assoc Q₂ (Q₁ * Q₁) Q₂]
              _ = Q₂ * Q₁ * Q₂ := by rw [h1s]
              _ = Q₁ * (Q₂ * Q₂) := by rw [hcm.symm.eq, Matrix.mul_assoc]
              _ = Q₁ * Q₂ := by rw [h2s]
          rw [hsq]
          exact (Complex.nonneg_iff.1 ((Matrix.posSemidef_conjTranspose_mul_self _).dotProduct_mulVec_nonneg v)).1
        let f (c₁ c₂ : ℕ) : ℝ :=
          (star v ⬝ᵥ ((regCountProj ℛ' Srem (star (WithLp.ofLp z)) c₁ *
            regCountProj ℛ' Sbad (star (WithLp.ofLp z)) c₂) *ᵥ v)).re
        have hf_eq : ∀ c, (star v ⬝ᵥ (regCountProj ℛ' Sfull (star (WithLp.ofLp z)) c *ᵥ v)).re =
            ∑ c₁ ∈ Finset.range (Srem.card + 1), ∑ c₂ ∈ Finset.range (Sbad.card + 1),
              if c₁ + c₂ = c then f c₁ c₂ else 0 := fun c => by
          rw [hrhs c, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun c₂ _ => by split_ifs <;> simp [f]
        conv_rhs => arg 2; ext c; rw [hf_eq c]
        rw [show ∑ c ∈ (Finset.range (Sfull.card + 1)).filter _,
              ∑ c₁ ∈ Finset.range (Srem.card + 1), ∑ c₂ ∈ Finset.range (Sbad.card + 1),
                (if c₁ + c₂ = c then f c₁ c₂ else 0) =
            ∑ c₁ ∈ Finset.range (Srem.card + 1), ∑ c₂ ∈ Finset.range (Sbad.card + 1),
              ∑ c ∈ (Finset.range (Sfull.card + 1)).filter _,
                (if c₁ + c₂ = c then f c₁ c₂ else 0) from
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)]
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun c₁ hc₁ => ?_
        have hpull_if : ∀ (P : Prop) [Decidable P] (t : Finset ℕ) (g : ℕ → ℝ),
            (if P then ∑ x ∈ t, g x else 0) = ∑ x ∈ t, if P then g x else 0 := fun P _ t g => by
          split_ifs <;> simp
        rw [hpull_if]
        refine Finset.sum_le_sum fun c₂ hc₂ => ?_
        have hc₁' : c₁ ≤ Srem.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc₁)
        have hc₂' : c₂ ≤ Sbad.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc₂)
        have hsum_le : c₁ + c₂ ≤ Sfull.card := by
          rw [← hun, Finset.card_union_of_disjoint hdisj]; omega
        by_cases hcond : 96 * HP.T₀ < |(c₁ : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|
        · rw [if_pos hcond]
          have hcond2 : 95 * HP.T₀ < |((c₁ + c₂ : ℕ) : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z| := by
            have hc2_le : (c₂ : ℝ) ≤ 1 := by exact_mod_cast hc₂'.trans hbad_card
            have htri : |(c₁ : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z| ≤
                |((c₁ + c₂ : ℕ) : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z| + (c₂ : ℝ) := by
              have htri' : |(c₁ : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z| ≤
                  |((c₁ + c₂ : ℕ) : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z| + |(c₂ : ℝ)| := by
                have := abs_add_le (((c₁ + c₂ : ℕ) : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z) (-(c₂ : ℝ))
                rw [abs_neg] at this
                have heq : (((c₁ + c₂ : ℕ) : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z) + (-(c₂ : ℝ)) =
                    (c₁ : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z := by push_cast; ring
                rwa [heq] at this
              rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c₂)] at htri'
            linarith
          rw [Finset.sum_eq_single (c₁ + c₂)]
          · simp only [↓reduceIte, f, le_rfl]
          · intro c _ hne; exact if_neg (fun h => hne h.symm)
          · intro hnot
            exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hsum_le), hcond2⟩)).elim
        · rw [if_neg hcond]
          exact Finset.sum_nonneg fun c _ => by split_ifs <;> [exact hpsd_prod c₁ c₂; exact le_rfl]
      have hconv : ∀ rs,
          ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
              (fun K : ℕ => 95 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
            (star (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ' (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)))).re =
          ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
              (fun i => (rd i).toSurv) = rs ∧
                95 * HP.T₀ < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|),
            Q.mass rd := fun rs => by
        have hstep : ∀ K,
            (star (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ' (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)))).re =
            ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
                (fun i => (rd i).toSurv) = rs ∧ hitCount rd = K), Q.mass rd := fun K => by
          have hm := regCountProj_unsampOut_eq_sum_dirTestOut P' (LC.Ref k) TC.Lens.empty (uvRefDataLens k)
            TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd des .v mask true
            (fun i hmi => by
              change decide (SampleList.v = .v ∧ P.pattern i = true) = true
              simp [((uncorrMask_eq_true P.pattern s i).1 hmi).2])
            hz_star rs (recFinal P' des zs.VA zs.VB zs.ψ (fun i => (rs i).sample)) K
          simp only [if_true, star_star] at hm
          have hm' : (star (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ' (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)))).re =
              ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
                  (fun i => (rd i).toSurv) = rs ∧ hitCount rd = K),
                ∑ ω, ‖(dirTestOut P' (LC.Ref k) des .v
                  (Matrix.vecMulVec (WithLp.ofLp z : TC.Dat k → ℂ) (star (WithLp.ofLp z : TC.Dat k → ℂ))) rd *ᵥ
                  (unsampOut P' (LC.Ref k) des mask rs *ᵥ
                    recFinal P' des zs.VA zs.VB zs.ψ (fun i => (rs i).sample))) ω‖ ^ 2 := by
            have hcong : ∀ (d₁ d₂ : DecidableEq (TC.Cfg ((Fin 2 × Fin D) × P'.Junk) (LC.Ref k) P'.L (LC.Lab2 k ⊕ LC.Lab2 k))),
                @regCountProj _ _ d₁ P'.L k ℛ' (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K =
                @regCountProj _ _ d₂ P'.L k ℛ' (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K :=
              fun d₁ d₂ => by cases Subsingleton.elim d₁ d₂; rfl
            rw [hcong _ (fun a b => LC.LCErrorTestsAux.instDecidableEqOmegaOut P' (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) a b)]
            exact hm
          rw [hm']
          refine Finset.sum_congr rfl fun rd hrd => ?_
          have hto : (fun i => (rd i).toSurv) = rs := (Finset.mem_filter.mp hrd).2.1
          rw [devLaw_mass, devMass, devFinal_unsampDir_eq, devFinal_unsamp_eq]; simp only [← hto]; convert rfl
        simp_rw [hstep]
        have hzero_rd : ∀ rd : Fin P.L → DirTestRec des,
            (∃ i, mask i = false ∧ rd i = .survHit) → Q.mass rd = 0 := by
          rintro rd ⟨i, hmi, hri⟩
          have hKi : dev.kraus i rd (rd i) = 0 := by
            show dirTestStepKraus des P'.pattern .v _ i (rd i) *
                (unsampStepKraus des P'.pattern mask i (rd i).toSurv * regKraus des (rd i).sample) = 0
            simp [hri, DirTestRec.toSurv, unsampStepKraus, hmi]
          have hdev : devOut P' (LC.Ref k) dev rd = 0 := by
            ext ω' ω; simp only [devOut, Matrix.of_apply, Matrix.zero_apply]
            split_ifs
            · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hKi])
            · rfl
          rw [devLaw_mass, devMass, devFinal_eq, hdev]; simp
        let Rgood := Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
          (fun i => (rd i).toSurv) = rs ∧
            95 * HP.T₀ < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z| ∧
            ∀ i, mask i = false → rd i ≠ .survHit)
        have hdrop : ∑ rd ∈ Finset.univ.filter (fun rd : Fin P.L → DirTestRec des =>
              (fun i => (rd i).toSurv) = rs ∧
                95 * HP.T₀ < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|),
              Q.mass rd = ∑ rd ∈ Rgood, Q.mass rd := by
          symm; refine Finset.sum_subset (fun rd hrd => by
            rcases (Finset.mem_filter.mp hrd).2 with ⟨h1, h2, _⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩) ?_
          intro rd hrd hnot; rcases (Finset.mem_filter.mp hrd).2 with ⟨h1, h2⟩
          exact hzero_rd rd (by by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, hall⟩))
        rw [hdrop, ← Finset.sum_fiberwise_of_maps_to (s := Rgood)
          (t := (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter fun K : ℕ =>
            95 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rs i).sample)) z|)
          (g := hitCount)]
        · refine Finset.sum_congr rfl fun K hK => ?_
          symm; refine Finset.sum_subset (fun rd hrd => by
            rcases Finset.mem_filter.mp hrd with ⟨hrd', hhc⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrd').2.1, hhc⟩) ?_
          intro rd hrd hnot; rcases (Finset.mem_filter.mp hrd).2 with ⟨hto, hhc⟩
          have hsamp : (fun i => (rd i).sample) = fun i => (rs i).sample := by rw [← hto]; rfl
          have hlt : 95 * HP.T₀ < |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z| := by
            rw [hhc, hsamp]; exact (Finset.mem_filter.mp hK).2
          exact hzero_rd rd (by by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hto, hlt, hall⟩, hhc⟩))
        · intro rd hrd; rcases (Finset.mem_filter.mp hrd).2 with ⟨hto, hlt, hall⟩
          have hsamp : (fun i => (rd i).sample) = fun i => (rs i).sample := by rw [← hto]; rfl
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), by rwa [← hsamp]⟩
          rw [card_maskedSurvAddrs]; unfold hitCount
          exact Finset.card_le_card fun i hi => by
            have hdi := (Finset.mem_filter.mp hi).2
            have hmi : mask i = true := by cases hm : mask i <;> [exact absurd hdi (hall i hm); rfl]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hmi, by rw [← congrFun hto i, hdi]; rfl⟩
      calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
            ∑ K ∈ (Finset.range (((maskedSurvAddrs .v mask rs).erase (.slotOut t')).card + 1)).filter _, _
          ≤ ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
              ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
                  (fun K : ℕ => 95 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
                (star (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)) ⬝ᵥ
                  (regCountProj ℛ' (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                    (unsampOut P' (LC.Ref k) des mask rs *ᵥ recFinal P' des zs.VA zs.VB zs.ψ (fun j => (rs j).sample)))).re :=
            Finset.sum_le_sum fun rs _ => (Finset.sum_le_sum fun K _ => hpull_j rs K).trans (hstep_rs rs)
        _ = ∑ rs ∈ _, ∑ rd ∈ _, Q.mass rd := Finset.sum_congr rfl fun rs _ => hconv rs
        _ ≤ Q.expect (({rd | 95 * HP.T₀ ≤ |(hitCount rd : ℝ) -
              reQuad (SiVPart des P'.pattern true s (fun i => (rd i).sample)) z|} : Set _).indicator fun _ => 1) := by
            let E : Finset (Fin P.L → DirTestRec des) := Finset.univ.filter fun rd =>
              95 * HP.T₀ ≤ |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z|
            calc ∑ rs ∈ _, ∑ rd ∈ _, Q.mass rd
                ≤ ∑ rs : Fin P.L → SurvRec des, ∑ rd ∈ E.filter (fun rd => (fun i => (rd i).toSurv) = rs), Q.mass rd :=
                  (Finset.sum_le_sum fun rs _ => Finset.sum_le_sum_of_subset_of_nonneg
                    (fun rd hrd => by rcases (Finset.mem_filter.mp hrd).2 with ⟨hto, hlt⟩; exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt.le⟩, hto⟩)
                    (fun _ _ _ => Q.mass_nonneg _)).trans
                    (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => Q.mass_nonneg _)
              _ = ∑ rd ∈ E, Q.mass rd :=
                  Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ)
                    (g := fun rd : Fin P.L → DirTestRec des => fun i => (rd i).toSurv)
                    (fun _ _ => Finset.mem_univ _) _
              _ = _ := by
                  unfold Records.expect; rw [Finset.sum_filter]
                  exact Finset.sum_congr rfl fun rd _ => by
                    change (if _ then _ else _) = _
                    by_cases hmem : 95 * HP.T₀ ≤ |(hitCount rd : ℝ) - reQuad (SiVPart des P.pattern true s (fun i => (rd i).sample)) z| <;> simp [hmem, P', zs, zetaSummand]
        _ ≤ 2 * Real.exp (-(23 * b)) := by
            dsimp only at htail; rw [Records.toOuterMeasure_eq_ofReal_expect] at htail
            have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(95 * b / 4)))).1 htail
            exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num))
    calc ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
          ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
              (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
            (star (unsampOut P (LC.Ref k) des mask rs *ᵥ w (fun j => (rs j).sample)) ⬝ᵥ
              (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                (unsampOut P (LC.Ref k) des mask rs *ᵥ w (fun j => (rs j).sample)))).re
        ≤ ∑ rs ∈ Finset.univ.filter (fun rs : Fin P.L → SurvRec des => (fun j => (rs j).sample) ∈ G),
            ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
                (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
              (I.card : ℝ) * ∑ t' ∈ I,
                (star (B t' (fun j => (rs j).sample) *ᵥ
                    (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample))) ⬝ᵥ
                  (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                    (B t' (fun j => (rs j).sample) *ᵥ
                      (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample))))).re := by
          refine Finset.sum_le_sum fun rs _ => Finset.sum_le_sum fun K _ => ?_
          rw [hw_eq, Matrix.mulVec_sum]
          have hmv : ∀ t' ∈ I, unsampOut P (LC.Ref k) des mask rs *ᵥ
              (B t' (fun j => (rs j).sample) *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)) =
              B t' (fun j => (rs j).sample) *ᵥ
                (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)) :=
            fun t' _ => by rw [Matrix.mulVec_mulVec, hB_unsamp, ← Matrix.mulVec_mulVec]
          rw [Finset.sum_congr rfl hmv]
          exact regCountProj_sum_le ℛ (maskedSurvAddrs .v mask rs) hz_star K I _
      _ ≤ (I.card : ℝ) * ∑ t' ∈ I, 8836 * (2 * Real.exp (-(23 * b))) := by
          have hsw : ∀ (f : (Fin P.L → SurvRec des) → ℕ → Fin P.L → ℝ)
              (Srs : Finset (Fin P.L → SurvRec des)) (SK : (Fin P.L → SurvRec des) → Finset ℕ),
              ∑ rs ∈ Srs, ∑ K ∈ SK rs, (I.card : ℝ) * ∑ t' ∈ I, f rs K t' =
              (I.card : ℝ) * ∑ t' ∈ I, ∑ rs ∈ Srs, ∑ K ∈ SK rs, f rs K t' := fun f Srs SK => by
            simp_rw [← Finset.mul_sum]; congr 1
            exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
          rw [hsw]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' ht' => ?_) (Nat.cast_nonneg _)
          have hdrop : ∀ rs,
              ∑ K ∈ (Finset.range ((maskedSurvAddrs .v mask rs).card + 1)).filter
                  (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
                (star (B t' (fun j => (rs j).sample) *ᵥ
                    (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample))) ⬝ᵥ
                  (regCountProj ℛ (maskedSurvAddrs .v mask rs) (star (WithLp.ofLp z)) K *ᵥ
                    (B t' (fun j => (rs j).sample) *ᵥ
                      (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample))))).re ≤
              8836 * ∑ K ∈ (Finset.range (((maskedSurvAddrs .v mask rs).erase (.slotOut t')).card + 1)).filter
                  (fun K : ℕ => 96 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
                (star (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)) ⬝ᵥ
                  (regCountProj ℛ ((maskedSurvAddrs .v mask rs).erase (.slotOut t')) (star (WithLp.ofLp z)) K *ᵥ
                    (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)))).re := by
            intro rs
            let Sfull := maskedSurvAddrs .v mask rs
            let Srem := Sfull.erase (.slotOut t')
            let Sbad := Sfull.filter (fun a => a = .slotOut t')
            have hun : Srem ∪ Sbad = Sfull := by
              ext a; simp only [Srem, Sbad, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
              by_cases ha : a = .slotOut t' <;> tauto
            have hdisj : Disjoint Srem Sbad := by
              rw [Finset.disjoint_left]; intro a h1 h2
              exact (Finset.mem_erase.mp h1).1 (Finset.mem_filter.mp h2).2
            have hbad_card : Sbad.card ≤ 1 :=
              (Finset.card_le_card fun a ha => Finset.mem_singleton.2 (Finset.mem_filter.mp ha).2).trans (by simp)
            have hcomm_rem : ∀ K, Commute (B t' (fun j => (rs j).sample))
                (regCountProj ℛ Srem (star (WithLp.ofLp z)) K) := fun K => by
              unfold regCountProj; refine Commute.sum_right _ _ _ fun A _ => ?_
              unfold regDirWord
              refine Finset.noncommProd_induction _ _ _ _ (fun _ _ hx hy => hx.mul_right hy)
                (Commute.one_right _) fun a ha => ?_
              have hne : a ≠ .slotOut t' := (Finset.mem_erase.mp ha).1
              have hmem : a ∈ Sfull := (Finset.mem_erase.mp ha).2
              rcases Finset.mem_image.1 hmem with ⟨j, hj, rfl⟩
              have hmj : mask j = true := (Finset.mem_filter.mp hj).2.1
              have hjt' : j ≠ t' := fun he => hne (by subst he; rfl)
              have hop1 : ∀ M, ℛ.op1 (.slotOut j) M = envRegOp (X := (Fin 2 × Fin D) × P.Junk) (R := LC.Ref k) j
                  ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op M) := fun M => by
                let optL := TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
                rw [show ℛ.op1 (.slotOut j) M = liftRE P
                    ((TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k)
                      TC.Lens.Lawful.whole.fst.snd).op1 (.slotOut j) M) from
                  TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) M]
                ext ⟨x', r', e'⟩ ⟨x, r₁, e⟩
                rw [liftRE, Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOp_apply,
                  TC.Regs.op1_apply]
                have hget : ∀ c : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                    ((TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).lens (.slotOut j)).get c =
                      optL.get (c.2 j) := fun _ => rfl
                have hset : ∀ (c : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) v,
                    ((TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).lens (.slotOut j)).set c v =
                      (c.1, Function.update c.2 j (optL.set (c.2 j) v)) := fun _ _ => rfl
                have hlink : ((TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).lens (.slotOut j)).link
                      (r', e') (r₁, e) =
                    if r' = r₁ ∧ Function.update e' j none = Function.update e j none then
                      optL.link (e' j) (e j)
                    else none := by
                  simp only [TC.Lens.link, hget, hset]
                  cases hg1 : optL.get (e' j) with
                  | none => split_ifs <;> rfl
                  | some v' =>
                    cases hg2 : optL.get (e j) with
                    | none => split_ifs <;> rfl
                    | some v =>
                      dsimp only
                      have hiff : ((r', Function.update e' j (optL.set (e' j) v)) = (r₁, e)) ↔
                          (r' = r₁ ∧ Function.update e' j none = Function.update e j none ∧ optL.set (e' j) v = e j) := by
                        constructor
                        · intro h; refine ⟨congrArg Prod.fst h, funext fun i => ?_, by simpa using congrFun (congrArg Prod.snd h) j⟩
                          by_cases hi : i = j
                          · subst hi; simp
                          · simpa [Function.update_of_ne hi] using congrFun (congrArg Prod.snd h) i
                        · rintro ⟨hr, hu, hs⟩; refine Prod.ext hr (funext fun i => ?_)
                          by_cases hi : i = j
                          · subst hi; simpa
                          · simpa [Function.update_of_ne hi] using congrFun hu i
                      by_cases hc : r' = r₁ ∧ Function.update e' j none = Function.update e j none
                      · by_cases hs : optL.set (e' j) v = e j
                        · rw [if_pos hc, if_pos hs, if_pos (hiff.2 ⟨hc.1, hc.2, hs⟩)]
                        · rw [if_pos hc, if_neg hs, if_neg (fun h => hs (hiff.1 h).2.2)]
                      · rw [if_neg hc, if_neg (fun h => hc ⟨(hiff.1 h).1, (hiff.1 h).2.1⟩)]
                change (if x' = x then (1 : ℂ) else 0) *
                  Option.elim (((TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).lens (.slotOut j)).link
                    (r', e') (r₁, e)) 0 (fun p => M p.1 p.2) = _
                rw [hlink]
                by_cases hx : x' = x <;> by_cases hr : r' = r₁ <;>
                  by_cases hu : Function.update e' j none = Function.update e j none
                · simp only [hx, hr, hu, and_self, ↓reduceIte, one_mul, TC.Lens.op_apply]; rfl
                all_goals simp [hx, hr, hu]
              rw [listAddr, hop1]
              exact hB_comm t' (fun j => (rs j).sample) j hmj hjt' _
            let vecB := B t' (fun j => (rs j).sample) *ᵥ
              (unsampOut P (LC.Ref k) des mask rs *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample))
            let vecU := unsampOut P (LC.Ref k) des mask rs *ᵥ
              zetaSample P (LC.Ref k) S des VA VB ψ t' (fun j => (rs j).sample)
            calc ∑ K ∈ (Finset.range (Sfull.card + 1)).filter
                    (fun K : ℕ => d < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
                  (star vecB ⬝ᵥ (regCountProj ℛ Sfull (star (WithLp.ofLp z)) K *ᵥ vecB)).re
                ≤ ∑ K ∈ (Finset.range (Srem.card + 1)).filter
                    (fun K : ℕ => 96 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
                  (star vecB ⬝ᵥ (regCountProj ℛ Srem (star (WithLp.ofLp z)) K *ᵥ vecB)).re := by
                    simpa only [hun, d, Nat.cast_one] using
                      sum_regCountProj_abs_sub_union_le ℛ hdisj hbad_card hz_star
                        (reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z) (96 * HP.T₀) vecB
              _ ≤ 8836 * ∑ K ∈ (Finset.range (Srem.card + 1)).filter
                    (fun K : ℕ => 96 * HP.T₀ < |(K : ℝ) - reQuad (SiVPart des P.pattern true s (fun j => (rs j).sample)) z|),
                  (star vecU ⬝ᵥ (regCountProj ℛ Srem (star (WithLp.ofLp z)) K *ᵥ vecU)).re := by
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun K _ => ?_
                    have hq_bound : ∀ {M Qr : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))}
                        (v : _ → ℂ), Qr.IsHermitian → Qr * Qr = Qr → Commute M Qr → ‖M‖ ≤ 94 →
                        (star (M *ᵥ v) ⬝ᵥ (Qr *ᵥ (M *ᵥ v))).re ≤
                          8836 * (star v ⬝ᵥ (Qr *ᵥ v)).re := fun {M Qr} v hQh hQp hcm hn => by
                      have hre_p : ∀ u : _ → ℂ, (star u ⬝ᵥ (Qr *ᵥ u)).re = ∑ ω, ‖(Qr *ᵥ u) ω‖ ^ 2 :=
                        fun u => by rw [TC.sum_norm_sq_mulVec_eq, hQh.eq, hQp]
                      rw [hre_p (M *ᵥ v), hre_p v, Matrix.mulVec_mulVec, ← hcm.eq, ← Matrix.mulVec_mulVec]
                      refine (TC.sum_norm_sq_mulVec_le M (Qr *ᵥ v)).trans ?_
                      have hsq : ‖M‖ ^ 2 ≤ 8836 := by nlinarith [norm_nonneg M]
                      exact mul_le_mul_of_nonneg_right hsq
                        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    exact hq_bound vecU
                      (regCountProj_isHermitian ℛ Srem (star (WithLp.ofLp z)) K)
                      (by simpa using regCountProj_mul_regCountProj ℛ Srem hz_star K K)
                      (hcomm_rem K) (hB_norm t' (fun j => (rs j).sample))
          calc _ ≤ 8836 * ∑ rs ∈ _, ∑ K ∈ _, _ := by
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun rs _ => hdrop rs
            _ ≤ 8836 * (2 * Real.exp (-(23 * b))) :=
                mul_le_mul_of_nonneg_left (hsingle t' ht') (by norm_num)
      _ = 8836 * (I.card : ℝ) ^ 2 * (2 * Real.exp (-(23 * b))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad : ∑ r ∈ Gᶜ, ∑ ω, ‖w r ω‖ ^ 2 ≤ 88360 * (I.card : ℝ) ^ 2 * Real.exp (-(15 * b)) := by
    have hsingle_bad : ∀ t' ∈ I,
        ∑ r ∈ Gᶜ, ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t' r ω‖ ^ 2 ≤
          10 * Real.exp (-(15 * b)) := fun t' _ => by
      have hGeq : Gᶜ = Finset.univ.filter (fun r => r ∉ Good des P.pattern HP.T₀ 255) := by
        ext r; simp [G]
      rw [hGeq]; exact zetaSample_bad_mass_le P S des HP hL hp θ t'
    have hcs_r : ∀ r, ∑ ω, ‖w r ω‖ ^ 2 ≤
        8836 * (I.card : ℝ) * ∑ t' ∈ I, ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t' r ω‖ ^ 2 := fun r => by
      have h1 : ∀ ω, ‖w r ω‖ ^ 2 ≤
          (I.card : ℝ) * ∑ t' ∈ I, ‖(B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖ ^ 2 := fun ω => by
        rw [hw_eq r, Finset.sum_apply]
        calc ‖∑ t' ∈ I, (B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖ ^ 2
            ≤ (∑ t' ∈ I, ‖(B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (∑ _t' ∈ I, (1 : ℝ) ^ 2) *
                ∑ t' ∈ I, ‖(B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖ ^ 2 := by
              simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq I
                (fun _ => (1 : ℝ)) (fun t' => ‖(B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖)
          _ = (I.card : ℝ) * ∑ t' ∈ I, ‖(B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖ ^ 2 := by
              simp
      calc ∑ ω, ‖w r ω‖ ^ 2
          ≤ ∑ ω, (I.card : ℝ) * ∑ t' ∈ I, ‖(B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖ ^ 2 :=
            Finset.sum_le_sum fun ω _ => h1 ω
        _ = (I.card : ℝ) * ∑ t' ∈ I, ∑ ω, ‖(B t' r *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t' r) ω‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (I.card : ℝ) * ∑ t' ∈ I, 8836 * ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t' r ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ => ?_) (Nat.cast_nonneg _)
            refine (TC.sum_norm_sq_mulVec_le (B t' r) _).trans ?_
            have hn := hB_norm t' r
            have hsq : ‖B t' r‖ ^ 2 ≤ 8836 := by nlinarith [norm_nonneg (B t' r)]
            exact mul_le_mul_of_nonneg_right hsq
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = 8836 * (I.card : ℝ) * ∑ t' ∈ I, ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t' r ω‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
    calc ∑ r ∈ Gᶜ, ∑ ω, ‖w r ω‖ ^ 2
        ≤ ∑ r ∈ Gᶜ, 8836 * (I.card : ℝ) * ∑ t' ∈ I, ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t' r ω‖ ^ 2 :=
          Finset.sum_le_sum fun r _ => hcs_r r
      _ = 8836 * (I.card : ℝ) * ∑ t' ∈ I, ∑ r ∈ Gᶜ, ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t' r ω‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 8836 * (I.card : ℝ) * ∑ _t' ∈ I, (10 * Real.exp (-(15 * b))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' ht' => hsingle_bad t' ht') (by positivity)
      _ = 88360 * (I.card : ℝ) ^ 2 * Real.exp (-(15 * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmain := uncorrected_of_tails P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
    TC.Lens.Lawful.whole.fst.snd des HP hL hlam8 (K_good := 255) (by norm_num) hKlam s w G
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (d := d) (u := u) (α := α) (by dsimp only [d]; have := HP.T₀_pos; linarith) (by dsimp only [u]; have := HP.T₀_pos; linarith)
    (Real.exp_pos _) hdir hbad
  dsimp only at hmain
  refine hmain.trans ?_
  have hnet : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * b) :=
    (by simpa [LC.card_bits] using card_sphereNet_le_exp (TC.Dat k) : _ ≤ Real.exp (5 * n)).trans
      (Real.exp_le_exp.2 (by linarith))
  have hm_eq : (HP.m : ℝ) = b * n ^ 2 := by
    rw [HP.hm, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have hpow_exp : ∀ (r : ℕ) (c : ℝ), 0 < c → (c * b) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp (c * b) :=
    fun r c hc =>
      (Finset.single_le_sum (f := fun i : ℕ => (c * b) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self r))).trans
        (Real.sum_le_exp_of_nonneg (by positivity) (r + 1))
  have hcoef_good : (1 / (2 * cs.lam) + (25 / 4 : ℝ) * 255) * b +
      (25 / 4 : ℝ) * (2 * (d + u) / n +
        α / n * ((n ^ 2 + (2 * HP.m : ℕ)) * (n ^ 2 + (2 * HP.m : ℕ) + 1) + (n + 2 * (HP.m : ℝ) * n) ^ 2) +
        ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
          Real.exp (-(u ^ 2 / (2 * (n + (2 * HP.m : ℕ) + u))))) ≤
      ((10 : ℝ) ^ 4 / cs.lam) * b := by
    have hdu : 2 * (d + u) / n ≤ 274 * b := by
      have hT : HP.T₀ = b * n := rfl
      have h1 : 2 * (d + u) = 272 * (b * n) + 2 := by dsimp only [d, u]; rw [hT]; ring
      rw [h1, div_le_iff₀ hn0]; nlinarith
    have hpoly : α / n * ((n ^ 2 + (2 * HP.m : ℕ)) * (n ^ 2 + (2 * HP.m : ℕ) + 1) +
        (n + 2 * (HP.m : ℝ) * n) ^ 2) ≤ 21 * b := by
      have h1 : n ^ 2 + ((2 * HP.m : ℕ) : ℝ) ≤ 3 * b ^ 3 := by push_cast; rw [hm_eq]; nlinarith [pow_nonneg hb0.le 2]
      have h2 : n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1 ≤ 4 * b ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hb1 3]
      have h3 : n + 2 * (HP.m : ℝ) * n ≤ 3 * b ^ 4 := by
        rw [hm_eq]
        have hn3 : n ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hn0.le hnb 3
        nlinarith [pow_nonneg hb0.le 3]
      have hinner : (n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) +
          (n + 2 * (HP.m : ℝ) * n) ^ 2 ≤ 21 * b ^ 8 := by
        have hb68 : b ^ 6 ≤ b ^ 8 := pow_le_pow_right₀ hb1 (by decide)
        have h12 : (n ^ 2 + ((2 * HP.m : ℕ) : ℝ)) * (n ^ 2 + ((2 * HP.m : ℕ) : ℝ) + 1) ≤ 12 * b ^ 6 := by
          nlinarith [pow_nonneg hb0.le 3, show (0 : ℝ) ≤ n ^ 2 + ((2 * HP.m : ℕ) : ℝ) by positivity]
        have h3sq : (n + 2 * (HP.m : ℝ) * n) ^ 2 ≤ 9 * b ^ 8 := by
          nlinarith [pow_nonneg hb0.le 4, show (0 : ℝ) ≤ n + 2 * (HP.m : ℝ) * n by positivity]
        linarith
      have hb7 : b ^ 7 ≤ Real.exp (10 * b) := by
        have h := hpow_exp 7 10 (by norm_num)
        have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
        rw [hfac] at h; nlinarith [pow_nonneg hb0.le 7]
      calc α / n * _ ≤ α * (21 * b ^ 8) := by
            rw [div_mul_eq_mul_div]
            exact (div_le_self (by positivity) hn1).trans (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le)
        _ = 21 * b * (b ^ 7 / Real.exp (10 * b)) := by dsimp only [α]; rw [Real.exp_neg]; ring
        _ ≤ 21 * b * 1 := mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).2 hb7) (by positivity)
        _ = 21 * b := mul_one _
    have hgam : ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
        Real.exp (-(u ^ 2 / (2 * (n + (2 * HP.m : ℕ) + u)))) ≤ b := by
      have hexp_ge : 15 * b ≤ u ^ 2 / (2 * (n + ((2 * HP.m : ℕ) : ℝ) + u)) := by
        have hT : HP.T₀ = b * n := rfl
        have hden : 2 * (n + ((2 * HP.m : ℕ) : ℝ) + u) ≤ 86 * b * n ^ 2 := by
          dsimp only [u]; push_cast; rw [hT, hm_eq]; nlinarith
        rw [le_div_iff₀ (by dsimp only [u]; have := HP.T₀_pos; linarith)]
        dsimp only [u]; rw [hT]
        nlinarith [pow_nonneg hn0.le 2, pow_nonneg hb0.le 2]
      calc ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) * Real.exp (-(u ^ 2 / _))
          ≤ Real.exp (5 * b) / α * Real.exp (-(15 * b)) := by
            refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg hexp_ge)) (Real.exp_pos _).le (by positivity)
            exact div_le_div₀ (Real.exp_pos _).le hnet (Real.exp_pos _) (by nlinarith [Real.exp_pos (-(10 * b))])
        _ = 1 := by
            dsimp only [α]; rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add, ← Real.exp_add]
            rw [show 5 * b + 10 * b + -(15 * b) = 0 by ring, Real.exp_zero]
        _ ≤ b := hb1
    have hlam0 : 0 < cs.lam := cs.lam_pos
    have hcoef_r : 1 / (2 * cs.lam) + 3446 ≤ (10 : ℝ) ^ 4 / cs.lam := by
      rw [show (1 / (2 * cs.lam) : ℝ) = (1 / 2) / cs.lam by ring]
      rw [le_div_iff₀ hlam0, add_mul, div_mul_cancel₀ _ hlam0.ne']; linarith
    nlinarith
  have herr : (25 / 8 : ℝ) * ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
        (8836 * (I.card : ℝ) ^ 2 * (2 * Real.exp (-(23 * b)))) +
      (75 / 2 : ℝ) * (HP.m : ℝ) * (88360 * (I.card : ℝ) ^ 2 * Real.exp (-(15 * b))) ≤
      (10 : ℝ) ^ 7 * Real.exp (-(3 * b)) := by
    have hI2 : (I.card : ℝ) ^ 2 ≤ 4 * b ^ 6 := by nlinarith [sq_nonneg (I.card : ℝ), pow_nonneg hb0.le 3]
    have hb6 : b ^ 6 ≤ Real.exp (5 * b) := by
      have h := hpow_exp 6 5 (by norm_num)
      have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac] at h; nlinarith [pow_nonneg hb0.le 6]
    have hb9 : b ^ 9 ≤ Real.exp (12 * b) := by
      have h := hpow_exp 9 12 (by norm_num)
      have hfac : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
      rw [hfac] at h; nlinarith [pow_nonneg hb0.le 9]
    have h1 : (25 / 8 : ℝ) * ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) *
        (8836 * (I.card : ℝ) ^ 2 * (2 * Real.exp (-(23 * b)))) ≤ 220900 * Real.exp (-(3 * b)) := by
      calc _ ≤ (25 / 8 : ℝ) * (Real.exp (5 * b) / α) * (8836 * (4 * b ^ 6) * (2 * Real.exp (-(23 * b)))) := by
            have hd' : ((sphereNet (TC.Dat k)).card : ℝ) / (α * n) ≤ Real.exp (5 * b) / α :=
              div_le_div₀ (Real.exp_pos _).le hnet (Real.exp_pos _) (by nlinarith [Real.exp_pos (-(10 * b))])
            have hi' : 8836 * (I.card : ℝ) ^ 2 * (2 * Real.exp (-(23 * b))) ≤
                8836 * (4 * b ^ 6) * (2 * Real.exp (-(23 * b))) := by gcongr
            rw [mul_div_assoc]; exact mul_le_mul (mul_le_mul_of_nonneg_left hd' (by norm_num)) hi'
              (by positivity) (by positivity)
        _ = 220900 * (b ^ 6 / Real.exp (5 * b)) * Real.exp (-(3 * b)) := by
            dsimp only [α]
            rw [div_eq_mul_inv (Real.exp (5 * b)), ← Real.exp_neg, neg_neg,
              show Real.exp (-(23 * b)) = Real.exp (-(15 * b)) * Real.exp (-(5 * b)) * Real.exp (-(3 * b)) by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
              Real.exp_neg (5 * b)]
            have h15 : Real.exp (5 * b) * Real.exp (10 * b) * Real.exp (-(15 * b)) = 1 := by
              rw [← Real.exp_add, ← Real.exp_add, show 5 * b + 10 * b + -(15 * b) = 0 by ring,
                Real.exp_zero]
            linear_combination (220900 * b ^ 6 * (Real.exp (5 * b))⁻¹ * Real.exp (-(3 * b))) * h15
        _ ≤ 220900 * 1 * Real.exp (-(3 * b)) := by
            gcongr; exact (div_le_one (Real.exp_pos _)).2 hb6
        _ = 220900 * Real.exp (-(3 * b)) := by ring
    have h2 : (75 / 2 : ℝ) * (HP.m : ℝ) * (88360 * (I.card : ℝ) ^ 2 * Real.exp (-(15 * b))) ≤
        13254000 * Real.exp (-(3 * b)) := by
      have hbad1 : (75 / 2 : ℝ) * (HP.m : ℝ) * (88360 * (I.card : ℝ) ^ 2 * Real.exp (-(15 * b))) ≤
          13254000 * (b ^ 9 / Real.exp (12 * b)) * Real.exp (-(3 * b)) := by
        calc _ ≤ (75 / 2 : ℝ) * b ^ 3 * (88360 * (4 * b ^ 6) * Real.exp (-(15 * b))) := by gcongr
          _ = 13254000 * b ^ 9 * (Real.exp (-(12 * b)) * Real.exp (-(3 * b))) := by
              rw [← Real.exp_add, show -(12 * b) + -(3 * b) = -(15 * b) by ring]; ring
          _ = _ := by rw [Real.exp_neg]; ring
      refine hbad1.trans ?_
      have : b ^ 9 / Real.exp (12 * b) ≤ 1 := (div_le_one (Real.exp_pos _)).2 hb9
      nlinarith [Real.exp_pos (-(3 * b))]
    -- Wait: 13254000 > 10^7! Use `14200 * b^9 ≤ exp(12 b)`!
    have h2' : (75 / 2 : ℝ) * (HP.m : ℝ) * (88360 * (I.card : ℝ) ^ 2 * Real.exp (-(15 * b))) ≤
        1000 * Real.exp (-(3 * b)) := by
      have hb9' : 14000 * b ^ 9 ≤ Real.exp (12 * b) := by
        have h := hpow_exp 9 12 (by norm_num)
        have hfac : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
        rw [hfac] at h; nlinarith [pow_nonneg hb0.le 9]
      calc _ ≤ (75 / 2 : ℝ) * b ^ 3 * (88360 * (4 * b ^ 6) * Real.exp (-(15 * b))) := by gcongr
        _ = 13254000 * (b ^ 9 / Real.exp (12 * b)) * Real.exp (-(3 * b)) := by
            rw [show Real.exp (-(15 * b)) = Real.exp (-(12 * b)) * Real.exp (-(3 * b)) by
              rw [← Real.exp_add]; congr 1; ring, Real.exp_neg]; ring
        _ ≤ 13254000 * (1 / 14000) * Real.exp (-(3 * b)) := by
            have hdiv : b ^ 9 / Real.exp (12 * b) ≤ 1 / 14000 :=
              (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (Real.exp_pos _).le
        _ ≤ 1000 * Real.exp (-(3 * b)) := by nlinarith [Real.exp_pos (-(3 * b))]
    linarith [Real.exp_pos (-(3 * b))]
  have hw_nn : 0 ≤ ∑ r, ∑ ω, ‖w r ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfirst := mul_le_mul_of_nonneg_right (by simpa only [n] using hcoef_good) hw_nn
  have h1_nn : 0 ≤ 25 / 8 * (sphereNet (TC.Dat k)).card / (α * n) * (8836 * I.card ^ 2 * (2 * Real.exp (-(23 * b)))) := by
    positivity
  linarith [hfirst, herr, h1_nn]

set_option maxHeartbeats 3000000 in
/-- **`CenteredIns` for `postZetaPauliSample` at an `A`-slot `i`** (even for `L = 0`, because
`∑_f flowSign (h + f) = 0`): used by both `derivDG_A_lt_path1_bell_le` and `LAppDerivG`. -/
theorem centeredIns_postZetaPauli (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k)
    {i : Fin P.L} (hi : P.pattern i = false) :
    let ℛ_run := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
    LC.CenteredIns P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i
      (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
        (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) := by
  intro ℛ_run
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let Ss := LC.slotOp P (LC.Ref k) VA VB i
  let E := ℛ_run.op1 (.slotOut i) (LC.pauli L) *
    (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) * Ss
  show Ssᴴ * E = 0
  ext ω₁ ω₂
  by_cases hbl : ω₁.2.2 i = none ∧ ω₂.2.2 i = none
  · by_cases hrest : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1 ∧
        Function.update ω₁.2.2 i none = Function.update ω₂.2.2 i none
    · let emb (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) (q : Fin D × LC.Lab2 k) :=
        ((q.1, ω.1.2), ω.2.1, Function.update ω.2.2 i (some (Sum.inl q.2)))
      have hS_emb : ∀ ω, ω.2.2 i = none → ∀ q, Ss (emb ω q) ω = LC.branchA2 S p θ q.2 q.1 ω.1.1 := by
        intro ω hω q
        have hka : TC.krausOf VA q.2 q.1 ω.1.1 = LC.branchA2 S p θ q.2 q.1 ω.1.1 :=
          congrFun (congrFun (krausOf_boxA2_zero S p θ q.2) q.1) ω.1.1
        rw [show Ss (emb ω q) ω = TC.krausOf VA q.2 q.1 ω.1.1 by
          simp [Ss, emb, LC.slotOp_apply, hi, hω, TC.Protocol.slotKraus, TC.Protocol.boxKraus,
            Function.update_eq_self]]
        exact hka
      have hS_zero : ∀ ω, ω.2.2 i = none → ∀ a, (∀ q, a ≠ emb ω q) → Ss a ω = 0 := by
        intro ω hω a ha
        simp only [Ss, LC.slotOp_apply]
        split_ifs with hc
        · cases hlab : a.2.2 i with
          | none => simp
          | some lab =>
            rcases lab with l | l
            · exfalso; apply ha (a.1.1, l)
              refine Prod.ext (Prod.ext rfl hc.1) (Prod.ext hc.2.1 (funext fun j => ?_))
              by_cases hj : j = i
              · subst hj; simpa [emb] using hlab
              · have := congrFun hc.2.2 j; simpa [emb, Function.update_of_ne hj] using this
            · simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hi]
        · rfl
      have hP_entry : ∀ q₁ q₂ : Fin D × LC.Lab2 k,
          (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
            (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
            (emb ω₁ q₁) (emb ω₂ q₂) =
          zetaDataOp S q₁.1 q₂.1 *
            (match q₁.2, q₂.2 with
             | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ =>
               if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | .mark f₁ u₁ v₁, .mark f₂ u₂ v₂ =>
               if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | _, _ => 0) := by
        intro ⟨d₁, l₁⟩ ⟨d₂, l₂⟩
        let mid : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) :=
          ((d₁, ω₂.1.2), ω₂.2.1, Function.update ω₂.2.2 i (some (Sum.inl l₂)))
        rw [Matrix.mul_apply, Finset.sum_eq_single mid]
        · have hZ : (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))
              mid (emb ω₂ (d₂, l₂)) = zetaDataOp S d₁ d₂ := by
            simp [mid, emb, zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
          have hupd_eq : Function.update (Function.update ω₁.2.2 i (some (Sum.inl l₁))) i none =
              Function.update (Function.update ω₂.2.2 i (some (Sum.inl l₂))) i none := by
            simpa only [Function.update_idem] using hrest.2.2
          have hop := op1_slotOut_apply_cfg TC.Lens.empty (uvRefDataLens k)
            TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd i (LC.pauli L)
            (emb ω₁ (d₁, l₁)) mid
          rw [hZ, mul_comm]
          congr 1
          rw [hop]
          simp only [emb, mid, hrest.1, hrest.2.1, hupd_eq, and_self, ↓reduceIte, Function.update_self]
          cases l₁ <;> cases l₂ <;> simp [TC.Lens.link, TC.Lens.option, TC.Lens.sum,
            TC.HasData.outField, LC.Lab2.vField, TC.Lens.op_apply, eq_comm]
          all_goals (try (rename_i f₁ u₁ v₁ f₂ u₂ v₂; by_cases h1 : f₁ = f₂ ∧ u₁ = u₂ <;> simp [h1]))
        · intro ⟨⟨da, ma⟩, ra, ea⟩ _ hne
          by_cases hZ0 : (zetaInsOp P S ⊗ₖ
              (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))
              ((da, ma), ra, ea) (emb ω₂ (d₂, l₂)) = 0
          · rw [hZ0, mul_zero]
          · have hm_eq : ma = ω₂.1.2 ∧ (ra, ea) = (ω₂.2.1, Function.update ω₂.2.2 i (some (Sum.inl l₂))) := by
              by_contra hc; apply hZ0
              simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, zetaInsOp, emb]
              by_cases hm1 : ma = ω₂.1.2
              · have hre : (ra, ea) ≠ (ω₂.2.1, Function.update ω₂.2.2 i (some (Sum.inl l₂))) := fun h => hc ⟨hm1, h⟩
                simp [hre]
              · simp [hm1]
            rcases Prod.mk.inj hm_eq.2 with ⟨rfl, rfl⟩
            have hda : da ≠ d₁ := fun he => hne (by cases hm_eq.1; subst he; rfl)
            have hop := op1_slotOut_apply_cfg TC.Lens.empty (uvRefDataLens k)
              TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd i (LC.pauli L)
              (emb ω₁ (d₁, l₁)) ((da, ma), ω₂.2.1, Function.update ω₂.2.2 i (some (Sum.inl l₂)))
            have hz_op : ℛ_run.op1 (.slotOut i) (LC.pauli L) (emb ω₁ (d₁, l₁))
                ((da, ma), ω₂.2.1, Function.update ω₂.2.2 i (some (Sum.inl l₂))) = 0 := by
              rw [hop]; simp [emb, hda.symm]
            rw [hz_op, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsum_eq : (Ssᴴ * E) ω₁ ω₂ =
          ∑ l₁ : LC.Lab2 k, ∑ l₂ : LC.Lab2 k,
            (match l₁, l₂ with
             | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | .mark f₁ u₁ v₁, .mark f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | _, _ => 0) *
            ((LC.branchA2 S p θ l₁)ᴴ * (zetaDataOp S * LC.branchA2 S p θ l₂)) ω₁.1.1 ω₂.1.1 := by
        have h1 : (Ssᴴ * E) ω₁ ω₂ =
            ∑ q₁ : Fin D × LC.Lab2 k, ∑ q₂ : Fin D × LC.Lab2 k,
              star (Ss (emb ω₁ q₁) ω₁) *
                ((ℛ_run.op1 (.slotOut i) (LC.pauli L) *
                  (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))))
                  (emb ω₁ q₁) (emb ω₂ q₂)) * Ss (emb ω₂ q₂) ω₂ := by
          have hE_eq : ∀ a, E a ω₂ = ∑ b,
              (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
                (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) a b * Ss b ω₂ :=
            fun a => Matrix.mul_apply
          rw [Matrix.mul_apply]
          have hcol : ∀ (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) (hω : ω.2.2 i = none)
              (g : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
              (∀ a, Ss a ω = 0 → g a = 0) → ∑ a, g a = ∑ q : Fin D × LC.Lab2 k, g (emb ω q) := fun ω hω g hg => by
            have hinj : Function.Injective (emb ω) := by
              rintro ⟨d1, l1⟩ ⟨d2, l2⟩ he
              have hd : d1 = d2 := congrArg (fun c => c.1.1) he
              have hl := congrFun (congrArg (fun c => c.2.2) he) i
              simp [emb] at hl; exact Prod.ext hd hl
            rw [← Finset.sum_image (s := Finset.univ) (f := g) (g := emb ω) fun _ _ _ _ h => hinj h]
            exact (Finset.sum_subset (Finset.subset_univ _) fun a _ hna => hg a
              (hS_zero ω hω a fun q hq => hna (Finset.mem_image.2 ⟨q, Finset.mem_univ q, hq.symm⟩))).symm
          rw [hcol ω₁ hbl.1 _ fun a ha => by simp [Matrix.conjTranspose_apply, ha]]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Matrix.conjTranspose_apply, hE_eq (emb ω₁ q₁), Finset.mul_sum]
          rw [hcol ω₂ hbl.2 _ fun b hb => by simp [hb]]
          exact Finset.sum_congr rfl fun q₂ _ => by ring
        rw [h1]
        simp_rw [hS_emb ω₁ hbl.1, hS_emb ω₂ hbl.2, hP_entry, Fintype.sum_prod_type]
        have hswap : ∀ (F : Fin D → LC.Lab2 k → Fin D → LC.Lab2 k → ℂ),
            ∑ d₁, ∑ l₁, ∑ d₂, ∑ l₂, F d₁ l₁ d₂ l₂ =
              ∑ l₁, ∑ l₂, ∑ d₁, ∑ d₂, F d₁ l₁ d₂ l₂ := fun F => by
          have s1 : ∑ d₁, ∑ l₁, ∑ d₂, ∑ l₂, F d₁ l₁ d₂ l₂ =
              ∑ d₁, ∑ d₂, ∑ l₁, ∑ l₂, F d₁ l₁ d₂ l₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have s2 : ∑ d₁, ∑ d₂, ∑ l₁, ∑ l₂, F d₁ l₁ d₂ l₂ =
              ∑ d₁, ∑ l₁, ∑ d₂, ∑ l₂, F d₁ l₁ d₂ l₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have s3 : ∑ d₁, ∑ l₁, ∑ d₂, ∑ l₂, F d₁ l₁ d₂ l₂ =
              ∑ l₁, ∑ d₁, ∑ d₂, ∑ l₂, F d₁ l₁ d₂ l₂ := Finset.sum_comm
          have s4 : ∑ l₁, ∑ d₁, ∑ d₂, ∑ l₂, F d₁ l₁ d₂ l₂ =
              ∑ l₁, ∑ d₁, ∑ l₂, ∑ d₂, F d₁ l₁ d₂ l₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have s5 : ∑ l₁, ∑ d₁, ∑ l₂, ∑ d₂, F d₁ l₁ d₂ l₂ =
              ∑ l₁, ∑ l₂, ∑ d₁, ∑ d₂, F d₁ l₁ d₂ l₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
        rw [hswap]
        refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [Matrix.conjTranspose_apply]; ring
      have hterm_ord : ∀ (f : Fin 2) (u v₁ v₂ : TC.Dat k),
          ((LC.branchA2 S p θ (.ord f u v₁))ᴴ * (zetaDataOp S * LC.branchA2 S p θ (.ord f u v₂))) ω₁.1.1 ω₂.1.1 =
          ((LC.amp2 k : ℂ) * star (LC.amp2 k) * ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) *
            ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) *
              ((LC.gate2 θ.G (h + f) * (LC.gate2 θ.G (h + f))ᴴ) v₁ v₂) *
              (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1)) ω₁.1.1 ω₂.1.1 := by
        intro f u v₁ v₂
        have hZ : zetaDataOp S * LC.branchA2 S p θ (.ord f u v₂) =
            LC.amp2 k • (Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v₂ u 1) := by
          simp only [zetaDataOp, LC.branchA2, LC.flipWire, Matrix.mul_smul, Matrix.mul_add,
            Finset.mul_sum, ← Matrix.mul_assoc, pathProj_Zh_mul_coreOp, Matrix.mul_one,
            Matrix.one_mul, Pi.one_apply, show (TC.Path.one = .one) = True by decide, if_true,
            show (TC.Path.one = .zero) = False by decide, if_false,
            Finset.sum_const_zero, add_zero]
        have hA_conj : (LC.branchA2 S p θ (.ord f u v₁))ᴴ =
            star (LC.amp2 k) • ((Real.sqrt (1 - p) : ℂ) • ∑ h₁ : Fin 2,
              S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₁ (h₁ + f) 1)
                (Matrix.single u v₁ 1 * LC.gate2 θ.G (h₁ + f)) +
              ∑ h₁ : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single h₁ (h₁ + f) 1)
                (Matrix.single v₁ u 1 * (LC.gate2 θ.U (h₁ + f))ᴴ)) := by
          simp only [LC.branchA2, LC.flipWire, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal,
            TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_one,
            Matrix.one_mul, Matrix.conjTranspose_one, Pi.one_apply]
        rw [hA_conj, hZ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul,
          Matrix.smul_mul]
        have hzero2 : (∑ h₁ : Fin 2, S.coreOp (Matrix.single .one .zero 1) (Matrix.single h₁ (h₁ + f) 1)
              (Matrix.single v₁ u 1 * (LC.gate2 θ.U (h₁ + f))ᴴ)) *
            (∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v₂ u 1)) = 0 := by
          rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun h₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h _ => ?_
          rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp,
            Matrix.single_mul_single_of_ne _ _ _ _ (by decide : (TC.Path.zero) ≠ .one),
            TC.Sectors.coreOp_zero_left, smul_zero]
        rw [hzero2, add_zero]
        have hprod1 : (∑ h₁ : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₁ (h₁ + f) 1)
              (Matrix.single u v₁ 1 * LC.gate2 θ.G (h₁ + f))) *
            (∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
              S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v₂ u 1)) =
            ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
              ((LC.gate2 θ.G (h + f) * (LC.gate2 θ.G (h + f))ᴴ) v₁ v₂) •
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single h₁]
          · rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp]
            simp only [Matrix.single_mul_single_same, one_mul,
              show Matrix.single u v₁ (1 : ℂ) * LC.gate2 θ.G (h₁ + f) *
                  ((LC.gate2 θ.G (h₁ + f))ᴴ * Matrix.single v₂ u 1) =
                ((LC.gate2 θ.G (h₁ + f) * (LC.gate2 θ.G (h₁ + f))ᴴ) v₁ v₂) • Matrix.single u u 1 by
                ext a b
                simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
                by_cases ha : a = u <;> by_cases hb : b = u
                · subst ha; subst hb
                  simp only [and_self, ↓reduceIte, mul_one, true_and, and_true,
                    ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
                    Finset.mem_univ]
                · subst ha
                  simp only [hb, Ne.symm hb, and_false, false_and, ↓reduceIte, mul_zero, zero_mul,
                    Finset.sum_const_zero]
                · subst hb
                  simp only [ha, Ne.symm ha, and_false, false_and, ↓reduceIte, mul_zero, zero_mul,
                    Finset.sum_const_zero]
                · simp only [ha, hb, Ne.symm ha, Ne.symm hb, and_false, false_and, ↓reduceIte,
                    mul_zero, zero_mul, Finset.sum_const_zero],
              TC.Sectors.coreOp_smul_right]
          · intro h _ hne
            rw [Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp]
            have hne' : h₁ + f ≠ h + f := fun he => hne (add_right_cancel he).symm
            rw [Matrix.single_mul_single_of_ne _ _ _ _ hne', TC.Sectors.coreOp_zero_mid, smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hprod1]
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      have hterm_zero : ∀ l₁ l₂ : LC.Lab2 k,
          (match l₁ with | .ord _ _ _ => false | _ => true) = true ∨
          (match l₂ with | .ord _ _ _ => false | _ => true) = true →
          (zetaDataOp S * LC.branchA2 S p θ l₂ = 0) ∨
          ((match l₁, l₂ with
            | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
            | .mark f₁ u₁ v₁, .mark f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
            | _, _ => 0) = 0) := by
        intro l₁ l₂ hor
        cases l₂ with
        | ord _ _ _ =>
          right; cases l₁ <;> rcases hor with h | h <;> first | exact Bool.noConfusion h | rfl
        | mark f u v =>
          left
          simp only [zetaDataOp, LC.branchA2, LC.flipWire, Matrix.mul_smul, Finset.mul_sum,
            pathProj_Zh_mul_coreOp, show (TC.Path.one = .bot) = False by decide,
            if_false, Finset.sum_const_zero, smul_zero]
        | bot =>
          left
          show S.pathProj .one * S.Zh * S.pathProj .bot = 0
          rw [Matrix.mul_assoc, (S.commute_Zh_pathProj .bot).eq, ← Matrix.mul_assoc,
            S.pathProj_mul_pathProj_of_ne (by decide), Matrix.zero_mul]
        | unused =>
          left
          show S.pathProj .one * S.Zh * S.unusedProj = 0
          rw [Matrix.mul_assoc, TC.Sectors.Zh, (S.commute_qubitOp_unusedProj _).eq,
            ← Matrix.mul_assoc, S.pathProj_mul_unusedProj, Matrix.zero_mul]
      rw [hsum_eq, LC.Lab2.sum_univ]
      have hkill : ∀ l₁ : LC.Lab2 k, (match l₁ with | .ord _ _ _ => false | _ => true) = true →
          ∑ l₂ : LC.Lab2 k,
            (match l₁, l₂ with
             | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | .mark f₁ u₁ v₁, .mark f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | _, _ => 0) *
            ((LC.branchA2 S p θ l₁)ᴴ * (zetaDataOp S * LC.branchA2 S p θ l₂)) ω₁.1.1 ω₂.1.1 = 0 := fun l₁ hl₁ => by
        refine Finset.sum_eq_zero fun l₂ _ => ?_
        rcases hterm_zero l₁ l₂ (Or.inl hl₁) with h0 | h0 <;> simp [h0]
      simp only [hkill (.mark _ _ _) rfl, hkill .bot rfl, hkill .unused rfl,
        Finset.sum_const_zero, add_zero]
      have hkill2 : ∀ (f₁ : Fin 2) (u₁ v₁ : TC.Dat k),
          ∑ l₂ : LC.Lab2 k,
            (match LC.Lab2.ord f₁ u₁ v₁, l₂ with
             | .ord f₁ u₁ v₁, .ord f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | .mark f₁ u₁ v₁, .mark f₂ u₂ v₂ => if f₁ = f₂ ∧ u₁ = u₂ then LC.pauli L v₁ v₂ else 0
             | _, _ => 0) *
            ((LC.branchA2 S p θ (.ord f₁ u₁ v₁))ᴴ * (zetaDataOp S * LC.branchA2 S p θ l₂)) ω₁.1.1 ω₂.1.1 =
          ∑ v₂ : TC.Dat k, LC.pauli L v₁ v₂ *
            ((LC.branchA2 S p θ (.ord f₁ u₁ v₁))ᴴ * (zetaDataOp S * LC.branchA2 S p θ (.ord f₁ u₁ v₂))) ω₁.1.1 ω₂.1.1 := by
        intro f₁ u₁ v₁
        rw [LC.Lab2.sum_univ]; simp only [zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single f₁]
        · rw [Finset.sum_eq_single u₁]
          · simp
          · intro u₂ _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro f₂ _ hf; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Ne.symm hf]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hkill2, hterm_ord]
      have hswap : (∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            LC.pauli L v₁ v₂ * ((LC.amp2 k * star (LC.amp2 k) * ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) *
              ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) *
                (LC.gate2 θ.G (h + f) * (LC.gate2 θ.G (h + f))ᴴ) v₁ v₂ *
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1) ω₁.1.1 ω₂.1.1)) =
          ∑ u : TC.Dat k, ∑ f : Fin 2, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            LC.pauli L v₁ v₂ * ((LC.amp2 k * star (LC.amp2 k) * ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) *
              ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) *
                (LC.gate2 θ.G (h + f) * (LC.gate2 θ.G (h + f))ᴴ) v₁ v₂ *
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1) ω₁.1.1 ω₂.1.1) :=
        Finset.sum_comm
      rw [hswap]; refine Finset.sum_eq_zero fun u _ => ?_
      have hpull : ∑ f : Fin 2, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
            LC.pauli L v₁ v₂ * ((LC.amp2 k * star (LC.amp2 k) * ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) *
              ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) *
                (LC.gate2 θ.G (h + f) * (LC.gate2 θ.G (h + f))ᴴ) v₁ v₂ *
                S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1) ω₁.1.1 ω₂.1.1) =
          (LC.amp2 k * star (LC.amp2 k) * ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) *
            ∑ h : Fin 2, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k,
              (if v₁ = v₂ then LC.pauli L v₁ v₂ else 0) *
              S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1) ω₁.1.1 ω₂.1.1 *
              ∑ f : Fin 2, (LC.flowSign (h + f) : ℂ) := by
        simp_rw [show ∀ g : Fin 2, LC.gate2 θ.G g * (LC.gate2 θ.G g)ᴴ = 1 from
            fun g => Matrix.mem_unitaryGroup_iff.1 (θ.G.get g).2, Matrix.one_apply, Finset.mul_sum]
        calc ∑ f : Fin 2, ∑ v₁ : TC.Dat k, ∑ v₂ : TC.Dat k, ∑ h : Fin 2,
              LC.pauli L v₁ v₂ * ((LC.amp2 k * star (LC.amp2 k) *
                ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) *
                ((LC.flowSign (h + f) : ℂ) * (if v₁ = v₂ then 1 else 0) *
                  S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) (Matrix.single u u 1) ω₁.1.1 ω₂.1.1))
            = ∑ v₁, ∑ f, ∑ v₂, ∑ h, _ := Finset.sum_comm
          _ = ∑ v₁, ∑ v₂, ∑ f, ∑ h, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ v₁, ∑ v₂, ∑ h, ∑ f, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ v₁, ∑ h, ∑ v₂, ∑ f, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ h, ∑ v₁, ∑ v₂, ∑ f, _ := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun v₁ _ =>
                Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun f _ => ?_
              by_cases hv : v₁ = v₂ <;> simp [hv]; ring
      rw [hpull]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun v₁ _ =>
        Finset.sum_eq_zero fun v₂ _ => ?_)
      have hzero_f : ∑ f : Fin 2, (LC.flowSign (h + f) : ℂ) = 0 := by
        fin_cases h <;> simp [Fin.sum_univ_two, LC.flowSign]
      rw [hzero_f, mul_zero]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, ← Matrix.mul_assoc]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : Ss a ω₁ = 0
      · simp [h1]
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
        by_cases h2 : Ss b ω₂ = 0
        · simp [h2]
        · have hc1 : a.1.2 = ω₁.1.2 ∧ a.2.1 = ω₁.2.1 ∧ Function.update a.2.2 i none = ω₁.2.2 := by
            by_contra hc; exact h1 (by simp [Ss, LC.slotOp_apply, hc])
          have hc2 : b.1.2 = ω₂.1.2 ∧ b.2.1 = ω₂.2.1 ∧ Function.update b.2.2 i none = ω₂.2.2 := by
            by_contra hc; exact h2 (by simp [Ss, LC.slotOp_apply, hc])
          have hne : a.1.2 ≠ b.1.2 ∨ a.2.1 ≠ b.2.1 ∨ Function.update a.2.2 i none ≠ Function.update b.2.2 i none := by
            by_contra hall; push Not at hall
            exact hrest ⟨hc1.1.symm.trans (hall.1.trans hc2.1),
              hc1.2.1.symm.trans (hall.2.1.trans hc2.2.1),
              (by rw [← Function.update_eq_self i ω₁.2.2, hbl.1, ← hc1.2.2, Function.update_idem,
                hall.2.2, Function.update_idem, hc2.2.2, ← hbl.2, Function.update_eq_self])⟩
          have hP0 : (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
              (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) a b = 0 := by
            rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
            by_cases hZ0 : (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) c b = 0
            · rw [hZ0, mul_zero]
            · have hcb : c.1.2 = b.1.2 ∧ c.2 = b.2 := by
                by_contra hc; apply hZ0
                simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, zetaInsOp]
                by_cases h1' : c.1.2 = b.1.2
                · have h2' : c.2 ≠ b.2 := fun h => hc ⟨h1', h⟩
                  simp [h2']
                · simp [h1']
              have hop := op1_slotOut_apply_cfg TC.Lens.empty (uvRefDataLens k)
                TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd i (LC.pauli L) a c
              have hne' : ¬ (a.1 = c.1 ∧ a.2.1 = c.2.1 ∧ Function.update a.2.2 i none = Function.update c.2.2 i none) := by
                rintro ⟨ha1, ha2, ha3⟩
                rcases hne with hm | hr | hu
                · exact hm ((congrArg Prod.snd ha1).trans hcb.1)
                · exact hr (ha2.trans (congrArg Prod.fst hcb.2))
                · exact hu (ha3.trans (congrArg (fun e => Function.update e i none) (congrArg Prod.snd hcb.2)))
              rw [hop, if_neg hne', zero_mul]
          rw [← Matrix.mul_apply, hP0, zero_mul]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, ← Matrix.mul_assoc]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : ω₁.2.2 i = none
    · have h2 : ω₂.2.2 i ≠ none := fun h => hbl ⟨h1, h⟩
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
      have hS0 : Ss b ω₂ = 0 := by
        simp only [Ss, LC.slotOp_apply]
        exact if_neg fun hc => h2 (by rw [← hc.2.2, Function.update_self])
      simp [hS0]
    · have hS0 : Ss a ω₁ = 0 := by
        simp only [Ss, LC.slotOp_apply]
        exact if_neg fun hc => h1 (by rw [← hc.2.2, Function.update_self])
      simp [hS0]

private theorem re_quad_Rv_bell_le_three_Cv (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (s : Fin P.L) (hs : P.pattern s = false) (r : SampleSeq P.L des)
    {Y : TC.Addr P.L} (hY : Y ≠ .slotOut s)
    (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := uvOutRegs P S
    (star v ⬝ᵥ
      ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
          ℛ.bellAt Y (.slotOut s) *
          ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)) *ᵥ v)).re ≤
      3 * (star v ⬝ᵥ
        ((ℛ.op1 (.slotOut s) (effWeight des P.pattern HP.a .v s r) *
            ℛ.bellAt Y (.slotOut s) *
            ℛ.op1 (.slotOut s) (effWeight des P.pattern HP.a .v s r)) *ᵥ v)).re := by
  intro ℛ
  have hCv_pd := Cv_posDef des P.pattern HP.a s r
  have havg_ge : (1 + 2 * cs.lam)⁻¹ ≤ (avg (Cv des P.pattern HP.a s r)).re :=
    avg_Ci_ge_high des P.pattern HP hL .v s r
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hinv_le : ((avg (Cv des P.pattern HP.a s r)).re)⁻¹ ≤ 5 / 4 := by
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 + 2 * cs.lam)⁻¹) havg_ge
    rw [inv_inv] at h1; linarith
  have hsq_le : ((avg (Cv des P.pattern HP.a s r)).re)⁻¹ ^ 2 ≤ 3 := by
    have h0 : 0 ≤ ((avg (Cv des P.pattern HP.a s r)).re)⁻¹ :=
      inv_nonneg.2 (re_avg_pos hCv_pd).le
    nlinarith
  have hRv_eq : Rv des P.pattern HP.a s r =
      (((avg (Cv des P.pattern HP.a s r)).re)⁻¹ : ℂ) • Cv des P.pattern HP.a s r := by
    simp [Rv, normWeight, Complex.ofReal_inv]
  have heff : effWeight des P.pattern HP.a .v s r = Cv des P.pattern HP.a s r := by
    simp [effWeight, hs, Cv]
  have hpsd : 0 ≤ (star v ⬝ᵥ
      ((ℛ.op1 (.slotOut s) (Cv des P.pattern HP.a s r) *
          ℛ.bellAt Y (.slotOut s) *
          ℛ.op1 (.slotOut s) (Cv des P.pattern HP.a s r)) *ᵥ v)).re := by
    have hK_h : (ℛ.op1 (.slotOut s) (Cv des P.pattern HP.a s r))ᴴ =
        ℛ.op1 (.slotOut s) (Cv des P.pattern HP.a s r) := by
      rw [TC.Regs.op1_conjTranspose, hCv_pd.isHermitian.eq]
    have hB_psd : (ℛ.bellAt Y (.slotOut s)).PosSemidef := by
      rw [TC.Regs.bellAt, show LC.bellProj (TC.Dat k) = (LC.bellProj (TC.Dat k))ᴴ * LC.bellProj (TC.Dat k) by
          rw [LC.bellProj_isHermitian.eq, LC.bellProj_mul_self],
        TC.Regs.op2_mul ℛ hY, ← TC.Regs.op2_conjTranspose ℛ hY]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hM := hB_psd.conjTranspose_mul_mul_same (ℛ.op1 (.slotOut s) (Cv des P.pattern HP.a s r))
    rw [hK_h] at hM
    exact (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg v)).1
  rw [hRv_eq, heff, TC.Regs.op1_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right hsq_le hpsd

/-- Exact Path-1 comparison inside `weighted_bell_zeta_sum_le`. -/
private theorem re_quad_Rs_sq_transpose_le {k : ℕ} (R : CMatrix (TC.Dat k))
    (hH : R.IsHermitian) (hR : ‖R‖ ≤ 5 / 2) (y : TC.Dat k → ℂ) :
    (star y ⬝ᵥ ((R * R)ᵀ *ᵥ y)).re ≤ (25 / 4 : ℝ) * ∑ b, ‖y b‖ ^ 2 := by
  have hT_adj : (Rᵀ)ᴴ = Rᵀ := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have := congrFun (congrFun hH.eq j) i; simpa [Matrix.conjTranspose_apply] using this
  have hsq : (R * R)ᵀ = (Rᵀ)ᴴ * Rᵀ := by rw [Matrix.transpose_mul, hT_adj]
  have hnorm : ∑ b, ‖(Rᵀ *ᵥ y) b‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 * ∑ b, ‖y b‖ ^ 2 := by
    have heq : ∀ b, ‖(Rᵀ *ᵥ y) b‖ = ‖(R *ᵥ star y) b‖ := fun b => by
      have hc : (Rᵀ *ᵥ y) b = star ((R *ᵥ star y) b) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.star_apply,
          star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun a _ => ?_
        have := congrFun (congrFun hH.eq a) b
        rw [Matrix.conjTranspose_apply] at this
        rw [← this]
      rw [hc, norm_star]
    calc ∑ b, ‖(Rᵀ *ᵥ y) b‖ ^ 2 = ∑ b, ‖(R *ᵥ star y) b‖ ^ 2 :=
            Finset.sum_congr rfl fun b _ => by rw [heq b]
      _ ≤ ‖R‖ ^ 2 * ∑ b, ‖star (y b)‖ ^ 2 := TC.sum_norm_sq_mulVec_le R (star y)
      _ ≤ (5 / 2 : ℝ) ^ 2 * ∑ b, ‖y b‖ ^ 2 := by
          simp_rw [norm_star]
          exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg R])
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hsq, ← TC.sum_norm_sq_mulVec_eq]
  exact hnorm.trans_eq (by ring)

private theorem op1_env_slotOut_entry {L k : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful) (j : Fin L) (M : CMatrix (TC.Dat k))
    (re' re : R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.Regs.refEnv (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (.slotOut j) M re' re =
      if re'.1 = re.1 ∧ Function.update re'.2 j none = Function.update re.2 j none then
        match re'.2 j, re.2 j with
        | some (Sum.inl (.ord f' u' v')), some (Sum.inl (.ord f u v)) =>
          if f' = f ∧ u' = u then M v' v else 0
        | some (Sum.inr (.ord f' u' v')), some (Sum.inr (.ord f u v)) =>
          if f' = f ∧ u' = u then M v' v else 0
        | some (Sum.inl (.mark f' u' v')), some (Sum.inl (.mark f u v)) =>
          if f' = f ∧ u' = u then M v' v else 0
        | some (Sum.inr (.mark f' u' v')), some (Sum.inr (.mark f u v)) =>
          if f' = f ∧ u' = u then M v' v else 0
        | _, _ => 0
      else 0 := by
  have hcfg := op1_slotOut_apply_cfg (L := L) (X := PUnit.{1}) (R := R)
    TC.Lens.empty rL TC.Lens.Lawful.empty hrL j M (PUnit.unit, re'.1, re'.2) (PUnit.unit, re.1, re.2)
  have heq : (TC.Regs.refEnv (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (.slotOut j) M re' re =
      (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (X := PUnit.{1}) (R := R)
        TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op1 (.slotOut j) M
        (PUnit.unit, re'.1, re'.2) (PUnit.unit, re.1, re.2) := by
    rw [TC.Regs.op1_apply, TC.Regs.op1_apply]
    rcases re' with ⟨r', e'⟩; rcases re with ⟨r, e⟩
    have hlink_eq : ((TC.Regs.refEnv rL hrL).lens (.slotOut j)).link (r', e') (r, e) =
        ((TC.Regs.cfg (X := PUnit.{1}) TC.Lens.empty rL TC.Lens.Lawful.empty hrL).lens
          (.slotOut j)).link (PUnit.unit, r', e') (PUnit.unit, r, e) := by
      let optL := TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
      have hg1 : ∀ c : R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
          ((TC.Regs.refEnv rL hrL).lens (.slotOut j)).get c = optL.get (c.2 j) := fun _ => rfl
      have hs1 : ∀ (c : R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) v,
          ((TC.Regs.refEnv rL hrL).lens (.slotOut j)).set c v =
            (c.1, Function.update c.2 j (optL.set (c.2 j) v)) := fun _ _ => rfl
      have hg2 : ∀ c : PUnit.{1} × R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
          ((TC.Regs.cfg (X := PUnit.{1}) TC.Lens.empty rL TC.Lens.Lawful.empty hrL).lens
            (.slotOut j)).get c = optL.get (c.2.2 j) := fun _ => rfl
      have hs2 : ∀ (c : PUnit.{1} × R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) v,
          ((TC.Regs.cfg (X := PUnit.{1}) TC.Lens.empty rL TC.Lens.Lawful.empty hrL).lens
            (.slotOut j)).set c v = (c.1, c.2.1, Function.update c.2.2 j (optL.set (c.2.2 j) v)) :=
        fun _ _ => rfl
      simp only [TC.Lens.link, hg1, hs1, hg2, hs2]
      cases optL.get (e' j) <;> cases optL.get (e j) <;> simp
    rw [hlink_eq]
  rw [heq, hcfg]
  simp only [true_and]

private theorem op1_env_slotOut_comm_op2_ref_slotIn {L k : ℕ}
    (s t : Fin L) (hst : s ≠ t) (A : CMatrix (TC.Dat k)) (B : CMatrix (TC.Dat k × TC.Dat k)) :
    let ℛ_re := uvRefEnvRegs L k
    Commute (ℛ_re.op1 (.slotOut t) A) (ℛ_re.op2 .ref (.slotIn s) B) := by
  intro ℛ_re
  exact ℛ_re.op1_op2_commute (by simp) (by simp) (by simp) A B

private theorem op1_env_slotOut_comm_op2_ref_slotIn_same {L k : ℕ}
    (s : Fin L) (A : CMatrix (TC.Dat k)) (B : CMatrix (TC.Dat k × TC.Dat k)) :
    let ℛ_re := uvRefEnvRegs L k
    Commute (ℛ_re.op1 (.slotOut s) A) (ℛ_re.op2 .ref (.slotIn s) B) := by
  intro ℛ_re
  exact ℛ_re.op1_op2_commute (by simp) (by simp) (by simp) A B

private theorem coreOp_mul_pathProj_local {k D : ℕ} (S : TC.Sectors k D)
    (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : CMatrix (TC.Dat k))
    (x : TC.Path) :
    S.coreOp P Q A * S.pathProj x = S.coreOp (P * Matrix.single x x 1) Q A := by
  rw [TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, Matrix.mul_one, Matrix.mul_one]

/-- Exact entry formula for `o_run * Ss * (P0 * w₀)` at an `A`-slot `s`. -/
theorem oRun_slotA_P0_mulVec (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (θ : LC.Theta2 k)
    {s : Fin P.L} (hs : P.pattern s = false)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    let VA := LC.boxA2 S p 0 0 0 θ
    let Ss := LC.slotOp P (LC.Ref k) VA VB s
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp false 1)
    let P0 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (o_run *ᵥ (Ss *ᵥ (P0 *ᵥ w₀))) ω =
      match ω.2.2 s with
      | some (Sum.inl (.ord f u v)) =>
        ∑ h' : Fin 2, ∑ d' : TC.Dat k,
          if ω.1.1 = S.lvl .one h' d' then
            LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h')ᴴ d' v *
              w₀ ((S.lvl .zero (h' + f) u, ω.1.2), ω.2.1, Function.update ω.2.2 s none)
          else 0
      | _ => 0 := by
  intro VA Ss o_run P0
  have hbranch_p0 : ∀ f u v, (LC.branchA2 S p θ (.ord f u v)) * S.pathProj .zero =
      LC.amp2 k • (Real.sqrt (1 - p) : ℂ) •
        LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u := fun f u v => by
    simp only [LC.branchA2, LC.flipWire, Matrix.smul_mul, Matrix.add_mul, Finset.sum_mul,
      coreOp_mul_pathProj_local, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ .zero),
      TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, add_zero, mul_one, Matrix.mul_one,
      Matrix.one_mul, one_mul]
  have hod : o_run = Matrix.diagonal fun c : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
      match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0 := by
    show envRegOp s (ordPairOp false 1) = _
    rw [ordPairOp_one_eq_diagonal false]
    refine (envRegOp_diagonal_eqA s _).trans ?_
    congr 1; funext c; cases ordPart (c.2.2 s) with
    | none => rfl | some q => rcases q with ⟨sb, _, _, _⟩; cases sb <;> rfl
  rw [hod, Matrix.mulVec_diagonal]
  cases hlab : ω.2.2 s with
  | none => simp [ordPart]
  | some lab =>
    rcases lab with l | l
    · cases l with
      | ord f u v =>
        simp only [ordPart, one_mul, Matrix.mulVec_mulVec]
        rw [Matrix.mulVec, dotProduct]
        have hstep : ∀ ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            (Ss * P0) ω ω' =
              if ω.1.2 = ω'.1.2 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 s none = ω'.2.2 then
                (LC.branchA2 S p θ (.ord f u v) * S.pathProj .zero) ω.1.1 ω'.1.1
              else 0 := fun ω' => by
          rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun d₁ : Fin D => ((d₁, ω'.1.2), ω'.2.1, ω'.2.2)))]
          · rw [Finset.sum_image fun _ _ _ _ h => congrArg (fun c => c.1.1) h]
            simp only [Ss, P0, LC.slotOp_apply, hs, hlab, Option.elim_some, TC.Protocol.slotKraus,
              TC.Protocol.boxKraus, Sum.elim_inl, krausOf_boxA2_zero, Matrix.kroneckerMap_apply,
              Matrix.one_apply, and_self, ↓reduceIte, mul_one]
            by_cases hc : ω.1.2 = ω'.1.2 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 s none = ω'.2.2
            · simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte, Matrix.mul_apply, VA]
              exact Finset.sum_congr rfl fun _ _ => by rw [krausOf_boxA2_zero]
            · simp only [hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          · intro ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ hnot
            by_cases hm : m₁ = ω'.1.2
            · by_cases hre : (r₁, e₁) = ω'.2
              · rcases Prod.mk.inj hre with ⟨hr', he'⟩
                exact (hnot (Finset.mem_image.2 ⟨d₁, Finset.mem_univ _, by subst hm hr' he'; rfl⟩)).elim
              · simp [P0, Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
            · simp [P0, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
        simp_rw [hstep, hbranch_p0, LC.flipWire, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rcases S.lvl_or_unusedLvl ω.1.1 with ⟨x0, h0, d0, hω0⟩ | ⟨a0, hω0⟩
        · cases x0 with
          | one =>
            have hsum_eq : ∑ ω', (if ω.1.2 = ω'.1.2 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 s none = ω'.2.2
                  then LC.amp2 k * ((Real.sqrt (1 - p) : ℂ) * ∑ h : Fin 2,
                    S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
                      ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v u 1 * 1) ω.1.1 ω'.1.1) else 0) * w₀ ω' =
                LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h0)ᴴ d0 v *
                  w₀ ((S.lvl .zero (h0 + f) u, ω.1.2), ω.2.1, Function.update ω.2.2 s none) := by
              rw [Finset.sum_eq_single ((S.lvl .zero (h0 + f) u, ω.1.2), ω.2.1, Function.update ω.2.2 s none)]
              · simp only [true_and, and_self, ↓reduceIte, hω0, Matrix.mul_one]
                rw [Finset.sum_eq_single (h0 + f)]
                · have hadd : h0 + f + f = h0 := by fin_cases h0 <;> fin_cases f <;> rfl
                  simp only [hadd, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
                    Matrix.mul_apply, and_self, ↓reduceIte, mul_one, one_mul,
                    Finset.sum_ite_eq', Finset.mem_univ, mul_ite, ite_mul, zero_mul, mul_zero,
                    Finset.sum_ite_eq]
                  simp [mul_assoc, mul_left_comm, mul_comm]
                · intro h _ hh
                  have hne : h + f ≠ h0 := fun he => hh (by
                    have hff : f + f = 0 := by fin_cases f <;> rfl
                    calc h = h + (f + f) := by rw [hff, add_zero]
                      _ = (h + f) + f := (add_assoc h f f).symm
                      _ = h0 + f := by rw [he])
                  simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro ⟨⟨da, ma⟩, ra, ea⟩ _ hne
                by_cases hc : ω.1.2 = ma ∧ ω.2.1 = ra ∧ Function.update ω.2.2 s none = ea
                · rcases hc with ⟨hm, hr, he⟩; subst hm hr he
                  have hda : da ≠ S.lvl .zero (h0 + f) u := fun h => hne (by subst h; rfl)
                  simp only [and_self, ↓reduceIte, hω0, Matrix.mul_one]
                  refine mul_eq_zero_of_left (mul_eq_zero_of_right _
                    (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => ?_))) _
                  rcases S.lvl_or_unusedLvl da with ⟨xa, ha, ua, rfl⟩ | ⟨a', rfl⟩
                  · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
                    by_cases hxa : xa = .zero
                    · subst hxa
                      by_cases hhf : h + f = h0
                      · have hh : h = h0 + f := by
                          have hff : f + f = 0 := by fin_cases f <;> rfl
                          calc h = h + (f + f) := by rw [hff, add_zero]
                            _ = (h + f) + f := (add_assoc h f f).symm
                            _ = h0 + f := by rw [hhf]
                        by_cases hha : ha = h
                        · subst hha; subst hh
                          have hu : ua ≠ u := fun h => hda (by subst h; rfl)
                          simp [Matrix.mul_apply, hu.symm]
                        · simp [hha, Ne.symm hha]
                      · simp [hhf, Ne.symm hhf]
                    · exact mul_eq_zero_of_left (by simp [Matrix.single_apply, hxa, Ne.symm hxa]) _
                  · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
                · simp [hc]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp only [Pi.one_apply, Matrix.mul_one] at hsum_eq ⊢
            rw [hsum_eq, Finset.sum_eq_single h0]
            · rw [Finset.sum_eq_single d0]
              · simp [hω0]
              · intro d' _ hd; rw [if_neg fun h => hd (by
                  have := S.lvl_inj.1 (hω0.symm.trans h); exact this.2.2.symm)]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h' _ hh
              exact Finset.sum_eq_zero fun d' _ => by
                rw [if_neg fun h => hh (by
                  have := S.lvl_inj.1 (hω0.symm.trans h); exact this.2.1.symm)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | zero =>
            have hL : ∀ (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
                (∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1)
                  (Matrix.single (h + f) h 1) ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v u 1)
                  (S.lvl .zero h0 d0) ω'.1.1) = 0 := fun ω' =>
              Finset.sum_eq_zero fun h _ => by
                rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨xa, ha, ua, hxa⟩ | ⟨a', ha'⟩
                · simp [hxa, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
                · simp [ha', TC.Sectors.coreOp_apply_unusedLvl_right]
            simp only [Pi.one_apply, Matrix.mul_one]
            simp [hω0, hL, show ∀ h' d', S.lvl .zero h0 d0 ≠ S.lvl .one h' d' from
              fun h' d' he => TC.Path.noConfusion (S.lvl_inj.1 he).1,
              show ∀ h' d', (S.lvl .zero h0 d0 = S.lvl .one h' d') = False from
                fun h' d' => eq_false fun he => TC.Path.noConfusion (S.lvl_inj.1 he).1]
          | bot =>
            have hL : ∀ (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
                (∑ h : Fin 2, S.coreOp (Matrix.single .one .zero 1)
                  (Matrix.single (h + f) h 1) ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v u 1)
                  (S.lvl .bot h0 d0) ω'.1.1) = 0 := fun ω' =>
              Finset.sum_eq_zero fun h _ => by
                rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨xa, ha, ua, hxa⟩ | ⟨a', ha'⟩
                · simp [hxa, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
                · simp [ha', TC.Sectors.coreOp_apply_unusedLvl_right]
            simp only [Pi.one_apply, Matrix.mul_one]
            simp [hω0, hL, show ∀ h' d', S.lvl .bot h0 d0 ≠ S.lvl .one h' d' from
              fun h' d' he => TC.Path.noConfusion (S.lvl_inj.1 he).1,
              show ∀ h' d', (S.lvl .bot h0 d0 = S.lvl .one h' d') = False from
                fun h' d' => eq_false fun he => TC.Path.noConfusion (S.lvl_inj.1 he).1]
        · simp [hω0, TC.Sectors.coreOp_apply_unusedLvl_left, S.lvl_ne_unusedLvl]
      | mark _ _ _ => simp [ordPart]
      | bot => simp [ordPart]
      | unused => simp [ordPart]
    · cases l <;> simp [ordPart]

/-- Exact entry formula for `o_run * Ss * (P1 * w₀)` at an `A`-slot `s`. -/
theorem oRun_slotA_P1_mulVec (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (θ : LC.Theta2 k)
    {s : Fin P.L} (hs : P.pattern s = false)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    let VA := LC.boxA2 S p 0 0 0 θ
    let Ss := LC.slotOp P (LC.Ref k) VA VB s
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp false 1)
    let P1 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (o_run *ᵥ (Ss *ᵥ (P1 *ᵥ w₀))) ω =
      match ω.2.2 s with
      | some (Sum.inl (.ord f u v)) =>
        ∑ h' : Fin 2, ∑ d' : TC.Dat k,
          if ω.1.1 = S.lvl .zero h' d' then
            LC.amp2 k * (LC.gate2 θ.U h') d' u *
              w₀ ((S.lvl .one (h' + f) v, ω.1.2), ω.2.1, Function.update ω.2.2 s none)
          else 0
      | _ => 0 := by
  intro VA Ss o_run P1
  have hbranch_p1 : ∀ f u v, (LC.branchA2 S p θ (.ord f u v)) * S.pathProj .one =
      LC.amp2 k • LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 u v := fun f u v => by
    simp only [LC.branchA2, LC.flipWire, Matrix.smul_mul, Matrix.add_mul, Finset.sum_mul,
      coreOp_mul_pathProj_local, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ .one),
      TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, zero_add, smul_zero, mul_one,
      Matrix.mul_one, Matrix.one_mul, one_mul]
  have hod : o_run = Matrix.diagonal fun c : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
      match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0 := by
    show envRegOp s (ordPairOp false 1) = _
    rw [ordPairOp_one_eq_diagonal false]
    refine (envRegOp_diagonal_eqA s _).trans ?_
    congr 1; funext c; cases ordPart (c.2.2 s) with
    | none => rfl | some q => rcases q with ⟨sb, _, _, _⟩; cases sb <;> rfl
  rw [hod, Matrix.mulVec_diagonal]
  cases hlab : ω.2.2 s with
  | none => simp [ordPart]
  | some lab =>
    rcases lab with l | l
    · cases l with
      | ord f u v =>
        simp only [ordPart, one_mul, Matrix.mulVec_mulVec]
        rw [Matrix.mulVec, dotProduct]
        have hstep : ∀ ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            (Ss * P1) ω ω' =
              if ω.1.2 = ω'.1.2 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 s none = ω'.2.2 then
                (LC.branchA2 S p θ (.ord f u v) * S.pathProj .one) ω.1.1 ω'.1.1
              else 0 := fun ω' => by
          rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun d₁ : Fin D => ((d₁, ω'.1.2), ω'.2.1, ω'.2.2)))]
          · rw [Finset.sum_image fun _ _ _ _ h => congrArg (fun c => c.1.1) h]
            simp only [Ss, P1, LC.slotOp_apply, hs, hlab, Option.elim_some, TC.Protocol.slotKraus,
              TC.Protocol.boxKraus, Sum.elim_inl, krausOf_boxA2_zero, Matrix.kroneckerMap_apply,
              Matrix.one_apply, and_self, ↓reduceIte, mul_one]
            by_cases hc : ω.1.2 = ω'.1.2 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 s none = ω'.2.2
            · simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte, Matrix.mul_apply, VA]
              exact Finset.sum_congr rfl fun _ _ => by rw [krausOf_boxA2_zero]
            · simp only [hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          · intro ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ hnot
            by_cases hm : m₁ = ω'.1.2
            · by_cases hre : (r₁, e₁) = ω'.2
              · rcases Prod.mk.inj hre with ⟨hr', he'⟩
                exact (hnot (Finset.mem_image.2 ⟨d₁, Finset.mem_univ _, by subst hm hr' he'; rfl⟩)).elim
              · simp [P1, Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
            · simp [P1, Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
        simp_rw [hstep, hbranch_p1, LC.flipWire, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rcases S.lvl_or_unusedLvl ω.1.1 with ⟨x0, h0, d0, hω0⟩ | ⟨a0, hω0⟩
        · cases x0 with
          | zero =>
            have hsum_eq : ∑ ω', (if ω.1.2 = ω'.1.2 ∧ ω.2.1 = ω'.2.1 ∧ Function.update ω.2.2 s none = ω'.2.2
                  then LC.amp2 k * ∑ h : Fin 2,
                    S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
                      (LC.gate2 θ.U (h + f) * Matrix.single u v 1 * 1) ω.1.1 ω'.1.1 else 0) * w₀ ω' =
                LC.amp2 k * (LC.gate2 θ.U h0) d0 u *
                  w₀ ((S.lvl .one (h0 + f) v, ω.1.2), ω.2.1, Function.update ω.2.2 s none) := by
              rw [Finset.sum_eq_single ((S.lvl .one (h0 + f) v, ω.1.2), ω.2.1, Function.update ω.2.2 s none)]
              · simp only [true_and, and_self, ↓reduceIte, hω0, Matrix.mul_one]
                rw [Finset.sum_eq_single (h0 + f)]
                · have hadd : h0 + f + f = h0 := by fin_cases h0 <;> fin_cases f <;> rfl
                  simp only [hadd, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
                    Matrix.mul_apply, and_self, ↓reduceIte, mul_one, one_mul,
                    Finset.sum_ite_eq', Finset.mem_univ, mul_ite, ite_mul, zero_mul, mul_zero,
                    Finset.sum_ite_eq]
                  simp [mul_assoc, mul_left_comm, mul_comm]
                · intro h _ hh
                  have hne : h + f ≠ h0 := fun he => hh (by
                    have hff : f + f = 0 := by fin_cases f <;> rfl
                    calc h = h + (f + f) := by rw [hff, add_zero]
                      _ = (h + f) + f := (add_assoc h f f).symm
                      _ = h0 + f := by rw [he])
                  simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro ⟨⟨da, ma⟩, ra, ea⟩ _ hne
                by_cases hc : ω.1.2 = ma ∧ ω.2.1 = ra ∧ Function.update ω.2.2 s none = ea
                · rcases hc with ⟨hm, hr, he⟩; subst hm hr he
                  have hda : da ≠ S.lvl .one (h0 + f) v := fun h => hne (by subst h; rfl)
                  simp only [and_self, ↓reduceIte, hω0, Matrix.mul_one]
                  refine mul_eq_zero_of_left (mul_eq_zero_of_right _
                    (Finset.sum_eq_zero fun h _ => ?_)) _
                  rcases S.lvl_or_unusedLvl da with ⟨xa, ha, ua, rfl⟩ | ⟨a', rfl⟩
                  · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
                    by_cases hxa : xa = .one
                    · subst hxa
                      by_cases hhf : h + f = h0
                      · have hh : h = h0 + f := by
                          have hff : f + f = 0 := by fin_cases f <;> rfl
                          calc h = h + (f + f) := by rw [hff, add_zero]
                            _ = (h + f) + f := (add_assoc h f f).symm
                            _ = h0 + f := by rw [hhf]
                        by_cases hha : ha = h
                        · subst hha; subst hh
                          have hu : ua ≠ v := fun h => hda (by subst h; rfl)
                          simp [Matrix.mul_apply, hu.symm]
                        · simp [hha, Ne.symm hha]
                      · simp [hhf, Ne.symm hhf]
                    · exact mul_eq_zero_of_left (by simp [Matrix.single_apply, hxa, Ne.symm hxa]) _
                  · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
                · simp [hc]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp only [Pi.one_apply, Matrix.mul_one] at hsum_eq ⊢
            rw [hsum_eq, Finset.sum_eq_single h0]
            · rw [Finset.sum_eq_single d0]
              · simp [hω0]
              · intro d' _ hd; rw [if_neg fun h => hd (by
                  have := S.lvl_inj.1 (hω0.symm.trans h); exact this.2.2.symm)]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h' _ hh
              exact Finset.sum_eq_zero fun d' _ => by
                rw [if_neg fun h => hh (by
                  have := S.lvl_inj.1 (hω0.symm.trans h); exact this.2.1.symm)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | one =>
            have hL : ∀ (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
                (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1)
                  (Matrix.single (h + f) h 1) (LC.gate2 θ.U (h + f) * Matrix.single u v 1)
                  (S.lvl .one h0 d0) ω'.1.1) = 0 := fun ω' =>
              Finset.sum_eq_zero fun h _ => by
                rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨xa, ha, ua, hxa⟩ | ⟨a', ha'⟩
                · simp [hxa, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
                · simp [ha', TC.Sectors.coreOp_apply_unusedLvl_right]
            simp only [Pi.one_apply, Matrix.mul_one]
            simp [hω0, hL, show ∀ h' d', S.lvl .one h0 d0 ≠ S.lvl .zero h' d' from
              fun h' d' he => TC.Path.noConfusion (S.lvl_inj.1 he).1,
              show ∀ h' d', (S.lvl .one h0 d0 = S.lvl .zero h' d') = False from
                fun h' d' => eq_false fun he => TC.Path.noConfusion (S.lvl_inj.1 he).1]
          | bot =>
            have hL : ∀ (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
                (∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1)
                  (Matrix.single (h + f) h 1) (LC.gate2 θ.U (h + f) * Matrix.single u v 1)
                  (S.lvl .bot h0 d0) ω'.1.1) = 0 := fun ω' =>
              Finset.sum_eq_zero fun h _ => by
                rcases S.lvl_or_unusedLvl ω'.1.1 with ⟨xa, ha, ua, hxa⟩ | ⟨a', ha'⟩
                · simp [hxa, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
                · simp [ha', TC.Sectors.coreOp_apply_unusedLvl_right]
            simp only [Pi.one_apply, Matrix.mul_one]
            simp [hω0, hL, show ∀ h' d', S.lvl .bot h0 d0 ≠ S.lvl .zero h' d' from
              fun h' d' he => TC.Path.noConfusion (S.lvl_inj.1 he).1,
              show ∀ h' d', (S.lvl .bot h0 d0 = S.lvl .zero h' d') = False from
                fun h' d' => eq_false fun he => TC.Path.noConfusion (S.lvl_inj.1 he).1]
        · simp [hω0, TC.Sectors.coreOp_apply_unusedLvl_left, S.lvl_ne_unusedLvl]
      | mark _ _ _ => simp [ordPart]
      | bot => simp [ordPart]
      | unused => simp [ordPart]
    · cases l <;> simp [ordPart]

set_option maxHeartbeats 4000000 in
/-- Decomposition `o_run * Ss * w₀ = o_run * Ss * (P0 * w₀) + o_run * Ss * (P1 * w₀)` at an `A`-slot `s`. -/
theorem oRun_slotA_eq_add_P0_P1 (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (θ : LC.Theta2 k)
    {s : Fin P.L} (hs : P.pattern s = false)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let VA := LC.boxA2 S p 0 0 0 θ
    let Ss := LC.slotOp P (LC.Ref k) VA VB s
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp false 1)
    let P0 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let P1 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    o_run *ᵥ (Ss *ᵥ w₀) = o_run *ᵥ (Ss *ᵥ (P0 *ᵥ w₀)) + o_run *ᵥ (Ss *ᵥ (P1 *ᵥ w₀)) := by
  intro VA Ss o_run P0 P1
  have hbranch_eq : ∀ f u v, LC.branchA2 S p θ (.ord f u v) =
      LC.branchA2 S p θ (.ord f u v) * (S.pathProj .zero + S.pathProj .one) := fun f u v => by
    simp only [LC.branchA2, LC.flipWire, Matrix.mul_add, Matrix.smul_mul, Matrix.add_mul,
      Finset.sum_mul, coreOp_mul_pathProj_local, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ .one),
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ .zero),
      TC.Sectors.coreOp_zero_left, Finset.sum_const_zero, add_zero, zero_add, mul_one, Matrix.mul_one,
      Matrix.one_mul, one_mul]
    simp [Matrix.add_mul, smul_add, add_assoc]
  have hcomp : o_run * Ss = o_run * Ss * (P0 + P1) := by
    have hod : o_run = Matrix.diagonal fun c : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
        match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0 := by
      show envRegOp s (ordPairOp false 1) = _
      rw [ordPairOp_one_eq_diagonal false]
      refine (envRegOp_diagonal_eqA s _).trans ?_
      congr 1; funext c; cases ordPart (c.2.2 s) with
      | none => rfl | some q => rcases q with ⟨sb, _, _, _⟩; cases sb <;> rfl
    ext ω' ω
    rw [hod, Matrix.diagonal_mul, Matrix.mul_apply]
    have hP01 : P0 + P1 = ((S.pathProj .zero + S.pathProj .one) ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
      simp [P0, P1, Matrix.add_kronecker]
    cases hlab : ω'.2.2 s with
    | none =>
      simp only [ordPart, zero_mul]
      exact (Finset.sum_eq_zero fun x _ => by rw [Matrix.diagonal_mul]; simp [hlab, ordPart]).symm
    | some lab =>
      rcases lab with l | l
      · cases l with
        | ord f u v =>
          simp only [ordPart, one_mul, Ss, LC.slotOp_apply, hs, hlab, Option.elim_some,
            TC.Protocol.slotKraus, TC.Protocol.boxKraus, Sum.elim_inl, krausOf_boxA2_zero]
          by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 s none = ω.2.2
          · rw [if_pos hc]
            have hrhs : ∑ x, (Matrix.diagonal (fun c : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                    match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) * Ss) ω' x *
                  (P0 + P1) x ω =
                (LC.branchA2 S p θ (.ord f u v) * (S.pathProj .zero + S.pathProj .one)) ω'.1.1 ω.1.1 := by
              rw [← Finset.sum_subset (Finset.subset_univ
                (Finset.univ.image fun d₁ : Fin D => ((d₁, ω.1.2), ω.2.1, ω.2.2)))]
              · rw [Finset.sum_image fun _ _ _ _ h => by
                    have := congrArg (fun c => c.1.1) h; exact this, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun d₁ _ => ?_
                rw [Matrix.diagonal_mul, hP01]
                simp only [hlab, ordPart, Ss, LC.slotOp_apply, hs, Option.elim_some,
                  TC.Protocol.slotKraus, TC.Protocol.boxKraus, Sum.elim_inl, krausOf_boxA2_zero,
                  hc.1, hc.2.1, hc.2.2, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.add_apply,
                  and_self, ↓reduceIte, mul_one, one_mul, VA]
              · intro ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ hnot
                rw [hP01]
                by_cases hm : m₁ = ω.1.2
                · by_cases hre : (r₁, e₁) = ω.2
                  · rcases Prod.mk.inj hre with ⟨hr', he'⟩
                    exact (hnot (Finset.mem_image.2 ⟨d₁, Finset.mem_univ _, by subst hm hr' he'; rfl⟩)).elim
                  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
                · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
            have hrhs' : (∑ x, (Matrix.diagonal (fun c : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                    match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) * Ss) ω' x *
                  (P0 + P1) x ω) =
                (LC.branchA2 S p θ (.ord f u v) * (S.pathProj .zero + S.pathProj .one)) ω'.1.1 ω.1.1 := hrhs
            rw [← hbranch_eq f u v] at hrhs'
            dsimp only [ordPart] at hrhs'
            dsimp only [VA]; rw [krausOf_boxA2_zero]
            exact hrhs'.symm
          · rw [if_neg hc]
            refine (Finset.sum_eq_zero fun x _ => ?_).symm
            rw [Matrix.diagonal_mul, hP01]
            simp only [hlab, ordPart, one_mul, Ss, LC.slotOp_apply, hs, Option.elim_some,
              TC.Protocol.slotKraus, TC.Protocol.boxKraus, Sum.elim_inl, krausOf_boxA2_zero]
            by_cases h1 : ω'.1.2 = x.1.2 ∧ ω'.2.1 = x.2.1 ∧ Function.update ω'.2.2 s none = x.2.2
            · have hne : x.1.2 ≠ ω.1.2 ∨ x.2 ≠ ω.2 := by
                by_contra hall; push Not at hall
                exact hc ⟨h1.1.trans hall.1, h1.2.1.trans (congrArg Prod.fst hall.2),
                  h1.2.2.trans (congrArg Prod.snd hall.2)⟩
              rcases hne with hm | hre
              · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hm]
              · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hre]
            · simp [h1]
        | mark _ _ _ =>
          simp only [ordPart, zero_mul]
          exact (Finset.sum_eq_zero fun x _ => by rw [Matrix.diagonal_mul]; simp [hlab, ordPart]).symm
        | bot =>
          simp only [ordPart, zero_mul]
          exact (Finset.sum_eq_zero fun x _ => by rw [Matrix.diagonal_mul]; simp [hlab, ordPart]).symm
        | unused =>
          simp only [ordPart, zero_mul]
          exact (Finset.sum_eq_zero fun x _ => by rw [Matrix.diagonal_mul]; simp [hlab, ordPart]).symm
      · cases l <;> simp only [ordPart, zero_mul]
        all_goals
          exact (Finset.sum_eq_zero fun x _ => by
            change (Matrix.diagonal (fun c : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
              match ordPart (c.2.2 s) with | some (false, _, _, _) => (1 : ℂ) | _ => 0) * Ss) ω' x *
                (P0 + P1) x ω = 0
            rw [Matrix.diagonal_mul]; simp [hlab, ordPart]).symm
  calc o_run *ᵥ (Ss *ᵥ w₀) = (o_run * Ss) *ᵥ w₀ := Matrix.mulVec_mulVec w₀ o_run Ss
    _ = (o_run * Ss * (P0 + P1)) *ᵥ w₀ := by rw [← hcomp]
    _ = (o_run * Ss) *ᵥ ((P0 + P1) *ᵥ w₀) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = o_run *ᵥ (Ss *ᵥ (P0 *ᵥ w₀)) + o_run *ᵥ (Ss *ᵥ (P1 *ᵥ w₀)) := by
          rw [Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-! #### Helpers for the fiberwise step of `weighted_bell_zeta_sum_le` -/

private def optOutGet {k : ℕ} : Option (LC.Lab2 k ⊕ LC.Lab2 k) → Option (TC.Dat k) :=
  (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get

private def optOutSet {k : ℕ} : Option (LC.Lab2 k ⊕ LC.Lab2 k) → TC.Dat k → Option (LC.Lab2 k ⊕ LC.Lab2 k) :=
  (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).set

private theorem optOutGet_set {k : ℕ} (o : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (v : TC.Dat k) :
    optOutGet (optOutSet o v) = (optOutGet o).map fun _ => v := by
  cases o with
  | none => rfl
  | some x => rcases x with a | a <;> cases a <;> rfl

private theorem optOutSet_set {k : ℕ} (o : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (v v' : TC.Dat k) :
    optOutSet (optOutSet o v) v' = optOutSet o v' := by
  cases o with
  | none => rfl
  | some x => rcases x with a | a <;> cases a <;> rfl

private theorem optOutSet_get {k : ℕ} (o : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (v : TC.Dat k)
    (h : optOutGet o = some v) : optOutSet o v = o := by
  cases o with
  | none => cases h
  | some x => rcases x with a | a <;> cases a <;> simp_all [optOutGet, optOutSet, TC.Lens.option,
      TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]

private theorem optOutLink_eq {k : ℕ} (o' o : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (M : CMatrix (TC.Dat k)) :
    ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op M) o' o =
      match optOutGet o', optOutGet o with
      | some v', some v => if optOutSet o' 0 = optOutSet o 0 then M v' v else 0
      | _, _ => 0 := by
  have hlink_eq : (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).link o' o =
      match optOutGet o', optOutGet o with
      | some v', some v => if optOutSet o' v = o then some (v', v) else none
      | _, _ => none := by
    simp only [TC.Lens.link, optOutGet, optOutSet]
    cases (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get o' <;>
      cases (TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get o <;> rfl
  rw [TC.Lens.op_apply, hlink_eq]
  cases h1 : optOutGet o' with
  | none => rfl
  | some v' =>
    cases h2 : optOutGet o with
    | none => rfl
    | some v =>
      dsimp only
      have hiff : optOutSet o' v = o ↔ optOutSet o' 0 = optOutSet o 0 := by
        constructor
        · intro he; have := congrArg (fun x => optOutSet x 0) he; dsimp only at this; rwa [optOutSet_set] at this
        · intro he
          calc optOutSet o' v = optOutSet (optOutSet o' 0) v := (optOutSet_set o' 0 v).symm
            _ = optOutSet (optOutSet o 0) v := by rw [he]
            _ = optOutSet o v := optOutSet_set o 0 v
            _ = o := optOutSet_get o v h2
      by_cases h : optOutSet o' 0 = optOutSet o 0
      · rw [if_pos (hiff.2 h), if_pos h]; rfl
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]; rfl

private theorem op1_env_slotOut_optOut {L k : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful) (j : Fin L) (M : CMatrix (TC.Dat k))
    (re' re : R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (TC.Regs.refEnv (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (.slotOut j) M re' re =
      if re'.1 = re.1 ∧ Function.update re'.2 j none = Function.update re.2 j none then
        match optOutGet (re'.2 j), optOutGet (re.2 j) with
        | some v', some v => if optOutSet (re'.2 j) 0 = optOutSet (re.2 j) 0 then M v' v else 0
        | _, _ => 0
      else 0 := by
  rw [op1_env_slotOut_entry]
  by_cases h : re'.1 = re.1 ∧ Function.update re'.2 j none = Function.update re.2 j none
  · rw [if_pos h, if_pos h]
    rcases re'.2 j with _ | (a' | a') <;> rcases re.2 j with _ | (a | a) <;>
      (try cases a') <;> (try cases a) <;>
      simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
  · rw [if_neg h, if_neg h]

private theorem op2_env_slotOut_entry {L k : ℕ}
    (s t : Fin L) (hst : s ≠ t) (B : CMatrix (TC.Dat k × TC.Dat k))
    (re' re : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    (uvRefEnvRegs L k).op2 (.slotOut s) (.slotOut t) B re' re =
      if re'.1 = re.1 ∧
          Function.update (Function.update re'.2 s none) t none =
          Function.update (Function.update re.2 s none) t none then
        match optOutGet (re'.2 s), optOutGet (re.2 s), optOutGet (re'.2 t), optOutGet (re.2 t) with
        | some v', some v, some w', some w =>
          if optOutSet (re'.2 s) 0 = optOutSet (re.2 s) 0 ∧
              optOutSet (re'.2 t) 0 = optOutSet (re.2 t) 0 then B (v', w') (v, w) else 0
        | _, _, _, _ => 0
      else 0 := by
  have hab : (TC.Addr.slotOut s : TC.Addr L) ≠ .slotOut t := fun h => hst (TC.Addr.slotOut.inj h)
  let optL := TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
  rcases re' with ⟨r', e'⟩; rcases re with ⟨r, e⟩
  rw [TC.Regs.op2_apply]
  have hgs : ∀ c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
      ((uvRefEnvRegs L k).lens (.slotOut s)).get c = optOutGet (c.2 s) := fun _ => rfl
  have hgt : ∀ c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
      ((uvRefEnvRegs L k).lens (.slotOut t)).get c = optOutGet (c.2 t) := fun _ => rfl
  have hss : ∀ (c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) v,
      ((uvRefEnvRegs L k).lens (.slotOut s)).set c v =
        (c.1, Function.update c.2 s (optOutSet (c.2 s) v)) := fun _ _ => rfl
  have hst_set : ∀ (c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) w,
      ((uvRefEnvRegs L k).lens (.slotOut t)).set c w =
        (c.1, Function.update c.2 t (optOutSet (c.2 t) w)) := fun _ _ => rfl
  have hget : ∀ (c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)),
      ((uvRefEnvRegs L k).lens (.slotOut s) |>.pair ((uvRefEnvRegs L k).lens (.slotOut t))).get c =
      match optOutGet (c.2 s), optOutGet (c.2 t) with
      | some v, some w => some (v, w)
      | _, _ => none := fun c => by
    simp only [TC.Lens.pair, hgs, hgt]
    cases optOutGet (c.2 s) <;> cases optOutGet (c.2 t) <;> rfl
  have hset : ∀ (c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) (vw : TC.Dat k × TC.Dat k),
      (optOutGet (c.2 s)).isSome = true → (optOutGet (c.2 t)).isSome = true →
      ((uvRefEnvRegs L k).lens (.slotOut s) |>.pair ((uvRefEnvRegs L k).lens (.slotOut t))).set c vw =
      (c.1, Function.update (Function.update c.2 s (optOutSet (c.2 s) vw.1)) t
        (optOutSet (c.2 t) vw.2)) := fun ⟨rr, ee⟩ ⟨v, w⟩ hs ht => by
    simp only [TC.Lens.pair, hgs, hgt, hss, hst_set, hs, ht, and_self, ↓reduceIte,
      Function.update_of_ne hst.symm]
    exact Prod.ext rfl (funext fun j => by
      dsimp only
      by_cases hjt : j = t
      · rw [hjt, Function.update_of_ne hst.symm, Function.update_self, Function.update_self]
      · by_cases hjs : j = s
        · rw [hjs, Function.update_of_ne hst, Function.update_self, Function.update_of_ne hst, Function.update_self]
        · simp [Function.update_of_ne hjt, Function.update_of_ne hjs])
  change ((((uvRefEnvRegs L k).lens (.slotOut s)).pair ((uvRefEnvRegs L k).lens (.slotOut t))).link
    (r', e') (r, e)).elim 0 (fun p => B p.1 p.2) = _
  rw [TC.Lens.link, hget (r', e'), hget (r, e)]
  cases hv' : optOutGet (e' s) <;> cases hv : optOutGet (e s) <;>
    cases hw' : optOutGet (e' t) <;> cases hw : optOutGet (e t)
  all_goals (try simp)
  rename_i v' v w' w
  rw [hset (r', e') (v, w) (by simp [hv']) (by simp [hw'])]
  have hiff : ((r', Function.update (Function.update e' s (optOutSet (e' s) v)) t (optOutSet (e' t) w)) = (r, e)) ↔
      (r' = r ∧ Function.update (Function.update e' s none) t none = Function.update (Function.update e s none) t none ∧
        optOutSet (e' s) 0 = optOutSet (e s) 0 ∧ optOutSet (e' t) 0 = optOutSet (e t) 0) := by
    have hs_eq : optOutSet (e' s) v = e s ↔ optOutSet (e' s) 0 = optOutSet (e s) 0 := by
      constructor
      · intro he; have := congrArg (fun x => optOutSet x 0) he; dsimp only at this; rwa [optOutSet_set] at this
      · intro he; calc optOutSet (e' s) v = optOutSet (optOutSet (e' s) 0) v := (optOutSet_set _ _ _).symm
          _ = optOutSet (optOutSet (e s) 0) v := by rw [he]
          _ = optOutSet (e s) v := optOutSet_set _ _ _
          _ = e s := optOutSet_get _ _ hv
    have ht_eq : optOutSet (e' t) w = e t ↔ optOutSet (e' t) 0 = optOutSet (e t) 0 := by
      constructor
      · intro he; have := congrArg (fun x => optOutSet x 0) he; dsimp only at this; rwa [optOutSet_set] at this
      · intro he; calc optOutSet (e' t) w = optOutSet (optOutSet (e' t) 0) w := (optOutSet_set _ _ _).symm
          _ = optOutSet (optOutSet (e t) 0) w := by rw [he]
          _ = optOutSet (e t) w := optOutSet_set _ _ _
          _ = e t := optOutSet_get _ _ hw
    constructor
    · intro h
      have hr := congrArg Prod.fst h
      have he := congrArg Prod.snd h
      refine ⟨hr, funext fun j => ?_, hs_eq.1 (by simpa [Function.update_of_ne hst] using congrFun he s),
        ht_eq.1 (by simpa using congrFun he t)⟩
      by_cases hjt : j = t
      · subst hjt; simp
      · by_cases hjs : j = s
        · subst hjs; simp [Function.update_of_ne hst]
        · simpa [Function.update_of_ne hjt, Function.update_of_ne hjs] using congrFun he j
    · rintro ⟨hr, hu, hse, hte⟩
      refine Prod.ext hr (funext fun j => ?_)
      by_cases hjt : j = t
      · subst hjt; simpa using ht_eq.2 hte
      · by_cases hjs : j = s
        · subst hjs; simpa [Function.update_of_ne hst] using hs_eq.2 hse
        · simpa [Function.update_of_ne hjt, Function.update_of_ne hjs] using congrFun hu j
  by_cases h1 : r' = r ∧ Function.update (Function.update e' s none) t none =
      Function.update (Function.update e s none) t none
  · by_cases h2 : optOutSet (e' s) 0 = optOutSet (e s) 0 ∧ optOutSet (e' t) 0 = optOutSet (e t) 0
    · rw [if_pos (hiff.2 ⟨h1.1, h1.2, h2.1, h2.2⟩), if_pos h1, if_pos h2]; rfl
    · rw [if_neg (fun he => h2 ⟨(hiff.1 he).2.2.1, (hiff.1 he).2.2.2⟩), if_pos h1, if_neg h2]; rfl
  · rw [if_neg (fun he => h1 ⟨(hiff.1 he).1, (hiff.1 he).2.1⟩), if_neg h1]; rfl

private theorem op2_env_ref_slotIn_ord_entry {L k : ℕ}
    (s : Fin L) (B : CMatrix (TC.Dat k × TC.Dat k))
    (r' r : LC.Ref k) (e' e : TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k))
    (f : Fin 2) (u v : TC.Dat k) (he' : e' s = some (Sum.inl (.ord f u v))) :
    (uvRefEnvRegs L k).op2 .ref (.slotIn s) B (r', e') (r, e) =
      if r'.1 = r.1 ∧ r'.2.2 = r.2.2 ∧ Function.update e' s none = Function.update e s none then
        match e s with
        | some (Sum.inl (.ord f₁ u₁ v₁)) =>
          if f₁ = f ∧ v₁ = v then B (r'.2.1, u) (r.2.1, u₁) else 0
        | _ => 0
      else 0 := by
  let optI := TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
  rw [TC.Regs.op2_apply]
  change ((((uvRefEnvRegs L k).lens .ref).pair ((uvRefEnvRegs L k).lens (.slotIn s))).link
    (r', e') (r, e)).elim 0 (fun p => B p.1 p.2) = _
  rw [TC.Lens.link]
  have hg1 : (((uvRefEnvRegs L k).lens .ref).pair ((uvRefEnvRegs L k).lens (.slotIn s))).get (r', e') =
      some (r'.2.1, u) := by
    simp [TC.Lens.pair, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, uvRefDataLens,
      TC.Lens.fst, TC.Lens.snd, TC.Lens.whole, TC.Lens.option, TC.Lens.sum,
      TC.HasData.inField, LC.Lab2.uField, he']
  rw [hg1]
  have hsr : ∀ (c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) a,
      ((uvRefEnvRegs L k).lens .ref).set c a = ((c.1.1, a, c.1.2.2), c.2) := fun _ _ => rfl
  have hsi : ∀ (c : LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) u₁,
      ((uvRefEnvRegs L k).lens (.slotIn s)).set c u₁ =
        (c.1, Function.update c.2 s (optI.set (c.2 s) u₁)) := fun _ _ => rfl
  have hset : ∀ a u₁, (((uvRefEnvRegs L k).lens .ref).pair ((uvRefEnvRegs L k).lens (.slotIn s))).set
      (r', e') (a, u₁) = ((r'.1, a, r'.2.2), Function.update e' s (some (Sum.inl (.ord f u₁ v)))) :=
    fun a u₁ => by
      have hset_e : optI.set (e' s) u₁ = some (Sum.inl (.ord f u₁ v)) := by
        simp [optI, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField, he']
      have hgr' : ((uvRefEnvRegs L k).lens .ref).get (r', e') = some r'.2.1 := rfl
      have hgi' : ((uvRefEnvRegs L k).lens (.slotIn s)).get (r', e') = some u := by
        change optI.get (e' s) = some u
        simp [optI, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField, he']
      simp only [TC.Lens.pair, hgr', hgi', Option.isSome_some, and_self, ↓reduceIte, hsr, hsi, hset_e]
  have hget2 : (((uvRefEnvRegs L k).lens .ref).pair ((uvRefEnvRegs L k).lens (.slotIn s))).get (r, e) =
      (optI.get (e s)).map fun u₁ => (r.2.1, u₁) := by
    simp only [TC.Lens.pair, uvRefEnvRegs, TC.Regs.refEnv, TC.refEnvLens, uvRefDataLens,
      TC.Lens.fst, TC.Lens.snd, TC.Lens.whole, TC.slotInLens, TC.Lens.pi, optI]
    cases (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get (e s) <;> simp
  rw [hget2]
  cases he : e s with
  | none =>
    simp [optI, TC.Lens.option]
  | some lab =>
    rcases lab with l | l
    · cases l with
      | ord f₁ u₁ v₁ =>
        have hg : optI.get (some (Sum.inl (LC.Lab2.ord f₁ u₁ v₁))) = some u₁ := rfl
        rw [hg]; dsimp only [Option.map_some, hset]
        have hiff : (((r'.1, r.2.1, r'.2.2), Function.update e' s (some (Sum.inl (.ord f u₁ v)))) = (r, e)) ↔
            (r'.1 = r.1 ∧ r'.2.2 = r.2.2 ∧ Function.update e' s none = Function.update e s none ∧
              f₁ = f ∧ v₁ = v) := by
          constructor
          · intro h
            have hr := congrArg Prod.fst h
            have hee := congrArg Prod.snd h
            dsimp only at hr hee
            have hs' : (Sum.inl (LC.Lab2.ord f u₁ v) : LC.Lab2 k ⊕ LC.Lab2 k) = Sum.inl (LC.Lab2.ord f₁ u₁ v₁) := by
              have := congrFun hee s; rw [Function.update_self, he] at this; exact Option.some.inj this
            have hfv := LC.Lab2.ord.inj (Sum.inl.inj hs')
            refine ⟨(Prod.mk.inj hr).1, (Prod.mk.inj (Prod.mk.inj hr).2).2, funext fun j => ?_, hfv.1.symm, hfv.2.2.symm⟩
            by_cases hj : j = s
            · subst hj; simp
            · simpa [Function.update_of_ne hj] using congrFun hee j
          · rintro ⟨h1, h2, hu, rfl, rfl⟩
            refine Prod.ext (Prod.ext h1 (Prod.ext rfl h2)) (funext fun j => ?_)
            by_cases hj : j = s
            · subst hj; simpa [he]
            · simpa [Function.update_of_ne hj] using congrFun hu j
        by_cases h1 : r'.1 = r.1 ∧ r'.2.2 = r.2.2 ∧ Function.update e' s none = Function.update e s none
        · by_cases h2 : f₁ = f ∧ v₁ = v
          · simp only [hset, if_pos (hiff.2 ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2⟩), if_pos h1, if_pos h2]; rfl
          · simp only [hset, if_neg (fun h => h2 ⟨(hiff.1 h).2.2.2.1, (hiff.1 h).2.2.2.2⟩), if_pos h1, if_neg h2]; rfl
        · simp only [hset, if_neg (fun h => h1 ⟨(hiff.1 h).1, (hiff.1 h).2.1, (hiff.1 h).2.2.1⟩), if_neg h1]; rfl
      | mark f₁ u₁ v₁ =>
        have hg : optI.get (some (Sum.inl (LC.Lab2.mark f₁ u₁ v₁))) = some u₁ := rfl
        rw [hg]; dsimp only [Option.map_some]
        have hne : ((r'.1, r.2.1, r'.2.2), Function.update e' s (some (Sum.inl (.ord f u₁ v)))) ≠ (r, e) := by
          intro h; have := congrFun (congrArg Prod.snd h) s
          dsimp only at this; rw [Function.update_self, he] at this; cases this
        simp only [hset, if_neg hne]; split_ifs <;> rfl
      | bot => simp [optI, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
      | unused => simp [optI, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
    · cases l with
      | ord f₁ u₁ v₁ =>
        have hg : optI.get (some (Sum.inr (LC.Lab2.ord f₁ u₁ v₁))) = some u₁ := rfl
        rw [hg]; dsimp only [Option.map_some]
        have hne : ((r'.1, r.2.1, r'.2.2), Function.update e' s (some (Sum.inl (.ord f u₁ v)))) ≠ (r, e) := by
          intro h; have := congrFun (congrArg Prod.snd h) s
          dsimp only at this; rw [Function.update_self, he] at this; cases this
        simp only [hset, if_neg hne]; split_ifs <;> rfl
      | mark f₁ u₁ v₁ =>
        have hg : optI.get (some (Sum.inr (LC.Lab2.mark f₁ u₁ v₁))) = some u₁ := rfl
        rw [hg]; dsimp only [Option.map_some]
        have hne : ((r'.1, r.2.1, r'.2.2), Function.update e' s (some (Sum.inl (.ord f u₁ v)))) ≠ (r, e) := by
          intro h; have := congrFun (congrArg Prod.snd h) s
          dsimp only at this; rw [Function.update_self, he] at this; cases this
        simp only [hset, if_neg hne]; split_ifs <;> rfl
      | bot => simp [optI, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]
      | unused => simp [optI, TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField]

private theorem op2_env_slotOut_Est_eq {L k : ℕ}
    (s t : Fin L) (hst : s ≠ t) (R : CMatrix (TC.Dat k)) :
    let ℛ_re := uvRefEnvRegs L k
    ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut s) (.slotOut t) * ℛ_re.op1 (.slotOut s) R =
      ℛ_re.op2 (.slotOut s) (.slotOut t)
        ((R ⊗ₖ (1 : CMatrix (TC.Dat k))) * LC.bellProj (TC.Dat k) * (R ⊗ₖ (1 : CMatrix (TC.Dat k)))) := by
  intro ℛ_re
  have hab : (TC.Addr.slotOut s : TC.Addr L) ≠ .slotOut t := fun h => hst (TC.Addr.slotOut.inj h)
  rw [TC.Regs.bellAt, TC.Regs.op1_mul_op2_left ℛ_re hab, TC.Regs.op2_mul_op1_left ℛ_re hab]

private theorem sum_opt_by_skel {k : ℕ} (F : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℝ) :
    ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k), F l =
      ∑ sk ∈ Finset.univ.filter (fun l : Option (LC.Lab2 k ⊕ LC.Lab2 k) => optOutGet l = none), F sk +
      ∑ sk ∈ Finset.univ.filter (fun l : Option (LC.Lab2 k ⊕ LC.Lab2 k) => optOutGet l = some 0),
        ∑ a : TC.Dat k, F (optOutSet sk a) := by
  let Snone := Finset.univ.filter fun l : Option (LC.Lab2 k ⊕ LC.Lab2 k) => optOutGet l = none
  let Ssome := Finset.univ.filter fun l : Option (LC.Lab2 k ⊕ LC.Lab2 k) => (optOutGet l).isSome
  have hsplit : ∑ l, F l = ∑ l ∈ Snone, F l + ∑ l ∈ Ssome, F l := by
    rw [← Finset.sum_union]
    · congr 1; ext l; simp [Snone, Ssome]; cases optOutGet l <;> simp
    · rw [Finset.disjoint_left]; intro l h1 h2
      simp only [Snone, Ssome, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp [h1] at h2
  rw [hsplit]; congr 1
  let S0 := Finset.univ.filter fun l : Option (LC.Lab2 k ⊕ LC.Lab2 k) => optOutGet l = some 0
  have hpart : Ssome = S0.biUnion fun sk => Finset.univ.image fun a : TC.Dat k => optOutSet sk a := by
    ext l; simp only [Ssome, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · intro hs
      cases hg : optOutGet l with
      | none => simp [hg] at hs
      | some a =>
        refine ⟨optOutSet l 0, ?_, a, ?_⟩
        · rw [optOutGet_set, hg]; rfl
        · rw [optOutSet_set, optOutSet_get l a hg]
    · rintro ⟨sk, hsk, a, rfl⟩
      rw [optOutGet_set, hsk]; rfl
  have hdisj : Set.PairwiseDisjoint (S0 : Set (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
      fun sk => Finset.univ.image fun a : TC.Dat k => optOutSet sk a := by
    intro sk₁ h1 sk₂ h2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro l hl1 hl2
    rcases Finset.mem_image.1 hl1 with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.1 hl2 with ⟨a₂, _, he⟩
    have hg1 : optOutGet sk₁ = some 0 := (Finset.mem_filter.mp h1).2
    have hg2 : optOutGet sk₂ = some 0 := (Finset.mem_filter.mp h2).2
    apply hne
    calc sk₁ = optOutSet sk₁ 0 := (optOutSet_get sk₁ 0 hg1).symm
      _ = optOutSet (optOutSet sk₁ a₁) 0 := (optOutSet_set sk₁ a₁ 0).symm
      _ = optOutSet (optOutSet sk₂ a₂) 0 := by rw [he]
      _ = optOutSet sk₂ 0 := optOutSet_set sk₂ a₂ 0
      _ = sk₂ := optOutSet_get sk₂ 0 hg2
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun sk hsk => ?_
  have hg : optOutGet sk = some 0 := (Finset.mem_filter.mp hsk).2
  exact Finset.sum_image fun a₁ _ a₂ _ he => by
    have := congrArg optOutGet he
    rw [optOutGet_set, optOutGet_set, hg] at this
    exact Option.some.inj this

set_option maxHeartbeats 1600000 in
/-- Exact Path-0 comparison inside `weighted_bell_zeta_sum_le`. -/
private theorem path0_Est_J_le_J (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k)
    {s t : Fin P.L} (hs : P.pattern s = false) (hst : s ≠ t)
    (R : CMatrix (TC.Dat k)) (hR_h : R.IsHermitian) (hR_n : ‖R‖ ≤ 5 / 2)
    (J_mat : CMatrix (TC.Dat k × TC.Dat k))
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ_re := uvRefEnvRegs P.L k
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let Ss := LC.slotOp P (LC.Ref k) VA VB s
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp false 1)
    let P0 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let v₀ := o_run *ᵥ (Ss *ᵥ (P0 *ᵥ w₀))
    let y := liftRunRE P (ℛ_re.op2 .ref (.slotIn s) J_mat) *ᵥ v₀
    let E_re := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut s) (.slotOut t) *
      ℛ_re.op1 (.slotOut s) R
    (star y ⬝ᵥ (liftRunRE P E_re *ᵥ y)).re ≤ (25 / (4 * (4 : ℝ) ^ k)) * ∑ ω, ‖y ω‖ ^ 2 := by
  intro ℛ_re VA VB Ss o_run P0 v₀ y E_re
  let g (h : Fin 2) (m : P.Mem) (r' : LC.Ref k) (u : TC.Dat k)
      (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) : ℂ :=
    ∑ a : TC.Dat k, ∑ u₁ : TC.Dat k,
      J_mat (r'.2.1, u) (a, u₁) * w₀ ((S.lvl .zero h u₁, m), (r'.1, a, r'.2.2), e₀)
  have hy_val : ∀ (h' : Fin 2) (d' : TC.Dat k) (m : P.Mem) (r' : LC.Ref k)
      (f : Fin 2) (u v : TC.Dat k) (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      e₀ s = none →
      y ((S.lvl .one h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v)))) =
        LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h')ᴴ d' v *
          g (h' + f) m r' u e₀ := fun h' d' m r' f u v e₀ he₀ => by
    let e := Function.update e₀ s (some (Sum.inl (.ord f u v)))
    change (∑ ω₁, liftRunRE P (ℛ_re.op2 .ref (.slotIn s) J_mat)
      ((S.lvl .one h' d', m), r', e) ω₁ * v₀ ω₁) = _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (S.lvl .one h' d', m)]
    · rw [Fintype.sum_prod_type]
      simp_rw [liftRunRE_apply, if_true]
      have hterm : ∀ r₁ : LC.Ref k,
          ∑ e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ℛ_re.op2 .ref (.slotIn s) J_mat (r', e) (r₁, e₁) * v₀ ((S.lvl .one h' d', m), r₁, e₁) =
          if r₁.1 = r'.1 ∧ r₁.2.2 = r'.2.2 then
            ∑ u₁ : TC.Dat k, J_mat (r'.2.1, u) (r₁.2.1, u₁) *
              (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h')ᴴ d' v *
                w₀ ((S.lvl .zero (h' + f) u₁, m), r₁, e₀))
          else 0 := fun r₁ => by
        have hupd_e : Function.update e s none = e₀ := by
          simp [e, Function.update_idem, Function.update_eq_self, he₀]
        by_cases hr : r₁.1 = r'.1 ∧ r₁.2.2 = r'.2.2
        · rw [if_pos hr]
          let emb (u₁ : TC.Dat k) := Function.update e₀ s (some (Sum.inl (.ord f u₁ v)))
          refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) ?_).symm.trans ?_
          · intro e₁ _ hnot
            suffices ℛ_re.op2 .ref (.slotIn s) J_mat (r', e) (r₁, e₁) = 0 by rw [this, zero_mul]
            rw [op2_env_ref_slotIn_ord_entry s J_mat r' r₁ e e₁ f u v (by simp [e])]
            by_cases hc : r'.1 = r₁.1 ∧ r'.2.2 = r₁.2.2 ∧ Function.update e s none = Function.update e₁ s none
            · rw [if_pos hc]
              cases he₁ : e₁ s with
              | none => simp
              | some lab₁ =>
                rcases lab₁ with l₁ | l₁ <;> (try cases l₁) <;> try simp
                rename_i f₁ u₁ v₁
                by_cases hfv : f₁ = f ∧ v₁ = v
                · intro _ _
                  exfalso; apply hnot
                  refine Finset.mem_image.2 ⟨u₁, Finset.mem_univ _, funext fun j => ?_⟩
                  by_cases hj : j = s
                  · subst hj; simp [emb, he₁, hfv.1, hfv.2]
                  · have := congrFun hc.2.2 j; simp only [Function.update_of_ne hj] at this
                    have he0j : e₀ j = e j := by dsimp only [e]; rw [Function.update_of_ne hj]
                    simpa [emb, Function.update_of_ne hj, he0j] using this
                · intro hf hv; exact (hfv ⟨hf, hv⟩).elim
            · simp [hc]
          · rw [Finset.sum_image fun u₁ _ u₂ _ he => by
              have := congrFun he s; simp [emb] at this; exact this]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [op2_env_ref_slotIn_ord_entry s J_mat r' r₁ e (emb u₁) f u v (by simp [e])]
            have hupd0 : Function.update e₀ s none = e₀ := by rw [← he₀, Function.update_eq_self]
            simp only [hr.1.symm, hr.2.symm, hupd_e, emb, Function.update_idem,
              Function.update_self, and_self, ↓reduceIte, hupd0]
            congr 1
            dsimp only [v₀]; rw [oRun_slotA_P0_mulVec P S p VB θ hs w₀]
            simp only [Function.update_self, Function.update_idem, hupd0, true_and, and_self, ↓reduceIte]
            rw [Finset.sum_eq_single h']
            · rw [Finset.sum_eq_single d']
              · simp
              · intro d'' _ hd; rw [if_neg fun h => hd (S.lvl_inj.1 h).2.2.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h'' _ hh; exact Finset.sum_eq_zero fun _ _ => by
                rw [if_neg fun h => hh (S.lvl_inj.1 h).2.1.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg hr]
          refine Finset.sum_eq_zero fun e₁ _ => ?_
          rw [op2_env_ref_slotIn_ord_entry s J_mat r' r₁ e e₁ f u v (by simp [e])]
          rw [if_neg fun h => hr ⟨h.1.symm, h.2.1.symm⟩, zero_mul]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r'.1]
      · simp_rw [Fintype.sum_prod_type]
        trans ∑ a : TC.Dat k, ∑ u₁ : TC.Dat k, J_mat (r'.2.1, u) (a, u₁) *
            (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h')ᴴ d' v *
              w₀ ((S.lvl .zero (h' + f) u₁, m), (r'.1, a, r'.2.2), e₀))
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single r'.2.2]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · dsimp only [g]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₁ _ => by ring
      · intro b _ hb; rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [liftRunRE_apply, Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hy_zero_of_ne : ∀ ω, (∀ h' d', ω.1.1 ≠ S.lvl .one h' d') → y ω = 0 := fun ω hne => by
    change (∑ ω₁, liftRunRE P (ℛ_re.op2 .ref (.slotIn s) J_mat) ω ω₁ * v₀ ω₁) = 0
    refine Finset.sum_eq_zero fun ω₁ _ => ?_
    rw [liftRunRE_apply]; split_ifs with hx
    · have hv0 : v₀ ω₁ = 0 := by
        dsimp only [v₀]; rw [oRun_slotA_P0_mulVec P S p VB θ hs w₀]
        cases ω₁.2.2 s with
        | none => rfl
        | some lab =>
          rcases lab with l | l
          · cases l with
            | ord f u v =>
              exact Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun d' _ =>
                if_neg fun he => hne h' d' ((congrArg Prod.fst hx).trans he)
            | mark _ _ _ => rfl
            | bot => rfl
            | unused => rfl
          · rfl
      rw [hv0, mul_zero]
    · rw [zero_mul]
  have hy_zero_of_lab : ∀ ω, (match ω.2.2 s with | some (Sum.inl (.ord _ _ _)) => False | _ => True) → y ω = 0 := by
    intro ω hbad
    change (∑ ω₁, liftRunRE P (ℛ_re.op2 .ref (.slotIn s) J_mat) ω ω₁ * v₀ ω₁) = 0
    refine Finset.sum_eq_zero fun ω₁ _ => ?_
    rw [liftRunRE_apply]; split_ifs with hx
    · by_cases hok : match ω₁.2.2 s with | some (Sum.inl (.ord _ _ _)) => True | _ => False
      · cases he₁ : ω₁.2.2 s with
        | none => simp [he₁] at hok
        | some lab₁ =>
          rcases lab₁ with l₁ | l₁ <;> (try cases l₁) <;> (try (simp [he₁] at hok))
          have h0 : ℛ_re.op2 .ref (.slotIn s) J_mat ω.2 ω₁.2 = 0 := by
            rw [TC.Regs.op2_apply]
            have hset_ne : ∀ v : TC.Dat k × TC.Dat k,
                ((ℛ_re.lens .ref).pair (ℛ_re.lens (.slotIn s))).set ω.2 v ≠ ω₁.2 := fun ⟨a, u₁⟩ hh => by
              have hs_eq := congrFun (congrArg Prod.snd hh) s
              have hsr : ∀ (c : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) a',
                  (ℛ_re.lens .ref).set c a' = ((c.1.1, a', c.1.2.2), c.2) := fun _ _ => rfl
              have hsi : ∀ (c : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) u',
                  (ℛ_re.lens (.slotIn s)).set c u' =
                    (c.1, Function.update c.2 s ((TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).set (c.2 s) u')) :=
                fun _ _ => rfl
              have hgr' : ∀ (c : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
                  (ℛ_re.lens .ref).get c = some c.1.2.1 := fun _ => rfl
              have hgi' : ∀ (c : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
                  (ℛ_re.lens (.slotIn s)).get c =
                    (TC.Lens.option (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).get (c.2 s) :=
                fun _ => rfl
              simp only [TC.Lens.pair, hgr', hgi', hsr, hsi, Option.isSome_some, true_and] at hs_eq
              cases he : ω.2.2 s with
              | none => simp [TC.Lens.option, he, he₁] at hs_eq
              | some lab =>
                rcases lab with l | l <;> cases l <;>
                  simp [TC.Lens.option, TC.Lens.sum, TC.HasData.inField, LC.Lab2.uField, he, he₁] at hs_eq
                all_goals (simp [he] at hbad)
            rw [TC.Lens.link]
            cases ((ℛ_re.lens .ref).pair (ℛ_re.lens (.slotIn s))).get ω.2 with
            | none => rfl
            | some v =>
              cases ((ℛ_re.lens .ref).pair (ℛ_re.lens (.slotIn s))).get ω₁.2 with
              | none => rfl
              | some v' => simp only [hset_ne v', ↓reduceIte]; rfl
          rw [h0, zero_mul]
      · have hv0 : v₀ ω₁ = 0 := by
          dsimp only [v₀]; rw [oRun_slotA_P0_mulVec P S p VB θ hs w₀]
          cases he₁ : ω₁.2.2 s with
          | none => rfl
          | some lab₁ =>
            rcases lab₁ with l₁ | l₁
            · cases l₁ with
              | ord _ _ _ => simp [he₁] at hok
              | mark _ _ _ => rfl
              | bot => rfl
              | unused => rfl
            · rfl
        rw [hv0, mul_zero]
    · rw [zero_mul]
  -- Unitarily sum out `d'`.
  have hG_orth : ∀ (h' : Fin 2) (v' v : TC.Dat k),
      ∑ d' : TC.Dat k, star ((LC.gate2 θ.G h')ᴴ d' v') * (LC.gate2 θ.G h')ᴴ d' v =
        if v' = v then 1 else 0 := fun h' v' v => by
    have hu := congrFun (congrFun (LC.gate2_mul_conjTranspose θ.G h') v') v
    rw [Matrix.mul_apply, Matrix.one_apply] at hu
    rw [← hu]; refine Finset.sum_congr rfl fun d' _ => ?_
    simp [Matrix.conjTranspose_apply, mul_comm]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hamp_sq : ‖LC.amp2 k‖ ^ 2 = (2 * (2 : ℝ) ^ k)⁻¹ := by
    rw [LC.amp2, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
  have hsqrt_sq : ‖(Real.sqrt (1 - p) : ℂ)‖ ^ 2 = 1 - p := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith [hp.2])]
  let EstM : CMatrix (TC.Dat k × TC.Dat k) :=
    (R ⊗ₖ (1 : CMatrix (TC.Dat k))) * LC.bellProj (TC.Dat k) * (R ⊗ₖ (1 : CMatrix (TC.Dat k)))
  have hE_eq : E_re = ℛ_re.op2 (.slotOut s) (.slotOut t) EstM :=
    op2_env_slotOut_Est_eq s t hst R
  -- Split `∑ ω, ‖y ω‖²` over `(h', m, r', e₀, f, u, v)`.
  let E0 := Finset.univ.filter fun e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => e₀ s = none
  let E0t := Finset.univ.filter fun e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => e₀ s = none ∧ e₀ t = none
  have hJ_sum : ∑ ω, ‖y ω‖ ^ 2 =
      (2 : ℝ)⁻¹ * (1 - p) * ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ h' : Fin 2, ∑ f : Fin 2,
        ∑ u : TC.Dat k, ∑ e₀ ∈ E0, ‖g (h' + f) m r' u e₀‖ ^ 2 := by
    have hstep1 : ∑ ω, ‖y ω‖ ^ 2 =
        ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ r' : LC.Ref k,
          ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            ‖y ((S.lvl .one h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      trans ∑ d : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k,
          ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            ‖y ((d, m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r' _ => ?_
        let img : (Fin 2 × TC.Dat k × TC.Dat k) → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) →
            TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) := fun q e₀ =>
          Function.update e₀ s (some (Sum.inl (.ord q.1 q.2.1 q.2.2)))
        have hbi : ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ‖y ((d, m), r', e)‖ ^ 2 =
            ∑ e₀ ∈ E0, ∑ q : Fin 2 × TC.Dat k × TC.Dat k, ‖y ((d, m), r', img q e₀)‖ ^ 2 := by
          let Simg := E0.biUnion fun e₀ => Finset.univ.image fun q => img q e₀
          have hsub : ∑ e, ‖y ((d, m), r', e)‖ ^ 2 = ∑ e ∈ Simg, ‖y ((d, m), r', e)‖ ^ 2 :=
            (Finset.sum_subset (Finset.subset_univ Simg) fun e _ hne => by
              have hbad : match e s with | some (Sum.inl (.ord _ _ _)) => False | _ => True := by
                cases he : e s with
                | none => trivial
                | some lab =>
                  rcases lab with l | l
                  · cases l with
                    | ord f u v =>
                      exfalso; apply hne
                      refine Finset.mem_biUnion.2 ⟨Function.update e s none,
                        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
                        Finset.mem_image.2 ⟨(f, u, v), Finset.mem_univ _, by
                          dsimp only [img]; rw [Function.update_idem, ← he, Function.update_eq_self]⟩⟩
                    | mark _ _ _ => trivial
                    | bot => trivial
                    | unused => trivial
                  · trivial
              rw [hy_zero_of_lab _ hbad, norm_zero, zero_pow (by norm_num)]).symm
          rw [hsub, Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
            change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.1 he1 with ⟨q₁, _, rfl⟩
            rcases Finset.mem_image.1 he2 with ⟨q₂, _, heq⟩
            apply hne; funext j; by_cases hj : j = s
            · subst hj; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
            · simpa [img, Function.update_of_ne hj] using congrFun heq.symm j]
          refine Finset.sum_congr rfl fun e₀ _ =>
            Finset.sum_image fun q₁ _ q₂ _ he => by
              have := congrFun he s; simp [img] at this
              exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)
        rw [hbi]; refine Finset.sum_congr rfl fun e₀ _ => by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      · let S1 := (Finset.univ : Finset (Fin 2 × TC.Dat k)).image fun p => S.lvl .one p.1 p.2
        have hsub : ∑ d : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ e₀ ∈ E0,
              ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                ‖y ((d, m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 =
            ∑ d ∈ S1, ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ e₀ ∈ E0,
              ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                ‖y ((d, m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ S1) fun d _ hnd =>
            Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r' _ =>
              Finset.sum_eq_zero fun e₀ _ => Finset.sum_eq_zero fun f _ =>
                Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
                  rw [hy_zero_of_ne _ fun h' d' he => hnd (Finset.mem_image.2 ⟨(h', d'), Finset.mem_univ _, he.symm⟩)]
                  simp).symm
        rw [hsub, Finset.sum_image fun p₁ _ p₂ _ he => by
          have := S.lvl_inj.1 he; exact Prod.ext this.2.1 this.2.2]
        exact Fintype.sum_prod_type _
    rw [hstep1]
    have hinner : ∀ h' m r' e₀ (he₀ : e₀ ∈ E0) f u,
        ∑ d' : TC.Dat k, ∑ v : TC.Dat k,
          ‖y ((S.lvl .one h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 =
        (2 : ℝ)⁻¹ * (1 - p) * ‖g (h' + f) m r' u e₀‖ ^ 2 := fun h' m r' e₀ he₀ f u => by
      have he0 : e₀ s = none := (Finset.mem_filter.mp he₀).2
      rw [Finset.sum_comm]
      have hvd : ∀ v : TC.Dat k,
          ∑ d' : TC.Dat k,
            ‖y ((S.lvl .one h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 =
          (2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) * ‖g (h' + f) m r' u e₀‖ ^ 2 := fun v => by
        simp_rw [hy_val h' _ m r' f u v e₀ he0, norm_mul, mul_pow, hamp_sq, hsqrt_sq]
        have hunit : ∑ d' : TC.Dat k, ‖(LC.gate2 θ.G h')ᴴ d' v‖ ^ 2 = 1 := by
          have h0 := hG_orth h' v v
          rw [if_pos rfl] at h0
          have := congrArg Complex.re h0
          simp only [Complex.re_sum, Complex.one_re] at this
          convert this using 1; refine Finset.sum_congr rfl fun d' _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [show ∑ d' : TC.Dat k, (2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) * ‖(LC.gate2 θ.G h')ᴴ d' v‖ ^ 2 *
              ‖g (h' + f) m r' u e₀‖ ^ 2 =
            ((2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) * ‖g (h' + f) m r' u e₀‖ ^ 2) *
              ∑ d' : TC.Dat k, ‖(LC.gate2 θ.G h')ᴴ d' v‖ ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hunit, mul_one]
      simp_rw [hvd, Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2pos.ne']
    have hreord : ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ r' : LC.Ref k,
          ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
            ‖y ((S.lvl .one h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 =
        ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ h' : Fin 2, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ e₀ ∈ E0,
          ∑ d' : TC.Dat k, ∑ v : TC.Dat k,
            ‖y ((S.lvl .one h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 := by
      calc ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, _
          = ∑ h', ∑ m, ∑ d', ∑ r', ∑ e₀ ∈ E0, ∑ f, ∑ u, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h', ∑ m, ∑ r', ∑ d', ∑ e₀ ∈ E0, ∑ f, ∑ u, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h', ∑ m, ∑ r', ∑ e₀ ∈ E0, ∑ d', ∑ f, ∑ u, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h', ∑ m, ∑ r', ∑ e₀ ∈ E0, ∑ f, ∑ d', ∑ u, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h', ∑ m, ∑ r', ∑ e₀ ∈ E0, ∑ f, ∑ u, ∑ d', ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ h', ∑ r', ∑ e₀ ∈ E0, ∑ f, ∑ u, ∑ d', ∑ v, _ := Finset.sum_comm
        _ = ∑ m, ∑ r', ∑ h', ∑ e₀ ∈ E0, ∑ f, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ r', ∑ h', ∑ f, ∑ e₀ ∈ E0, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ r', ∑ h', ∑ f, ∑ u, ∑ e₀ ∈ E0, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₀ he₀ => hinner h' m r' e₀ he₀ f u
  -- Now evaluate `(star y ⬝ᵥ (liftRunRE P E_re *ᵥ y)).re` per `(m, r', h', f, u, e₀_st, skel)`.
  let Skel0 := Finset.univ.filter fun l : Option (LC.Lab2 k ⊕ LC.Lab2 k) => optOutGet l = some 0
  have hQ_eq : (star y ⬝ᵥ (liftRunRE P E_re *ᵥ y)).re =
      (2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) *
        ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ h' : Fin 2, ∑ f : Fin 2, ∑ u : TC.Dat k,
          ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
            (star (fun a => g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))) ⬝ᵥ
              (((2 : ℝ) ^ k : ℂ) • ((4 ^ k : ℂ)⁻¹ • (R * R)ᵀ) *ᵥ
                (fun a => g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))))).re := by
    rw [hE_eq]
    have hE_slice : ∀ m r' h' f u (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) (he₀ : e₀ ∈ E0t)
        (sk : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (hsk : sk ∈ Skel0),
        let emb (d' : TC.Dat k) (v a : TC.Dat k) :=
          ((S.lvl .one h' d', m), r',
            Function.update (Function.update e₀ t (optOutSet sk a)) s (some (Sum.inl (.ord f u v))))
        (∑ d' : TC.Dat k, ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
          star (y (emb d' v' a')) * EstM (v', a') (v, a) * y (emb d' v a)).re =
        (2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) *
          (star (fun a => g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))) ⬝ᵥ
            (((2 : ℝ) ^ k : ℂ) • ((4 ^ k : ℂ)⁻¹ • (R * R)ᵀ) *ᵥ
              (fun a => g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))))).re := by
      intro m r' h' f u e₀ he₀ sk hsk emb
      have hs0 : e₀ s = none := (Finset.mem_filter.mp he₀).2.1
      have hupd_s : ∀ a, Function.update e₀ t (optOutSet sk a) s = none := fun a => by
        rw [Function.update_of_ne hst, hs0]
      have hc : (∑ d' : TC.Dat k, ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
            star (y (emb d' v' a')) * EstM (v', a') (v, a) * y (emb d' v a)) =
          ((star (LC.amp2 k) * LC.amp2 k) * (1 - p : ℂ)) *
            (star (fun a => g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))) ⬝ᵥ
              (((2 : ℝ) ^ k : ℂ) • ((4 ^ k : ℂ)⁻¹ • (R * R)ᵀ) *ᵥ
                (fun a => g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))))) := by
        simp_rw [emb, hy_val h' _ m r' f u _ _ (hupd_s _), star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have hsqrtc : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = (1 - p : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [hp.2])]; push_cast; rfl
        have hsum_d : ∀ v' a' v a,
            ∑ d' : TC.Dat k,
              (starRingEnd ℂ) (LC.amp2 k) * (Real.sqrt (1 - p) : ℂ) *
                (starRingEnd ℂ) ((LC.gate2 θ.G h')ᴴ d' v') *
                (starRingEnd ℂ) (g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a'))) *
                EstM (v', a') (v, a) *
                (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h')ᴴ d' v *
                  g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))) =
            ((star (LC.amp2 k) * LC.amp2 k) * (1 - p : ℂ)) *
              ((if v' = v then (1 : ℂ) else 0) * EstM (v', a') (v, a) *
                (star (g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a'))) *
                  g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a)))) := fun v' a' v a => by
          have hg0 := hG_orth h' v' v
          simp only [Complex.star_def] at hg0 ⊢
          calc _ = ((starRingEnd ℂ) (LC.amp2 k) * LC.amp2 k * ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ))) *
                  ((∑ d', (starRingEnd ℂ) ((LC.gate2 θ.G h')ᴴ d' v') * (LC.gate2 θ.G h')ᴴ d' v) *
                    EstM (v', a') (v, a) *
                    ((starRingEnd ℂ) (g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a'))) *
                      g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a)))) := by
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun d' _ => by ring
            _ = _ := by rw [hsqrtc, hg0]
        trans ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
            ∑ d' : TC.Dat k,
              (starRingEnd ℂ) (LC.amp2 k) * (Real.sqrt (1 - p) : ℂ) *
                (starRingEnd ℂ) ((LC.gate2 θ.G h')ᴴ d' v') *
                (starRingEnd ℂ) (g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a'))) *
                EstM (v', a') (v, a) *
                (LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G h')ᴴ d' v *
                  g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a)))
        · calc _ = ∑ v', ∑ d', ∑ a', ∑ v, ∑ a, _ := Finset.sum_comm
            _ = ∑ v', ∑ a', ∑ d', ∑ v, ∑ a, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ v', ∑ a', ∑ v, ∑ d', ∑ a, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        simp_rw [hsum_d, ← Finset.mul_sum]
        congr 1
        have hcol : ∀ a' a : TC.Dat k,
            ∑ v' : TC.Dat k, ∑ v : TC.Dat k, (if v' = v then (1 : ℂ) else 0) * EstM (v', a') (v, a) =
              ((2 : ℝ) ^ k : ℂ) * ((4 ^ k : ℂ)⁻¹ * (R * R)ᵀ a' a) := fun a' a => by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have htr := congrFun (congrFun (av₁_conj_bellProj_eq R) a') a
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at htr
          have hne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by exact_mod_cast h2pos.ne'
          calc ∑ v' : TC.Dat k, EstM (v', a') (v', a)
              = ((2 : ℝ) ^ k : ℂ) * (((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ v' : TC.Dat k, EstM (v', a') (v', a)) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
            _ = ((2 : ℝ) ^ k : ℂ) * ((4 ^ k : ℂ)⁻¹ * (R * R)ᵀ a' a) := by rw [htr]
        calc ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
                (if v' = v then (1 : ℂ) else 0) * EstM (v', a') (v, a) *
                  (star (g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a'))) *
                    g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a)))
            = ∑ a' : TC.Dat k, ∑ a : TC.Dat k,
                (∑ v' : TC.Dat k, ∑ v : TC.Dat k, (if v' = v then (1 : ℂ) else 0) * EstM (v', a') (v, a)) *
                  (star (g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a'))) *
                    g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))) := by
                calc _ = ∑ a', ∑ v', ∑ v, ∑ a, _ := Finset.sum_comm
                  _ = ∑ a', ∑ a, ∑ v', ∑ v, _ := by
                      refine Finset.sum_congr rfl fun _ _ => ?_
                      calc _ = ∑ v', ∑ a, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                        _ = ∑ a, ∑ v', ∑ v, _ := Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                      simp_rw [← Finset.sum_mul]
          _ = _ := by
                simp only [dotProduct, Pi.star_apply, Matrix.smul_apply, smul_eq_mul]
                simp_rw [hcol]
                refine Finset.sum_congr rfl fun a' _ => ?_
                simp only [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
                  Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                push_cast; ring
      rw [hc, show star (LC.amp2 k) * LC.amp2 k * (1 - p : ℂ) = (((2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) : ℝ) : ℂ) by
        have : star (LC.amp2 k) * LC.amp2 k = ((2 * (2 : ℝ) ^ k)⁻¹ : ℂ) := by
          rw [LC.amp2, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
        rw [this]; push_cast; rfl, Complex.re_ofReal_mul]
    -- Expand `star y ⬝ᵥ (liftRunRE P (op2 slotOut_s slotOut_t EstM) *ᵥ y)`.
    have hexp : star y ⬝ᵥ (liftRunRE P (ℛ_re.op2 (.slotOut s) (.slotOut t) EstM) *ᵥ y) =
        ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ h' : Fin 2, ∑ f : Fin 2, ∑ u : TC.Dat k,
          ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
            ∑ d' : TC.Dat k, ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
              star (y ((S.lvl .one h' d', m), r',
                Function.update (Function.update e₀ t (optOutSet sk a')) s (some (Sum.inl (.ord f u v'))))) *
              EstM (v', a') (v, a) *
              y ((S.lvl .one h' d', m), r',
                Function.update (Function.update e₀ t (optOutSet sk a)) s (some (Sum.inl (.ord f u v)))) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      simp_rw [Finset.mul_sum]
      have hterm : ∀ ω' ω,
          star (y ω') * (liftRunRE P (ℛ_re.op2 (.slotOut s) (.slotOut t) EstM) ω' ω * y ω) =
          if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
              Function.update (Function.update ω'.2.2 s none) t none =
              Function.update (Function.update ω.2.2 s none) t none then
            match optOutGet (ω'.2.2 s), optOutGet (ω.2.2 s), optOutGet (ω'.2.2 t), optOutGet (ω.2.2 t) with
            | some v', some v, some a', some a =>
              if optOutSet (ω'.2.2 s) 0 = optOutSet (ω.2.2 s) 0 ∧
                  optOutSet (ω'.2.2 t) 0 = optOutSet (ω.2.2 t) 0 then
                star (y ω') * EstM (v', a') (v, a) * y ω
              else 0
            | _, _, _, _ => 0
          else 0 := fun ω' ω => by
        rw [liftRunRE_apply, op2_env_slotOut_entry s t hst EstM]
        by_cases h1 : ω'.1 = ω.1
        · rw [if_pos h1]
          by_cases h2 : ω'.2.1 = ω.2.1 ∧
              Function.update (Function.update ω'.2.2 s none) t none =
              Function.update (Function.update ω.2.2 s none) t none
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
            cases optOutGet (ω'.2.2 s) <;> cases optOutGet (ω.2.2 s) <;>
              cases optOutGet (ω'.2.2 t) <;> cases optOutGet (ω.2.2 t) <;>
              simp [mul_assoc]
          · rw [if_neg h2, if_neg (fun h => h2 h.2), zero_mul, mul_zero]
        · rw [if_neg h1, if_neg (fun h => h1 h.1), zero_mul, mul_zero]
      have hsum_t : ∑ ω', ∑ ω, star (y ω') * (liftRunRE P (ℛ_re.op2 (.slotOut s) (.slotOut t) EstM) ω' ω * y ω) =
          ∑ ω', ∑ ω, if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 ∧
              Function.update (Function.update ω'.2.2 s none) t none =
              Function.update (Function.update ω.2.2 s none) t none then
            match optOutGet (ω'.2.2 s), optOutGet (ω.2.2 s), optOutGet (ω'.2.2 t), optOutGet (ω.2.2 t) with
            | some v', some v, some a', some a =>
              if optOutSet (ω'.2.2 s) 0 = optOutSet (ω.2.2 s) 0 ∧
                  optOutSet (ω'.2.2 t) 0 = optOutSet (ω.2.2 t) 0 then
                star (y ω') * EstM (v', a') (v, a) * y ω
              else 0
            | _, _, _, _ => 0
          else 0 :=
        Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => hterm ω' ω
      rw [hsum_t]
      -- Collapse `ω = (ω'.1, ω'.2.1, e)` and partition `ω'.1.1` by `S.lvl .one h' d'`, `ω'.2.2` by `(e₀ ∈ E0t, sk ∈ Skel0, f, u, v', a')`.
      let emb (d : Fin D) (m : P.Mem) (r' : LC.Ref k) (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))
          (sk : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (f : Fin 2) (u v a : TC.Dat k) :=
        ((d, m), r', Function.update (Function.update e₀ t (optOutSet sk a)) s (some (Sum.inl (.ord f u v))))
      have he_eq : ∀ (d : Fin D) (m : P.Mem) (r' : LC.Ref k) (e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
          ∑ ω, (if ((d, m), r', e').1 = ω.1 ∧ ((d, m), r', e').2.1 = ω.2.1 ∧
              Function.update (Function.update e' s none) t none =
              Function.update (Function.update ω.2.2 s none) t none then
            match optOutGet (e' s), optOutGet (ω.2.2 s), optOutGet (e' t), optOutGet (ω.2.2 t) with
            | some v', some v, some a', some a =>
              if optOutSet (e' s) 0 = optOutSet (ω.2.2 s) 0 ∧
                  optOutSet (e' t) 0 = optOutSet (ω.2.2 t) 0 then
                star (y ((d, m), r', e')) * EstM (v', a') (v, a) * y ω
              else 0
            | _, _, _, _ => 0
          else 0) =
          match optOutGet (e' s), optOutGet (e' t) with
          | some v', some a' =>
            ∑ v : TC.Dat k, ∑ a : TC.Dat k,
              star (y ((d, m), r', e')) * EstM (v', a') (v, a) *
                y ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) v)) t (optOutSet (e' t) a))
          | _, _ => 0 := fun d m r' e' => by
        cases hgs : optOutGet (e' s) with
        | none => exact Finset.sum_eq_zero fun ω _ => by split_ifs <;> simp [hgs]
        | some v' =>
          cases hgt : optOutGet (e' t) with
          | none => exact Finset.sum_eq_zero fun ω _ => by split_ifs <;> simp [hgs, hgt]
          | some a' =>
            let f_e (va : TC.Dat k × TC.Dat k) :=
              ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) va.1)) t (optOutSet (e' t) va.2))
            dsimp only
            rw [← Fintype.sum_prod_type (f := fun p : TC.Dat k × TC.Dat k =>
              star (y ((d, m), r', e')) * EstM (v', a') (p.1, p.2) *
                y ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) p.1)) t (optOutSet (e' t) p.2)))]
            have hsum_img : ∑ ω ∈ Finset.univ.image f_e,
                  (if (d, m) = ω.1 ∧ r' = ω.2.1 ∧
                      Function.update (Function.update e' s none) t none =
                      Function.update (Function.update ω.2.2 s none) t none then
                    match some v', optOutGet (ω.2.2 s), some a', optOutGet (ω.2.2 t) with
                    | some v', some v, some a', some a =>
                      if optOutSet (e' s) 0 = optOutSet (ω.2.2 s) 0 ∧
                          optOutSet (e' t) 0 = optOutSet (ω.2.2 t) 0 then
                        star (y ((d, m), r', e')) * EstM (v', a') (v, a) * y ω
                      else 0
                    | _, _, _, _ => 0
                  else 0) =
                ∑ x : TC.Dat k × TC.Dat k,
                  star (y ((d, m), r', e')) * EstM (v', a') (x.1, x.2) *
                    y ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) x.1)) t (optOutSet (e' t) x.2)) := by
              rw [Finset.sum_image fun p₁ _ p₂ _ he => by
                have h1 := congrArg optOutGet (congrFun (congrArg (fun c => c.2.2) he) s)
                have h2 := congrArg optOutGet (congrFun (congrArg (fun c => c.2.2) he) t)
                simp only [f_e, Function.update_of_ne hst, Function.update_self, optOutGet_set, hgs, hgt] at h1 h2
                exact Prod.ext (Option.some.inj h1) (Option.some.inj h2)]
              refine Finset.sum_congr rfl fun ⟨v, a⟩ _ => ?_
              dsimp only [f_e]
              simp [Function.update_of_ne hst, optOutGet_set, optOutSet_set, hgs, hgt,
                Function.update_comm hst, Function.update_idem, Function.update_self]
            rw [← hsum_img]
            refine (Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot => ?_).symm
            by_cases hcond : (d, m) = ω.1 ∧ r' = ω.2.1 ∧
                Function.update (Function.update e' s none) t none =
                Function.update (Function.update ω.2.2 s none) t none
            · rw [if_pos hcond]
              cases hgs2 : optOutGet (ω.2.2 s) with
              | none => rfl
              | some v =>
                cases hgt2 : optOutGet (ω.2.2 t) with
                | none => rfl
                | some a =>
                  dsimp only
                  by_cases h0 : optOutSet (e' s) 0 = optOutSet (ω.2.2 s) 0 ∧
                      optOutSet (e' t) 0 = optOutSet (ω.2.2 t) 0
                  · exfalso; apply hnot
                    refine Finset.mem_image.2 ⟨(v, a), Finset.mem_univ _, ?_⟩
                    rcases ω with ⟨⟨d₁, m₁⟩, r₁, e₁⟩
                    have hd1 : d = d₁ := congrArg Prod.fst hcond.1
                    have hm1 : m = m₁ := congrArg Prod.snd hcond.1
                    refine Prod.ext (Prod.ext hd1 hm1) (Prod.ext hcond.2.1 (funext fun j => ?_))
                    dsimp only [f_e]
                    by_cases hjt : j = t
                    · rw [hjt, Function.update_self]
                      calc optOutSet (e' t) a = optOutSet (optOutSet (e' t) 0) a := (optOutSet_set _ _ _).symm
                        _ = optOutSet (optOutSet (e₁ t) 0) a := by rw [h0.2]
                        _ = optOutSet (e₁ t) a := optOutSet_set _ _ _
                        _ = e₁ t := optOutSet_get _ _ hgt2
                    · by_cases hjs : j = s
                      · rw [hjs, Function.update_of_ne hst, Function.update_self]
                        calc optOutSet (e' s) v = optOutSet (optOutSet (e' s) 0) v := (optOutSet_set _ _ _).symm
                          _ = optOutSet (optOutSet (e₁ s) 0) v := by rw [h0.1]
                          _ = optOutSet (e₁ s) v := optOutSet_set _ _ _
                          _ = e₁ s := optOutSet_get _ _ hgs2
                      · simpa [Function.update_of_ne hjt, Function.update_of_ne hjs] using congrFun hcond.2.2 j
                  · rw [if_neg h0]
            · rw [if_neg hcond]

      rw [Fintype.sum_prod_type]; rw [Fintype.sum_prod_type]
      trans ∑ d : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          match optOutGet (e' s), optOutGet (e' t) with
          | some v', some a' =>
            ∑ v : TC.Dat k, ∑ a : TC.Dat k,
              star (y ((d, m), r', e')) * EstM (v', a') (v, a) *
                y ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) v)) t (optOutSet (e' t) a))
          | _, _ => 0
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun e' _ => he_eq d m r' e'
      -- Restrict `d` to `S.lvl .one h' d'`, and decompose `e'` into `(e₀ ∈ E0t, f, u, v', sk ∈ Skel0, a')`.
      have hde : ∀ d m r',
          ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            (match optOutGet (e' s), optOutGet (e' t) with
            | some v', some a' =>
              ∑ v : TC.Dat k, ∑ a : TC.Dat k,
                star (y ((d, m), r', e')) * EstM (v', a') (v, a) *
                  y ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) v)) t (optOutSet (e' t) a))
            | _, _ => 0) =
          ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
            ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
              star (y (emb d m r' e₀ sk f u v' a')) * EstM (v', a') (v, a) *
                y (emb d m r' e₀ sk f u v a) := fun d m r' => by
        let G_env (e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) : ℂ :=
          match optOutGet (e' s), optOutGet (e' t) with
          | some v', some a' =>
            ∑ v : TC.Dat k, ∑ a : TC.Dat k,
              star (y ((d, m), r', e')) * EstM (v', a') (v, a) *
                y ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) v)) t (optOutSet (e' t) a))
          | _, _ => 0
        change ∑ e', G_env e' = _
        have hstep_s : ∑ e', G_env e' =
            ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k,
              G_env (Function.update e₀ s (some (Sum.inl (.ord f u v')))) := by
          let Simg := E0.biUnion fun e₀ => Finset.univ.image fun q : Fin 2 × TC.Dat k × TC.Dat k =>
            Function.update e₀ s (some (Sum.inl (.ord q.1 q.2.1 q.2.2)))
          have hsub : ∑ e', G_env e' = ∑ e' ∈ Simg, G_env e' :=
            (Finset.sum_subset (Finset.subset_univ Simg) fun e' _ hne => by
              have hbad : match e' s with | some (Sum.inl (.ord _ _ _)) => False | _ => True := by
                cases he : e' s with
                | none => trivial
                | some lab =>
                  rcases lab with l | l
                  · cases l with
                    | ord f u v =>
                      exfalso; apply hne
                      refine Finset.mem_biUnion.2 ⟨Function.update e' s none,
                        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
                        Finset.mem_image.2 ⟨(f, u, v), Finset.mem_univ _, by
                          rw [Function.update_idem, ← he, Function.update_eq_self]⟩⟩
                    | mark _ _ _ => trivial
                    | bot => trivial
                    | unused => trivial
                  · trivial
              have hy0 : y ((d, m), r', e') = 0 := hy_zero_of_lab _ hbad
              dsimp only [G_env]; cases optOutGet (e' s) <;> cases optOutGet (e' t) <;> simp [hy0]).symm
          rw [hsub, Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
            change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.1 he1 with ⟨q₁, _, rfl⟩
            rcases Finset.mem_image.1 he2 with ⟨q₂, _, heq⟩
            apply hne; funext j; by_cases hj : j = s
            · subst hj; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
            · simpa [Function.update_of_ne hj] using congrFun heq.symm j]
          refine Finset.sum_congr rfl fun e₀ _ => ?_
          rw [Finset.sum_image fun q₁ _ q₂ _ he => by
            have := congrFun he s; simp at this; exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)]
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
        have hstep_t : ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k,
              G_env (Function.update e₀ s (some (Sum.inl (.ord f u v')))) =
            ∑ e₀ ∈ E0t, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k, ∑ sk ∈ Skel0, ∑ a' : TC.Dat k,
              G_env (Function.update (Function.update e₀ t (optOutSet sk a')) s (some (Sum.inl (.ord f u v')))) := by
          let Simg := E0t.biUnion fun e₀ => Skel0.biUnion fun sk =>
            Finset.univ.image fun a' : TC.Dat k => Function.update e₀ t (optOutSet sk a')
          let H_e0 (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
            ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k,
              G_env (Function.update e₀ s (some (Sum.inl (.ord f u v'))))
          change ∑ e₀ ∈ E0, H_e0 e₀ = _
          have hsub : ∑ e₀ ∈ E0, H_e0 e₀ = ∑ e₀ ∈ Simg, H_e0 e₀ := by
            have hss : Simg ⊆ E0 := fun e he => by
              rcases Finset.mem_biUnion.1 he with ⟨e₀, he₀, h1⟩
              rcases Finset.mem_biUnion.1 h1 with ⟨sk, _, h2⟩
              rcases Finset.mem_image.1 h2 with ⟨a', _, rfl⟩
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                rw [Function.update_of_ne hst, (Finset.mem_filter.mp he₀).2.1]⟩
            refine (Finset.sum_subset hss fun e₀ he₀ hne => Finset.sum_eq_zero fun f _ =>
              Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v' _ => ?_).symm
            have hgn : optOutGet (e₀ t) = none := by
              cases hg : optOutGet (e₀ t) with
              | none => rfl
              | some a' =>
                exfalso; apply hne
                refine Finset.mem_biUnion.2 ⟨Function.update e₀ t none,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _,
                    by rw [Function.update_of_ne hst, (Finset.mem_filter.mp he₀).2], by simp⟩,
                  Finset.mem_biUnion.2 ⟨optOutSet (e₀ t) 0,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [optOutGet_set, hg]; rfl⟩,
                    Finset.mem_image.2 ⟨a', Finset.mem_univ _, by
                      rw [Function.update_idem, optOutSet_set, optOutSet_get _ _ hg, Function.update_eq_self]⟩⟩⟩
            dsimp only [G_env]; rw [Function.update_of_ne hst.symm, hgn]
            cases optOutGet (Function.update e₀ s (some (Sum.inl (.ord f u v'))) s) <;> rfl
          rw [hsub, Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
            change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_biUnion.1 he1 with ⟨sk₁, _, ha1⟩
            rcases Finset.mem_image.1 ha1 with ⟨a₁, _, rfl⟩
            rcases Finset.mem_biUnion.1 he2 with ⟨sk₂, _, ha2⟩
            rcases Finset.mem_image.1 ha2 with ⟨a₂, _, heq⟩
            apply hne; funext j; by_cases hj : j = t
            · subst hj; rw [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
            · simpa [Function.update_of_ne hj] using congrFun heq.symm j]
          refine Finset.sum_congr rfl fun e₀ _ => ?_
          rw [Finset.sum_biUnion fun sk₁ h1 sk₂ h2 hne => by
            change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.1 he1 with ⟨a₁, _, rfl⟩
            rcases Finset.mem_image.1 he2 with ⟨a₂, _, heq⟩
            have ht_eq := congrFun heq t; simp at ht_eq
            apply hne
            have hg1 : optOutGet sk₁ = some 0 := (Finset.mem_filter.mp h1).2
            have hg2 : optOutGet sk₂ = some 0 := (Finset.mem_filter.mp h2).2
            calc sk₁ = optOutSet sk₁ 0 := (optOutSet_get _ _ hg1).symm
              _ = optOutSet (optOutSet sk₁ a₁) 0 := (optOutSet_set _ _ _).symm
              _ = optOutSet (optOutSet sk₂ a₂) 0 := by rw [ht_eq]
              _ = optOutSet sk₂ 0 := optOutSet_set _ _ _
              _ = sk₂ := optOutSet_get _ _ hg2]
          have : ∑ sk ∈ Skel0, ∑ e ∈ Finset.univ.image (fun a' => Function.update e₀ t (optOutSet sk a')), H_e0 e =
              ∑ sk ∈ Skel0, ∑ a' : TC.Dat k, H_e0 (Function.update e₀ t (optOutSet sk a')) :=
            Finset.sum_congr rfl fun sk hsk => Finset.sum_image fun a₁ _ a₂ _ he => by
              have ht_eq := congrArg optOutGet (congrFun he t)
              simp only [Function.update_self, optOutGet_set, (Finset.mem_filter.mp hsk).2] at ht_eq
              exact Option.some.inj ht_eq
          rw [this]; dsimp only [H_e0]
          calc ∑ sk ∈ Skel0, ∑ a', ∑ f, ∑ u, ∑ v', _
              = ∑ sk ∈ Skel0, ∑ f, ∑ a', ∑ u, ∑ v', _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ f, ∑ sk ∈ Skel0, ∑ a', ∑ u, ∑ v', _ := Finset.sum_comm
            _ = ∑ f, ∑ sk ∈ Skel0, ∑ u, ∑ a', ∑ v', _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ f, ∑ u, ∑ sk ∈ Skel0, ∑ a', ∑ v', _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ f, ∑ u, ∑ sk ∈ Skel0, ∑ v', ∑ a', _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ f, ∑ u, ∑ v', ∑ sk ∈ Skel0, ∑ a', _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hstep_s, hstep_t]
        have hG_eval : ∀ e₀ sk (hsk : sk ∈ Skel0) f u v' a',
            G_env (Function.update (Function.update e₀ t (optOutSet sk a')) s (some (Sum.inl (.ord f u v')))) =
            ∑ v : TC.Dat k, ∑ a : TC.Dat k,
              star (y (emb d m r' e₀ sk f u v' a')) * EstM (v', a') (v, a) *
                y (emb d m r' e₀ sk f u v a) := fun e₀ sk hsk f u v' a' => by
          have hgs : optOutGet (Function.update (Function.update e₀ t (optOutSet sk a')) s
              (some (Sum.inl (.ord f u v'))) s) = some v' := by simp [optOutGet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
          have hgt : optOutGet (Function.update (Function.update e₀ t (optOutSet sk a')) s
              (some (Sum.inl (.ord f u v'))) t) = some a' := by
            rw [Function.update_of_ne hst.symm, Function.update_self, optOutGet_set,
              (Finset.mem_filter.mp hsk).2]; rfl
          dsimp only [G_env]; rw [hgs, hgt]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
          refine congrArg (fun e => star (y (emb d m r' e₀ sk f u v' a')) * EstM (v', a') (v, a) *
            y ((d, m), r', e)) (funext fun j => ?_)
          by_cases hjs : j = s
          · subst hjs; simp [emb, Function.update_of_ne hst, optOutSet, TC.Lens.option,
              TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
          · by_cases hjt : j = t
            · subst hjt; simp [emb, Function.update_of_ne hst.symm, optOutSet_set]
            · simp [emb, Function.update_of_ne hjs, Function.update_of_ne hjt]
        have hG_rw : ∑ e₀ ∈ E0t, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k,
              ∑ sk ∈ Skel0, ∑ a' : TC.Dat k,
                G_env (Function.update (Function.update e₀ t (optOutSet sk a')) s (some (Sum.inl (.ord f u v')))) =
            ∑ e₀ ∈ E0t, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k,
              ∑ sk ∈ Skel0, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
                star (y (emb d m r' e₀ sk f u v' a')) * EstM (v', a') (v, a) *
                  y (emb d m r' e₀ sk f u v a) :=
          Finset.sum_congr rfl fun e₀ _ => Finset.sum_congr rfl fun f _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v' _ =>
              Finset.sum_congr rfl fun sk hsk => Finset.sum_congr rfl fun a' _ =>
                hG_eval e₀ sk hsk f u v' a'
        rw [hG_rw]
        calc ∑ e₀ ∈ E0t, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v' : TC.Dat k,
                ∑ sk ∈ Skel0, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k, _
            = ∑ f, ∑ e₀ ∈ E0t, ∑ u, ∑ v', ∑ sk ∈ Skel0, ∑ a', ∑ v, ∑ a, _ := Finset.sum_comm
          _ = ∑ f, ∑ u, ∑ e₀ ∈ E0t, ∑ v', ∑ sk ∈ Skel0, ∑ a', ∑ v, ∑ a, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ f, ∑ u, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0, ∑ v', ∑ a', ∑ v, ∑ a, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hde_sum : ∑ d : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k,
            ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (match optOutGet (e' s), optOutGet (e' t) with
              | some v', some a' =>
                ∑ v : TC.Dat k, ∑ a : TC.Dat k,
                  star (y ((d, m), r', e')) * EstM (v', a') (v, a) *
                    y ((d, m), r', Function.update (Function.update e' s (optOutSet (e' s) v)) t (optOutSet (e' t) a))
              | _, _ => 0) =
          ∑ d : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k,
            ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
                star (y (emb d m r' e₀ sk f u v' a')) * EstM (v', a') (v, a) *
                  y (emb d m r' e₀ sk f u v a) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun r' _ => hde d m r'
      rw [hde_sum]
      let S1 := (Finset.univ : Finset (Fin 2 × TC.Dat k)).image fun q => S.lvl .one q.1 q.2
      have hd_sub : ∑ d : Fin D, ∑ m : P.Mem, ∑ r' : LC.Ref k,
            ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
                star (y (emb d m r' e₀ sk f u v' a')) * EstM (v', a') (v, a) *
                  y (emb d m r' e₀ sk f u v a) =
          ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem, ∑ r' : LC.Ref k,
            ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v' : TC.Dat k, ∑ a' : TC.Dat k, ∑ v : TC.Dat k, ∑ a : TC.Dat k,
                star (y (emb (S.lvl .one h' d') m r' e₀ sk f u v' a')) * EstM (v', a') (v, a) *
                  y (emb (S.lvl .one h' d') m r' e₀ sk f u v a) := by
        refine (Finset.sum_subset (Finset.subset_univ S1) fun d _ hnd =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            rw [hy_zero_of_ne _ fun h' d' he => hnd (Finset.mem_image.2 ⟨(h', d'), Finset.mem_univ _, he.symm⟩),
              star_zero, zero_mul, zero_mul]).symm.trans ?_
        rw [Finset.sum_image fun q₁ _ q₂ _ he => by
          have := S.lvl_inj.1 he; exact Prod.ext this.2.1 this.2.2]
        exact Fintype.sum_prod_type _
      rw [hd_sub]
      calc _ = ∑ h', ∑ m, ∑ d', ∑ r', ∑ f, ∑ u, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v', ∑ a', ∑ v, ∑ a, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ h', ∑ d', ∑ r', ∑ f, ∑ u, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v', ∑ a', ∑ v, ∑ a, _ := Finset.sum_comm
        _ = ∑ m, ∑ h', ∑ r', ∑ d', ∑ f, ∑ u, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v', ∑ a', ∑ v, ∑ a, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ r', ∑ h', ∑ d', ∑ f, ∑ u, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v', ∑ a', ∑ v, ∑ a, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ r', ∑ h', ∑ f, ∑ d', ∑ u, ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v', ∑ a', ∑ v, ∑ a, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ r', ∑ h', ∑ f, ∑ u, ∑ d', ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              ∑ v', ∑ a', ∑ v, ∑ a, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ r', ∑ h', ∑ f, ∑ u, ∑ e₀ ∈ E0t, ∑ d', ∑ sk ∈ Skel0,
              ∑ v', ∑ a', ∑ v, ∑ a, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun e₀ he₀ => ?_
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun sk hsk => ?_
    exact hE_slice m r' h' f u e₀ he₀ sk hsk
  -- Apply `re_quad_Rs_sq_transpose_le` to every `(m, r', h', f, u, e₀, sk)` slice and compare with `hJ_sum`!
  rw [hQ_eq, hJ_sum]
  calc (2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) * _
      ≤ (2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) *
          ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ h' : Fin 2, ∑ f : Fin 2, ∑ u : TC.Dat k,
            ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0,
              (2 : ℝ) ^ k * ((4 : ℝ) ^ k)⁻¹ * ((25 / 4 : ℝ) *
                ∑ a : TC.Dat k, ‖g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum fun r' _ => Finset.sum_le_sum fun h' _ =>
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun u _ =>
          Finset.sum_le_sum fun e₀ _ => Finset.sum_le_sum fun sk _ => ?_)
          (mul_nonneg (by positivity) (by linarith [hp.2]))
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_smul, smul_eq_mul, ← mul_assoc,
          show ((2 : ℝ) ^ k : ℂ) * (4 ^ k : ℂ)⁻¹ = (((2 : ℝ) ^ k * ((4 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left (re_quad_Rs_sq_transpose_le R hR_h hR_n _) (by positivity)
    _ = (25 / (4 * (4 : ℝ) ^ k)) * ((2 : ℝ)⁻¹ * (1 - p) *
          ∑ m : P.Mem, ∑ r' : LC.Ref k, ∑ h' : Fin 2, ∑ f : Fin 2, ∑ u : TC.Dat k,
            ∑ e₀ ∈ E0t, ∑ sk ∈ Skel0, ∑ a : TC.Dat k,
              ‖g (h' + f) m r' u (Function.update e₀ t (optOutSet sk a))‖ ^ 2) := by
        simp_rw [← Finset.mul_sum]; field_simp [h2pos.ne']
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum fun r' _ => Finset.sum_le_sum fun h' _ =>
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun u _ => ?_)
          (mul_nonneg (by norm_num) (by linarith [hp.2]))) (by positivity)
        -- `∑ e₀ ∈ E0t, ∑ sk ∈ Skel0, ∑ a, ... ≤ ∑ e₀ ∈ E0, ...` by `sum_opt_by_skel`!
        let H := fun e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => ‖g (h' + f) m r' u e‖ ^ 2
        have hpart : ∑ e₀ ∈ E0, H e₀ =
            ∑ e₀ ∈ E0t, ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k), H (Function.update e₀ t l) := by
          let Simg := E0t.biUnion fun e₀ => Finset.univ.image fun l => Function.update e₀ t l
          have hset_eq : E0 = Simg := by
            ext e; simp only [E0, Simg, E0t, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_image]
            constructor
            · intro he; exact ⟨Function.update e t none,
                ⟨by rw [Function.update_of_ne hst, he], by simp⟩,
                e t, by rw [Function.update_idem, Function.update_eq_self]⟩
            · rintro ⟨e₀, ⟨he₀, _⟩, l, rfl⟩; rw [Function.update_of_ne hst, he₀]
          rw [hset_eq, Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
            change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.1 he1 with ⟨l₁, _, rfl⟩
            rcases Finset.mem_image.1 he2 with ⟨l₂, _, heq⟩
            apply hne; funext j; by_cases hj : j = t
            · subst hj; rw [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
            · simpa [Function.update_of_ne hj] using congrFun heq.symm j]
          exact Finset.sum_congr rfl fun e₀ _ => Finset.sum_image fun l₁ _ l₂ _ he => by
            simpa using congrFun he t
        rw [hpart]
        refine Finset.sum_le_sum fun e₀ _ => ?_
        rw [sum_opt_by_skel (fun l => H (Function.update e₀ t l))]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 3500000 in
/-- Exact Path-1 comparison inside `weighted_bell_zeta_sum_le`. -/
private theorem path1_Est_J_le_E (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {p : ℝ} (θ : LC.Theta2 k)
    {s t : Fin P.L} (hs : P.pattern s = false) (hst : s ≠ t)
    (R C : CMatrix (TC.Dat k)) (hR_h : R.IsHermitian)
    (hC_h : C.IsHermitian) (hC_n : ‖C‖ ≤ 2) (hc0 : 0 ≤ calibScalar C) (hc3 : calibScalar C ≤ 3)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ_re := uvRefEnvRegs P.L k
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let Ss := LC.slotOp P (LC.Ref k) VA VB s
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp false 1)
    let P1 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let v₁ := o_run *ᵥ (Ss *ᵥ (P1 *ᵥ w₀))
    let J_mat : CMatrix (TC.Dat k × TC.Dat k) := (calibScalar C : ℂ) •
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ C) *
        (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ C))
    let J_re := ℛ_re.op2 .ref (.slotIn s) J_mat
    let E_re := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut t) (.slotOut s) *
      ℛ_re.op1 (.slotOut s) R
    (star (liftRunRE P J_re *ᵥ v₁) ⬝ᵥ (liftRunRE P E_re *ᵥ (liftRunRE P J_re *ᵥ v₁))).re ≤
      (576 / (4 : ℝ) ^ k) * (star v₁ ⬝ᵥ (liftRunRE P E_re *ᵥ v₁)).re := by
  intro ℛ_re VA VB Ss o_run P1 v₁ J_mat J_re E_re
  have hst_addr : (TC.Addr.slotOut s : TC.Addr P.L) ≠ .slotOut t := fun h => hst (TC.Addr.slotOut.inj h)
  have hbell_sym : ℛ_re.bellAt (.slotOut t) (.slotOut s) = ℛ_re.bellAt (.slotOut s) (.slotOut t) := by
    rw [TC.Regs.bellAt, TC.Regs.bellAt, TC.Regs.op2_swap ℛ_re hst_addr]
    congr 1; ext ⟨a', b'⟩ ⟨a, b⟩; simp [Matrix.submatrix_apply, LC.bellProj_apply, eq_comm]
  let E_halfM : CMatrix (TC.Dat k × TC.Dat k) :=
    LC.bellProj (TC.Dat k) * (R ⊗ₖ (1 : CMatrix (TC.Dat k)))
  let E_half : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    ℛ_re.op2 (.slotOut s) (.slotOut t) E_halfM
  have hE_half_eq : E_half = ℛ_re.bellAt (.slotOut s) (.slotOut t) * ℛ_re.op1 (.slotOut s) R := by
    dsimp only [E_half, E_halfM]; rw [TC.Regs.bellAt, TC.Regs.op2_mul_op1_left ℛ_re hst_addr]
  have hE_fac : E_halfᴴ * E_half = E_re := by
    rw [hE_half_eq, Matrix.conjTranspose_mul, TC.Regs.op1_conjTranspose, hR_h.eq,
      TC.Regs.bellAt, TC.Regs.op2_conjTranspose ℛ_re hst_addr, LC.bellProj_isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (ℛ_re.op2 (.slotOut s) (.slotOut t) _),
      ← TC.Regs.op2_mul ℛ_re hst_addr, LC.bellProj_mul_self, ← TC.Regs.bellAt, ← hbell_sym,
      ← Matrix.mul_assoc]
  have hJ_h : J_matᴴ = J_mat := by
    have hKH : ((1 : CMatrix (TC.Dat k)) ⊗ₖ C)ᴴ = (1 : CMatrix (TC.Dat k)) ⊗ₖ C := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hC_h.eq]
    have hB : (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • (1 : CMatrix (TC.Dat k × TC.Dat k)))ᴴ =
        LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1 := by
      rw [Matrix.conjTranspose_sub, LC.bellProj_isHermitian.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, star_inv₀, show star (4 ^ k : ℂ) = (4 ^ k : ℂ) by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal]]
    simp only [J_mat, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hKH, hB,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  have hcomm_JE : Commute J_re E_half := by
    rw [hE_half_eq]
    have haux_disj : ∀ (B₁ B₂ : CMatrix (TC.Dat k × TC.Dat k)),
        Commute ((uvRefEnvRegs P.L k).op2 .ref (.slotIn s) B₁)
          ((uvRefEnvRegs P.L k).op2 (.slotOut s) (.slotOut t) B₂) := fun B₁ B₂ =>
      TC.Regs.op2_commute_of_disjoint (uvRefEnvRegs P.L k)
        (by simp) hst_addr (by simp) (by simp) (by simp) (by simp) B₁ B₂
    have haux_12 : ∀ (A : CMatrix (TC.Dat k)) (B : CMatrix (TC.Dat k × TC.Dat k)),
        Commute ((uvRefEnvRegs P.L k).op2 .ref (.slotIn s) B)
          ((uvRefEnvRegs P.L k).op1 (.slotOut s) A) := fun A B =>
      (TC.Regs.op1_op2_commute (uvRefEnvRegs P.L k) (by simp) (by simp) (by simp) A B).symm
    rw [TC.Regs.bellAt]
    exact (haux_disj J_mat _).mul_right (haux_12 R J_mat)
  let z := liftRunRE P E_half *ᵥ v₁
  have hquad_fac : ∀ (A : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
      (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      star (liftRunRE P A *ᵥ v) ⬝ᵥ (liftRunRE P A *ᵥ v) =
        star v ⬝ᵥ (liftRunRE P (Aᴴ * A) *ᵥ v) := fun A v => by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec,
      show (liftRunRE P A)ᴴ = liftRunRE P Aᴴ by simp [liftRunRE, Matrix.conjTranspose_kronecker],
      ← liftRunRE_mul_eq]
  have hLHS_eq : star (liftRunRE P J_re *ᵥ v₁) ⬝ᵥ (liftRunRE P E_re *ᵥ (liftRunRE P J_re *ᵥ v₁)) =
      star z ⬝ᵥ (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat)) *ᵥ z) := by
    have hJz : liftRunRE P E_half *ᵥ (liftRunRE P J_re *ᵥ v₁) = liftRunRE P J_re *ᵥ z := by
      dsimp only [z]; rw [Matrix.mulVec_mulVec, ← liftRunRE_mul_eq, ← hcomm_JE.eq, liftRunRE_mul_eq,
        ← Matrix.mulVec_mulVec]
    have hJ_re_h : J_reᴴ = J_re := by
      dsimp only [J_re]; rw [TC.Regs.op2_conjTranspose ℛ_re (by simp), hJ_h]
    have hJ_sq : J_reᴴ * J_re = ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat) := by
      rw [hJ_re_h]; exact (TC.Regs.op2_mul ℛ_re (by simp) J_mat J_mat).symm
    rw [← hE_fac, ← hquad_fac E_half (liftRunRE P J_re *ᵥ v₁), hJz, hquad_fac J_re z, hJ_sq]
  have hRHS_eq : (star v₁ ⬝ᵥ (liftRunRE P E_re *ᵥ v₁)).re = ∑ ω, ‖z ω‖ ^ 2 := by
    have h1 : star v₁ ⬝ᵥ (liftRunRE P E_re *ᵥ v₁) = star z ⬝ᵥ z := by
      rw [← hE_fac, ← hquad_fac E_half v₁]
    rw [h1, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun ω _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
  rw [hLHS_eq, hRHS_eq]
  -- Factor `z` over `u` and `d'`:
  let g₁ (h : Fin 2) (m : P.Mem) (r_rest : Fin 2 × Fin 2) (v : TC.Dat k)
      (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) (a : TC.Dat k) : ℂ :=
    match optOutGet (e₀ t) with
    | none => 0
    | some w' =>
      ∑ v₁' : TC.Dat k, ∑ w₁ : TC.Dat k, E_halfM (v, w') (v₁', w₁) *
        w₀ ((S.lvl .one h v₁', m), (r_rest.1, a, r_rest.2),
          Function.update e₀ t (optOutSet (e₀ t) w₁))
  have hz_val : ∀ (h' : Fin 2) (d' : TC.Dat k) (m : P.Mem) (b₁ b₂ : Fin 2) (a : TC.Dat k)
      (f : Fin 2) (u v : TC.Dat k) (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      e₀ s = none →
      z ((S.lvl .zero h' d', m), (b₁, a, b₂), Function.update e₀ s (some (Sum.inl (.ord f u v)))) =
        LC.amp2 k * (LC.gate2 θ.U h') d' u * g₁ (h' + f) m (b₁, b₂) v e₀ a := by
    intro h' d' m b₁ b₂ a f u v e₀ he₀
    let r' : LC.Ref k := (b₁, a, b₂)
    let e := Function.update e₀ s (some (Sum.inl (.ord f u v)))
    change (∑ ω₁, liftRunRE P E_half ((S.lvl .zero h' d', m), r', e) ω₁ * v₁ ω₁) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (S.lvl .zero h' d', m)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r']
      · simp_rw [liftRunRE_apply, if_true]
        cases hgt : optOutGet (e₀ t) with
        | none =>
          have h0 : ∀ e₁, E_half (r', e) (r', e₁) = 0 := fun e₁ => by
            dsimp only [E_half]; rw [op2_env_slotOut_entry s t hst E_halfM]
            have het : e t = e₀ t := Function.update_of_ne hst.symm _ _
            simp [het, hgt]
          simp [g₁, hgt, h0]
        | some w' =>
          let emb (vw : TC.Dat k × TC.Dat k) :=
            Function.update (Function.update e₀ t (optOutSet (e₀ t) vw.2)) s (some (Sum.inl (.ord f u vw.1)))
          have hsub_e : ∑ x : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                E_half (r', e) (r', x) * v₁ ((S.lvl .zero h' d', m), r', x) =
              ∑ x ∈ Finset.univ.image emb,
                E_half (r', e) (r', x) * v₁ ((S.lvl .zero h' d', m), r', x) :=
            (Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => by
              dsimp only [E_half]; rw [op2_env_slotOut_entry s t hst E_halfM]
              by_cases hc : r' = r' ∧ Function.update (Function.update e s none) t none = Function.update (Function.update x s none) t none
              · rw [if_pos hc]
                cases hgsx : optOutGet (x s) with
                | none => exact mul_eq_zero_of_left (by cases optOutGet (e s) <;> cases optOutGet (e t) <;> rfl) _
                | some v₁' =>
                  cases hgtx : optOutGet (x t) with
                  | none => exact mul_eq_zero_of_left (by cases optOutGet (e s) <;> cases optOutGet (e t) <;> rfl) _
                  | some w₁ =>
                    have hgs1 : optOutGet (e s) = some v := by
                      simp [e, optOutGet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
                    have hgt1 : optOutGet (e t) = some w' := by
                      simp [e, Function.update_of_ne hst.symm, hgt]
                    dsimp only; rw [hgs1, hgt1]; dsimp only
                    by_cases h0 : optOutSet (e s) 0 = optOutSet (x s) 0 ∧ optOutSet (e t) 0 = optOutSet (x t) 0
                    · exfalso; apply hnot
                      refine Finset.mem_image.2 ⟨(v₁', w₁), Finset.mem_univ _, funext fun j => ?_⟩
                      by_cases hjs : j = s
                      · rw [hjs]
                        have hset0 : optOutSet (e s) v₁' = some (Sum.inl (.ord f u v₁')) := by
                          simp [e, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
                        calc emb (v₁', w₁) s = some (Sum.inl (.ord f u v₁')) := by simp [emb]
                          _ = optOutSet (e s) v₁' := hset0.symm
                          _ = optOutSet (optOutSet (e s) 0) v₁' := (optOutSet_set _ _ _).symm
                          _ = optOutSet (optOutSet (x s) 0) v₁' := by rw [h0.1]
                          _ = optOutSet (x s) v₁' := optOutSet_set _ _ _
                          _ = x s := optOutSet_get _ _ hgsx
                      · by_cases hjt : j = t
                        · rw [hjt]
                          calc emb (v₁', w₁) t = optOutSet (e₀ t) w₁ := by simp [emb, Function.update_of_ne hst.symm]
                            _ = optOutSet (e t) w₁ := by simp [e, Function.update_of_ne hst.symm]
                            _ = optOutSet (optOutSet (e t) 0) w₁ := (optOutSet_set _ _ _).symm
                            _ = optOutSet (optOutSet (x t) 0) w₁ := by rw [h0.2]
                            _ = optOutSet (x t) w₁ := optOutSet_set _ _ _
                            _ = x t := optOutSet_get _ _ hgtx
                        · have := congrFun hc.2 j
                          simpa [e, emb, Function.update_of_ne hjs, Function.update_of_ne hjt] using this
                    · rw [if_neg h0, zero_mul]
              · rw [if_neg hc, zero_mul]).symm
          rw [hsub_e, Finset.sum_image fun p₁ _ p₂ _ he => by
            have h1 := congrArg optOutGet (congrFun he s)
            have h2 := congrArg optOutGet (congrFun he t)
            simp only [emb, Function.update_self, Function.update_of_ne hst.symm, optOutGet_set, hgt] at h1 h2
            exact Prod.ext (Option.some.inj h1) (Option.some.inj h2)]
          rw [Fintype.sum_prod_type]
          dsimp only [g₁]; rw [hgt, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₁' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₁ _ => ?_
          have hE_e : E_half (r', e) (r', emb (v₁', w₁)) = E_halfM (v, w') (v₁', w₁) := by
            dsimp only [E_half]; rw [op2_env_slotOut_entry s t hst E_halfM]
            have hupd : Function.update (Function.update e s none) t none =
                Function.update (Function.update (emb (v₁', w₁)) s none) t none := by
              funext j; by_cases hjt : j = t
              · subst hjt; simp
              · by_cases hjs : j = s
                · subst hjs; simp [Function.update_of_ne hst]
                · simp [e, emb, Function.update_of_ne hjt, Function.update_of_ne hjs]
            have hgs1 : optOutGet (e s) = some v := by simp [e, optOutGet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
            have hgs2 : optOutGet (emb (v₁', w₁) s) = some v₁' := by simp [emb, optOutGet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
            have hgt1 : optOutGet (e t) = some w' := by simp [e, Function.update_of_ne hst.symm, hgt]
            have hgt2 : optOutGet (emb (v₁', w₁) t) = some w₁ := by
              simp [emb, Function.update_of_ne hst.symm, optOutGet_set, hgt]
            have hss : optOutSet (e s) 0 = optOutSet (emb (v₁', w₁) s) 0 := by
              simp [e, emb, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField]
            have hst_e : optOutSet (e t) 0 = optOutSet (emb (v₁', w₁) t) 0 := by
              simp [e, emb, Function.update_of_ne hst.symm, optOutSet_set]
            rw [if_pos ⟨rfl, hupd⟩, hgs1, hgs2, hgt1, hgt2]; dsimp only; rw [if_pos ⟨hss, hst_e⟩]
          have hv1_e : v₁ ((S.lvl .zero h' d', m), r', emb (v₁', w₁)) =
              LC.amp2 k * (LC.gate2 θ.U h') d' u *
                w₀ ((S.lvl .one (h' + f) v₁', m), r', Function.update e₀ t (optOutSet (e₀ t) w₁)) := by
            dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀]
            simp only [emb, Function.update_self, Function.update_idem,
              show Function.update (Function.update e₀ t (optOutSet (e₀ t) w₁)) s none =
                Function.update e₀ t (optOutSet (e₀ t) w₁) from
                by rw [show (none : Option (LC.Lab2 k ⊕ LC.Lab2 k)) = Function.update e₀ t (optOutSet (e₀ t) w₁) s by rw [Function.update_of_ne hst, he₀], Function.update_eq_self]]
            rw [Finset.sum_eq_single h']
            · rw [Finset.sum_eq_single d']
              · simp
              · intro d'' _ hd; rw [if_neg fun h => hd (S.lvl_inj.1 h).2.2.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h'' _ hh; exact Finset.sum_eq_zero fun _ _ => by
                rw [if_neg fun h => hh (S.lvl_inj.1 h).2.1.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hE_e, hv1_e]; ring
      · intro r₁ _ hr; exact Finset.sum_eq_zero fun _ _ => by
          rw [liftRunRE_apply]; split_ifs
          · dsimp only [E_half]; rw [op2_env_slotOut_entry s t hst E_halfM, if_neg (fun h => hr h.1.symm), zero_mul]
          · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [liftRunRE_apply, Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hz_zero_of_ne : ∀ ω, (∀ h' d', ω.1.1 ≠ S.lvl .zero h' d') → z ω = 0 := fun ω hne => by
    change (∑ ω₁, liftRunRE P E_half ω ω₁ * v₁ ω₁) = 0
    refine Finset.sum_eq_zero fun ω₁ _ => ?_
    rw [liftRunRE_apply]; split_ifs with hx
    · have hv0 : v₁ ω₁ = 0 := by
        dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀]
        cases ω₁.2.2 s with
        | none => rfl
        | some lab =>
          rcases lab with l | l
          · cases l with
            | ord f u v =>
              exact Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun d' _ =>
                if_neg fun he => hne h' d' ((congrArg Prod.fst hx).trans he)
            | mark _ _ _ => rfl
            | bot => rfl
            | unused => rfl
          · rfl
      rw [hv0, mul_zero]
    · rw [zero_mul]
  have hz_zero_of_lab : ∀ ω, (match ω.2.2 s with | some (Sum.inl (.ord _ _ _)) => False | _ => True) → z ω = 0 := by
    intro ω hbad
    change (∑ ω₁, liftRunRE P E_half ω ω₁ * v₁ ω₁) = 0
    refine Finset.sum_eq_zero fun ω₁ _ => ?_
    rw [liftRunRE_apply]; split_ifs with hx
    · cases he₁ : ω₁.2.2 s with
      | none =>
        have hv0 : v₁ ω₁ = 0 := by dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀, he₁]
        rw [hv0, mul_zero]
      | some lab₁ =>
        rcases lab₁ with l₁ | l₁
        · cases l₁ with
          | ord f u v =>
            have h0 : E_half ω.2 ω₁.2 = 0 := by
              dsimp only [E_half]; rw [op2_env_slotOut_entry s t hst E_halfM]
              by_cases hc : ω.2.1 = ω₁.2.1 ∧
                  Function.update (Function.update ω.2.2 s none) t none =
                  Function.update (Function.update ω₁.2.2 s none) t none
              · rw [if_pos hc]
                cases hgs : optOutGet (ω.2.2 s) with
                | none => rfl
                | some v' =>
                  have hgs1 : optOutGet (ω₁.2.2 s) = some v := by
                    rw [he₁]; rfl
                  rw [hgs1]
                  cases optOutGet (ω.2.2 t) with
                  | none => rfl
                  | some wt =>
                    cases optOutGet (ω₁.2.2 t) with
                    | none => rfl
                    | some wt1 =>
                      dsimp only
                      rw [if_neg]
                      intro ⟨hss, _⟩
                      cases he : ω.2.2 s with
                      | none => simp [he, optOutGet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hgs
                      | some lab =>
                        rcases lab with l | l <;> (try cases l) <;>
                          simp [he, he₁, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hss hgs hbad
              · rw [if_neg hc]
            rw [h0, zero_mul]
          | mark _ _ _ =>
            have hv0 : v₁ ω₁ = 0 := by dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀, he₁]
            rw [hv0, mul_zero]
          | bot =>
            have hv0 : v₁ ω₁ = 0 := by dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀, he₁]
            rw [hv0, mul_zero]
          | unused =>
            have hv0 : v₁ ω₁ = 0 := by dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀, he₁]
            rw [hv0, mul_zero]
        · have hv0 : v₁ ω₁ = 0 := by dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀, he₁]
          rw [hv0, mul_zero]
    · rw [zero_mul]
  have hU_orth : ∀ (h' : Fin 2) (u' u : TC.Dat k),
      ∑ d' : TC.Dat k, star (LC.gate2 θ.U h' d' u') * LC.gate2 θ.U h' d' u =
        if u' = u then 1 else 0 := fun h' u' u => by
    have hu := congrFun (congrFun (LC.conjTranspose_gate2_mul θ.U h') u') u
    rw [Matrix.mul_apply, Matrix.one_apply] at hu
    rw [← hu]; exact Finset.sum_congr rfl fun d' _ => by simp [Matrix.conjTranspose_apply]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hamp_sq : ‖LC.amp2 k‖ ^ 2 = (2 * (2 : ℝ) ^ k)⁻¹ := by
    rw [LC.amp2, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
  have hav2 := av₂_sampleJMat_sq_le hC_h hC_n hc0 hc3
  let M_av : CMatrix (TC.Dat k) := Matrix.of fun a' a : TC.Dat k =>
    ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ u : TC.Dat k, (J_mat * J_mat) (a', u) (a, u)
  have hM_le : ∀ x : TC.Dat k → ℂ, (star x ⬝ᵥ (M_av *ᵥ x)).re ≤ (576 / (4 : ℝ) ^ k) * ∑ a, ‖x a‖ ^ 2 :=
    fun x => by
      have hpsd : ((((576 / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k))) - M_av).PosSemidef :=
        Matrix.le_iff.1 hav2
      have hnn := (Complex.nonneg_iff.1 (hpsd.dotProduct_mulVec_nonneg x)).1
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hnn
      have hsq : (star x ⬝ᵥ x).re = ∑ a, ‖x a‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]; exact Finset.sum_congr rfl fun a _ => by
          rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
      rw [hsq] at hnn; linarith
  -- Partition `∑ ω, ‖z ω‖²` and `LHS` by `(m, b₁, b₂, h', f, v, e₀ ∈ E0)`!
  let E0 := Finset.univ.filter fun e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => e₀ s = none
  let emb (h' : Fin 2) (d' : TC.Dat k) (m : P.Mem) (b₁ b₂ : Fin 2) (a : TC.Dat k)
      (f : Fin 2) (u v : TC.Dat k) (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    ((S.lvl .zero h' d', m), (b₁, a, b₂), Function.update e₀ s (some (Sum.inl (.ord f u v))))
  have hRHS_val : ∑ ω, ‖z ω‖ ^ 2 =
      (2 : ℝ)⁻¹ * ∑ m : P.Mem, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ h' : Fin 2, ∑ f : Fin 2,
        ∑ v : TC.Dat k, ∑ e₀ ∈ E0, ∑ a : TC.Dat k, ‖g₁ (h' + f) m (b₁, b₂) v e₀ a‖ ^ 2 := by
    have hsplit : ∑ ω, ‖z ω‖ ^ 2 =
        ∑ m : P.Mem, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ h' : Fin 2, ∑ f : Fin 2,
          ∑ v : TC.Dat k, ∑ e₀ ∈ E0, ∑ a : TC.Dat k, ∑ u : TC.Dat k, ∑ d' : TC.Dat k,
            ‖z (emb h' d' m b₁ b₂ a f u v e₀)‖ ^ 2 := by
      let S0 := (Finset.univ : Finset (Fin 2 × TC.Dat k)).image fun q => S.lvl .zero q.1 q.2
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hd_sub : ∑ d : Fin D, ∑ m : P.Mem, ∑ re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ‖z ((d, m), re)‖ ^ 2 =
          ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem,
            ∑ re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ‖z ((S.lvl .zero h' d', m), re)‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ S0) fun d _ hnd =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            rw [hz_zero_of_ne _ fun h' d' he => hnd (Finset.mem_image.2 ⟨(h', d'), Finset.mem_univ _, he.symm⟩),
              norm_zero, zero_pow (by norm_num)]).symm.trans ?_
        rw [Finset.sum_image fun q₁ _ q₂ _ he => by
          have := S.lvl_inj.1 he; exact Prod.ext this.2.1 this.2.2]
        exact Fintype.sum_prod_type _
      rw [hd_sub]
      have hre_split : ∀ h' d' m,
          ∑ re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ‖z ((S.lvl .zero h' d', m), re)‖ ^ 2 =
          ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ e₀ ∈ E0, ∑ a : TC.Dat k, ∑ u : TC.Dat k,
            ‖z (emb h' d' m b₁ b₂ a f u v e₀)‖ ^ 2 := fun h' d' m => by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have he_s : ∀ r' : LC.Ref k,
            ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ‖z ((S.lvl .zero h' d', m), r', e)‖ ^ 2 =
            ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ e₀ ∈ E0, ∑ u : TC.Dat k,
              ‖z ((S.lvl .zero h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 :=
          fun r' => by
            let Simg := E0.biUnion fun e₀ => Finset.univ.image fun q : Fin 2 × TC.Dat k × TC.Dat k =>
              Function.update e₀ s (some (Sum.inl (.ord q.1 q.2.1 q.2.2)))
            have hsub : ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ‖z ((S.lvl .zero h' d', m), r', e)‖ ^ 2 =
                ∑ e ∈ Simg, ‖z ((S.lvl .zero h' d', m), r', e)‖ ^ 2 :=
              (Finset.sum_subset (Finset.subset_univ Simg) fun e _ hne => by
                have hbad : match e s with | some (Sum.inl (.ord _ _ _)) => False | _ => True := by
                  cases he : e s with
                  | none => trivial
                  | some lab =>
                    rcases lab with l | l
                    · cases l with
                      | ord f u v =>
                        exfalso; apply hne
                        exact Finset.mem_biUnion.2 ⟨Function.update e s none,
                          Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
                          Finset.mem_image.2 ⟨(f, u, v), Finset.mem_univ _, by
                            rw [Function.update_idem, ← he, Function.update_eq_self]⟩⟩
                      | mark _ _ _ => trivial
                      | bot => trivial
                      | unused => trivial
                    · trivial
                rw [hz_zero_of_lab _ hbad, norm_zero, zero_pow (by norm_num)]).symm
            rw [hsub, Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
              change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
              rcases Finset.mem_image.1 he1 with ⟨q₁, _, rfl⟩
              rcases Finset.mem_image.1 he2 with ⟨q₂, _, heq⟩
              apply hne; funext j; by_cases hj : j = s
              · subst hj; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
              · simpa [Function.update_of_ne hj] using congrFun heq.symm j]
            have : ∑ e₀ ∈ E0, ∑ e ∈ Finset.univ.image (fun q : Fin 2 × TC.Dat k × TC.Dat k =>
                  Function.update e₀ s (some (Sum.inl (.ord q.1 q.2.1 q.2.2)))),
                    ‖z ((S.lvl .zero h' d', m), r', e)‖ ^ 2 =
                ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                  ‖z ((S.lvl .zero h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2 :=
              Finset.sum_congr rfl fun e₀ _ => by
                rw [Finset.sum_image fun q₁ _ q₂ _ he => by
                  have := congrFun he s
                  simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq, LC.Lab2.ord.injEq] at this
                  exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)]
                simp_rw [Fintype.sum_prod_type]
            rw [this]
            calc ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                    ‖z ((S.lvl .zero h' d', m), r', Function.update e₀ s (some (Sum.inl (.ord f u v))))‖ ^ 2
                = ∑ f : Fin 2, ∑ e₀ ∈ E0, ∑ u : TC.Dat k, ∑ v : TC.Dat k, _ := Finset.sum_comm
              _ = ∑ f : Fin 2, ∑ e₀ ∈ E0, ∑ v : TC.Dat k, ∑ u : TC.Dat k, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ e₀ ∈ E0, ∑ u : TC.Dat k, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        simp_rw [Fintype.sum_prod_type, he_s]
        calc ∑ b₁, ∑ a, ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ u, _
            = ∑ b₁, ∑ b₂, ∑ a, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₁, ∑ b₂, ∑ f, ∑ a, ∑ v, ∑ e₀ ∈ E0, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₁, ∑ b₂, ∑ f, ∑ v, ∑ a, ∑ e₀ ∈ E0, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₁, ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hre_split]
      -- Swap `(h', d', m, b₁, b₂, f, v, e₀, a, u) ↦ (m, b₁, b₂, h', f, v, e₀, a, u, d')`
      calc _ = ∑ h', ∑ m, ∑ d', ∑ b₁, ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ h', ∑ d', ∑ b₁, ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ := Finset.sum_comm
        _ = ∑ m, ∑ h', ∑ b₁, ∑ d', ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ b₁, ∑ h', ∑ d', ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ b₁, ∑ h', ∑ b₂, ∑ d', ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ b₁, ∑ b₂, ∑ h', ∑ d', ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            calc _ = ∑ f, ∑ d', ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ u, _ := Finset.sum_comm
              _ = ∑ f, ∑ v, ∑ d', ∑ e₀ ∈ E0, ∑ a, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ d', ∑ a, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a, ∑ d', ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₀ he₀ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he0 : e₀ s = none := (Finset.mem_filter.mp he₀).2
    simp_rw [emb, hz_val h' _ m b₁ b₂ a f _ v e₀ he0, norm_mul, mul_pow, hamp_sq]
    have hdu : ∀ u : TC.Dat k, ∑ d' : TC.Dat k, ‖LC.gate2 θ.U h' d' u‖ ^ 2 = 1 := fun u => by
      have h0 := hU_orth h' u u; rw [if_pos rfl] at h0
      have := congrArg Complex.re h0; simp only [Complex.re_sum, Complex.one_re] at this
      convert this using 1; exact Finset.sum_congr rfl fun d' _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    calc ∑ u : TC.Dat k, ∑ d' : TC.Dat k, (2 * (2 : ℝ) ^ k)⁻¹ * ‖LC.gate2 θ.U h' d' u‖ ^ 2 *
            ‖g₁ (h' + f) m (b₁, b₂) v e₀ a‖ ^ 2
        = ∑ _u : TC.Dat k, (2 * (2 : ℝ) ^ k)⁻¹ * ‖g₁ (h' + f) m (b₁, b₂) v e₀ a‖ ^ 2 :=
            Finset.sum_congr rfl fun u _ => by
              rw [show ∑ d', (2 * (2 : ℝ) ^ k)⁻¹ * ‖LC.gate2 θ.U h' d' u‖ ^ 2 *
                    ‖g₁ (h' + f) m (b₁, b₂) v e₀ a‖ ^ 2 =
                  ((2 * (2 : ℝ) ^ k)⁻¹ * ‖g₁ (h' + f) m (b₁, b₂) v e₀ a‖ ^ 2) *
                    ∑ d', ‖LC.gate2 θ.U h' d' u‖ ^ 2 by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hdu u, mul_one]
      _ = (2 : ℝ)⁻¹ * ‖g₁ (h' + f) m (b₁, b₂) v e₀ a‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [h2pos.ne']
  have hLHS_val : (star z ⬝ᵥ (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat)) *ᵥ z)).re =
      (2 : ℝ)⁻¹ * ∑ m : P.Mem, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ h' : Fin 2, ∑ f : Fin 2,
        ∑ v : TC.Dat k, ∑ e₀ ∈ E0,
          (star (g₁ (h' + f) m (b₁, b₂) v e₀) ⬝ᵥ (M_av *ᵥ g₁ (h' + f) m (b₁, b₂) v e₀)).re := by
    have hslice : ∀ m b₁ b₂ h' f v (e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)), e₀ ∈ E0 →
        (∑ d' : TC.Dat k, ∑ a' : TC.Dat k, ∑ u' : TC.Dat k, ∑ a : TC.Dat k, ∑ u : TC.Dat k,
          star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) * (J_mat * J_mat) (a', u') (a, u) *
            z (emb h' d' m b₁ b₂ a f u v e₀)).re =
        (2 : ℝ)⁻¹ * (star (g₁ (h' + f) m (b₁, b₂) v e₀) ⬝ᵥ (M_av *ᵥ g₁ (h' + f) m (b₁, b₂) v e₀)).re := by
      intro m b₁ b₂ h' f v e₀ he₀
      have he0 : e₀ s = none := (Finset.mem_filter.mp he₀).2
      have hc : (∑ d' : TC.Dat k, ∑ a' : TC.Dat k, ∑ u' : TC.Dat k, ∑ a : TC.Dat k, ∑ u : TC.Dat k,
            star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) * (J_mat * J_mat) (a', u') (a, u) *
              z (emb h' d' m b₁ b₂ a f u v e₀)) =
          ((2 : ℝ)⁻¹ : ℂ) * (star (g₁ (h' + f) m (b₁, b₂) v e₀) ⬝ᵥ (M_av *ᵥ g₁ (h' + f) m (b₁, b₂) v e₀)) := by
        simp_rw [emb, hz_val h' _ m b₁ b₂ _ f _ v e₀ he0, star_mul']
        have hamp_c : star (LC.amp2 k) * LC.amp2 k = (2 * (2 : ℝ) ^ k : ℂ)⁻¹ := by
          rw [LC.amp2, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
        have hsum_d : ∀ a' u' a u,
            ∑ d' : TC.Dat k,
              star (LC.amp2 k) * star (LC.gate2 θ.U h' d' u') *
                star (g₁ (h' + f) m (b₁, b₂) v e₀ a') *
                (J_mat * J_mat) (a', u') (a, u) *
                (LC.amp2 k * LC.gate2 θ.U h' d' u * g₁ (h' + f) m (b₁, b₂) v e₀ a) =
            (2 * (2 : ℝ) ^ k : ℂ)⁻¹ *
              ((if u' = u then (1 : ℂ) else 0) * (J_mat * J_mat) (a', u') (a, u) *
                (star (g₁ (h' + f) m (b₁, b₂) v e₀ a') * g₁ (h' + f) m (b₁, b₂) v e₀ a)) := fun a' u' a u => by
          calc _ = (star (LC.amp2 k) * LC.amp2 k) *
                ((∑ d', star (LC.gate2 θ.U h' d' u') * LC.gate2 θ.U h' d' u) *
                  (J_mat * J_mat) (a', u') (a, u) *
                  (star (g₁ (h' + f) m (b₁, b₂) v e₀ a') * g₁ (h' + f) m (b₁, b₂) v e₀ a)) := by
                rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [hamp_c, hU_orth]
        let F : TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → ℂ := fun d' a' u' a u =>
          star (LC.amp2 k) * star (LC.gate2 θ.U h' d' u') *
            star (g₁ (h' + f) m (b₁, b₂) v e₀ a') *
            (J_mat * J_mat) (a', u') (a, u) *
            (LC.amp2 k * LC.gate2 θ.U h' d' u * g₁ (h' + f) m (b₁, b₂) v e₀ a)
        have hre_d : (∑ d', ∑ a', ∑ u', ∑ a, ∑ u, F d' a' u' a u) =
            ∑ a', ∑ u', ∑ a, ∑ u, ∑ d', F d' a' u' a u :=
          calc ∑ d', ∑ a', ∑ u', ∑ a, ∑ u, F d' a' u' a u
              = ∑ a', ∑ d', ∑ u', ∑ a, ∑ u, F d' a' u' a u := Finset.sum_comm
            _ = ∑ a', ∑ u', ∑ d', ∑ a, ∑ u, F d' a' u' a u :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a', ∑ u', ∑ a, ∑ d', ∑ u, F d' a' u' a u :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a', ∑ u', ∑ a, ∑ u, ∑ d', F d' a' u' a u :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [show (∑ d', ∑ a', ∑ u', ∑ a, ∑ u,
            star (LC.amp2 k) * star (LC.gate2 θ.U h' d' u') *
              star (g₁ (h' + f) m (b₁, b₂) v e₀ a') *
              (J_mat * J_mat) (a', u') (a, u) *
              (LC.amp2 k * LC.gate2 θ.U h' d' u * g₁ (h' + f) m (b₁, b₂) v e₀ a)) =
            ∑ a', ∑ u', ∑ a, ∑ u, ∑ d', F d' a' u' a u from hre_d]
        dsimp only [F]
        simp_rw [hsum_d, ← Finset.mul_sum]
        have hne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by exact_mod_cast h2pos.ne'
        rw [show (2 * (2 : ℝ) ^ k : ℂ)⁻¹ = ((2 : ℝ)⁻¹ : ℂ) * ((2 : ℝ) ^ k : ℂ)⁻¹ by
          rw [mul_inv]; push_cast; rfl, mul_assoc]
        refine congrArg (((2 : ℝ)⁻¹ : ℂ) * ·) ?_
        let vec := g₁ (h' + f) m (b₁, b₂) v e₀
        let T : TC.Dat k → TC.Dat k → TC.Dat k → TC.Dat k → ℂ := fun a' u' a u =>
          (if u' = u then (1 : ℂ) else 0) * (J_mat * J_mat) (a', u') (a, u) * (star (vec a') * vec a)
        have hstep : (∑ a', ∑ u', ∑ a, ∑ u, T a' u' a u) =
            ∑ a', ∑ a, (∑ u', (J_mat * J_mat) (a', u') (a, u')) * (star (vec a') * vec a) := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          calc ∑ u', ∑ a, ∑ u, T a' u' a u
              = ∑ a, ∑ u', ∑ u, T a' u' a u := Finset.sum_comm
            _ = ∑ a, (∑ u', (J_mat * J_mat) (a', u') (a, u')) * (star (vec a') * vec a) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u' _ => ?_
              rw [Finset.sum_eq_single u']
              · simp [T]
              · intro u _ hu; simp [T, Ne.symm hu]
              · intro h; exact (h (Finset.mem_univ _)).elim
        rw [show (∑ a', ∑ u', ∑ a, ∑ u,
            (if u' = u then (1 : ℂ) else 0) * (J_mat * J_mat) (a', u') (a, u) *
              (star (g₁ (h' + f) m (b₁, b₂) v e₀ a') * g₁ (h' + f) m (b₁, b₂) v e₀ a)) =
            ∑ a', ∑ u', ∑ a, ∑ u, T a' u' a u from rfl, hstep]
        dsimp only [dotProduct, Pi.star_apply, Matrix.mulVec, M_av, Matrix.of_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [vec]; ring
      rw [hc, show ((2 : ℝ)⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    have hexp : star z ⬝ᵥ (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat)) *ᵥ z) =
        ∑ m : P.Mem, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ h' : Fin 2, ∑ f : Fin 2,
          ∑ v : TC.Dat k, ∑ e₀ ∈ E0,
            ∑ d' : TC.Dat k, ∑ a' : TC.Dat k, ∑ u' : TC.Dat k, ∑ a : TC.Dat k, ∑ u : TC.Dat k,
              star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) * (J_mat * J_mat) (a', u') (a, u) *
                z (emb h' d' m b₁ b₂ a f u v e₀) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      simp_rw [Finset.mul_sum]
      let S0 := (Finset.univ : Finset (Fin 2 × TC.Dat k)).image fun q => S.lvl .zero q.1 q.2
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hd_sub : ∑ d : Fin D, ∑ m : P.Mem, ∑ re' : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ∑ ω, star (z ((d, m), re')) * (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat)) ((d, m), re') ω * z ω) =
          ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem,
            ∑ re' : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ ω, star (z ((S.lvl .zero h' d', m), re')) *
                (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat)) ((S.lvl .zero h' d', m), re') ω * z ω) := by
        refine (Finset.sum_subset (Finset.subset_univ S0) fun d _ hnd =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            rw [hz_zero_of_ne _ fun h' d' he => hnd (Finset.mem_image.2 ⟨(h', d'), Finset.mem_univ _, he.symm⟩),
              star_zero, zero_mul]).symm.trans ?_
        rw [Finset.sum_image fun q₁ _ q₂ _ he => by
          have := S.lvl_inj.1 he; exact Prod.ext this.2.1 this.2.2]
        exact Fintype.sum_prod_type _
      rw [hd_sub]
      have hre_e : ∀ h' d' m,
          ∑ re' : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ∑ ω, star (z ((S.lvl .zero h' d', m), re')) *
              (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat)) ((S.lvl .zero h' d', m), re') ω * z ω) =
          ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ e₀ ∈ E0,
            ∑ a' : TC.Dat k, ∑ u' : TC.Dat k, ∑ a : TC.Dat k, ∑ u : TC.Dat k,
              star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) * (J_mat * J_mat) (a', u') (a, u) *
                z (emb h' d' m b₁ b₂ a f u v e₀) := fun h' d' m => by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hinner : ∀ b₁ a' b₂,
            ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ ω, star (z ((S.lvl .zero h' d', m), (b₁, a', b₂), e')) *
                (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat))
                  ((S.lvl .zero h' d', m), (b₁, a', b₂), e') ω * z ω) =
            ∑ e₀ ∈ E0, ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ u' : TC.Dat k,
              ∑ a : TC.Dat k, ∑ u : TC.Dat k,
                star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) * (J_mat * J_mat) (a', u') (a, u) *
                  z (emb h' d' m b₁ b₂ a f u v e₀) := fun b₁ a' b₂ => by
          let Simg := E0.biUnion fun e₀ => Finset.univ.image fun q : Fin 2 × TC.Dat k × TC.Dat k =>
            Function.update e₀ s (some (Sum.inl (.ord q.1 q.2.1 q.2.2)))
          have hsub : ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                ∑ ω, star (z ((S.lvl .zero h' d', m), (b₁, a', b₂), e')) *
                  (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat))
                    ((S.lvl .zero h' d', m), (b₁, a', b₂), e') ω * z ω) =
              ∑ e' ∈ Simg,
                ∑ ω, star (z ((S.lvl .zero h' d', m), (b₁, a', b₂), e')) *
                  (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat))
                    ((S.lvl .zero h' d', m), (b₁, a', b₂), e') ω * z ω) :=
            (Finset.sum_subset (Finset.subset_univ Simg) fun e' _ hne =>
              Finset.sum_eq_zero fun _ _ => by
                have hbad : match e' s with | some (Sum.inl (.ord _ _ _)) => False | _ => True := by
                  cases he : e' s with
                  | none => trivial
                  | some lab =>
                    rcases lab with l | l
                    · cases l with
                      | ord f u v =>
                        exfalso; apply hne
                        exact Finset.mem_biUnion.2 ⟨Function.update e' s none,
                          Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
                          Finset.mem_image.2 ⟨(f, u, v), Finset.mem_univ _, by
                            rw [Function.update_idem, ← he, Function.update_eq_self]⟩⟩
                      | mark _ _ _ => trivial
                      | bot => trivial
                      | unused => trivial
                    · trivial
                rw [hz_zero_of_lab _ hbad, star_zero, zero_mul]).symm
          rw [hsub, Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
            change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.1 he1 with ⟨q₁, _, rfl⟩
            rcases Finset.mem_image.1 he2 with ⟨q₂, _, heq⟩
            apply hne; funext j; by_cases hj : j = s
            · subst hj; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
            · simpa [Function.update_of_ne hj] using congrFun heq.symm j]
          refine Finset.sum_congr rfl fun e₀ he₀ => ?_
          have he0 : e₀ s = none := (Finset.mem_filter.mp he₀).2
          rw [Finset.sum_image fun q₁ _ q₂ _ he => by
            have := congrFun he s
            simp only [Function.update_self, Option.some.injEq, Sum.inl.injEq, LC.Lab2.ord.injEq] at this
            exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)]
          simp_rw [Fintype.sum_prod_type]
          refine (Finset.sum_congr rfl fun f _ => Finset.sum_comm).trans
            (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun u' _ => ?_)
          let f_ω (au : TC.Dat k × TC.Dat k) := emb h' d' m b₁ b₂ au.1 f au.2 v e₀
          have hsub_ω : ∑ ω, star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) *
                (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat))
                  (emb h' d' m b₁ b₂ a' f u' v e₀) ω * z ω) =
              ∑ ω ∈ Finset.univ.image f_ω, star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) *
                (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat))
                  (emb h' d' m b₁ b₂ a' f u' v e₀) ω * z ω) :=
            (Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot => by
              rcases ω with ⟨x, r, e⟩
              rw [liftRunRE_apply]
              by_cases hx : (S.lvl TC.Path.zero h' d', m) = x
              · rw [if_pos hx, op2_env_ref_slotIn_ord_entry s (J_mat * J_mat) (b₁, a', b₂) r _ e f u' v (by simp)]
                dsimp only
                rw [Function.update_idem]
                by_cases hr : b₁ = r.1 ∧ b₂ = r.2.2 ∧ Function.update e₀ s none = Function.update e s none
                · rw [if_pos hr]
                  cases he_s : e s with
                  | none => simp
                  | some lab =>
                    rcases lab with l | l <;> (try cases l) <;> try simp
                    rename_i f₁ u₁ v₁
                    by_cases hfv : f₁ = f ∧ v₁ = v
                    · rcases hfv with ⟨rfl, rfl⟩
                      exfalso; apply hnot
                      refine Finset.mem_image.2 ⟨(r.2.1, u₁), Finset.mem_univ _, ?_⟩
                      dsimp only [f_ω, emb]
                      refine Prod.ext hx (Prod.ext (Prod.ext hr.1 (Prod.ext rfl hr.2.1))
                        (funext fun j => ?_))
                      by_cases hj : j = s
                      · subst hj; simp [f_ω, emb, he_s]
                      · have := congrFun hr.2.2 j
                        simpa [f_ω, emb, Function.update_of_ne hj] using this
                    · exact fun hf hv => (hfv ⟨hf, hv⟩).elim
                · rw [if_neg hr, zero_mul, mul_zero]
              · rw [if_neg hx, zero_mul, mul_zero]).symm
          have heq_ω : ∑ ω, star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) *
                (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat))
                  (emb h' d' m b₁ b₂ a' f u' v e₀) ω * z ω) =
              ∑ a : TC.Dat k, ∑ u : TC.Dat k,
                star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) * (J_mat * J_mat) (a', u') (a, u) *
                  z (emb h' d' m b₁ b₂ a f u v e₀) := by
            have hinj_ω : Set.InjOn f_ω ((Finset.univ : Finset (TC.Dat k × TC.Dat k)) : Set _) := by
              rintro ⟨a₁, u₁⟩ _ ⟨a₂, u₂⟩ _ he
              have hre := (Prod.mk.inj he).2
              have h1 : a₁ = a₂ := congrArg (fun r => r.2.1) (Prod.mk.inj hre).1
              have h2 := congrFun (Prod.mk.inj hre).2 s
              simp only [f_ω, emb, Function.update_self, Option.some.injEq, Sum.inl.injEq,
                LC.Lab2.ord.injEq] at h2
              exact Prod.ext h1 h2.2.1
            rw [hsub_ω, Finset.sum_image hinj_ω]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
            rw [liftRunRE_apply, if_pos rfl,
              op2_env_ref_slotIn_ord_entry s (J_mat * J_mat) (b₁, a', b₂) (b₁, a, b₂)
                _ _ f u' v (by simp)]
            simp [f_ω, emb, Function.update_idem, he0, mul_assoc]
          simpa only [Fintype.sum_prod_type, emb] using heq_ω
        refine (Finset.sum_congr rfl fun b₁ _ => (Fintype.sum_prod_type _).trans
          (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b₂ _ => hinner b₁ a' b₂)).trans ?_
        calc ∑ b₁, ∑ a', ∑ b₂, ∑ e₀ ∈ E0, ∑ f, ∑ v, ∑ u', ∑ a, ∑ u, _
            = ∑ b₁, ∑ b₂, ∑ a', ∑ e₀ ∈ E0, ∑ f, ∑ v, ∑ u', ∑ a, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₁, ∑ b₂, ∑ e₀ ∈ E0, ∑ a', ∑ f, ∑ v, ∑ u', ∑ a, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₁, ∑ b₂, ∑ f, ∑ e₀ ∈ E0, ∑ a', ∑ v, ∑ u', ∑ a, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          _ = ∑ b₁, ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      have hre_all : ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem,
          ∑ re' : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ∑ ω,
            star (z ((S.lvl .zero h' d', m), re')) *
              (liftRunRE P (ℛ_re.op2 .ref (.slotIn s) (J_mat * J_mat)) ((S.lvl .zero h' d', m), re') ω * z ω) =
        ∑ h' : Fin 2, ∑ d' : TC.Dat k, ∑ m : P.Mem,
          ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ e₀ ∈ E0,
            ∑ a' : TC.Dat k, ∑ u' : TC.Dat k, ∑ a : TC.Dat k, ∑ u : TC.Dat k,
              star (z (emb h' d' m b₁ b₂ a' f u' v e₀)) * (J_mat * J_mat) (a', u') (a, u) *
                z (emb h' d' m b₁ b₂ a f u v e₀) :=
        Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun d' _ =>
          Finset.sum_congr rfl fun m _ => hre_e h' d' m
      rw [hre_all]
      calc _ = ∑ h', ∑ m, ∑ d', ∑ b₁, ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ h', ∑ d', ∑ b₁, ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ := Finset.sum_comm
        _ = ∑ m, ∑ h', ∑ b₁, ∑ d', ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ b₁, ∑ h', ∑ d', ∑ b₂, ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ b₁, ∑ h', ∑ b₂, ∑ d', ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m, ∑ b₁, ∑ b₂, ∑ h', ∑ d', ∑ f, ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            calc _ = ∑ f, ∑ d', ∑ v, ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ := Finset.sum_comm
              _ = ∑ f, ∑ v, ∑ d', ∑ e₀ ∈ E0, ∑ a', ∑ u', ∑ a, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_; rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_; rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_; rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_; rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_; rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_; rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₀ he₀ => hslice m b₁ b₂ h' f v e₀ he₀
  rw [hLHS_val, hRHS_val,
    show ∀ a : ℝ, (576 / (4 : ℝ) ^ k) * ((2 : ℝ)⁻¹ * a) = (2 : ℝ)⁻¹ * ((576 / (4 : ℝ) ^ k) * a) from fun _ => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b₂ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h' _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun f _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e₀ _ => hM_le _

private theorem quad_conj_eq {α : Type*} [Fintype α]
    (A B : CMatrix α) (v : α → ℂ) (hA : Aᴴ = A) :
    star v ⬝ᵥ ((A * B * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)) := by
  have h1 : ∀ w : α → ℂ, star v ⬝ᵥ (A *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w := fun w => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := by
      have := congrFun (congrFun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [show star (A i j) = A j i by rw [← hij, star_star]]; ring
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]

private theorem quad_self_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) (v : α → ℂ) (hA : Aᴴ = A) :
    star v ⬝ᵥ ((A * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  simpa only [Matrix.mul_one, Matrix.one_mulVec] using quad_conj_eq A 1 v hA

set_option maxHeartbeats 2500000 in
private theorem weighted_bell_zeta_hfib_quad (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {p : ℝ} (θ : LC.Theta2 k)
    (hA : (LC.boxA2 S p 0 0 0 θ)ᴴ * LC.boxA2 S p 0 0 0 θ = 1)
    (hB : (LC.boxB2 S θ)ᴴ * LC.boxB2 S θ = 1)
    {t s : Fin P.L} (r₀ : SampleSeq P.L des)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hvec_eq : ∀ r, (∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) →
      zetaSample P (LC.Ref k) S des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false) t r =
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) r ((s : ℕ) + 1)
            (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
              (envRegOp s (regKraus des none) *ᵥ (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s *ᵥ w₀))) P.L)
    (hbl_u : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none →
      (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
        (envRegOp s (regKraus des none) *ᵥ (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s *ᵥ w₀))) ω = 0)
    (Z : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hZ : SuppLERE (s : ℕ) Z) :
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let ψ := LC.basisInput S false
    let o_re := envRegOpRE (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp false 1)
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp (k := k) false 1)
    let Ss := LC.slotOp P (LC.Ref k) VA VB s
    (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
      (star (zetaSample P (LC.Ref k) S des VA VB ψ t r) ⬝ᵥ
        (liftRE P (o_re * Z * o_re) *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)).re) =
    2⁻¹ * (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ (liftRunRE P Z *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re := by
  intro VA VB ψ o_re o_run Ss
  let u := LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
    (envRegOp s (regKraus des none) *ᵥ (Ss *ᵥ w₀))
  have ho_supp : SuppLERE (s : ℕ) o_re := suppLERE_envRegOpRE s _
  let X := o_re * Z * o_re
  have hX_s : SuppLERE (s : ℕ) X := suppLERE_mul (suppLERE_mul ho_supp hZ) ho_supp
  have h1 : ∀ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
      (star (zetaSample P (LC.Ref k) S des VA VB ψ t r) ⬝ᵥ
        (liftRE P X *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)).re =
      (star (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r ((s : ℕ) + 1) u P.L) ⬝ᵥ
        (liftRE P X *ᵥ (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r ((s : ℕ) + 1) u P.L))).re := fun r hr => by
    rw [hvec_eq r (Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl h1, ← Complex.re_sum]
  have htail := sum_fiber_tail_inner P des VA VB hA hB r₀ ((s : ℕ) + 1) s.isLt
    u u hbl_u hbl_u 1 X
    (fun _ _ => suppLERE_one _) (fun _ ht => suppLERE_mono (by omega) hX_s)
    (fun _ _ _ => by rw [liftRunRE_one_eq]; exact Commute.one_left _)
    (fun j hj M => suppLERE_commute_envRegOp_gt P (by omega) hX_s M)
    (fun _ _ => by rw [liftRunRE_one_eq]; exact Commute.one_left _)
    (fun j hj => suppLERE_commute_slotOp_gt P VA VB (by omega) hX_s)
  simp only [liftRE_one_eq, liftRunRE_one_eq, Matrix.one_mulVec] at htail
  rw [htail]; dsimp only [u]
  have hmid_c : (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ * liftRunRE P X *
      LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s = liftRunRE P X := by
    rw [Matrix.mul_assoc, (liftRunRE_commute_midOp P X s).eq, ← Matrix.mul_assoc,
      LC.midOp_isometry, Matrix.one_mul]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec _ ((LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s)ᴴ * liftRunRE P X)
      (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s),
    hmid_c]
  have hdiag_o : ordPairOp (k := k) false 1 * regKraus des none =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp false 1 := by
    ext c' c; simp only [regKraus, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      ordPairOp_apply]
    cases ordPart c' <;> cases ordPart c <;> simp [mul_comm]
  have hdiag_lo : (regKraus des none)ᴴ * ordPairOp (k := k) false 1 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ordPairOp false 1 := by
    ext c' c; simp only [regKraus, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, ordPairOp_apply, Pi.star_apply]
    cases ordPart c' <;> cases ordPart c <;> simp [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have h2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hX_reg : (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none))ᴴ *
      liftRunRE P X * envRegOp s (regKraus des none) = (2 : ℂ)⁻¹ • liftRunRE P X := by
    have hX_eq : liftRunRE P X = envRegOp s (ordPairOp false 1) * liftRunRE P Z * envRegOp s (ordPairOp false 1) := by
      simp only [X, o_re, liftRunRE_mul_eq, liftRun_envRegOpRE]
    rw [hX_eq, envRegOp_conjTranspose]
    calc envRegOp s (regKraus des none)ᴴ *
            (envRegOp s (ordPairOp false 1) * liftRunRE P Z * envRegOp s (ordPairOp false 1)) *
            envRegOp s (regKraus des none)
        = (envRegOp s (regKraus des none)ᴴ * envRegOp s (ordPairOp false 1)) * liftRunRE P Z *
            (envRegOp s (ordPairOp false 1) * envRegOp s (regKraus des none)) := by
              simp only [Matrix.mul_assoc]
      _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • envRegOp s (ordPairOp false 1)) * liftRunRE P Z *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • envRegOp s (ordPairOp false 1)) := by
              have hesm : ∀ (c : ℂ) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                  envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (c • M) = c • envRegOp s M :=
                fun c M => by ext ω' ω; simp [envRegOp_apply, Matrix.smul_apply]
              rw [← envRegOp_mul, ← envRegOp_mul, hdiag_lo, hdiag_o, hesm]
      _ = (2 : ℂ)⁻¹ • (envRegOp s (ordPairOp false 1) * liftRunRE P Z * envRegOp s (ordPairOp false 1)) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2inv]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    show (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (regKraus des none))ᴴ * liftRunRE P X *
        envRegOp s (regKraus des none) = (2 : ℂ)⁻¹ • liftRunRE P X from hX_reg,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  congr 1
  have ho_run_h : (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) s (ordPairOp (k := k) false 1))ᴴ =
      envRegOp s (ordPairOp false 1) := by
    rw [envRegOp_conjTranspose, ordPairOp_one_eq_diagonal false, Matrix.diagonal_conjTranspose]
    apply congrArg (envRegOp s); apply congrArg Matrix.diagonal; funext x; rw [Pi.star_apply]
    cases ordPart x with
    | none => exact star_zero _
    | some q => rcases q with ⟨sb, _, _, _⟩; cases sb <;> [exact star_one _; exact star_zero _]
  have hX_eq : liftRunRE P X = envRegOp s (ordPairOp false 1) * liftRunRE P Z * envRegOp s (ordPairOp false 1) := by
    simp only [X, o_re, liftRunRE_mul_eq, liftRun_envRegOpRE]
  exact congrArg Complex.re (by
    rw [hX_eq]
    exact quad_conj_eq o_run (liftRunRE P Z) (Ss *ᵥ w₀) ho_run_h)

private theorem weighted_bell_zeta_hbl_u (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k))
    (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (t s : Fin P.L) (r₀ : SampleSeq P.L des) :
    let ops := preInsSlotOps P (LC.Ref k) VA VB t (zetaInsOp P S)
    let w₀ := LC.historyWith P (fun j => envRegOp j (regKraus des (r₀ j)) * ops j) ψ s
    let Ss := LC.slotOp P (LC.Ref k) VA VB s
    let u := LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
      (envRegOp s (regKraus des none) *ᵥ (Ss *ᵥ w₀))
    ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → ∀ ω, ω.2.2 j ≠ none → u ω = 0 := by
  intro ops w₀ Ss u j hj ⟨y, rf, κ⟩ hω
  have hne : j ≠ s := fun he => by have := congrArg Fin.val he; omega
  dsimp only [u]; rw [LC.midOp_mulVec_apply]
  refine Finset.sum_eq_zero fun y' _ => ?_
  have h1 : (envRegOp s (regKraus des none) *ᵥ (Ss *ᵥ w₀)) (y', rf, κ) = 0 := by
    simp only [Matrix.mulVec, dotProduct, envRegOp_apply]
    refine Finset.sum_eq_zero fun ω1 _ => ?_
    split_ifs with hcond
    · have hκ1 : ω1.2.2 j = κ j := by
        have := congrFun hcond.2.2 j; simpa [Function.update_of_ne hne] using this.symm
      have h2 : ∑ x, Ss ω1 x * w₀ x = 0 := by
        change (Ss *ᵥ w₀) ω1 = 0
        simp only [Matrix.mulVec, dotProduct, Ss, LC.slotOp_apply]
        refine Finset.sum_eq_zero fun ω2 _ => ?_
        split_ifs with hc2
        · have hκ2 : ω2.2.2 j = ω1.2.2 j := by
            have := congrFun hc2.2.2 j; simpa [Function.update_of_ne hne] using this.symm
          have h3 : w₀ ω2 = 0 := historyWith_blank P _ (fun j₁ i₁ hji ω' ω h0 => by
            have hne1 : i₁ ≠ j₁ := fun he => by have := congrArg Fin.val he; omega
            by_contra hneq; apply h0
            dsimp only [ops, preInsSlotOps]; split_ifs
            · simp only [Matrix.mul_apply, envRegOp_apply, LC.slotOp_apply,
                Matrix.kroneckerMap_apply, Matrix.one_apply]
              refine Finset.sum_eq_zero fun ωa _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_eq_zero fun ωb _ => ?_
              split_ifs with h1 h2 h3
              · exfalso; apply hneq
                have e1 := congrFun h1.2.2 i₁; have e2 := congrFun h2.2.2 i₁
                simp only [Function.update_of_ne hne1] at e1 e2
                exact e1.trans (e2.trans (by rw [← congrArg Prod.snd h3]))
              all_goals simp
            · simp only [Matrix.mul_apply, envRegOp_apply, LC.slotOp_apply]
              refine Finset.sum_eq_zero fun ωa _ => ?_
              split_ifs with h1 h2
              · exfalso; apply hneq
                have e1 := congrFun h1.2.2 i₁; have e2 := congrFun h2.2.2 i₁
                simp only [Function.update_of_ne hne1] at e1 e2
                exact e1.trans e2
              all_goals simp) ψ s j (by omega) ω2 (by rw [hκ2, hκ1]; exact hω)
          rw [h3, mul_zero]
        · simp
      rw [h2, mul_zero]
    · simp
  rw [h1, mul_zero]

private theorem weighted_bell_zeta_cross (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {p : ℝ} (θ : LC.Theta2 k) {s : Fin P.L} (hs : P.pattern s = false)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (M : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) :
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp (k := k) false 1)
    let VB := LC.boxB2 S θ
    let Ss := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) VB s
    let P0 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let P1 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
        (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let v₀ := o_run *ᵥ (Ss *ᵥ (P0 *ᵥ w₀))
    let v₁ := o_run *ᵥ (Ss *ᵥ (P1 *ᵥ w₀))
    star (v₀ + v₁) ⬝ᵥ (liftRunRE P M *ᵥ (v₀ + v₁)) =
      star v₀ ⬝ᵥ (liftRunRE P M *ᵥ v₀) + star v₁ ⬝ᵥ (liftRunRE P M *ᵥ v₁) := by
  intro o_run VB Ss P0 P1 v₀ v₁
  have h01 : star v₀ ⬝ᵥ (liftRunRE P M *ᵥ v₁) = 0 := by
    dsimp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun ω _ => ?_
    rw [liftRunRE_apply]; split_ifs with hx
    · by_cases h1 : ∃ h' d', ω'.1.1 = S.lvl .one h' d'
      · rcases h1 with ⟨h', d', he1⟩
        have hv1_0 : v₁ ω = 0 := by
          dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀]
          cases ω.2.2 s with
          | none => rfl
          | some lab =>
            rcases lab with l | l
            · cases l with
              | ord _ _ _ =>
                exact Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun d'' _ =>
                  if_neg fun he => by
                    have := (S.lvl_inj.1 (he1.symm.trans ((congrArg Prod.fst hx).trans he))).1
                    cases this
              | mark _ _ _ => rfl | bot => rfl | unused => rfl
            · rfl
        rw [hv1_0, mul_zero, mul_zero]
      · have hv0_0 : v₀ ω' = 0 := by
          dsimp only [v₀]
          rw [oRun_slotA_P0_mulVec P S p VB θ hs w₀]
          cases ω'.2.2 s with
          | none => rfl
          | some lab =>
            rcases lab with l | l
            · cases l with
              | ord _ _ _ =>
                exact Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun d' _ =>
                  if_neg fun he => h1 ⟨h', d', he⟩
              | mark _ _ _ => rfl | bot => rfl | unused => rfl
            · rfl
        rw [hv0_0, star_zero, zero_mul]
    · rw [zero_mul, mul_zero]
  have h10 : star v₁ ⬝ᵥ (liftRunRE P M *ᵥ v₀) = 0 := by
    dsimp only [dotProduct, Pi.star_apply, Matrix.mulVec]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun ω _ => ?_
    rw [liftRunRE_apply]; split_ifs with hx
    · by_cases h1 : ∃ h' d', ω'.1.1 = S.lvl .zero h' d'
      · rcases h1 with ⟨h', d', he1⟩
        have hv0_0 : v₀ ω = 0 := by
          dsimp only [v₀]
          rw [oRun_slotA_P0_mulVec P S p VB θ hs w₀]
          cases ω.2.2 s with
          | none => rfl
          | some lab =>
            rcases lab with l | l
            · cases l with
              | ord _ _ _ =>
                exact Finset.sum_eq_zero fun h'' _ => Finset.sum_eq_zero fun d'' _ =>
                  if_neg fun he => by
                    have := (S.lvl_inj.1 (he1.symm.trans ((congrArg Prod.fst hx).trans he))).1
                    cases this
              | mark _ _ _ => rfl | bot => rfl | unused => rfl
            · rfl
        rw [hv0_0, mul_zero, mul_zero]
      · have hv1_0 : v₁ ω' = 0 := by
          dsimp only [v₁]; rw [oRun_slotA_P1_mulVec P S p VB θ hs w₀]
          cases ω'.2.2 s with
          | none => rfl
          | some lab =>
            rcases lab with l | l
            · cases l with
              | ord _ _ _ =>
                exact Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun d' _ =>
                  if_neg fun he => h1 ⟨h', d', he⟩
              | mark _ _ _ => rfl | bot => rfl | unused => rfl
            · rfl
        rw [hv1_0, star_zero, zero_mul]
    · rw [zero_mul, mul_zero]
  rw [Matrix.mulVec_add, star_add, dotProduct_add, add_dotProduct, add_dotProduct,
    h01, h10]; ring

private theorem weighted_bell_zeta_E_nn (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {t s : Fin P.L} (hst : s ≠ t) (R : CMatrix (TC.Dat k)) (hR_h : R.IsHermitian)
    (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ_re := uvRefEnvRegs P.L k
    let E_re := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut t) (.slotOut s) *
      ℛ_re.op1 (.slotOut s) R
    0 ≤ (star v ⬝ᵥ (liftRunRE P E_re *ᵥ v)).re := by
  intro ℛ_re E_re
  have hE_psd : (liftRunRE P E_re).PosSemidef := by
    have hne : (TC.Addr.slotOut t : TC.Addr P.L) ≠ .slotOut s :=
      fun h => hst (TC.Addr.slotOut.inj h).symm
    let half_re := ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k)) * ℛ_re.op1 (.slotOut s) R
    have hK_h : (ℛ_re.op1 (.slotOut s) R)ᴴ = ℛ_re.op1 (.slotOut s) R := by
      rw [TC.Regs.op1_conjTranspose, hR_h.eq]
    have hE_fac : E_re = half_reᴴ * half_re := by
      dsimp only [E_re, half_re, TC.Regs.bellAt]
      have h1 : (ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k)))ᴴ *
          ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k)) =
          ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k)) := by
        rw [TC.Regs.op2_conjTranspose ℛ_re hne, ← TC.Regs.op2_mul ℛ_re hne,
          LC.bellProj_isHermitian.eq, LC.bellProj_mul_self]
      calc ℛ_re.op1 (.slotOut s) R * ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k)) *
              ℛ_re.op1 (.slotOut s) R
          = ℛ_re.op1 (.slotOut s) R *
              ((ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k)))ᴴ *
                ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k))) *
              ℛ_re.op1 (.slotOut s) R := by rw [h1]
        _ = half_reᴴ * half_re := by
              dsimp only [half_re]; rw [Matrix.conjTranspose_mul, hK_h]
              simp only [Matrix.mul_assoc]
    have hL_fac : liftRunRE P E_re = (liftRunRE P half_re)ᴴ * liftRunRE P half_re := by
      rw [hE_fac, liftRunRE_mul_eq]
      congr 1; simp [liftRunRE, Matrix.conjTranspose_kronecker]
    rw [hL_fac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact (Complex.nonneg_iff.1 (hE_psd.dotProduct_mulVec_nonneg v)).1

private theorem weighted_bell_zeta_J_herm (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (s : Fin P.L) (Cu_s : CMatrix (TC.Dat k)) (hCu_h : Cu_s.IsHermitian) :
    let ℛ_re := uvRefEnvRegs P.L k
    let J_mat : CMatrix (TC.Dat k × TC.Dat k) := (calibScalar Cu_s : ℂ) •
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s) *
        (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s))
    let J_re := ℛ_re.op2 .ref (.slotIn s) J_mat
    J_reᴴ = J_re := by
  intro ℛ_re J_mat J_re
  have hKH : ((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s)ᴴ = (1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hCu_h.eq]
  have hB : (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • (1 : CMatrix (TC.Dat k × TC.Dat k)))ᴴ =
      LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1 := by
    rw [Matrix.conjTranspose_sub, LC.bellProj_isHermitian.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_inv₀, show star (4 ^ k : ℂ) = (4 ^ k : ℂ) by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal]]
  rw [show J_re = ℛ_re.op2 .ref (.slotIn s) J_mat from rfl,
    TC.Regs.op2_conjTranspose ℛ_re (by simp)]
  congr 1
  simp only [J_mat, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hKH, hB,
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]

private theorem weighted_bell_zeta_hp0 (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k)
    {t s : Fin P.L} (hs : P.pattern s = false) (hst : s ≠ t)
    (R : CMatrix (TC.Dat k)) (hR_h : R.IsHermitian) (hR_n : ‖R‖ ≤ 5 / 2)
    (J_mat : CMatrix (TC.Dat k × TC.Dat k)) (hJ_re_h : ((uvRefEnvRegs P.L k).op2 .ref (.slotIn s) J_mat)ᴴ = (uvRefEnvRegs P.L k).op2 .ref (.slotIn s) J_mat)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ_re := uvRefEnvRegs P.L k
    let J_re := ℛ_re.op2 .ref (.slotIn s) J_mat
    let E_re := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut t) (.slotOut s) * ℛ_re.op1 (.slotOut s) R
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp (k := k) false 1)
    let Ss := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s
    let P0 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let v₀ := o_run *ᵥ (Ss *ᵥ (P0 *ᵥ w₀))
    (star v₀ ⬝ᵥ (liftRunRE P (J_re * E_re * J_re) *ᵥ v₀)).re ≤
      (25 / (4 * (4 : ℝ) ^ k)) * (star v₀ ⬝ᵥ (liftRunRE P (J_re * J_re) *ᵥ v₀)).re := by
  intro ℛ_re J_re E_re o_run Ss P0 v₀
  let E_re' := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut s) (.slotOut t) * ℛ_re.op1 (.slotOut s) R
  have hE_eq' : E_re = E_re' := by
    dsimp only [E_re, E_re']; congr 2
    rw [TC.Regs.bellAt, TC.Regs.bellAt, TC.Regs.op2_swap ℛ_re (fun h => hst (TC.Addr.slotOut.inj h))]
    congr 1; ext ⟨a', b'⟩ ⟨a, b⟩; simp [Matrix.submatrix_apply, LC.bellProj_apply, eq_comm]
  have hJh : (liftRunRE P J_re)ᴴ = liftRunRE P J_re := by
    rw [show (liftRunRE P J_re)ᴴ = liftRunRE P J_reᴴ by simp [liftRunRE, Matrix.conjTranspose_kronecker], hJ_re_h]
  have hL : star v₀ ⬝ᵥ (liftRunRE P (J_re * E_re * J_re) *ᵥ v₀) =
      star (liftRunRE P J_re *ᵥ v₀) ⬝ᵥ (liftRunRE P E_re' *ᵥ (liftRunRE P J_re *ᵥ v₀)) := by
    rw [hE_eq', liftRunRE_mul_eq, liftRunRE_mul_eq]
    exact quad_conj_eq (liftRunRE P J_re) (liftRunRE P E_re') v₀ hJh
  have hR : (star v₀ ⬝ᵥ (liftRunRE P (J_re * J_re) *ᵥ v₀)).re = ∑ ω, ‖(liftRunRE P J_re *ᵥ v₀) ω‖ ^ 2 := by
    have hRR : star v₀ ⬝ᵥ (liftRunRE P (J_re * J_re) *ᵥ v₀) =
        star (liftRunRE P J_re *ᵥ v₀) ⬝ᵥ (liftRunRE P J_re *ᵥ v₀) := by
      rw [liftRunRE_mul_eq]; exact quad_self_eq (liftRunRE P J_re) v₀ hJh
    rw [hRR]; dsimp only [dotProduct]; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun ω _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact (congrArg Complex.re hL).le.trans
    ((path0_Est_J_le_J P S hp θ hs hst R hR_h hR_n J_mat w₀).trans_eq (congrArg _ hR.symm))

private theorem weighted_bell_zeta_hp1 (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {p : ℝ} (θ : LC.Theta2 k)
    {t s : Fin P.L} (hs : P.pattern s = false) (hst : s ≠ t)
    (R Cu_s : CMatrix (TC.Dat k)) (hR_h : R.IsHermitian)
    (hCu_h : Cu_s.IsHermitian) (hCu_n : ‖Cu_s‖ ≤ 2)
    (hc0 : 0 ≤ calibScalar Cu_s) (hc3 : calibScalar Cu_s ≤ 3)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ_re := uvRefEnvRegs P.L k
    let J_mat : CMatrix (TC.Dat k × TC.Dat k) := (calibScalar Cu_s : ℂ) •
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s) *
        (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s))
    let J_re := ℛ_re.op2 .ref (.slotIn s) J_mat
    let E_re := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut t) (.slotOut s) * ℛ_re.op1 (.slotOut s) R
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp (k := k) false 1)
    let Ss := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s
    let P1 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      (S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    let v₁ := o_run *ᵥ (Ss *ᵥ (P1 *ᵥ w₀))
    (star v₁ ⬝ᵥ (liftRunRE P (J_re * E_re * J_re) *ᵥ v₁)).re ≤
      (576 / (4 : ℝ) ^ k) * (star v₁ ⬝ᵥ (liftRunRE P E_re *ᵥ v₁)).re := by
  intro ℛ_re J_mat J_re E_re o_run Ss P1 v₁
  have hJ_re_h : J_reᴴ = J_re := weighted_bell_zeta_J_herm P s Cu_s hCu_h
  have hJh : (liftRunRE P J_re)ᴴ = liftRunRE P J_re := by
    rw [show (liftRunRE P J_re)ᴴ = liftRunRE P J_reᴴ by simp [liftRunRE, Matrix.conjTranspose_kronecker], hJ_re_h]
  have hL : star v₁ ⬝ᵥ (liftRunRE P (J_re * E_re * J_re) *ᵥ v₁) =
      star (liftRunRE P J_re *ᵥ v₁) ⬝ᵥ (liftRunRE P E_re *ᵥ (liftRunRE P J_re *ᵥ v₁)) := by
    rw [liftRunRE_mul_eq, liftRunRE_mul_eq]
    exact quad_conj_eq (liftRunRE P J_re) (liftRunRE P E_re) v₁ hJh
  exact (congrArg Complex.re hL).le.trans
    (path1_Est_J_le_E P S θ hs hst R Cu_s hR_h hCu_h hCu_n hc0 hc3 w₀)

private theorem weighted_bell_zeta_J_nn (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (J_re : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) (hJ_re_h : J_reᴴ = J_re)
    (v : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    0 ≤ (star v ⬝ᵥ (liftRunRE P (J_re * J_re) *ᵥ v)).re := by
  have hJh : (liftRunRE P J_re)ᴴ = liftRunRE P J_re := by
    rw [show (liftRunRE P J_re)ᴴ = liftRunRE P J_reᴴ by simp [liftRunRE, Matrix.conjTranspose_kronecker], hJ_re_h]
  have hRR : star v ⬝ᵥ (liftRunRE P (J_re * J_re) *ᵥ v) =
      star (liftRunRE P J_re *ᵥ v) ⬝ᵥ (liftRunRE P J_re *ᵥ v) := by
    rw [liftRunRE_mul_eq]; exact quad_self_eq (liftRunRE P J_re) v hJh
  rw [hRR]; dsimp only [dotProduct]; rw [Complex.re_sum]
  exact Finset.sum_nonneg fun ω _ => by
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

private theorem add_quad_le {a0 a1 b0 b1 c0 c1 α β : ℝ}
    (h0 : a0 ≤ α * b0) (h1 : a1 ≤ β * c1) (hb1 : 0 ≤ b1) (hc0 : 0 ≤ c0) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    a0 + a1 ≤ α * (b0 + b1) + β * (c0 + c1) := by nlinarith

private theorem weighted_bell_zeta_fiber_core (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k)
    {t s : Fin P.L} (hs : P.pattern s = false) (hst : s ≠ t)
    (R Cu_s : CMatrix (TC.Dat k)) (hR_h : R.IsHermitian) (hR_n : ‖R‖ ≤ 5 / 2)
    (hCu_h : Cu_s.IsHermitian) (hCu_n : ‖Cu_s‖ ≤ 2)
    (hc0 : 0 ≤ calibScalar Cu_s) (hc3 : calibScalar Cu_s ≤ 3)
    (w₀ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ_re := uvRefEnvRegs P.L k
    let J_mat : CMatrix (TC.Dat k × TC.Dat k) := (calibScalar Cu_s : ℂ) •
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s) *
        (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s))
    let J_re := ℛ_re.op2 .ref (.slotIn s) J_mat
    let E_re := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut t) (.slotOut s) *
      ℛ_re.op1 (.slotOut s) R
    let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp (k := k) false 1)
    let Ss := LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) s
    (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ
      (liftRunRE P (J_re * E_re * J_re) *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re ≤
    (25 / (4 * (4 : ℝ) ^ k)) *
        (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ
          (liftRunRE P (J_re * J_re) *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re +
      (576 / (4 : ℝ) ^ k) *
        (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ
          (liftRunRE P E_re *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re := by
  intro ℛ_re J_mat J_re E_re o_run Ss
  have hJ_re_h : J_reᴴ = J_re := weighted_bell_zeta_J_herm P s Cu_s hCu_h
  have hdecomp := oRun_slotA_eq_add_P0_P1 P S p (LC.boxB2 S θ) θ hs w₀
  have hcr : ∀ M, (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ (liftRunRE P M *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re =
      (star (o_run *ᵥ (Ss *ᵥ (((S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix _)) *ᵥ w₀))) ⬝ᵥ
        (liftRunRE P M *ᵥ (o_run *ᵥ (Ss *ᵥ (((S.pathProj .zero ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix _)) *ᵥ w₀))))).re +
      (star (o_run *ᵥ (Ss *ᵥ (((S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix _)) *ᵥ w₀))) ⬝ᵥ
        (liftRunRE P M *ᵥ (o_run *ᵥ (Ss *ᵥ (((S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ (1 : CMatrix _)) *ᵥ w₀))))).re :=
    fun M => by
      rw [hdecomp, weighted_bell_zeta_cross P S θ hs w₀ M, Complex.add_re]
  rw [hcr (J_re * E_re * J_re), hcr (J_re * J_re), hcr E_re]
  exact add_quad_le
    (weighted_bell_zeta_hp0 P S hp θ hs hst R hR_h hR_n J_mat hJ_re_h w₀)
    (weighted_bell_zeta_hp1 P S (p := p) θ hs hst R Cu_s hR_h hCu_h hCu_n hc0 hc3 w₀)
    (weighted_bell_zeta_J_nn P J_re hJ_re_h _)
    (weighted_bell_zeta_E_nn P hst R hR_h _)
    (by positivity) (by positivity)

set_option maxHeartbeats 2000000 in
private theorem weighted_bell_zeta_fiber_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hlam : cs.lam ≤ 1 / 1024) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k)
    (hlam0 : 0 < cs.lam) (hlam8 : cs.lam ≤ 1 / 8)
    (hL : P.L ≤ 2 * HP.m)
    (hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k)
    (hA : (LC.boxA2 S p 0 0 0 θ)ᴴ * LC.boxA2 S p 0 0 0 θ = 1)
    (hB : (LC.boxB2 S θ)ᴴ * LC.boxB2 S θ = 1)
    {t s : Fin P.L} (ht : P.pattern t = true) (hs : P.pattern s = false)
    (hts : (t : ℕ) < s) (hst : s ≠ t)
    (hEst_sym : ∀ r, EstSample (uvOutRegs P S) des P.pattern HP.a s t r =
      (uvOutRegs P S).op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
        (uvOutRegs P S).bellAt (.slotOut t) (.slotOut s) *
        (uvOutRegs P S).op1 (.slotOut s) (Rv des P.pattern HP.a s r)) :
    let ℛ := uvOutRegs P S
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let ψ := LC.basisInput S false
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
      (star (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
          (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)) ⬝ᵥ
        (EstSample ℛ des P.pattern HP.a s t r *ᵥ
          (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)))).re ≤
    (25 / (4 * (4 : ℝ) ^ k)) *
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖(Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)) ω‖ ^ 2 +
      (576 / (4 : ℝ) ^ k) *
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r) ⬝ᵥ
            ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
                ℛ.bellAt (.slotOut t) (.slotOut s) *
                ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)) *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))).re := by
  intro ℛ VA VB ψ
  let ℛ_re := uvRefEnvRegs P.L k
  let ops := preInsSlotOps P (LC.Ref k) VA VB t (zetaInsOp P S)
  let pref : SampleSeq P.L des → SampleSeq P.L des :=
    fun r j => if (j : ℕ) < (s : ℕ) + 1 then r j else none
  let S_pref := (Finset.univ.filter (fun r : SampleSeq P.L des => r s = none)).image pref
  have hpart : Finset.univ.filter (fun r : SampleSeq P.L des => r s = none) =
      S_pref.biUnion fun r₀ => Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      S_pref, Finset.mem_image]
    constructor
    · intro hrs
      exact ⟨pref r, ⟨r, hrs, rfl⟩, fun j hj => by dsimp only [pref]; rw [if_pos hj]⟩
    · rintro ⟨r₀, ⟨r', hr's, rfl⟩, hagr⟩
      simpa [pref, hr's] using hagr s (Nat.lt_succ_self _)
  have hdisj : Set.PairwiseDisjoint (S_pref : Set (SampleSeq P.L des)) fun r₀ =>
      Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) := by
    intro r₁ h1 r₂ h2 hne
    rcases Finset.mem_image.1 h1 with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨a₂, _, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]; intro r hr1 hr2
    apply hne; funext j; by_cases hj : (j : ℕ) < (s : ℕ) + 1
    · exact ((Finset.mem_filter.mp hr1).2 j hj).symm.trans ((Finset.mem_filter.mp hr2).2 j hj)
    · dsimp only [pref]; rw [if_neg hj, if_neg hj]
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r₀ hr₀_mem => ?_
  have hr₀_s : r₀ s = none := by
    rcases Finset.mem_image.1 hr₀_mem with ⟨a, ha, rfl⟩
    simpa [pref] using (Finset.mem_filter.mp ha).2
  let C := Cv des P.pattern HP.a s r₀
  let R := Rv des P.pattern HP.a s r₀
  let Cu_s := Cu des P.pattern HP.a s r₀
  let c := calibScalar Cu_s
  have hC_pd := Cv_posDef des P.pattern HP.a s r₀
  have hR_h : R.IsHermitian := by
    simp only [R, Rv, normWeight, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      hC_pd.isHermitian.eq, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hR_n : ‖R‖ ≤ 5 / 2 := (norm_Rv_le des P.pattern HP.a HP.a_pos.le hlam0.le hbd s r₀).trans (by linarith)
  have hCu_h : Cu_s.IsHermitian := (Cu_posDef des P.pattern HP.a s r₀).isHermitian
  have hCu_n : ‖Cu_s‖ ≤ 2 := norm_Cu_le des P.pattern HP.a s r₀
  have hc0 : 0 ≤ c := ci_nonneg des P.pattern HP.a s r₀
  have hc3 : c ≤ 3 := c_le des P.pattern HP.a HP.a_pos.le hlam0.le hlam8 hbd s r₀
  let J_mat : CMatrix (TC.Dat k × TC.Dat k) := (c : ℂ) •
    (((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s) *
      (LC.bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) * ((1 : CMatrix (TC.Dat k)) ⊗ₖ Cu_s))
  let J_re := ℛ_re.op2 .ref (.slotIn s) J_mat
  let E_re := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut t) (.slotOut s) *
    ℛ_re.op1 (.slotOut s) R
  let E_re' := ℛ_re.op1 (.slotOut s) R * ℛ_re.bellAt (.slotOut s) (.slotOut t) *
    ℛ_re.op1 (.slotOut s) R
  have hE_eq' : E_re = E_re' := by
    dsimp only [E_re, E_re']; congr 2
    rw [TC.Regs.bellAt, TC.Regs.bellAt,
      TC.Regs.op2_swap ℛ_re (fun h => hst (TC.Addr.slotOut.inj h))]
    congr 1; ext ⟨a', b'⟩ ⟨a, b⟩; simp [Matrix.submatrix_apply, LC.bellProj_apply, eq_comm]
  let o_re := envRegOpRE (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp false 1)
  let o_run := envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) s (ordPairOp (k := k) false 1)
  let w₀ := LC.historyWith P (fun j => envRegOp j (regKraus des (r₀ j)) * ops j) ψ s
  let Ss := LC.slotOp P (LC.Ref k) VA VB s
  let u := LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) s *ᵥ
    (envRegOp s (regKraus des none) *ᵥ (Ss *ᵥ w₀))
  have hcomm_ops : ∀ (j i : Fin P.L), (i : ℕ) < (j : ℕ) → ∀ M,
      Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k) i M) (ops j) := fun j i hij M => by
    have hne : i ≠ j := fun he => by have := congrArg Fin.val he; omega
    dsimp only [ops, preInsSlotOps]; split_ifs
    · refine (comm_envRegOp_slotOp_ne P VA VB hne M).mul_right ?_
      show envRegOp i M * (zetaInsOp P S ⊗ₖ 1) = (zetaInsOp P S ⊗ₖ 1) * envRegOp i M
      rw [← liftRun_envRegOpRE]; simp [liftRunRE, ← Matrix.mul_kronecker_mul]
    · exact comm_envRegOp_slotOp_ne P VA VB hne M
  have hvec_eq : ∀ r, (∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) →
      zetaSample P (LC.Ref k) S des VA VB ψ t r =
        LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          tailProp P des VA VB r ((s : ℕ) + 1) u P.L := fun r hr => by
    rw [zetaSample, devOut_finalWith_eq P des ops hcomm_ops ψ r]; congr 1
    rw [historyWith_eq_tailProp P des VA VB ops ψ r ((s : ℕ) + 1)
      (fun j hj => by simp [ops, preInsSlotOps, show j ≠ t from fun he => by
        have := congrArg Fin.val he; omega]) P.L s.isLt]
    congr 1; rw [LC.historyWith, dif_pos s.isLt]
    have hpref_h : LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ s = w₀ := by
      have : ∀ m : ℕ, m ≤ (s : ℕ) →
          LC.historyWith P (fun j => envRegOp j (regKraus des (r j)) * ops j) ψ m =
          LC.historyWith P (fun j => envRegOp j (regKraus des (r₀ j)) * ops j) ψ m := fun m hm => by
        induction m with
        | zero => simp [LC.historyWith_zero]
        | succ m ih =>
          have hlt : m < P.L := by omega
          rw [LC.historyWith, dif_pos hlt, LC.historyWith, dif_pos hlt,
            ih (by omega), hr ⟨m, hlt⟩ (by dsimp only; omega)]
      exact this s le_rfl
    rw [hpref_h, hr s (Nat.lt_succ_self _), hr₀_s]
    simp only [ops, preInsSlotOps, show s ≠ t from hst, ↓reduceIte, Fin.eta]
    dsimp only [u, Ss]; simp only [Matrix.mulVec_mulVec]
  have hbl_u := weighted_bell_zeta_hbl_u P S des VA VB ψ t s r₀
  have hJ_supp : SuppLERE (s : ℕ) J_re := by
    have hJ_eq : J_re = Ji ℛ_re des P.pattern HP.a s r₀ .ref := by
      dsimp only [J_re, J_mat, Cu_s, c, Ji, sampleJ]
      exact TC.Regs.op2_smul ℛ_re .ref (.slotIn s) _ _
    rw [hJ_eq]
    exact suppLERE_Ji P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a le_rfl r₀
  have hE_supp : SuppLERE (s : ℕ) E_re := by
    have hE_eq : E_re = EstSample ℛ_re des P.pattern HP.a s t r₀ := by
      dsimp only [E_re, R, Rv, EstSample, sampleE]
      rw [TC.Regs.bellAt_comm ℛ_re (fun h => hst (TC.Addr.slotOut.inj h))]
    rw [hE_eq]
    exact suppLERE_EstSample P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des P.pattern HP.a hst le_rfl hts.le r₀
  have ho_supp : SuppLERE (s : ℕ) o_re := suppLERE_envRegOpRE s _
  have ho_h : o_reᴴ = o_re := by
    dsimp only [o_re]
    rw [envRegOpRE_conjTranspose, ordPairOp_one_eq_diagonal false, Matrix.diagonal_conjTranspose]
    apply congrArg (envRegOpRE s); apply congrArg Matrix.diagonal; funext x; rw [Pi.star_apply]
    cases ordPart x with
    | none => exact star_zero _ | some q => rcases q with ⟨sb, _, _, _⟩; cases sb <;> [exact star_one _; exact star_zero _]
  have hJ_lift : ∀ r, (∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) →
      Ji ℛ des P.pattern HP.a s r .ref = liftRE P J_re := fun r hr => by
    rw [show Ji ℛ des P.pattern HP.a s r .ref = Ji ℛ des P.pattern HP.a s r₀ .ref from Ji_dependsBefore ℛ des P.pattern HP.a s .ref r r₀ fun j hj => hr j (by omega)]
    dsimp only [ℛ, uvOutRegs, ℛ_re, uvRefEnvRegs, liftRE, J_re, J_mat, Cu_s, c, Ji, sampleJ]
    rw [TC.Regs.cfg_op2_of_ne_out (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd
      (a := .ref) (b := .slotIn s) (by simp) (by simp) _]
    ext ⟨x', r'⟩ ⟨x, r⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      TC.Regs.op2_smul]
    ring
  have hE_lift : ∀ r, (∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j) →
      EstSample ℛ des P.pattern HP.a s t r = liftRE P E_re := fun r hr => by
    rw [show EstSample ℛ des P.pattern HP.a s t r = EstSample ℛ des P.pattern HP.a s t r₀ from EstSample_dependsBefore ℛ des P.pattern HP.a s t r r₀ fun j hj => hr j (by omega), hEst_sym r₀]
    simp only [E_re, liftRE_mul_eq, TC.Regs.bellAt]
    have h1 : ℛ.op1 (.slotOut s) R = liftRE P (ℛ_re.op1 (.slotOut s) R) :=
      TC.Regs.cfg_op1_of_ne_out (uvOutDataLens S) (uvRefDataLens k)
        S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd (by simp) R
    have h2 : ℛ.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k)) =
        liftRE P (ℛ_re.op2 (.slotOut t) (.slotOut s) (LC.bellProj (TC.Dat k))) :=
      TC.Regs.cfg_op2_of_ne_out (uvOutDataLens S) (uvRefDataLens k)
        S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd (by simp) (by simp) _
    rw [h1, h2]
  have hfib_quad := weighted_bell_zeta_hfib_quad P S des θ hA hB r₀ w₀ hvec_eq hbl_u
  have hJ_re_h : J_reᴴ = J_re := weighted_bell_zeta_J_herm P s Cu_s hCu_h
  have hLHS_f : (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
      (star (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
          (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)) ⬝ᵥ
        (EstSample ℛ des P.pattern HP.a s t r *ᵥ
          (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)))).re) =
      2⁻¹ * (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ
        (liftRunRE P (J_re * E_re * J_re) *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re := by
    rw [← hfib_quad (J_re * E_re * J_re) (suppLERE_mul (suppLERE_mul hJ_supp hE_supp) hJ_supp)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := (Finset.mem_filter.mp hr).2
    have ho_lh : (liftRE P o_re)ᴴ = liftRE P o_re := by
      rw [show (liftRE P o_re)ᴴ = liftRE P o_reᴴ by simp [liftRE, Matrix.conjTranspose_kronecker], ho_h]
    have hJ_lh : (liftRE P J_re)ᴴ = liftRE P J_re := by
      rw [show (liftRE P J_re)ᴴ = liftRE P J_reᴴ by simp [liftRE, Matrix.conjTranspose_kronecker], hJ_re_h]
    rw [hJ_lift r hr', hE_lift r hr', show ordSideOp P (LC.Ref k) k s = liftRE P o_re by
        simp [ordSideOp, hs, o_re, lift_envRegOpRE]]
    let ζ := zetaSample P (LC.Ref k) S des VA VB ψ t r
    have hinner_eq : star ζ ⬝ᵥ (liftRE P (o_re * (J_re * E_re * J_re) * o_re) *ᵥ ζ) =
        star (liftRE P J_re *ᵥ (liftRE P o_re *ᵥ ζ)) ⬝ᵥ
          (liftRE P E_re *ᵥ (liftRE P J_re *ᵥ (liftRE P o_re *ᵥ ζ))) := by
      rw [liftRE_mul_eq, liftRE_mul_eq, liftRE_mul_eq, liftRE_mul_eq,
        quad_conj_eq (liftRE P o_re) _ ζ ho_lh,
        quad_conj_eq (liftRE P J_re) _ (liftRE P o_re *ᵥ ζ) hJ_lh]
    exact congrArg Complex.re hinner_eq.symm
  have hJ_f : (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
      ∑ ω, ‖(Ji ℛ des P.pattern HP.a s r .ref *ᵥ
        (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)) ω‖ ^ 2) =
      2⁻¹ * (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ
        (liftRunRE P (J_re * J_re) *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re := by
    rw [← hfib_quad (J_re * J_re) (suppLERE_mul hJ_supp hJ_supp)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := (Finset.mem_filter.mp hr).2
    rw [TC.sum_norm_sq_mulVec_eq, hJ_lift r hr', show ordSideOp P (LC.Ref k) k s = liftRE P o_re by
        simp [ordSideOp, hs, o_re, lift_envRegOpRE],
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      show (liftRE P o_re)ᴴ = liftRE P o_re by
        rw [show (liftRE P o_re)ᴴ = liftRE P o_reᴴ by simp [liftRE, Matrix.conjTranspose_kronecker], ho_h],
      show (liftRE P J_re)ᴴ = liftRE P J_re by
        rw [show (liftRE P J_re)ᴴ = liftRE P J_reᴴ by simp [liftRE, Matrix.conjTranspose_kronecker], hJ_re_h],
      ← liftRE_mul_eq, ← liftRE_mul_eq, ← liftRE_mul_eq]
  have hE_f : (∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        ∀ j : Fin P.L, (j : ℕ) < (s : ℕ) + 1 → r j = r₀ j),
      (star (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r) ⬝ᵥ
        ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
            ℛ.bellAt (.slotOut t) (.slotOut s) *
            ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)) *ᵥ
          (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))).re) =
      2⁻¹ * (star (o_run *ᵥ (Ss *ᵥ w₀)) ⬝ᵥ (liftRunRE P E_re *ᵥ (o_run *ᵥ (Ss *ᵥ w₀)))).re := by
    rw [← hfib_quad E_re hE_supp]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := (Finset.mem_filter.mp hr).2
    rw [← hEst_sym r, hE_lift r hr', show ordSideOp P (LC.Ref k) k s = liftRE P o_re by
        simp [ordSideOp, hs, o_re, lift_envRegOpRE],
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      show (liftRE P o_re)ᴴ = liftRE P o_re by
        rw [show (liftRE P o_re)ᴴ = liftRE P o_reᴴ by simp [liftRE, Matrix.conjTranspose_kronecker], ho_h],
      ← liftRE_mul_eq, ← liftRE_mul_eq]
  rw [hLHS_f, hJ_f, hE_f,
    show ∀ a b : ℝ, (25 / (4 * (4 : ℝ) ^ k)) * (2⁻¹ * a) + (576 / (4 : ℝ) ^ k) * (2⁻¹ * b) =
      2⁻¹ * ((25 / (4 * (4 : ℝ) ^ k)) * a + (576 / (4 : ℝ) ^ k) * b) from fun _ _ => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact weighted_bell_zeta_fiber_core P S hp θ hs hst R Cu_s hR_h hR_n hCu_h hCu_n hc0 hc3 w₀

set_option maxHeartbeats 2500000 in
/-- **Combined `E⟨J_s(R)² E_{st}⟩_{ζ_t}` bound** (`sampling.tex` lines 645–650): splitting at input
path `0` (fresh `v_s`, `av₁_conj_bellProj_eq`, `coherent_counts_J`) vs input path `1` (fresh `u_s`,
`av₂_sampleJMat_sq_le`, `coherent_counts_weighted_bell`) gives `≤ (10⁸ / λ) (β b)`. -/
theorem weighted_bell_zeta_sum_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 1024)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k) :
    let ℛ := uvOutRegs P S
    let VA := LC.boxA2 S p 0 0 0 θ
    let VB := LC.boxB2 S θ
    let ψ := LC.basisInput S false
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (t : ℕ) < s),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none ∧ r t = none),
          (star (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ
                (ordSideOp P (LC.Ref k) k t *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))) ⬝ᵥ
            (EstSample ℛ des P.pattern HP.a s t r *ᵥ
              (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ
                  (ordSideOp P (LC.Ref k) k t *ᵥ
                    zetaSample P (LC.Ref k) S des VA VB ψ t r))))).re ≤
      ((10 : ℝ) ^ 8 / cs.lam) * (HP.β * HP.b) := by
  intro ℛ VA VB ψ
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := by simpa [ψ] using LC.basisInput_norm S false
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  have hKlam : (255 : ℝ) * cs.lam ≤ 1 / 4 := by linarith
  have hlam8 : cs.lam ≤ 1 / 8 := by linarith
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hb0 : 0 < HP.b := HP.b_pos
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    have h4_eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [HP.hm] at hL'; rw [TC.HighParams.a, TC.HighParams.T₀]
    calc (cs.lam / (HP.b * (2 : ℝ) ^ k)) * (P.L : ℝ)
        ≤ (cs.lam / (HP.b * (2 : ℝ) ^ k)) * (2 * (HP.b * (4 : ℝ) ^ k)) := by gcongr
      _ = 2 * cs.lam * (2 : ℝ) ^ k := by rw [h4_eq]; field_simp [hb0.ne', h2pos.ne']
  have hB_card : ((Finset.univ.filter fun t : Fin P.L => P.pattern t = true).card : ℝ) ≤
      HP.β * (4 : ℝ) ^ k := by
    have h1 : (Finset.univ.filter fun t : Fin P.L => P.pattern t = true).card ≤ HP.ℓ := hc.countB_le
    calc _ ≤ (HP.ℓ : ℝ) := by exact_mod_cast h1
      _ = HP.β * (4 : ℝ) ^ k := HP.hℓ
  have hexp : Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ (64 * HP.b ^ 6)⁻¹ := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 6 * HP.b) (by positivity) 7
    have hterm : (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) ≤
        ∑ i ∈ Finset.range 7, (6 * HP.b) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (6 * HP.b) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.2 (by decide))
    have h64 : 64 * HP.b ^ 6 ≤ (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) := by
      have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [this]; nlinarith [pow_nonneg hb0.le 6]
    exact (Real.exp_le_exp.2 (by linarith [hb0] : -(255 / 32 : ℝ) * HP.b ≤ -(6 * HP.b))).trans
      (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (h64.trans (hterm.trans hsum)))
  have hsingle_t : ∀ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (t : ℕ) < s),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none ∧ r t = none),
          (star (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ
                (ordSideOp P (LC.Ref k) k t *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))) ⬝ᵥ
            (EstSample ℛ des P.pattern HP.a s t r *ᵥ
              (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ
                  (ordSideOp P (LC.Ref k) k t *ᵥ
                    zetaSample P (LC.Ref k) S des VA VB ψ t r))))).re ≤
      ((10 : ℝ) ^ 8 / (cs.lam * (4 : ℝ) ^ k)) * HP.b := by
    intro t ht_mem
    have ht : P.pattern t = true := (Finset.mem_filter.mp ht_mem).2
    let mask : Fin P.L → Bool := fun s => !P.pattern s && decide ((t : ℕ) < s)
    let zs := zetaSummand P (LC.Ref k) S des VA VB hA hB ψ hψ t
    have hzs_vec : ∀ r, zs.vec r = zetaSample P (LC.Ref k) S des VA VB ψ t r :=
      fun r => zetaSummand_vec P (LC.Ref k) S des VA VB hA hB ψ hψ t r
    have hzs_norm : ∑ r : SampleSeq P.L des, ∑ ω, ‖zs.vec r ω‖ ^ 2 ≤ 1 := by
      have h1 : ∀ r, ∑ ω, ‖zs.vec r ω‖ ^ 2 ≤
          ∑ ω, ‖recFinal zs.sched.toProtocol des zs.VA zs.VB zs.ψ r ω‖ ^ 2 := fun r => by
        rw [show zs.vec r = junkMap (Out := Fin 2 × Fin D) (R := LC.Ref k)
            (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (L := P.L) zs.junkOp *ᵥ
            recFinal zs.sched.toProtocol des zs.VA zs.VB zs.ψ r by
          change zs.postOp r *ᵥ _ = _; have hp1 : zs.postOp r = 1 := rfl; rw [hp1, Matrix.one_mulVec]]
        exact junkMap_mulVec_normSq_le zs.hjunk _
      calc ∑ r, ∑ ω, ‖zs.vec r ω‖ ^ 2
          ≤ ∑ r, devMass zs.sched.toProtocol (sampleDevice P.L des) zs.VA zs.VB zs.ψ r :=
            Finset.sum_le_sum fun r _ => h1 r
        _ = 1 := by rw [devMass_sum zs.sched.toProtocol (sampleDevice P.L des) zs.VA zs.VB zs.hA zs.hB zs.ψ, zs.hψ]
    -- Fiberwise split bound: `LHS_t ≤ (25 / (4 * 4^k)) * J_sum + (576 / 4^k) * E_sum`.
    have hsplit : ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (t : ℕ) < s),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none ∧ r t = none),
          (star (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ
                (ordSideOp P (LC.Ref k) k t *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))) ⬝ᵥ
            (EstSample ℛ des P.pattern HP.a s t r *ᵥ
              (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
                (ordSideOp P (LC.Ref k) k s *ᵥ
                  (ordSideOp P (LC.Ref k) k t *ᵥ
                    zetaSample P (LC.Ref k) S des VA VB ψ t r))))).re ≤
      (25 / (4 * (4 : ℝ) ^ k)) *
        ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          ∑ ω, ‖(Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)) ω‖ ^ 2 +
      (576 / (4 : ℝ) ^ k) *
        ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r) ⬝ᵥ
            ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
                ℛ.bellAt (.slotOut t) (.slotOut s) *
                ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)) *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))).re := by
      have hswap : ∀ (F : SampleSeq P.L des → Fin P.L → ℝ),
          ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none), F r s =
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (t : ℕ) < s),
            ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), F r s := fun F => by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by
          have hm : mask s = true ↔ P.pattern s = false ∧ (t : ℕ) < s := by simp [mask]
          by_cases hs : P.pattern s = false ∧ (t : ℕ) < s
          · simp [hm, hs]
          · simp only [hm, hs, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [hswap, hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s hs_mem => ?_
      have hs : P.pattern s = false := (Finset.mem_filter.mp hs_mem).2.1
      have hts : (t : ℕ) < s := (Finset.mem_filter.mp hs_mem).2.2
      have hst : s ≠ t := fun he => by subst he; omega
      have hEst_psd : ∀ r, (EstSample ℛ des P.pattern HP.a s t r).PosSemidef := fun r => by
        have hRv_h : (normWeight (Cv des P.pattern HP.a s r)).IsHermitian := by
          simp only [normWeight, Matrix.IsHermitian, Matrix.conjTranspose_smul,
            (Cv_posDef des P.pattern HP.a s r).isHermitian.eq, Complex.star_def,
            map_inv₀, Complex.conj_ofReal]
        have hK_h : (ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern HP.a s r)))ᴴ =
            ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern HP.a s r)) := by
          rw [TC.Regs.op1_conjTranspose, hRv_h.eq]
        have hB_psd : (ℛ.bellAt (.slotOut s) (.slotOut t)).PosSemidef := by
          rw [TC.Regs.bellAt]
          have hne : (TC.Addr.slotOut s : TC.Addr P.L) ≠ .slotOut t :=
            fun h => hst (TC.Addr.slotOut.inj h)
          rw [show ℛ.op2 (.slotOut s) (.slotOut t) (LC.bellProj (TC.Dat k)) =
              (ℛ.op2 (.slotOut s) (.slotOut t) (LC.bellProj (TC.Dat k)))ᴴ *
              ℛ.op2 (.slotOut s) (.slotOut t) (LC.bellProj (TC.Dat k)) by
            have hB := TC.Regs.op2_conjTranspose ℛ hne (LC.bellProj (TC.Dat k))
            rw [LC.bellProj_isHermitian.eq] at hB
            rw [hB, ← TC.Regs.op2_mul ℛ hne, LC.bellProj_mul_self]]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        simpa only [EstSample, sampleE, hK_h] using
          hB_psd.conjTranspose_mul_mul_same (ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern HP.a s r)))
      have hEst_sym : ∀ r, EstSample ℛ des P.pattern HP.a s t r =
          ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
            ℛ.bellAt (.slotOut t) (.slotOut s) *
            ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) := fun r => by
        simp only [EstSample, sampleE, Rv]
        congr 2
        rw [TC.Regs.bellAt, TC.Regs.bellAt, TC.Regs.op2_swap ℛ (fun h => hst (TC.Addr.slotOut.inj h))]
        congr 1; ext ⟨a', b'⟩ ⟨a, b⟩
        simp [Matrix.submatrix_apply, LC.bellProj_apply, eq_comm]
      -- Remove `ordSideOp t`, drop `r t = none`, and evaluate per `(s, r₀)` fiber.
      calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none ∧ r t = none), _
          ≤ ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              (star (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
                  (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)) ⬝ᵥ
                (EstSample ℛ des P.pattern HP.a s t r *ᵥ
                  (Ji ℛ des P.pattern HP.a s r .ref *ᵥ
                    (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)))).re := by
            have h_ot : ∀ r, ordSideOp P (LC.Ref k) k t *ᵥ
                zetaSample P (LC.Ref k) S des VA VB ψ t r =
                zetaSample P (LC.Ref k) S des VA VB ψ t r :=
              ordSideOp_mulVec_zetaSample_eq P S des p θ ht
            simp_rw [h_ot]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.1⟩)
              (fun r _ _ => (Complex.nonneg_iff.1 ((hEst_psd r).dotProduct_mulVec_nonneg _)).1)
        _ ≤ _ := weighted_bell_zeta_fiber_le P S des HP hlam hp θ hlam0 hlam8 hL hbd hA hB ht hs hts hst hEst_sym
    -- Apply `coherent_counts_J` (`K = 255, q = 0, Y = .ref`) and `coherent_counts_weighted_bell` (`K = 255, q = 0, Y = .slotOut t`).
    have hJ_bd := coherent_counts_J P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
      TC.Lens.Lawful.whole.fst.snd des HP hL (K := 255) (by norm_num) hKlam mask
      (Y := .ref) (fun j _ => by simp) ({PUnit.unit} : Finset PUnit.{1}) (fun _ => zs) (q := 0)
      (fun _ _ => by simp [zs, zetaSummand, CoherentSummand.ofPreIns])
    have hE_bd := coherent_counts_weighted_bell P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hL (K := 255) (by norm_num) hKlam
      .v mask (fun s hs' => by simp [mask, inList] at hs' ⊢)
      (Y := .slotOut t) (fun j hj => by
        simp only [mask, Bool.and_eq_true, decide_eq_true_eq] at hj
        exact ⟨by simp, fun he => by have := TC.Addr.slotOut.inj he; subst this; omega⟩)
      ({PUnit.unit} : Finset PUnit.{1}) (fun _ => zs) (q := 0)
      (fun _ _ => by simp [zs, zetaSummand, CoherentSummand.ofPreIns])
    have hE_dom : ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r) ⬝ᵥ
            ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
                ℛ.bellAt (.slotOut t) (.slotOut s) *
                ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)) *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))).re ≤
        3 * ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ zs.vec r) ⬝ᵥ
            ((ℛ.op1 (.slotOut s) (effWeight des P.pattern HP.a .v s r) *
                ℛ.bellAt (.slotOut t) (.slotOut s) *
                ℛ.op1 (.slotOut s) (effWeight des P.pattern HP.a .v s r)) *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ zs.vec r))).re := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs' => ?_
      have hms := (Finset.mem_filter.mp hs').2.1
      simp only [mask, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hms
      simpa only [hzs_vec, listAddr] using
        re_quad_Rv_bell_le_three_Cv P S des HP hL hlam8 s hms.1 r
          (fun he => by have := TC.Addr.slotOut.inj he; subst this; omega)
          (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)
    have hJ_num : ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          ∑ ω, ‖(Ji ℛ des P.pattern HP.a s r .ref *ᵥ
            (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r)) ω‖ ^ 2 ≤
        (5500 / cs.lam) * HP.b := by
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
        Nat.cast_zero, mul_zero, add_zero, hzs_vec] at hJ_bd
      have hnb : zs.normBound = 1 := rfl
      rw [hnb, one_pow, mul_one] at hJ_bd
      have hc1 : (2304 / cs.lam + 7488 * 255 + 870048) * HP.b ≤ (5100 / cs.lam) * HP.b :=
        mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hlam0, add_mul, add_mul, div_mul_cancel₀ _ hlam0.ne']; linarith) hb0.le
      have hc2 : 70272 * Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ (400 / cs.lam) * HP.b := by
        have h1 : 70272 * Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ 70272 * (64 * HP.b ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
        have h2 : (64 * HP.b ^ 6)⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [one_le_pow₀ hb1 (n := 6)])
        have h3 : 70272 * (64 : ℝ)⁻¹ ≤ 400 / cs.lam := by rw [le_div_iff₀ hlam0]; linarith
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (h3.trans (le_mul_of_one_le_right (by positivity) hb1)))
      have hsn : ∑ r, ∑ ω, ‖zetaSample P (LC.Ref k) S des VA VB ψ t r ω‖ ^ 2 ≤ 1 := by simpa only [hzs_vec] using hzs_norm
      have hc0 : 0 ≤ (2304 / cs.lam + 7488 * 255 + 870048) * HP.b := by positivity
      calc _ ≤ (2304 / cs.lam + 7488 * 255 + 870048) * HP.b * 1 + 70272 * Real.exp (-(255 / 32 : ℝ) * HP.b) :=
            hJ_bd.trans (add_le_add (mul_le_mul_of_nonneg_left hsn hc0) le_rfl)
        _ ≤ (5100 / cs.lam) * HP.b + (400 / cs.lam) * HP.b := by linarith
        _ = (5500 / cs.lam) * HP.b := by ring
    have hE_num : ∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => mask s = true ∧ r s = none),
          (star (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r) ⬝ᵥ
            ((ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r) *
                ℛ.bellAt (.slotOut t) (.slotOut s) *
                ℛ.op1 (.slotOut s) (Rv des P.pattern HP.a s r)) *ᵥ
              (ordSideOp P (LC.Ref k) k s *ᵥ zetaSample P (LC.Ref k) S des VA VB ψ t r))).re ≤
        3 * ((73 / cs.lam) * HP.b) := by
      refine hE_dom.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
        Nat.cast_zero, mul_zero, add_zero] at hE_bd
      have hnb : zs.normBound = 1 := rfl
      rw [hnb, one_pow, mul_one] at hE_bd
      have hc1 : (32 / cs.lam + 104 * 255 + 12080) * HP.b ≤ (72 / cs.lam) * HP.b :=
        mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hlam0, add_mul, add_mul, div_mul_cancel₀ _ hlam0.ne']; linarith) hb0.le
      have hc2 : 976 * Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ (1 / cs.lam) * HP.b := by
        have h1 : 976 * Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ 976 * (64 * HP.b ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
        have h2 : (64 * HP.b ^ 6)⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [one_le_pow₀ hb1 (n := 6)])
        have h3 : 976 * (64 : ℝ)⁻¹ ≤ 1 / cs.lam := by rw [le_div_iff₀ hlam0]; linarith
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (h3.trans (le_mul_of_one_le_right (by positivity) hb1)))
      have hc0 : 0 ≤ (32 / cs.lam + 104 * 255 + 12080) * HP.b := by positivity
      calc _ ≤ (32 / cs.lam + 104 * 255 + 12080) * HP.b * 1 + 976 * Real.exp (-(255 / 32 : ℝ) * HP.b) :=
            hE_bd.trans (add_le_add (mul_le_mul_of_nonneg_left hzs_norm hc0) le_rfl)
        _ ≤ (72 / cs.lam) * HP.b + (1 / cs.lam) * HP.b := by linarith
        _ = (73 / cs.lam) * HP.b := by ring
    calc _ ≤ (25 / (4 * (4 : ℝ) ^ k)) * ((5500 / cs.lam) * HP.b) +
            (576 / (4 : ℝ) ^ k) * (3 * ((73 / cs.lam) * HP.b)) :=
          hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hJ_num (by positivity))
            (mul_le_mul_of_nonneg_left hE_num (by positivity)))
      _ = (25 * 5500 / 4 + 576 * 3 * 73) * (HP.b / (cs.lam * (4 : ℝ) ^ k)) := by ring
      _ ≤ (10 : ℝ) ^ 8 * (HP.b / (cs.lam * (4 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((10 : ℝ) ^ 8 / (cs.lam * (4 : ℝ) ^ k)) * HP.b := by ring
  calc _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
            ((10 : ℝ) ^ 8 / (cs.lam * (4 : ℝ) ^ k)) * HP.b := Finset.sum_le_sum hsingle_t
    _ = ((Finset.univ.filter fun t : Fin P.L => P.pattern t = true).card : ℝ) *
          (((10 : ℝ) ^ 8 / (cs.lam * (4 : ℝ) ^ k)) * HP.b) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (HP.β * (4 : ℝ) ^ k) * (((10 : ℝ) ^ 8 / (cs.lam * (4 : ℝ) ^ k)) * HP.b) :=
        mul_le_mul_of_nonneg_right hB_card (by positivity)
    _ = ((10 : ℝ) ^ 8 / cs.lam) * (HP.β * HP.b) := by field_simp [h4pos.ne', hlam0.ne']

/-! Helper definitions and proof for `derivDG_A_lt_path1_bell_le`. -/

section Path1BellHelpers

variable {k D : ℕ}

private theorem liftRE_eq_mulVec_p1_p1 {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
    (A : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :
    (liftRE P A *ᵥ v) ω = ∑ re, A ω.2 re * v (ω.1, re) := by
  simp only [Matrix.mulVec, dotProduct, liftRE, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ω.1]
  · simp
  · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem envRegOpRE_diagonal_eq_p1 {L k : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (j : Fin L) (f : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ) :
    envRegOpRE (R := R) j (Matrix.diagonal f) = Matrix.diagonal fun c => f (c.2 j) := by
  ext ⟨r', e'⟩ ⟨r, e⟩
  simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases h : (r', e') = (r, e)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · rw [if_neg h]
    by_cases hr : r' = r
    · subst hr; have he : e' ≠ e := fun he => h (Prod.ext rfl he)
      by_cases hu : Function.update e' j none = Function.update e j none
      · have hj : e' j ≠ e j := fun hj => he (funext fun i => by
          by_cases hi : i = j
          · subst hi; exact hj
          · simpa [Function.update_of_ne hi] using congrFun hu i)
        simp [hu, hj]
      · simp [hu]
    · simp [hr]

private theorem op1_env_slotOut_eq_envRegOpRE_p1 {L k : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful) (s : Fin L) (M : CMatrix (TC.Dat k)) :
    (TC.Regs.refEnv (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) rL hrL).op1 (.slotOut s) M =
      envRegOpRE s ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op M) := by
  let optL := TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))
  ext ⟨r', e'⟩ ⟨r, e⟩
  rw [TC.Regs.op1_apply]
  have hget : ∀ c : R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k),
      ((TC.Regs.refEnv rL hrL).lens (.slotOut s)).get c = optL.get (c.2 s) := fun _ => rfl
  have hset : ∀ (c : R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) v,
      ((TC.Regs.refEnv rL hrL).lens (.slotOut s)).set c v =
        (c.1, Function.update c.2 s (optL.set (c.2 s) v)) := fun _ _ => rfl
  have hlink : ((TC.Regs.refEnv rL hrL).lens (.slotOut s)).link (r', e') (r, e) =
      if r' = r ∧ Function.update e' s none = Function.update e s none then
        optL.link (e' s) (e s)
      else none := by
    simp only [TC.Lens.link, hget, hset]
    cases hg1 : optL.get (e' s) with
    | none => split_ifs <;> rfl
    | some v' =>
      cases hg2 : optL.get (e s) with
      | none => split_ifs <;> rfl
      | some v =>
        dsimp only
        have hiff : ((r', Function.update e' s (optL.set (e' s) v)) = (r, e)) ↔
            (r' = r ∧ Function.update e' s none = Function.update e s none ∧ optL.set (e' s) v = e s) := by
          constructor
          · intro h
            refine ⟨congrArg Prod.fst h, funext fun j => ?_, by simpa using congrFun (congrArg Prod.snd h) s⟩
            by_cases hj : j = s
            · subst hj; simp
            · simpa [Function.update_of_ne hj] using congrFun (congrArg Prod.snd h) j
          · rintro ⟨hr, hu, hs⟩
            refine Prod.ext hr (funext fun j => ?_)
            by_cases hj : j = s
            · subst hj; simpa
            · simpa [Function.update_of_ne hj] using congrFun hu j
        by_cases hc : r' = r ∧ Function.update e' s none = Function.update e s none
        · by_cases hs : optL.set (e' s) v = e s
          · rw [if_pos hc, if_pos hs, if_pos (hiff.2 ⟨hc.1, hc.2, hs⟩)]
          · rw [if_pos hc, if_neg hs, if_neg (fun h => hs (hiff.1 h).2.2)]
        · rw [if_neg hc, if_neg (fun h => hc ⟨(hiff.1 h).1, (hiff.1 h).2.1⟩)]
  change Option.elim (((TC.Regs.refEnv rL hrL).lens (.slotOut s)).link (r', e') (r, e)) 0 _ = _
  rw [hlink]
  by_cases hc : r' = r ∧ Function.update e' s none = Function.update e s none
  · rw [if_pos hc, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      if_pos hc.1, one_mul, if_pos hc.2, TC.Lens.op_apply]
  · rw [if_neg hc, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hr : r' = r
    · rw [if_pos hr, one_mul, if_neg (fun he => hc ⟨hr, he⟩)]; rfl
    · rw [if_neg hr, zero_mul]; rfl

private theorem envRegOpRE_apply {L k : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (j : Fin L) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
    (a b : R × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) :
    envRegOpRE (R := R) j M a b =
      if a.1 = b.1 ∧ Function.update a.2 j none = Function.update b.2 j none then
        M (a.2 j) (b.2 j)
      else 0 := by
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : Function.update a.2 j none = Function.update b.2 j none <;>
    simp [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, h1, h2]

private def singleDataOp (S : TC.Sectors k D) (a : TC.Dat k) (p : ℝ) (θ : LC.Theta2 k) :
    LC.Lab2 k → CMatrix (Fin D)
  | .ord f u _ =>
      LC.amp2 k • (Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
        S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
          ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single a u 1)
  | _ => 0

private def singleSlotOp (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k) (i : Fin P.L) (a b : TC.Dat k) :
    CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  Matrix.of fun ω' ω =>
    if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2 then
      match ω'.2.2 i with
      | some (Sum.inl (.ord f u v₁)) =>
          if v₁ = b then singleDataOp S a p θ (.ord f u v₁) ω'.1.1 ω.1.1 else 0
      | _ => 0
    else 0

private def postZetaSingleSample (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (θ : LC.Theta2 k)
    (i : Fin P.L) (a b : TC.Dat k) (r : SampleSeq P.L des) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.insAt P i (singleSlotOp P S p θ i a b)) (LC.basisInput S false)

set_option maxHeartbeats 800000 in
private theorem sum_pauli_postZetaPauliSlot_eq
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k) {i : Fin P.L} (hi : P.pattern i = false)
    (a b : TC.Dat k) :
    let ℛ_run := TC.Regs.cfg (X := Fin D × P.Mem) (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
    ∑ L : LC.PIdx k, LC.pauli L a b •
        (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
          (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) =
      (2 ^ k : ℂ) • singleSlotOp P S p θ i a b := by
  intro ℛ_run
  have hZ_ord : ∀ f u v, zetaDataOp S * LC.branchA2 S p θ (.ord f u v) =
      LC.amp2 k • (Real.sqrt (1 - p) : ℂ) • ∑ h : Fin 2, (LC.flowSign (h + f) : ℂ) •
        S.coreOp (Matrix.single .one .zero 1) (Matrix.single (h + f) h 1)
          ((LC.gate2 θ.G (h + f))ᴴ * Matrix.single v u 1) := fun f u v => by
    simp only [zetaDataOp, LC.branchA2, LC.flipWire, Matrix.mul_smul, Matrix.mul_add,
      Finset.mul_sum, ← Matrix.mul_assoc, pathProj_Zh_mul_coreOp, Matrix.mul_one, Matrix.one_mul,
      Pi.one_apply, show (TC.Path.one = .one) = True by decide, if_true,
      show (TC.Path.one = .zero) = False by decide, if_false,
      Finset.sum_const_zero, add_zero]
  have hZ_zero : ∀ l : LC.Lab2 k, (match l with | .ord _ _ _ => False | _ => True) →
      zetaDataOp S * LC.branchA2 S p θ l = 0 := fun l hl => by
    cases l with
    | ord _ _ _ => exact hl.elim
    | mark f u v =>
      simp only [zetaDataOp, LC.branchA2, LC.flipWire, Matrix.mul_smul, Finset.mul_sum,
        ← Matrix.mul_assoc, pathProj_Zh_mul_coreOp,
        show (TC.Path.one = .bot) = False by decide, if_false, Finset.sum_const_zero, smul_zero]
    | bot =>
      rw [zetaDataOp, LC.branchA2, Matrix.mul_assoc, (S.commute_Zh_pathProj .bot).eq, ← Matrix.mul_assoc,
        S.pathProj_mul_pathProj_of_ne (by decide : TC.Path.one ≠ .bot), Matrix.zero_mul]
    | unused =>
      rw [zetaDataOp, LC.branchA2]
      ext x y; rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases S.lvl_or_unusedLvl z with ⟨xz, hz, uz, rfl⟩ | ⟨az, rfl⟩
      · simp [S.unusedProj_apply]
      · have hxz : (S.pathProj .one * S.Zh) x (S.unusedLvl az) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun w _ => ?_
          rcases S.lvl_or_unusedLvl w with ⟨xw, hw, uw, rfl⟩ | ⟨aw, rfl⟩
          · have : S.Zh (S.lvl xw hw uw) (S.unusedLvl az) = 0 := by
              simp [TC.Sectors.Zh, TC.Sectors.qubitOp]
            simp [this]
          · rw [S.pathProj_apply]
            split_ifs with h
            · rcases h with ⟨rfl, hp⟩; simp [S.path_unusedLvl] at hp
            · exact zero_mul _
        simp [hxz]
  have hterm : ∀ L ω' ω,
      (ℛ_run.op1 (.slotOut i) (LC.pauli L) *
        (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) ω' ω =
      if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2 then
        match ω'.2.2 i with
        | some (Sum.inl (.ord f u v₁)) =>
            ∑ v₂ : TC.Dat k, LC.pauli L v₁ v₂ *
              (zetaDataOp S * LC.branchA2 S p θ (.ord f u v₂)) ω'.1.1 ω.1.1
        | _ => 0
      else 0 := fun L ω' ω => by
    rw [Matrix.mul_apply]
    have hZS : ∀ x, ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) x ω =
        if x.1.2 = ω.1.2 ∧ x.2.1 = ω.2.1 ∧ Function.update x.2.2 i none = ω.2.2 then
          match x.2.2 i with
          | some (Sum.inl l) => (zetaDataOp S * LC.branchA2 S p θ l) x.1.1 ω.1.1
          | _ => 0
        else 0 := fun x => by
      rw [Matrix.mul_apply]
      by_cases hc : x.1.2 = ω.1.2 ∧ x.2.1 = ω.2.1 ∧ Function.update x.2.2 i none = ω.2.2
      · rw [if_pos hc]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun d₁ : Fin D => ((d₁, x.1.2), x.2.1, x.2.2)))]
        · rw [Finset.sum_image fun _ _ _ _ h => congrArg (fun c => c.1.1) h]
          cases hl : x.2.2 i with
          | none => simp [LC.slotOp_apply, hl]
          | some lab =>
            rcases lab with l | l
            · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, zetaInsOp, LC.slotOp_apply,
                hi, ↓reduceIte, hc.1, hc.2.1, hc.2.2, hl, Option.elim_some, TC.Protocol.slotKraus,
                TC.Protocol.boxKraus, Sum.elim_inl, krausOf_boxA2_zero, Matrix.mul_apply, and_self,
                mul_one, one_mul]
              exact Finset.sum_congr rfl fun d₁ _ => by
                have hx2 : x.2 = (ω.2.1, x.2.2) := Prod.ext hc.2.1 rfl
                rw [if_pos hx2, mul_one]
            · simp [LC.slotOp_apply, hi, hl, TC.Protocol.slotKraus]
        · intro ⟨⟨d₁, m₁⟩, r₁, e₁⟩ _ hnot
          by_cases hm : m₁ = x.1.2
          · by_cases hre : (r₁, e₁) = x.2
            · rcases Prod.mk.inj hre with ⟨hr', he'⟩
              exact (hnot (Finset.mem_image.2 ⟨d₁, Finset.mem_univ _, by subst hm hr' he'; rfl⟩)).elim
            · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply,
                if_neg (show x.2 ≠ (r₁, e₁) from fun h => hre h.symm), mul_zero, zero_mul]
          · simp only [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
              if_neg (show x.1.2 ≠ m₁ from fun h => hm h.symm), false_and, ↓reduceIte, zero_mul, mul_zero]
      · rw [if_neg hc]; refine Finset.sum_eq_zero fun y _ => ?_
        by_cases h1 : x.1.2 = y.1.2 ∧ x.2 = y.2
        · have hne : ¬ (y.1.2 = ω.1.2 ∧ y.2.1 = ω.2.1 ∧ Function.update y.2.2 i none = ω.2.2) :=
            fun h2 => hc ⟨h1.1.trans h2.1, (congrArg Prod.fst h1.2).trans h2.2.1,
              by rw [congrArg Prod.snd h1.2]; exact h2.2.2⟩
          simp [LC.slotOp_apply, hne]
        · by_cases hm : x.1.2 = y.1.2
          · have h2 : x.2 ≠ y.2 := fun h => h1 ⟨hm, h⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg h2, mul_zero, zero_mul]
          · simp only [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg hm, false_and, ↓reduceIte, zero_mul, mul_zero]
    simp only [Matrix.mul_apply, hZS]
    rw [show ℛ_run.op1 (.slotOut i) (LC.pauli L) =
        (1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
          envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L)) by
      rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp),
        op1_env_slotOut_eq_envRegOpRE_p1 (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd i (LC.pauli L)]]
    by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2
    · rw [if_pos hc]
      cases hl : ω'.2.2 i with
      | none =>
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [Matrix.kroneckerMap_apply, envRegOpRE_apply, TC.Lens.op_apply, TC.Lens.link,
          TC.Lens.option, hl]
      | some lab =>
        rcases lab with l | l
        · cases l with
          | ord f u v₁ =>
            let emb (v₂ : TC.Dat k) := (ω'.1, ω'.2.1, Function.update ω'.2.2 i (some (Sum.inl (.ord f u v₂))))
            -- Collapse `op1 * zetaIns * slotOp` using `hZS` directly.
            -- Directly rewrite `∑ x, (∑ j, ...) * slotOp x ω` using `hZS`!
            have hlhs_eq : (∑ x,
                  (∑ j, ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' j *
                  (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) j x) *
                  LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i x ω) =
                ∑ x,
                  ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' x *
                  ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
                    LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) x ω := by
              simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
            rw [hlhs_eq]
            simp_rw [hZS]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image fun v₂ _ v₂' _ he => by
                have := congrFun (congrArg (fun z => z.2.2) he) i
                simp [emb] at this; exact this]
              refine Finset.sum_congr rfl fun v₂ _ => ?_
              have hup : Function.update (emb v₂).2.2 i none = ω.2.2 := by
                simp [emb, Function.update_idem, hc.2.2]
              simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply, emb,
                Function.update_self, Function.update_idem, hup, hc.1, hc.2.1, and_self, ↓reduceIte,
                one_mul, TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                TC.HasData.outField, LC.Lab2.vField, hl, Option.bind_some, Option.map_some]
              simp [Function.update_idem, hc.2.2]
              left; rw [Matrix.mul_apply]
            · intro x _ hnot
              by_cases h1 : ω'.1 = x.1 ∧ ω'.2.1 = x.2.1 ∧ Function.update ω'.2.2 i none = Function.update x.2.2 i none
              · cases hx : x.2.2 i with
                | none => simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                    TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, hx]
                | some labx =>
                  rcases labx with lx | lx <;> (try cases lx)
                  · rename_i fx ux vx
                    by_cases hfu : fx = f ∧ ux = u
                    · exfalso; apply hnot
                      refine Finset.mem_image.2 ⟨vx, Finset.mem_univ _, Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun j => ?_))⟩
                      by_cases hj : j = i
                      · subst hj; simp [emb, hx, hfu.1, hfu.2]
                      · simpa [emb, Function.update_of_ne hj] using congrFun h1.2.2 j
                    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                        TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                        TC.HasData.outField, LC.Lab2.vField, hl, hx, h1.1, h1.2.1, h1.2.2,
                        and_self, ↓reduceIte, one_mul, Option.bind_some, Option.map_some]
                      have hne_upd : ¬ ((some (Sum.inl (LC.Lab2.ord f u vx)) : Option (LC.Lab2 k ⊕ LC.Lab2 k)) = some (Sum.inl (LC.Lab2.ord fx ux vx))) := by
                        intro h; simp only [Option.some.injEq, Sum.inl.injEq, LC.Lab2.ord.injEq] at h
                        exact hfu ⟨h.1.symm, h.2.1.symm⟩
                      simp [hne_upd]
                  all_goals simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                    TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                    TC.HasData.outField, LC.Lab2.vField, hl, hx, Option.bind_some, Option.map_some]
              · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply]
                by_cases h0 : ω'.1 = x.1
                · rw [if_pos h0, one_mul, if_neg (fun h => h1 ⟨h0, h.1, h.2⟩), zero_mul]
                · rw [if_neg h0, zero_mul, zero_mul]
          | mark f u v =>
            have hlhs_eq : (∑ x,
                  (∑ j, ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' j *
                  (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) j x) *
                  LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i x ω) =
                ∑ x,
                  ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' x *
                  ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
                    LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) x ω := by
              simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
            rw [hlhs_eq]; simp_rw [hZS]
            refine Finset.sum_eq_zero fun x _ => ?_
            cases hx : x.2.2 i with
            | none => simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, hx]
            | some labx =>
              rcases labx with lx | lx <;> (try cases lx)
              · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                  TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                  TC.HasData.outField, LC.Lab2.vField, hl, hx, Option.bind_some, Option.map_some]
              · simp [hZ_zero (.mark _ _ _) trivial]
              all_goals simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                TC.HasData.outField, LC.Lab2.vField, hl, hx, Option.bind_some, Option.map_some]
          | bot =>
            have hlhs_eq : (∑ x,
                  (∑ j, ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' j *
                  (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) j x) *
                  LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i x ω) =
                ∑ x,
                  ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' x *
                  ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
                    LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) x ω := by
              simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
            rw [hlhs_eq]; simp_rw [hZS]
            refine Finset.sum_eq_zero fun x _ => ?_
            cases hx : x.2.2 i with
            | none => simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, hx]
            | some labx =>
              rcases labx with lx | lx <;> (try cases lx) <;>
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                  TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                  TC.HasData.outField, LC.Lab2.vField, hl, hx, Option.bind_some, Option.map_some,
                  hZ_zero .bot trivial]
          | unused =>
            have hlhs_eq : (∑ x,
                  (∑ j, ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' j *
                  (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) j x) *
                  LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i x ω) =
                ∑ x,
                  ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                    envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' x *
                  ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
                    LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) x ω := by
              simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
            rw [hlhs_eq]; simp_rw [hZS]
            refine Finset.sum_eq_zero fun x _ => ?_
            cases hx : x.2.2 i with
            | none => simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, hx]
            | some labx =>
              rcases labx with lx | lx <;> (try cases lx) <;>
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                  TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                  TC.HasData.outField, LC.Lab2.vField, hl, hx, Option.bind_some, Option.map_some,
                  hZ_zero .unused trivial]
        · have hlhs_eq : (∑ x,
                (∑ j, ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                  envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' j *
                (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) j x) *
                LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i x ω) =
              ∑ x,
                ((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ
                  envRegOpRE (R := LC.Ref k) i ((TC.Lens.option (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k))).op (LC.pauli L))) ω' x *
                ((zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
                  LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) i) x ω := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
          rw [hlhs_eq]; simp_rw [hZS]
          refine Finset.sum_eq_zero fun x _ => ?_
          cases hx : x.2.2 i with
          | none => simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
              TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, hx]
          | some labx =>
            rcases labx with lx | lx <;> (try cases lx) <;> cases l <;>
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOpRE_apply,
                TC.Lens.op_apply, TC.Lens.link, TC.Lens.option, TC.Lens.sum,
                TC.HasData.outField, LC.Lab2.vField, hl, hx, Option.bind_some, Option.map_some]
    · rw [if_neg hc]; refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : ω'.1.2 = x.1.2 ∧ ω'.2.1 = x.2.1 ∧ Function.update ω'.2.2 i none = Function.update x.2.2 i none
      · have hne : ¬ (x.1.2 = ω.1.2 ∧ x.2.1 = ω.2.1 ∧ Function.update x.2.2 i none = ω.2.2) :=
          fun h2 => hc ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
        simp [LC.slotOp_apply, hne]
      · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun j _ => ?_) _
        rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.one_apply, envRegOpRE_apply]
        by_cases h0 : ω'.1 = j.1
        · rw [if_pos h0, one_mul]
          by_cases h2 : ω'.2.1 = j.2.1 ∧ Function.update ω'.2.2 i none = Function.update j.2.2 i none
          · rw [if_pos h2]
            by_cases h3 : j.1.2 = x.1.2
            · by_cases h4 : j.2 = x.2
              · exfalso; exact h1 ⟨(congrArg Prod.snd h0).trans h3, h2.1.trans (congrArg Prod.fst h4),
                  h2.2.trans (by rw [congrArg Prod.snd h4])⟩
              · rw [if_neg h4, mul_zero, mul_zero]
            · have hne_zx : zetaInsOp P S j.1 x.1 = 0 := by
                simp only [zetaInsOp, Matrix.kroneckerMap_apply, Matrix.one_apply, h3, ↓reduceIte, mul_zero]
              rw [hne_zx, zero_mul, mul_zero]
          · rw [if_neg h2, zero_mul]
        · rw [if_neg h0, zero_mul, zero_mul]
  ext ω' ω
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hterm, singleSlotOp, Matrix.of_apply]
  by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 i none = ω.2.2
  · simp only [hc, ↓reduceIte]
    cases hl : ω'.2.2 i with
    | none => simp
    | some lab =>
      rcases lab with l | l
      · cases l with
        | ord f u v₁ =>
          simp only [true_and, and_self, ↓reduceIte]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [← mul_assoc, ← Finset.sum_mul, LC.pauli_complete]
          by_cases hv : v₁ = b
          · subst hv; rw [Finset.sum_eq_single a]
            · simp only [and_self, ↓reduceIte, hZ_ord, singleDataOp]
            · intro v₂ _ hv2; simp [hv2.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [if_neg hv, mul_zero]
            refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hv]
        | mark _ _ _ => simp
        | bot => simp
        | unused => simp
      · simp
  · simp [hc]

private theorem sum_pauli_postZetaPauliSample_eq
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (θ : LC.Theta2 k)
    {i : Fin P.L} (hi : P.pattern i = false) (a b : TC.Dat k) (r : SampleSeq P.L des) :
    ∑ L : LC.PIdx k, LC.pauli L a b • postZetaPauliSample P S des p θ i L r =
      (2 ^ k : ℂ) • postZetaSingleSample P S des p θ i a b r := by
  let ℛ_run := TC.Regs.cfg (X := Fin D × P.Mem) (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  let E (L : LC.PIdx k) := ℛ_run.op1 (.slotOut i) (LC.pauli L) *
    (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
    LC.slotOp P (LC.Ref k) VA VB i
  have hslot := sum_pauli_postZetaPauliSlot_eq P S p θ hi a b
  have hhist : ∀ m ≤ P.L,
      ∑ L : LC.PIdx k, LC.pauli L a b • LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E L))) ψ m =
        if (i : ℕ) < m then
          (2 ^ k : ℂ) • LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b))) ψ m
        else
          (∑ L : LC.PIdx k, LC.pauli L a b) •
            LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b))) ψ m := fun m hm => by
    induction m with
    | zero => simp [LC.historyWith_zero, Finset.sum_smul]
    | succ m ih =>
      simp_rw [LC.historyWith, dif_pos (Nat.lt_of_succ_le hm)]
      by_cases h1 : (i : ℕ) < m
      · have hne : (⟨m, hm⟩ : Fin P.L) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hop : ∀ L, LC.insOps P VA VB (LC.insAt P i (E L)) ⟨m, hm⟩ = LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ := fun _ =>
          LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne])
        have hopS : LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b)) ⟨m, hm⟩ = LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ :=
          LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne])
        simp_rw [hop, hopS, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
        rw [ih (by omega), if_pos h1, if_pos (by omega), Matrix.mulVec_smul, Matrix.mulVec_smul]
      · by_cases h2 : m = (i : ℕ)
        · have heq : (⟨m, hm⟩ : Fin P.L) = i := Fin.ext h2
          have hpre : ∀ L, LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E L))) ψ m =
              LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b))) ψ m := fun L => by
            have aux : ∀ m' ≤ m, LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E L))) ψ m' =
                LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b))) ψ m' := fun m' hm' => by
              induction m' with
              | zero => rfl
              | succ m' ih' =>
                rw [LC.historyWith, dif_pos (by omega), LC.historyWith, dif_pos (by omega), ih' (by omega)]
                have hne : (⟨m', by omega⟩ : Fin P.L) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne]),
                    LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne])]
            exact aux m le_rfl
          have hinsE : ∀ L, LC.insOps P VA VB (LC.insAt P i (E L)) i = E L := fun L =>
            LC.insOps_of_eq_some P VA VB (by simp [LC.insAt])
          have hinsS : LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b)) i = singleSlotOp P S p θ i a b :=
            LC.insOps_of_eq_some P VA VB (by simp [LC.insAt])
          simp only [if_neg h1, if_pos (show (i : ℕ) < m + 1 by omega), heq, hpre, hinsE, hinsS]
          let vm := LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b))) ψ m
          calc ∑ L : LC.PIdx k, LC.pauli L a b • (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ (E L *ᵥ vm))
              = LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ ∑ L : LC.PIdx k, (LC.pauli L a b • E L) *ᵥ vm := by
                rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun L _ => by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
            _ = LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ ((∑ L : LC.PIdx k, LC.pauli L a b • E L) *ᵥ vm) := by
                rw [Matrix.sum_mulVec]
            _ = LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ (((2 ^ k : ℂ) • singleSlotOp P S p θ i a b) *ᵥ vm) := by
                rw [hslot]
            _ = (2 ^ k : ℂ) • (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) i *ᵥ (singleSlotOp P S p θ i a b *ᵥ vm)) := by
                rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
        · have hne : (⟨m, hm⟩ : Fin P.L) ≠ i := fun h => h2 (congrArg Fin.val h)
          have hop : ∀ L, LC.insOps P VA VB (LC.insAt P i (E L)) ⟨m, hm⟩ = LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ := fun _ =>
            LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne])
          have hopS : LC.insOps P VA VB (LC.insAt P i (singleSlotOp P S p θ i a b)) ⟨m, hm⟩ = LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ :=
            LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne])
          simp_rw [hop, hopS, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
          rw [ih (by omega), if_neg h1, if_neg (by omega), Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [postZetaPauliSample, postZetaSingleSample, LC.runWith, LC.finalWith]
  simp_rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [hhist P.L le_rfl, if_pos i.isLt, Matrix.mulVec_smul, Matrix.mulVec_smul]

private theorem norm_kron_one_le_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : CMatrix α) (hA : ‖A‖ ≤ 1) : ‖A ⊗ₖ (1 : CMatrix β)‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hm : ∀ a b, ((A ⊗ₖ (1 : CMatrix β)) *ᵥ v) (a, b) = (A *ᵥ fun a' => v (a', b)) a := fun a b => by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, one_pow, one_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  simp_rw [hm _ b]
  exact (TC.sum_norm_sq_mulVec_le A _).trans
    ((mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A])
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _))

set_option maxHeartbeats 1500000 in
private theorem postZetaPauliSample_orth_and_norm
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta2 k) (L : LC.PIdx k) :
    (∀ i₁ i₂ : Fin P.L, P.pattern i₁ = false → P.pattern i₂ = false → (i₁ : ℕ) < (i₂ : ℕ) →
      ∑ r : SampleSeq P.L des,
        star (postZetaPauliSample P S des p θ i₁ L r) ⬝ᵥ postZetaPauliSample P S des p θ i₂ L r = 0) ∧
    (∀ i : Fin P.L, P.pattern i = false →
      ∑ r : SampleSeq P.L des, ∑ ω, ‖postZetaPauliSample P S des p θ i L r ω‖ ^ 2 ≤ 1) := by
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let ψ := LC.basisInput S false
  have hA : VAᴴ * VA = 1 := LC.boxA2_iso S hp (by simp) 0 0 θ
  have hB : VBᴴ * VB = 1 := LC.boxB2_iso S θ
  let ℛ_run := TC.Regs.cfg (X := Fin D × P.Mem) (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    TC.Lens.empty (uvRefDataLens k) TC.Lens.Lawful.empty TC.Lens.Lawful.whole.fst.snd
  let E (i : Fin P.L) := ℛ_run.op1 (.slotOut i) (LC.pauli L) *
    (zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
    LC.slotOp P (LC.Ref k) VA VB i
  have hdev : ∀ v₁ v₂ : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ r : SampleSeq P.L des,
        star (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₁) ⬝ᵥ
          (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₂) = star v₁ ⬝ᵥ v₂ := fun v₁ v₂ => by
    have h1 : ∀ r, star (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₁) ⬝ᵥ
          (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ v₂) =
        star v₁ ⬝ᵥ (((devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
          devOut P (LC.Ref k) (sampleDevice P.L des) r) *ᵥ v₂) := fun r => by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    simp_rw [h1, ← dotProduct_sum, ← Matrix.sum_mulVec,
      devOut_complete P (LC.Ref k) (sampleDevice P.L des), Matrix.one_mulVec]
  constructor
  · intro i₁ i₂ hi1 hi2 h12
    simp_rw [postZetaPauliSample, hdev, LC.runWith, LC.finalWith]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      LC.postOp_isometry P, Matrix.vecMul_one]
    have hstep : ∀ m, (i₂ : ℕ) + 1 ≤ m → m ≤ P.L →
        star (LC.historyWith P (LC.insOps P VA VB (LC.insAt P i₁ (E i₁))) ψ m) ⬝ᵥ
          LC.historyWith P (LC.insOps P VA VB (LC.insAt P i₂ (E i₂))) ψ m = 0 := fun m h1 hm => by
      induction m with
      | zero => omega
      | succ m ih =>
        rw [LC.historyWith, dif_pos (Nat.lt_of_succ_le hm), LC.historyWith, dif_pos (Nat.lt_of_succ_le hm), Matrix.star_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          LC.midOp_isometry P ⟨m, hm⟩,
          Matrix.vecMul_one]
        by_cases heq : m = (i₂ : ℕ)
        · have hm2 : (⟨m, hm⟩ : Fin P.L) = i₂ := Fin.ext heq
          have hne : (⟨m, hm⟩ : Fin P.L) ≠ i₁ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [show LC.insOps P VA VB (LC.insAt P i₁ (E i₁)) ⟨m, hm⟩ = LC.slotOp P (LC.Ref k) VA VB i₂ by
              rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne]), hm2],
            show LC.insOps P VA VB (LC.insAt P i₂ (E i₂)) ⟨m, hm⟩ = E i₂ by
              rw [LC.insOps_of_eq_some P VA VB (show LC.insAt P i₂ (E i₂) ⟨m, hm⟩ = some (E i₂) by simp [LC.insAt, hm2])],
            Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
          have hc : (LC.slotOp P (LC.Ref k) VA VB i₂)ᴴ * E i₂ = 0 :=
            centeredIns_postZetaPauli P S p L θ hi2
          rw [hc, Matrix.vecMul_zero, zero_dotProduct]
        · have hne1 : (⟨m, hm⟩ : Fin P.L) ≠ i₁ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨m, hm⟩ : Fin P.L) ≠ i₂ := fun h => heq (congrArg Fin.val h)
          rw [show LC.insOps P VA VB (LC.insAt P i₁ (E i₁)) ⟨m, hm⟩ = LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ by
              rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne1])],
            show LC.insOps P VA VB (LC.insAt P i₂ (E i₂)) ⟨m, hm⟩ = LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ by
              rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne2])],
            Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            LC.slotOp_adj_mul P VA VB hA hB ⟨m, hm⟩]
          -- `LC.blankProj ⟨m, hm⟩` is `1` on `historyWith ... m`!
          have hbl : ∀ (j : Fin P.L), m ≤ (j : ℕ) →
              ∀ (ops : Fin P.L → CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))),
              (∀ (j' : Fin P.L), (j' : ℕ) < (j : ℕ) →
                ∀ (ω' ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)), ω'.2.2 j ≠ ω.2.2 j → ops j' ω' ω = 0) →
              LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ LC.historyWith P ops ψ m =
              LC.historyWith P ops ψ m := by
            intro j hmj ops hops; funext ω
            simp only [LC.blankProj, Matrix.mulVec_diagonal]
            by_cases h : ω.2.2 j = none; · simp [h]
            · simp only [h, ↓reduceIte, zero_mul]
              have hz : ∀ m' ≤ (j : ℕ), ∀ ω', ω'.2.2 j ≠ none → LC.historyWith P ops ψ m' ω' = 0 := by
                intro m' hm'; induction m' with
                | zero => intro ω' hn; simp only [LC.historyWith_zero, LC.initVec]; exact if_neg fun hb => hn (by rw [hb]; rfl)
                | succ m' ih' =>
                  intro ω' hn; rw [LC.historyWith, dif_pos (by omega), LC.midOp_mulVec_apply]
                  refine Finset.sum_eq_zero fun y' _ => by
                    rw [Matrix.mulVec, dotProduct]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ω2 _ => ?_)
                    by_cases he : ω'.2.2 j = ω2.2.2 j
                    · rw [ih' (by omega) ω2 (he ▸ hn), mul_zero]
                    · rw [hops ⟨m', by omega⟩ (by dsimp only; omega) (y', ω'.2) ω2 he, zero_mul]
              rw [hz m hmj ω h]
          have h1bl := hbl ⟨m, hm⟩ le_rfl (LC.insOps P VA VB (LC.insAt P i₁ (E i₁))) fun j' hj' ω' ω hne => by
            by_cases hji : j' = i₁
            · subst j'
              rw [LC.insOps_of_eq_some P VA VB (show LC.insAt P i₁ (E i₁) i₁ = some (E i₁) by simp [LC.insAt])]
              simp only [E, Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hxy : x.2.2 ⟨m, hm⟩ = ω.2.2 ⟨m, hm⟩
              · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ => ?_) _
                by_cases hrx : x.2.2 ⟨m, hm⟩ = y.2.2 ⟨m, hm⟩
                · have hne' : ω'.2.2 ⟨m, hm⟩ ≠ y.2.2 ⟨m, hm⟩ := by rw [← hrx, hxy]; exact hne
                  have : ℛ_run.op1 (.slotOut i₁) (LC.pauli L) ω' y = 0 := by
                    rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp),
                      op1_env_slotOut_eq_envRegOpRE_p1 (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd, Matrix.kroneckerMap_apply, envRegOpRE_apply]
                    split_ifs with hc
                    · exfalso; exact hne' (by simpa [Function.update_of_ne (show (⟨m, hm⟩ : Fin P.L) ≠ i₁ from hne1)] using congrFun hc.2 ⟨m, hm⟩)
                    · simp
                  rw [this, zero_mul]
                · have hxy2 : y.2 ≠ x.2 := fun h => hrx (congrFun (congrArg Prod.snd h.symm) ⟨m, hm⟩)
                  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hxy2, ↓reduceIte, mul_zero]
              · refine mul_eq_zero_of_right _ ?_
                rw [LC.slotOp_apply, if_neg (fun h1 => hxy (by simpa [Function.update_of_ne (show (⟨m, hm⟩ : Fin P.L) ≠ i₁ from hne1)] using congrFun h1.2.2 ⟨m, hm⟩))]
            · rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hji])]; rw [LC.slotOp_apply]
              refine if_neg fun h1 => hne ?_
              have heq := congrFun h1.2.2 ⟨m, hm⟩
              rwa [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this hj'; omega)] at heq
          have hbl_eq : star (LC.historyWith P (LC.insOps P VA VB (LC.insAt P i₁ (E i₁))) ψ m) ᵥ*
                LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨m, hm⟩ =
              star (LC.historyWith P (LC.insOps P VA VB (LC.insAt P i₁ (E i₁))) ψ m) := by
            rw [show star (LC.historyWith P (LC.insOps P VA VB (LC.insAt P i₁ (E i₁))) ψ m) ᵥ*
                LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨m, hm⟩ =
              star (LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨m, hm⟩ *ᵥ
                LC.historyWith P (LC.insOps P VA VB (LC.insAt P i₁ (E i₁))) ψ m) by
              rw [Matrix.star_mulVec]; congr 1; ext a b
              simp only [Matrix.conjTranspose_apply, LC.blankProj, Matrix.diagonal_apply]
              by_cases hab : a = b
              · subst hab; split_ifs <;> simp
              · simp [hab, Ne.symm hab]]
            exact congrArg star h1bl
          rw [hbl_eq]; exact ih (by omega) (by omega)
    exact hstep P.L i₂.isLt le_rfl
  · intro i hi
    have hsq : ∀ v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [postZetaPauliSample, hsq, ← Complex.re_sum, hdev, ← hsq, LC.runWith, LC.finalWith]
    change ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ P.L) ω‖ ^ 2 ≤ 1
    rw [show ∑ ω, ‖(LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ P.L) ω‖ ^ 2 =
        ∑ ω, ‖LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ P.L ω‖ ^ 2 by
      have h1 := TC.sum_norm_sq_mulVec_eq (LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
        (LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ P.L)
      rw [LC.postOp_isometry P, Matrix.one_mulVec] at h1
      have h2 := TC.sum_norm_sq_mulVec_eq (1 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)))
        (LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ P.L)
      simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec] at h2
      exact h1.trans h2.symm]
    have hstep_n : ∀ m ≤ P.L, ∑ ω, ‖LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ m ω‖ ^ 2 ≤ 1 := fun m hm => by
      induction m with
      | zero =>
        rw [LC.historyWith_zero]
        have hinit_eq : ∑ ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k), ‖LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω‖ ^ 2 =
            ∑ x, ‖ψ x‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          have hcol : ∀ (x : Fin D × P.Mem), ∑ re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ‖LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ (x, re)‖ ^ 2 =
            ∑ rf : LC.Ref k, ‖∑ j, P.pre x j * ψ (j, rf)‖ ^ 2 := fun x => by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun rf _ => by
              rw [Finset.sum_eq_single TC.Env.blank]
              · simp [LC.initVec]
              · intro e _ he; simp [LC.initVec, he]
              · intro h; exact (h (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl fun x _ => hcol x, Finset.sum_comm,
            show ∑ x, ‖ψ x‖ ^ 2 = ∑ rf : LC.Ref k, ∑ j : Fin 2 × Fin D, ‖ψ (j, rf)‖ ^ 2 from Fintype.sum_prod_type_right _]
          refine Finset.sum_congr rfl fun rf _ => ?_
          have h1 := TC.sum_norm_sq_mulVec_eq P.pre (fun j => ψ (j, rf))
          rw [P.pre_iso, Matrix.one_mulVec] at h1
          have h2 := TC.sum_norm_sq_mulVec_eq (1 : CMatrix (Fin 2 × Fin D)) (fun j => ψ (j, rf))
          simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec] at h2
          exact h1.trans h2.symm
        exact hinit_eq.le.trans_eq (LC.basisInput_norm S false)
      | succ m ih =>
        rw [LC.historyWith, dif_pos (Nat.lt_of_succ_le hm)]
        let vm := LC.insOps P VA VB (LC.insAt P i (E i)) ⟨m, hm⟩ *ᵥ LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ m
        have hm1 : ∑ ω, ‖(LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨m, hm⟩ *ᵥ vm) ω‖ ^ 2 =
            ∑ ω, ‖vm ω‖ ^ 2 := by
          have h1 := TC.sum_norm_sq_mulVec_eq (LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨m, hm⟩) vm
          rw [LC.midOp_isometry P ⟨m, hm⟩,
            Matrix.one_mulVec] at h1
          have h2 := TC.sum_norm_sq_mulVec_eq (1 : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))) vm
          simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec] at h2
          exact h1.trans h2.symm
        rw [hm1]
        have hslot_le : ∀ v, ∑ ω, ‖(LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := fun v => by
          have h1 := TC.sum_norm_sq_mulVec_eq (LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩) v
          rw [LC.slotOp_adj_mul P VA VB hA hB ⟨m, hm⟩] at h1
          refine h1.le.trans ?_
          simp only [dotProduct, LC.blankProj, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs
          · rw [one_mul, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          · simp [sq_nonneg]
        by_cases heq : (⟨m, hm⟩ : Fin P.L) = i
        · dsimp only [vm]
          rw [LC.insOps_of_eq_some P VA VB (show LC.insAt P i (E i) ⟨m, hm⟩ = some (E i) by rw [heq]; simp [LC.insAt])]
          let Z1 := zetaInsOp P S ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
          let v0 := LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ m
          let v1 := LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ *ᵥ v0
          let v2 := Z1 *ᵥ v1
          have hmul : E i *ᵥ v0 = ℛ_run.op1 (.slotOut i) (LC.pauli L) *ᵥ v2 := by
            dsimp only [v2, v1, Z1, E]
            rw [show LC.slotOp P (LC.Ref k) VA VB i = LC.slotOp P (LC.Ref k) VA VB ⟨m, hm⟩ by rw [heq]]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [show E i *ᵥ LC.historyWith P (LC.insOps P VA VB (LC.insAt P i (E i))) ψ m =
              ℛ_run.op1 (.slotOut i) (LC.pauli L) *ᵥ v2 from hmul]
          have hs1 : ∑ ω, ‖(ℛ_run.op1 (.slotOut i) (LC.pauli L) *ᵥ v2) ω‖ ^ 2 ≤ ∑ ω, ‖v2 ω‖ ^ 2 := by
            have h1 := TC.sum_norm_sq_mulVec_eq (ℛ_run.op1 (.slotOut i) (LC.pauli L)) v2
            rw [TC.Regs.op1_conjTranspose, ← TC.Regs.op1_mul, (LC.pauli_isHermitian L).eq, LC.pauli_mul_self] at h1
            have hdiag : ∀ a a', (ℛ_run.op1 (.slotOut i) (1 : CMatrix (TC.Dat k))) a a' =
                if a = a' ∧ ((ℛ_run.lens (.slotOut i)).get a).isSome then 1 else 0 := fun a a' => by
              let ℓ := ℛ_run.lens (.slotOut i)
              have hℓ := ℛ_run.lawful (.slotOut i)
              change ℓ.op 1 a a' = if a = a' ∧ (ℓ.get a).isSome then 1 else 0
              rw [TC.Lens.op_apply]
              cases hl : ℓ.link a a' with
              | none =>
                simp only [Option.elim_none]
                split_ifs with h
                · exfalso; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.2
                  have hlk := (TC.Lens.link_eq_some_iff hℓ (v := v) (v' := v)).2 ⟨hv, by rw [hℓ.set_get a v hv, h.1]⟩
                  rw [hl] at hlk; cases hlk
                · rfl
              | some q =>
                rcases (TC.Lens.link_eq_some_iff hℓ).1 hl with ⟨ha, hset⟩
                simp only [Option.elim_some, Matrix.one_apply, ha, Option.isSome_some, and_true]
                by_cases hq : q.1 = q.2
                · rw [if_pos hq]
                  have haeq : a = a' := by rw [← hset, ← hq, hℓ.set_get a q.1 ha]
                  have hne : ¬ ℓ.get a = none := by rw [show ℓ.get a = some q.1 from ha]; simp
                  simp [← haeq, hne]
                · rw [if_neg hq, if_neg (fun h => hq (Option.some.inj (by rw [← ha, h.1, ← hset, hℓ.get_set a q.2, ha, Option.map_some])))]
            rw [show ℛ_run.op1 (.slotOut i) 1 = Matrix.diagonal (fun a => if ((ℛ_run.lens (.slotOut i)).get a).isSome then 1 else 0) by
              ext a a'; rw [hdiag, Matrix.diagonal_apply]; by_cases haa : a = a' <;> simp [haa]] at h1
            refine h1.le.trans ?_
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs
            · rw [one_mul, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
            · simp [sq_nonneg]
          have hs2 : ∑ ω, ‖v2 ω‖ ^ 2 ≤ ∑ ω, ‖v1 ω‖ ^ 2 := by
            have h1 := TC.sum_norm_sq_mulVec_eq Z1 v1
            have hZZ : Z1ᴴ * Z1 = Matrix.diagonal (fun ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                if S.path ω.1.1 = some .one then 1 else 0) := by
              have hZ1 : Z1ᴴ * Z1 = (S.pathProj .one ⊗ₖ (1 : CMatrix P.Mem)) ⊗ₖ
                  (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
                dsimp only [Z1]
                rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                  (zetaInsOp_isHermitian P S).eq, ← Matrix.mul_kronecker_mul, zetaInsOp_mul_self, Matrix.mul_one]
              rw [hZ1]
              ext ⟨⟨d₁, m₁⟩, re₁⟩ ⟨⟨d₂, m₂⟩, re₂⟩
              simp only [Matrix.kroneckerMap_apply, S.pathProj_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
              by_cases h1' : d₁ = d₂ ∧ m₁ = m₂ ∧ re₁ = re₂
              · rcases h1' with ⟨rfl, rfl, rfl⟩; simp
              · have hne : ¬ ((d₁ = d₂ ∧ m₁ = m₂) ∧ re₁ = re₂) := fun h => h1' ⟨h.1.1, h.1.2, h.2⟩
                rw [if_neg hne]
                by_cases hd : d₁ = d₂
                · by_cases hm' : m₁ = m₂
                  · have hre : re₁ ≠ re₂ := fun h => h1' ⟨hd, hm', h⟩; simp [hre]
                  · simp [hm']
                · simp [hd]
            rw [hZZ] at h1
            refine h1.le.trans ?_
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs
            · rw [one_mul, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
            · simp [sq_nonneg]
          exact hs1.trans (hs2.trans ((hslot_le v0).trans (ih (by omega))))
        · dsimp only [vm]
          rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, heq])]
          exact (hslot_le _).trans (ih (by omega))
    exact hstep_n P.L le_rfl

/-! ### Auxiliary protocol `P'` for the matrix-unit Bell rewrite -/

private noncomputable def path1EquivD (D k : ℕ) : Fin D × Fin 3 × TC.Dat k ≃ Fin (D * 3 * 2 ^ k) :=
  Fintype.equivFinOfCardEq (by simp [TC.card_dat, mul_assoc])

private def path1BoxA (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k) (a : TC.Dat k) :
    Matrix (Fin (D * 3 * 2 ^ k) × LC.Lab2 k) (Fin (D * 3 * 2 ^ k)) ℂ :=
  let eD := path1EquivD D k
  Matrix.of fun ⟨d', lab⟩ d =>
    let ⟨x', fl', tag'⟩ := eD.symm d'
    let ⟨x, fl, tag⟩ := eD.symm d
    match fl with
    | 0 => if fl' = 0 ∧ tag' = tag then LC.branchA2 S p θ lab x' x else 0
    | 1 =>
      match lab with
      | .ord f u b =>
        if (∃ h v, x = S.lvl .zero h v) then
          if fl' = 1 ∧ tag' = tag + b then singleDataOp S a p θ (.ord f u b) x' x else 0
        else if fl' = 2 ∧ tag' = tag then LC.branchA2 S p θ (.ord f u b) x' x else 0
      | l => if fl' = 2 ∧ tag' = tag then LC.branchA2 S p θ l x' x else 0
    | 2 =>
      match lab with
      | .ord f u b =>
        if (∃ h v, x = S.lvl .zero h v) then
          if fl' = 2 ∧ tag' = tag then LC.branchA2 S p θ (.ord f u b) x' x else 0
        else if fl' = 1 ∧ tag' = tag then LC.branchA2 S p θ (.ord f u b) x' x else 0
      | l => if fl' = 1 ∧ tag' = tag then LC.branchA2 S p θ l x' x else 0

set_option maxHeartbeats 800000 in
private theorem path1BoxA_iso (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta2 k) (a : TC.Dat k) :
    (path1BoxA S p θ a)ᴴ * path1BoxA S p θ a = 1 := by
  let eD := path1EquivD D k
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have hamp_sq : star (LC.amp2 k) * LC.amp2 k = ((2 * (2 : ℝ) ^ k)⁻¹ : ℂ) := by
    rw [LC.amp2, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hsqrt_sq : star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1p]
  have hboxA : ∀ x₁ x₂ : Fin D,
      ∑ lab : LC.Lab2 k, ∑ x' : Fin D, star (LC.branchA2 S p θ lab x' x₁) * LC.branchA2 S p θ lab x' x₂ =
        if x₁ = x₂ then 1 else 0 := fun x₁ x₂ => by
    have h := congrFun (congrFun (LC.boxA2_iso S hp (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num) 0 0 θ) x₁) x₂
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun lab _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [Matrix.conjTranspose_apply,
      show LC.boxA2 S p 0 0 0 θ (x', lab) x₁ = LC.branchA2 S p θ lab x' x₁ from
        congrFun (congrFun (krausOf_boxA2_zero S p θ lab) x') x₁,
      show LC.boxA2 S p 0 0 0 θ (x', lab) x₂ = LC.branchA2 S p θ lab x' x₂ from
        congrFun (congrFun (krausOf_boxA2_zero S p θ lab) x') x₂]
  have hsingle_sum : ∀ (x₁ x₂ : Fin D) (tag₁ tag₂ : TC.Dat k),
      (∃ h v, x₁ = S.lvl .zero h v) → (∃ h v, x₂ = S.lvl .zero h v) →
      ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ b : TC.Dat k, ∑ x' : Fin D, ∑ tag' : TC.Dat k,
        star (if tag' = tag₁ + b then singleDataOp S a p θ (.ord f u b) x' x₁ else 0) *
        (if tag' = tag₂ + b then singleDataOp S a p θ (.ord f u b) x' x₂ else 0) =
      if x₁ = x₂ ∧ tag₁ = tag₂ then ((1 - p : ℝ) : ℂ) else 0 := by
    rintro x₁ x₂ tag₁ tag₂ ⟨h₁, u₁, rfl⟩ ⟨h₂, u₂, rfl⟩
    have htag_eq : ∀ b : TC.Dat k, tag₁ + b = tag₂ + b ↔ tag₁ = tag₂ := fun b =>
      ⟨fun h => funext fun i => by have hi := congrFun h i; change tag₁ i + b i = tag₂ i + b i at hi; exact add_right_cancel hi,
       fun h => h ▸ rfl⟩
    have hs_eval : ∀ h0 u0 f u b x',
        singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h0 u0) =
        if u = u0 then
          match S.e x' with
          | Sum.inl (.one, h', d') =>
              if h' = h0 + f then
                LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.flowSign (h0 + f) : ℂ) * (LC.gate2 θ.G (h0 + f))ᴴ d' a
              else 0
          | _ => 0
        else 0 := fun h0 u0 f u b x' => by
      simp only [singleDataOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      rcases S.lvl_or_unusedLvl x' with ⟨xx', hx', dx', rfl⟩ | ⟨a', rfl⟩
      · simp only [TC.Sectors.coreOp_apply_lvl_lvl, S.e_lvl, Matrix.single_apply, Matrix.mul_apply]
        by_cases hu : u = u0
        · subst hu; rw [if_pos rfl]
          by_cases hx1 : xx' = .one
          · subst hx1; rw [Finset.sum_eq_single h0]
            · simp only [and_self, ↓reduceIte, mul_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ]
              by_cases hh : hx' = h0 + f
              · subst hh; simp [mul_assoc]
              · simp [hh, Ne.symm hh, mul_assoc]
            · intro h _ hh; simp [hh, hh.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · symm; dsimp only; cases xx' <;> simp_all [Matrix.single_apply]
        · rw [if_neg hu]; refine Finset.sum_eq_zero fun h _ => ?_
          simp [Matrix.mul_apply, hu]
      · simp [TC.Sectors.coreOp_apply_unusedLvl_left, S.e_unusedLvl]
    have hsum_t : ∀ f u b x',
        ∑ tag' : TC.Dat k,
          star (if tag' = tag₁ + b then singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₁ u₁) else 0) *
          (if tag' = tag₂ + b then singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₂ u₂) else 0) =
        if tag₁ = tag₂ then
          star (singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₁ u₁)) *
          singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₂ u₂)
        else 0 := fun f u b x' => by
      rw [Finset.sum_eq_single (tag₁ + b)]
      · by_cases ht : tag₁ = tag₂
        · simp [ht]
        · simp [ht, (htag_eq b).not.2 ht]
      · intro tag' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hsum_t]
    by_cases ht : tag₁ = tag₂
    · simp only [ht, ↓reduceIte, and_true]
      have hG : ∀ f : Fin 2, ∑ d' : TC.Dat k,
          star ((LC.gate2 θ.G (h₁ + f))ᴴ d' a) * (LC.gate2 θ.G (h₁ + f))ᴴ d' a = 1 := fun f => by
        have hu := Matrix.mem_unitaryGroup_iff.1 (θ.G.get (h₁ + f)).2
        have h0 := congrFun (congrFun hu a) a
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h0
        simpa [Matrix.conjTranspose_apply, mul_comm] using h0
      by_cases hx : S.lvl .zero h₁ u₁ = S.lvl .zero h₂ u₂
      · have heq := S.lvl_inj.1 hx
        rcases heq with ⟨_, rfl, rfl⟩
        simp only [if_pos rfl]
        have hinner : ∀ f b : Fin 2, True := fun _ _ => trivial
        have hval : ∀ f : Fin 2, ∀ b : TC.Dat k,
            ∑ u : TC.Dat k, ∑ x' : Fin D,
              star (singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₁ u₁)) *
              singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₁ u₁) =
            ((2 * (2 : ℝ) ^ k)⁻¹ : ℂ) * ((1 - p : ℝ) : ℂ) := fun f b => by
          rw [Finset.sum_eq_single u₁]
          · let S1 := (Finset.univ : Finset (TC.Dat k)).image fun d' => S.lvl .one (h₁ + f) d'
            rw [← Finset.sum_subset (Finset.subset_univ S1)]
            · rw [Finset.sum_image fun _ _ _ _ he => (S.lvl_inj.1 he).2.2]
              have ht' : ∀ d', star (singleDataOp S a p θ (.ord f u₁ b) (S.lvl .one (h₁ + f) d') (S.lvl .zero h₁ u₁)) *
                    singleDataOp S a p θ (.ord f u₁ b) (S.lvl .one (h₁ + f) d') (S.lvl .zero h₁ u₁) =
                  ((2 * (2 : ℝ) ^ k)⁻¹ : ℂ) * ((1 - p : ℝ) : ℂ) *
                    (star ((LC.gate2 θ.G (h₁ + f))ᴴ d' a) * (LC.gate2 θ.G (h₁ + f))ᴴ d' a) := fun d' => by
                simp only [hs_eval h₁ u₁ f u₁ b (S.lvl .one (h₁ + f) d'), S.e_lvl, ↓reduceIte]
                have hfs : star (LC.flowSign (h₁ + f) : ℂ) * (LC.flowSign (h₁ + f) : ℂ) = 1 := by
                  have hy : h₁ + f = 0 ∨ h₁ + f = 1 := by
                    generalize h₁ + f = y; fin_cases y <;> simp
                  rcases hy with hy | hy <;> simp [hy, LC.flowSign]
                calc _ = (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
                        (star (LC.flowSign (h₁ + f) : ℂ) * (LC.flowSign (h₁ + f) : ℂ)) *
                        (star ((LC.gate2 θ.G (h₁ + f))ᴴ d' a) * (LC.gate2 θ.G (h₁ + f))ᴴ d' a) := by
                          simp [star_mul']; ring
                  _ = _ := by rw [hamp_sq, hsqrt_sq, hfs, mul_one]
              simp_rw [ht', ← Finset.mul_sum, hG f, mul_one]
            · intro x' _ hx'
              rw [hs_eval h₁ u₁ f u₁ b x', if_pos rfl]
              cases he' : S.e x' with
              | inr _ => simp
              | inl q => rcases q with ⟨xx', hx'', dx'⟩
                         cases xx' <;> simp
                         intro hh'; subst hh'; exfalso; apply hx'
                         refine Finset.mem_image.2 ⟨dx', Finset.mem_univ _, ?_⟩
                         exact (S.e.injective (by simpa [S.e_lvl] using he')).symm
          · intro u _ hu; simp [hs_eval h₁ u₁ f u b, hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        trans ∑ f : Fin 2, ∑ b : TC.Dat k, ∑ u : TC.Dat k, ∑ x' : Fin D,
            star (singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₁ u₁)) *
            singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₁ u₁)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        simp only [hval, Finset.sum_const, Finset.card_univ, TC.card_dat, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2pos : (2 : ℂ) ^ k ≠ 0 := by positivity
        field_simp [h2pos]; norm_num
      · simp only [if_neg hx]
        refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x' _ => ?_
        rw [hs_eval h₁ u₁ f u b x', hs_eval h₂ u₂ f u b x']
        by_cases h1u : u = u₁
        · subst h1u
          by_cases h2u : u = u₂
          · subst h2u
            have hh : h₁ ≠ h₂ := fun he => hx (by subst he; rfl)
            have hh' : h₁ + f ≠ h₂ + f := fun he => hh (add_right_cancel he)
            rw [if_pos rfl, if_pos rfl]; cases S.e x' with
            | inr _ => simp
            | inl q => rcases q with ⟨xx', hx'', dx'⟩; cases xx' <;> simp; by_cases h' : hx'' = h₁ + f <;> simp [h', hh', Ne.symm hh']
          · rw [if_neg h2u, mul_zero]
        · by_cases h2u : u = u₂
          · rw [if_neg h1u, star_zero, zero_mul]
          · simp [h1u, h2u]
    · simp [ht]
  ext d₁ d₂
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hre : ∀ (F : Fin (D * 3 * 2 ^ k) → ℂ), ∑ d', F d' = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
    fun F => (Equiv.sum_comp eD F).symm
  simp_rw [hre, Fintype.sum_prod_type]
  rcases h1 : eD.symm d₁ with ⟨x₁, fl₁, tag₁⟩
  rcases h2 : eD.symm d₂ with ⟨x₂, fl₂, tag₂⟩
  have hinj : (d₁ = d₂) ↔ (x₁ = x₂ ∧ fl₁ = fl₂ ∧ tag₁ = tag₂) := by
    rw [← eD.symm.injective.eq_iff, h1, h2]; simp
  rw [show (if d₁ = d₂ then (1 : ℂ) else 0) = if x₁ = x₂ ∧ fl₁ = fl₂ ∧ tag₁ = tag₂ then 1 else 0 by
    simp only [hinj]]
  -- Split by `(fl₁, fl₂)`!
  fin_cases fl₁ <;> fin_cases fl₂
  · -- (0, 0): plain boxA2 on `fl' = 0`!
    have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
    simp only [Matrix.conjTranspose_apply]
    have hterm_00 : ∀ x' fl' tag' lab,
        star (path1BoxA S p θ a (eD (x', fl', tag'), lab) d₁) *
          path1BoxA S p θ a (eD (x', fl', tag'), lab) d₂ =
        star (if fl' = 0 ∧ tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
          (if fl' = 0 ∧ tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) :=
      fun x' fl' tag' lab => by
        simp only [path1BoxA, Matrix.of_apply, eD, hsym,
          show (path1EquivD D k).symm.toFun d₁ = (x₁, 0, tag₁) from h1,
          show (path1EquivD D k).symm.toFun d₂ = (x₂, 0, tag₂) from h2,
          true_and, ↓reduceIte]
    have hfl_single : ∀ x' : Fin D, ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
        star (if fl' = 0 ∧ tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
        (if fl' = 0 ∧ tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) =
      ∑ lab : LC.Lab2 k,
        if tag₁ = tag₂ then star (LC.branchA2 S p θ lab x' x₁) * LC.branchA2 S p θ lab x' x₂ else 0 := fun x' => by
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp only [true_and]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lab _ => ?_
        rw [Finset.sum_eq_single tag₁]
        · by_cases h : tag₁ = tag₂ <;> simp [h]
        · intro t _ ht; simp [ht]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro fl' _ hfl; simp [hfl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    refine (Finset.sum_congr rfl fun x' _ =>
      (Finset.sum_congr rfl fun fl' _ => Finset.sum_congr rfl fun tag' _ =>
        Finset.sum_congr rfl fun lab _ => hterm_00 x' fl' tag' lab).trans (hfl_single x')).trans ?_
    rw [Finset.sum_comm]
    by_cases ht : tag₁ = tag₂
    · simp only [ht, ↓reduceIte, and_true]; exact hboxA x₁ x₂
    · simp [ht]
  · -- (0, 1): disjoint `fl'`!
    rw [if_neg (by intro h; exact (by decide : (0 : Fin 3) ≠ 1) h.2.1)]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ => Finset.sum_eq_zero fun tag' _ =>
      Finset.sum_eq_zero fun lab _ => ?_
    have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
    change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₁) *
      path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₂ = 0
    simp only [path1BoxA, Matrix.of_apply, hsym,
      show (path1EquivD D k).symm.toFun d₁ = (x₁, 0, tag₁) from h1,
      show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2]
    by_cases hf : fl' = 0
    · subst hf; cases lab <;> simp [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide]
    · simp [hf]
  · -- (0, 2): disjoint `fl'`!
    rw [if_neg (by intro h; exact (by decide : (0 : Fin 3) ≠ 2) h.2.1)]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ => Finset.sum_eq_zero fun tag' _ =>
      Finset.sum_eq_zero fun lab _ => ?_
    have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
    change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₁) *
      path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₂ = 0
    simp only [path1BoxA, Matrix.of_apply, hsym,
      show (path1EquivD D k).symm.toFun d₁ = (x₁, 0, tag₁) from h1,
      show (path1EquivD D k).symm.toFun d₂ = (x₂, 2, tag₂) from h2]
    by_cases hf : fl' = 0
    · subst hf; cases lab <;> simp [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide]
    · simp [hf]
  · -- (1, 0): disjoint `fl'`!
    rw [if_neg (by intro h; exact (by decide : (1 : Fin 3) ≠ 0) h.2.1)]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ => Finset.sum_eq_zero fun tag' _ =>
      Finset.sum_eq_zero fun lab _ => ?_
    have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
    change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₁) *
      path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₂ = 0
    simp only [path1BoxA, Matrix.of_apply, hsym,
      show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
      show (path1EquivD D k).symm.toFun d₂ = (x₂, 0, tag₂) from h2]
    by_cases hf : fl' = 0
    · subst hf; cases lab <;> simp [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide]
    · simp [hf]
  · -- (1, 1): diagonal!
    simp only [true_and, and_true]
    by_cases hz1 : ∃ h v, x₁ = S.lvl .zero h v
    · by_cases hz2 : ∃ h v, x₂ = S.lvl .zero h v
      · -- Both on `.zero`: `.ord` goes to `(1, tag+b)` via `singleDataOp`, `.mark` goes to `(2, tag)` via `branchA2`!
        have hmark_sum : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ x' : Fin D,
            star (LC.branchA2 S p θ (.mark f u v) x' x₁) * LC.branchA2 S p θ (.mark f u v) x' x₂ =
            if x₁ = x₂ then (p : ℂ) else 0 := by
          rcases hz1 with ⟨h₁, u₁, rfl⟩; rcases hz2 with ⟨h₂, u₂, rfl⟩
          -- Subtract `∑ ord` from `hboxA`!
          have hord0 : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ x' : Fin D,
              star (LC.branchA2 S p θ (.ord f u v) x' (S.lvl .zero h₁ u₁)) *
              LC.branchA2 S p θ (.ord f u v) x' (S.lvl .zero h₂ u₂) =
              if S.lvl .zero h₁ u₁ = S.lvl .zero h₂ u₂ then ((1 - p : ℝ) : ℂ) else 0 := by
            have hb_eval : ∀ h0 u0 f u v x',
                LC.branchA2 S p θ (.ord f u v) x' (S.lvl .zero h0 u0) =
                if u = u0 then
                  match S.e x' with
                  | Sum.inl (.one, h', d') =>
                      if h' = h0 + f then LC.amp2 k * (Real.sqrt (1 - p) : ℂ) * (LC.gate2 θ.G (h0 + f))ᴴ d' v else 0
                  | _ => 0
                else 0 := fun h0 u0 f u v x' => by
              simp only [LC.branchA2, LC.flipWire, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
              rcases S.lvl_or_unusedLvl x' with ⟨xx', hx', dx', rfl⟩ | ⟨a', rfl⟩
              · simp only [TC.Sectors.coreOp_apply_lvl_lvl, S.e_lvl, Matrix.single_apply, Matrix.mul_apply,
                  Matrix.one_apply, show (TC.Path.zero = .one) = False by decide, if_false, Finset.sum_const_zero, add_zero]
                by_cases hu : u = u0
                · subst hu; rw [if_pos rfl]
                  by_cases hx1 : xx' = .one
                  · subst hx1; rw [Finset.sum_eq_single h0]
                    · simp only [and_self, ↓reduceIte, mul_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ]
                      by_cases hh : hx' = h0 + f
                      · subst hh; simp [Matrix.one_apply, Finset.sum_ite_eq, mul_assoc]
                      · simp [hh, Ne.symm hh]
                    · intro h _ hh; simp only [hh, hh.symm, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
                    · intro h; exact (h (Finset.mem_univ _)).elim
                  · simp [hx1, Ne.symm hx1]
                · rw [if_neg hu]
                  refine mul_eq_zero_of_right _ ?_
                  have h1 : ∀ x : Fin 2, ∑ x₁ : TC.Dat k,
                      (∑ x₂ : TC.Dat k, (LC.gate2 θ.G (x + f))ᴴ dx' x₂ * if v = x₂ ∧ u = x₁ then (1 : ℂ) else 0) *
                        (1 : Fin 2 → CMatrix (TC.Dat k)) x x₁ u0 = 0 := fun x =>
                    Finset.sum_eq_zero fun x₁ _ => by
                      by_cases hxu : u = x₁
                      · subst hxu; rw [show (1 : Fin 2 → CMatrix (TC.Dat k)) x u u0 = 0 from Matrix.one_apply_ne hu, mul_zero]
                      · rw [Finset.sum_eq_zero fun _ _ => by simp [hxu], zero_mul]
                  simp only [show (TC.Path.one = .zero) = False by decide, and_false, ↓reduceIte,
                    zero_mul, Finset.sum_const_zero, add_zero, h1, mul_zero]
              · simp [TC.Sectors.coreOp_apply_unusedLvl_left, S.e_unusedLvl]
            have hG : ∀ f : Fin 2, ∑ v : TC.Dat k, ∑ d' : TC.Dat k,
                star ((LC.gate2 θ.G (h₁ + f))ᴴ d' v) * (LC.gate2 θ.G (h₁ + f))ᴴ d' v = (2 ^ k : ℂ) := fun f => by
              have hu := Matrix.mem_unitaryGroup_iff.1 (θ.G.get (h₁ + f)).2
              have hv : ∀ v : TC.Dat k, ∑ d', star ((LC.gate2 θ.G (h₁ + f))ᴴ d' v) * (LC.gate2 θ.G (h₁ + f))ᴴ d' v = 1 := fun v => by
                have h0 := congrFun (congrFun hu v) v; rw [Matrix.mul_apply, Matrix.one_apply_eq] at h0
                simpa [Matrix.conjTranspose_apply, mul_comm] using h0
              simp_rw [hv, Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
            by_cases hx : S.lvl .zero h₁ u₁ = S.lvl .zero h₂ u₂
            · rcases S.lvl_inj.1 hx with ⟨_, rfl, rfl⟩; simp only [if_pos rfl]
              have hval : ∀ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ x' : Fin D,
                  star (LC.branchA2 S p θ (.ord f u v) x' (S.lvl .zero h₁ u₁)) *
                  LC.branchA2 S p θ (.ord f u v) x' (S.lvl .zero h₁ u₁) = ((2 : ℝ)⁻¹ * (1 - p) : ℂ) := fun f => by
                rw [Finset.sum_eq_single u₁]
                · let S1 := (Finset.univ : Finset (TC.Dat k)).image fun d' => S.lvl .one (h₁ + f) d'
                  have hs1 : ∀ v, ∑ x' : Fin D,
                        star (LC.branchA2 S p θ (.ord f u₁ v) x' (S.lvl .zero h₁ u₁)) *
                        LC.branchA2 S p θ (.ord f u₁ v) x' (S.lvl .zero h₁ u₁) =
                      ((2 * (2 : ℝ) ^ k)⁻¹ * (1 - p) : ℂ) * ∑ d' : TC.Dat k,
                        star ((LC.gate2 θ.G (h₁ + f))ᴴ d' v) * (LC.gate2 θ.G (h₁ + f))ᴴ d' v := fun v => by
                    rw [← Finset.sum_subset (Finset.subset_univ S1)]
                    · rw [Finset.sum_image fun _ _ _ _ he => (S.lvl_inj.1 he).2.2, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun d' _ => ?_
                      rw [hb_eval h₁ u₁ f u₁ v (S.lvl .one (h₁ + f) d'), if_pos rfl, S.e_lvl]; dsimp only; rw [if_pos rfl]
                      calc _ = (star (LC.amp2 k) * LC.amp2 k) * (star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
                              (star ((LC.gate2 θ.G (h₁ + f))ᴴ d' v) * (LC.gate2 θ.G (h₁ + f))ᴴ d' v) := by
                                simp [star_mul']; ring
                        _ = _ := by rw [hamp_sq, hsqrt_sq]; push_cast; ring
                    · intro x' _ hx'; rw [hb_eval h₁ u₁ f u₁ v x', if_pos rfl]
                      cases he' : S.e x' with
                      | inr _ => simp
                      | inl q => rcases q with ⟨xx', hx'', dx'⟩; cases xx' <;> simp; intro hh'; subst hh'
                                 exfalso; exact hx' (Finset.mem_image.2 ⟨dx', Finset.mem_univ _,
                                   (S.e.injective (by simpa [S.e_lvl] using he')).symm⟩)
                  simp_rw [hs1, ← Finset.mul_sum, hG f]
                  have h2pos : (2 : ℂ) ^ k ≠ 0 := by positivity
                  push_cast; field_simp [h2pos]
                · intro u _ hu; simp [hb_eval h₁ u₁ f u, hu]
                · intro h; exact (h (Finset.mem_univ _)).elim
              simp_rw [hval]; rw [Fin.sum_univ_two]; push_cast; ring
            · simp only [if_neg hx]
              refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u _ =>
                Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x' _ => ?_
              rw [hb_eval h₁ u₁ f u v x', hb_eval h₂ u₂ f u v x']
              by_cases h1u : u = u₁
              · subst h1u; by_cases h2u : u = u₂
                · subst h2u
                  have hh : h₁ ≠ h₂ := fun he => hx (by subst he; rfl)
                  have hh' : h₁ + f ≠ h₂ + f := fun he => hh (add_right_cancel he)
                  rw [if_pos rfl, if_pos rfl]; cases S.e x' with
                  | inr _ => simp
                  | inl q => rcases q with ⟨xx', hx'', dx'⟩; cases xx' <;> simp; by_cases h' : hx'' = h₁ + f <;> simp [h', hh', Ne.symm hh']
                · simp [h2u]
              · simp [h1u]
          have htot := hboxA (S.lvl .zero h₁ u₁) (S.lvl .zero h₂ u₂)
          rw [LC.Lab2.sum_univ] at htot
          have hbz : ∀ x', LC.branchA2 S p θ .bot x' (S.lvl .zero h₂ u₂) = 0 := fun x' => by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', hx', dx', rfl⟩ | ⟨a', rfl⟩
            · simp only [LC.branchA2, S.pathProj_apply, S.path_lvl, Option.some.injEq]
              split_ifs with h
              · exact absurd (h.2 ▸ (S.lvl_inj.1 h.1).1) (by decide)
              · rfl
            · simp only [LC.branchA2, S.pathProj_apply, S.path_lvl, Option.some.injEq,
                S.lvl_ne_unusedLvl, (S.lvl_ne_unusedLvl _ _ _ _).symm, false_and, ↓reduceIte]
          have huz : ∀ x', LC.branchA2 S p θ .unused x' (S.lvl .zero h₂ u₂) = 0 := fun x' => by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', hx', dx', rfl⟩ | ⟨a', rfl⟩ <;>
              simp [LC.branchA2, S.unusedProj_apply]
          simp_rw [hbz, huz, mul_zero, Finset.sum_const_zero, add_zero] at htot
          have heq : (∑ f, ∑ u, ∑ v, ∑ x', star (LC.branchA2 S p θ (.mark f u v) x' (S.lvl .zero h₁ u₁)) *
                LC.branchA2 S p θ (.mark f u v) x' (S.lvl .zero h₂ u₂)) =
              (if S.lvl .zero h₁ u₁ = S.lvl .zero h₂ u₂ then 1 else 0) -
              (∑ f, ∑ u, ∑ v, ∑ x', star (LC.branchA2 S p θ (.ord f u v) x' (S.lvl .zero h₁ u₁)) *
                LC.branchA2 S p θ (.ord f u v) x' (S.lvl .zero h₂ u₂)) := by
            linear_combination htot
          rw [heq, hord0]; by_cases h : S.lvl .zero h₁ u₁ = S.lvl .zero h₂ u₂ <;> simp [h]
        have hs_val := hsingle_sum x₁ x₂ tag₁ tag₂ hz1 hz2
        have hfl_split : ∀ x',
            ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₂, 1, tag₂)) =
            (∑ f, ∑ u, ∑ b, ∑ tag',
              star (if tag' = tag₁ + b then singleDataOp S a p θ (.ord f u b) x' x₁ else 0) *
              (if tag' = tag₂ + b then singleDataOp S a p θ (.ord f u b) x' x₂ else 0)) +
            (if tag₁ = tag₂ then ∑ f, ∑ u, ∑ v,
              star (LC.branchA2 S p θ (.mark f u v) x' x₁) * LC.branchA2 S p θ (.mark f u v) x' x₂ else 0) := by
          intro x'; rw [Fin.sum_univ_three]
          have h0 : ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', 0, tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', 0, tag'), lab) (eD (x₂, 1, tag₂)) = 0 :=
            Finset.sum_eq_zero fun tag' _ => Finset.sum_eq_zero fun lab _ => by
              have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
              have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
              cases lab <;> simp [path1BoxA, eD, hsym, hsym', hz1, hz2]
          have h1 : ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', 1, tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', 1, tag'), lab) (eD (x₂, 1, tag₂)) =
              ∑ f, ∑ u, ∑ b, ∑ tag',
                star (if tag' = tag₁ + b then singleDataOp S a p θ (.ord f u b) x' x₁ else 0) *
                (if tag' = tag₂ + b then singleDataOp S a p θ (.ord f u b) x' x₂ else 0) := by
            have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
            have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
            simp only [LC.Lab2.sum_univ, path1BoxA, Matrix.of_apply, eD, hsym, hsym',
              if_pos hz1, if_pos hz2, ↓reduceIte, true_and,
              show ((1 : Fin 3) = 2) = False by decide, false_and,
              mul_zero, add_zero, Finset.sum_const_zero]
            exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
              Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
          have h2 : ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₂, 1, tag₂)) =
              if tag₁ = tag₂ then ∑ f, ∑ u, ∑ v,
                star (LC.branchA2 S p θ (.mark f u v) x' x₁) * LC.branchA2 S p θ (.mark f u v) x' x₂ else 0 := by
            rw [Finset.sum_eq_single tag₁]
            · by_cases ht : tag₁ = tag₂
              · have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
                have hsym_e' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
                simp only [ht, ↓reduceIte, LC.Lab2.sum_univ, path1BoxA, Matrix.of_apply, hsym_e, hsym_e',
                  if_pos hz1, if_pos hz2, show ((2 : Fin 3) = 1) = False by decide, false_and,
                  true_and, if_true, if_false, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
                rcases hz2 with ⟨h₂, u₂, rfl⟩
                have hbot0 : LC.branchA2 S p θ .bot x' (S.lvl .zero h₂ u₂) = 0 := by
                  rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
                  · simp only [LC.branchA2, S.pathProj_apply, S.path_lvl, Option.some.injEq]
                    split_ifs with h
                    · exact absurd (h.2 ▸ (S.lvl_inj.1 h.1).1) (by decide)
                    · rfl
                  · simp [LC.branchA2, S.pathProj_apply, S.path_unusedLvl]
                have hun0 : LC.branchA2 S p θ .unused x' (S.lvl .zero h₂ u₂) = 0 := by
                  rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [LC.branchA2, S.unusedProj_apply]
                simp [hbot0, hun0]
              · simp only [ht, ↓reduceIte]
                have hsym : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
                have hsym' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
                refine Finset.sum_eq_zero fun lab _ => ?_
                cases lab <;> simp [path1BoxA, hsym, hsym', hz1, hz2, ht]
            · intro tag' _ hne
              have hsym : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
              have hsym' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
              refine Finset.sum_eq_zero fun lab _ => ?_
              cases lab <;> simp [path1BoxA, hsym, hsym', hz1, hz2, hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [h0, h1, h2, zero_add]
        have hfl_split' : ∀ x', ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              (path1BoxA S p θ a)ᴴ d₁ (eD (x', fl', tag'), lab) *
              path1BoxA S p θ a (eD (x', fl', tag'), lab) d₂ =
            (∑ f, ∑ u, ∑ b, ∑ tag',
              star (if tag' = tag₁ + b then singleDataOp S a p θ (.ord f u b) x' x₁ else 0) *
              (if tag' = tag₂ + b then singleDataOp S a p θ (.ord f u b) x' x₂ else 0)) +
            (if tag₁ = tag₂ then ∑ f, ∑ u, ∑ v,
              star (LC.branchA2 S p θ (.mark f u v) x' x₁) * LC.branchA2 S p θ (.mark f u v) x' x₂ else 0) := fun x' => by
          have hd1 : d₁ = eD (x₁, 1, tag₁) := eD.symm.injective (by simp [h1])
          have hd2 : d₂ = eD (x₂, 1, tag₂) := eD.symm.injective (by simp [h2])
          rw [hd1, hd2]
          simp only [Matrix.conjTranspose_apply]
          exact hfl_split x'
        rw [Finset.sum_congr rfl fun x' _ => hfl_split' x', Finset.sum_add_distrib]
        let G1 : Fin D → Fin 2 → TC.Dat k → TC.Dat k → TC.Dat k → ℂ := fun x' f u b tag' =>
          star (if tag' = tag₁ + b then singleDataOp S a p θ (.ord f u b) x' x₁ else 0) *
          (if tag' = tag₂ + b then singleDataOp S a p θ (.ord f u b) x' x₂ else 0)
        have hreorder1 : (∑ x', ∑ f, ∑ u, ∑ b, ∑ tag', G1 x' f u b tag') =
            ∑ f, ∑ u, ∑ b, ∑ x', ∑ tag', G1 x' f u b tag' :=
          calc ∑ x', ∑ f, ∑ u, ∑ b, ∑ tag', G1 x' f u b tag'
              = ∑ f, ∑ x', ∑ u, ∑ b, ∑ tag', G1 x' f u b tag' := Finset.sum_comm
            _ = ∑ f, ∑ u, ∑ b, ∑ x', ∑ tag', G1 x' f u b tag' :=
                Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
        change (∑ x', ∑ f, ∑ u, ∑ b, ∑ tag', G1 x' f u b tag') + _ = _
        rw [hreorder1, hs_val]
        by_cases ht : tag₁ = tag₂
        · simp only [ht, ↓reduceIte, and_true]
          let G2 : Fin D → Fin 2 → TC.Dat k → TC.Dat k → ℂ := fun x' f u v =>
            star (LC.branchA2 S p θ (.mark f u v) x' x₁) * LC.branchA2 S p θ (.mark f u v) x' x₂
          have hreorder2 : (∑ x', ∑ f, ∑ u, ∑ v, G2 x' f u v) =
              ∑ f, ∑ u, ∑ v, ∑ x', G2 x' f u v :=
            calc ∑ x', ∑ f, ∑ u, ∑ v, G2 x' f u v
                = ∑ f, ∑ x', ∑ u, ∑ v, G2 x' f u v := Finset.sum_comm
              _ = ∑ f, ∑ u, ∑ v, ∑ x', G2 x' f u v :=
                  Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
          change _ + (∑ x', ∑ f, ∑ u, ∑ v, G2 x' f u v) = _
          rw [hreorder2, hmark_sum]; by_cases hx : x₁ = x₂ <;> simp [hx]
        · simp [ht]
      · -- `hz1`, `¬ hz2`: disjoint `fl'`!
        simp only [show x₁ ≠ x₂ from fun he => hz2 (he ▸ hz1), false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ =>
          Finset.sum_eq_zero fun tag' _ => Finset.sum_eq_zero fun lab _ => ?_
        cases lab with
        | ord f u b =>
          have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
          change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₁) *
            path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₂ = 0
          simp only [path1BoxA, Matrix.of_apply, hsym, hsym',
            show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm d₂ = (x₂, 1, tag₂) from h2,
            show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2, if_pos hz1, if_neg hz2]
          by_cases hf : fl' = 1
          · subst hf; simp [show ((1 : Fin 3) = 2) = False by decide]
          · simp [hf]
        | mark f u v =>
          have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
          change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .mark f u v) d₁) *
            path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .mark f u v) d₂ = 0
          simp only [path1BoxA, Matrix.of_apply, hsym, hsym',
            show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm d₂ = (x₂, 1, tag₂) from h2,
            show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2]
          -- Both go to `fl' = 2`, wait: `x₁ ∈ .zero` gives `lvl .bot`, `x₂ ∉ .zero` gives `0`!
          rcases hz1 with ⟨h₁, u₁, rfl⟩
          have hm0 : LC.branchA2 S p θ (.mark f u v) x' x₂ = 0 := by
            rcases S.lvl_or_unusedLvl x₂ with ⟨xx₂, hx₂, dx₂, rfl⟩ | ⟨a₂, rfl⟩
            · have hne : xx₂ ≠ .zero := fun h => hz2 ⟨hx₂, dx₂, by subst h; rfl⟩
              rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
              · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
              · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_left]
            · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
          simp [hm0]
        | bot =>
          rcases hz1 with ⟨h₁, u₁, rfl⟩
          have hb0 : LC.branchA2 S p θ .bot x' (S.lvl .zero h₁ u₁) = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
            · simp only [LC.branchA2, S.pathProj_apply, S.path_lvl, Option.some.injEq]
              split_ifs with h
              · exact absurd (h.2 ▸ (S.lvl_inj.1 h.1).1) (by decide)
              · rfl
            · simp [LC.branchA2, S.pathProj_apply, S.path_unusedLvl]
          have hsym : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
          have hsym1 : ∀ q, (path1EquivD D k).symm.1 (eD q) = q := Equiv.symm_apply_apply _
          simp only [Matrix.conjTranspose_apply, path1BoxA, Matrix.of_apply, hsym, hsym', hsym1,
            show (path1EquivD D k).symm d₁ = (S.lvl .zero h₁ u₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.toFun d₁ = (S.lvl .zero h₁ u₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.1 d₁ = (S.lvl .zero h₁ u₁, 1, tag₁) from h1,
            hb0, ite_self, star_zero, zero_mul]
        | unused =>
          rcases hz1 with ⟨h₁, u₁, rfl⟩
          have hu0 : LC.branchA2 S p θ .unused x' (S.lvl .zero h₁ u₁) = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [LC.branchA2, S.unusedProj_apply]
          have hsym : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
          have hsym1 : ∀ q, (path1EquivD D k).symm.1 (eD q) = q := Equiv.symm_apply_apply _
          simp only [Matrix.conjTranspose_apply, path1BoxA, Matrix.of_apply, hsym, hsym', hsym1,
            show (path1EquivD D k).symm d₁ = (S.lvl .zero h₁ u₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.toFun d₁ = (S.lvl .zero h₁ u₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.1 d₁ = (S.lvl .zero h₁ u₁, 1, tag₁) from h1,
            hu0, ite_self, star_zero, zero_mul]
    · by_cases hz2 : ∃ h v, x₂ = S.lvl .zero h v
      · -- symmetric to `hz1, ¬ hz2`!
        simp only [show x₁ ≠ x₂ from fun he => hz1 (he ▸ hz2), false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ =>
          Finset.sum_eq_zero fun tag' _ => Finset.sum_eq_zero fun lab _ => ?_
        cases lab with
        | ord f u b =>
          have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
          change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₁) *
            path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₂ = 0
          simp only [path1BoxA, Matrix.of_apply, hsym, hsym',
            show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm d₂ = (x₂, 1, tag₂) from h2,
            show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2, if_neg hz1, if_pos hz2]
          by_cases hf : fl' = 1
          · subst hf; simp [show ((1 : Fin 3) = 2) = False by decide]
          · simp [hf]
        | mark f u v =>
          rcases hz2 with ⟨h₂, u₂, rfl⟩
          have hm0 : LC.branchA2 S p θ (.mark f u v) x' x₁ = 0 := by
            rcases S.lvl_or_unusedLvl x₁ with ⟨xx₁, hx₁, dx₁, rfl⟩ | ⟨a₁, rfl⟩
            · have hne : xx₁ ≠ .zero := fun h => hz1 ⟨hx₁, dx₁, by subst h; rfl⟩
              rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
              · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
              · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_left]
            · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
          have hsym : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
          have hsym1 : ∀ q, (path1EquivD D k).symm.1 (eD q) = q := Equiv.symm_apply_apply _
          simp only [Matrix.conjTranspose_apply, path1BoxA, Matrix.of_apply, hsym, hsym', hsym1,
            show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
            show (path1EquivD D k).symm.1 d₁ = (x₁, 1, tag₁) from h1,
            hm0, ite_self, star_zero, zero_mul]
        | bot =>
          rcases hz2 with ⟨h₂, u₂, rfl⟩
          have hb0 : LC.branchA2 S p θ .bot x' (S.lvl .zero h₂ u₂) = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
            · simp only [LC.branchA2, S.pathProj_apply, S.path_lvl, Option.some.injEq]
              split_ifs with h
              · exact absurd (h.2 ▸ (S.lvl_inj.1 h.1).1) (by decide)
              · rfl
            · simp [LC.branchA2, S.pathProj_apply, S.path_unusedLvl]
          have hsym : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
          simp only [path1BoxA, Matrix.of_apply, hsym, hsym',
            show (path1EquivD D k).symm d₂ = (S.lvl .zero h₂ u₂, 1, tag₂) from h2,
            show (path1EquivD D k).symm.toFun d₂ = (S.lvl .zero h₂ u₂, 1, tag₂) from h2,
            hb0, ite_self, mul_zero]
        | unused =>
          rcases hz2 with ⟨h₂, u₂, rfl⟩
          have hu0 : LC.branchA2 S p θ .unused x' (S.lvl .zero h₂ u₂) = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [LC.branchA2, S.unusedProj_apply]
          have hsym : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          have hsym' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
          simp only [path1BoxA, Matrix.of_apply, hsym, hsym',
            show (path1EquivD D k).symm d₂ = (S.lvl .zero h₂ u₂, 1, tag₂) from h2,
            show (path1EquivD D k).symm.toFun d₂ = (S.lvl .zero h₂ u₂, 1, tag₂) from h2,
            hu0, ite_self, mul_zero]
      · -- Neither on `.zero`: plain `boxA2` on `fl' = 2`!
        have hfl2 : ∀ x', ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₂, 1, tag₂)) =
            ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₂, 1, tag₂)) := fun x' => by
          rw [Finset.sum_eq_single (2 : Fin 3)]
          · intro fl' _ hfl
            have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
            refine Finset.sum_eq_zero fun tag' _ => Finset.sum_eq_zero fun lab _ => ?_
            have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
            cases lab <;> simp only [path1BoxA, Matrix.of_apply, eD, hsym, hsym', if_neg hz1, if_neg hz2,
              show ¬ (fl' = 2 ∧ _) from fun h => hfl h.1, ↓reduceIte, mul_zero, star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hfl2_rew : ∑ x' : Fin D, ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₂, 1, tag₂)) =
            ∑ x' : Fin D, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₂, 1, tag₂)) :=
          Finset.sum_congr rfl fun x' _ => hfl2 x'
        have hd1 : d₁ = eD (x₁, 1, tag₁) := eD.symm.injective (by simp [h1])
        have hd2 : d₂ = eD (x₂, 1, tag₂) := eD.symm.injective (by simp [h2])
        have hfl2_rew' : ∑ x' : Fin D, ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              (path1BoxA S p θ a)ᴴ d₁ (eD (x', fl', tag'), lab) *
              path1BoxA S p θ a (eD (x', fl', tag'), lab) d₂ =
            ∑ x' : Fin D, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
              star (path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₁, 1, tag₁))) *
              path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₂, 1, tag₂)) := by
          rw [hd1, hd2]; simpa only [Matrix.conjTranspose_apply] using hfl2_rew
        refine hfl2_rew'.trans ?_
        have hts : ∀ lab x', ∑ tag' : TC.Dat k,
            star (if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
            (if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) =
            if tag₁ = tag₂ then star (LC.branchA2 S p θ lab x' x₁) * LC.branchA2 S p θ lab x' x₂ else 0 :=
          fun lab x' => by
            rw [Finset.sum_eq_single tag₁]
            · by_cases h : tag₁ = tag₂ <;> simp [h]
            · intro t _ ht; simp [ht]
            · intro h; exact (h (Finset.mem_univ _)).elim
        have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
        have hsym_e' : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
        simp_rw [show ∀ x' tag' lab, path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₁, 1, tag₁)) =
            if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0 from
              fun x' tag' lab => by
                cases lab <;> simp only [path1BoxA, Matrix.of_apply, hsym_e, hsym_e', if_neg hz1, true_and, ↓reduceIte],
          show ∀ x' tag' lab, path1BoxA S p θ a (eD (x', 2, tag'), lab) (eD (x₂, 1, tag₂)) =
            if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0 from
              fun x' tag' lab => by
                cases lab <;> simp only [path1BoxA, Matrix.of_apply, hsym_e, hsym_e', if_neg hz2, true_and, ↓reduceIte]]
        rw [Finset.sum_comm]
        have hsw : ∑ tag' : TC.Dat k, ∑ x' : Fin D, ∑ lab : LC.Lab2 k,
              star (if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
              (if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) =
            ∑ x' : Fin D, ∑ lab : LC.Lab2 k, ∑ tag' : TC.Dat k,
              star (if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
              (if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
        rw [hsw]
        simp_rw [hts]
        by_cases ht : tag₁ = tag₂
        · simp only [ht, ↓reduceIte, and_true]; rw [Finset.sum_comm]; exact hboxA x₁ x₂
        · simp [ht]
  · -- (1, 2): cross-term vanishes because all 11 rows are disjoint!
    rw [if_neg (by intro h; exact (by decide : (1 : Fin 3) ≠ 2) h.2.1)]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ =>
      Finset.sum_eq_zero fun tag' _ => Finset.sum_eq_zero fun lab _ => ?_
    cases lab with
    | ord f u b =>
      have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₁) *
        path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₂ = 0
      simp only [path1BoxA, Matrix.of_apply, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 2, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 2, tag₂) from h2]
      by_cases hz1 : ∃ h v, x₁ = S.lvl .zero h v <;> by_cases hz2 : ∃ h v, x₂ = S.lvl .zero h v
      · simp only [hz1, hz2, ↓reduceIte]; by_cases hf : fl' = 1
        · subst hf; simp [show ((1 : Fin 3) = 2) = False by decide]
        · simp [hf]
      · simp only [hz1, hz2, ↓reduceIte]
        -- `fl = 1, .zero` maps to `lvl .one`, while `fl = 2, ¬.zero` maps to `lvl .zero`!
        rcases hz1 with ⟨h₁, u₁, rfl⟩
        by_cases hf : fl' = 1
        · subst hf
          have h20 : LC.branchA2 S p θ (.ord f u b) x' x₂ = 0 ∨ singleDataOp S a p θ (.ord f u b) x' (S.lvl .zero h₁ u₁) = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
            · by_cases hx1 : xx' = .one
              · left; subst hx1; rcases S.lvl_or_unusedLvl x₂ with ⟨xx₂, hx₂, dx₂, rfl⟩ | ⟨_, rfl⟩
                · have hne : xx₂ ≠ .zero := fun h => hz2 ⟨hx₂, dx₂, by subst h; rfl⟩
                  simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
                · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
              · right
                simp only [singleDataOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
                  TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hx1, Ne.symm hx1, false_and,
                  ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
            · right; simp [singleDataOp, TC.Sectors.coreOp_apply_unusedLvl_left]
          rcases h20 with h0 | h0 <;> simp [h0]
        · simp [hf]
      · simp only [hz1, hz2, ↓reduceIte]
        by_cases hf : fl' = 2
        · subst hf
          have h10 : LC.branchA2 S p θ (.ord f u b) x' x₁ = 0 ∨ LC.branchA2 S p θ (.ord f u b) x' x₂ = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
            · by_cases hx1 : xx' = .one
              · left; subst hx1; rcases S.lvl_or_unusedLvl x₁ with ⟨xx₁, hx₁, dx₁, rfl⟩ | ⟨_, rfl⟩
                · have hne : xx₁ ≠ .zero := fun h => hz1 ⟨hx₁, dx₁, by subst h; rfl⟩
                  simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
                · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
              · right; rcases hz2 with ⟨h₂, u₂, rfl⟩
                simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, hx1, Ne.symm hx1]
            · right; simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_left]
          rcases h10 with h0 | h0 <;> simp [h0]
        · simp [hf]
      · simp only [hz1, hz2, ↓reduceIte]; by_cases hf : fl' = 2
        · subst hf; simp [show ((2 : Fin 3) = 1) = False by decide]
        · simp [hf]
    | mark _ _ _ =>
      have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      simp only [path1BoxA, Matrix.conjTranspose_apply, Matrix.of_apply, eD, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 2, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 2, tag₂) from h2]
      by_cases hf : fl' = 2
      · subst hf; simp only [show ((2 : Fin 3) = 1) = False by decide, false_and, and_false, ↓reduceIte, star_zero, zero_mul, mul_zero]
      · simp [hf]
    | bot =>
      have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      simp only [path1BoxA, Matrix.conjTranspose_apply, Matrix.of_apply, eD, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 2, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 2, tag₂) from h2]
      by_cases hf : fl' = 2
      · subst hf; simp only [show ((2 : Fin 3) = 1) = False by decide, false_and, and_false, ↓reduceIte, star_zero, zero_mul, mul_zero]
      · simp [hf]
    | unused =>
      have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      simp only [path1BoxA, Matrix.conjTranspose_apply, Matrix.of_apply, eD, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 1, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 2, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 2, tag₂) from h2]
      by_cases hf : fl' = 2
      · subst hf; simp only [show ((2 : Fin 3) = 1) = False by decide, false_and, and_false, ↓reduceIte, star_zero, zero_mul, mul_zero]
      · simp [hf]
  · -- (2, 0)
    rw [if_neg (by intro h; exact (by decide : (2 : Fin 3) ≠ 0) h.2.1)]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ => Finset.sum_eq_zero fun tag' _ =>
      Finset.sum_eq_zero fun lab _ => ?_
    have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
    change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₁) *
      path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), lab) d₂ = 0
    simp only [path1BoxA, Matrix.of_apply, hsym,
      show (path1EquivD D k).symm.toFun d₁ = (x₁, 2, tag₁) from h1,
      show (path1EquivD D k).symm.toFun d₂ = (x₂, 0, tag₂) from h2]
    by_cases hf : fl' = 0
    · subst hf; cases lab <;> simp [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide]
    · simp [hf]
  · -- (2, 1): symmetric to (1, 2)!
    rw [if_neg (by intro h; exact (by decide : (2 : Fin 3) ≠ 1) h.2.1)]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ =>
      Finset.sum_eq_zero fun tag' _ => Finset.sum_eq_zero fun lab _ => ?_
    cases lab with
    | ord f u b =>
      have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      change star (path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₁) *
        path1BoxA S p θ a (path1EquivD D k (x', fl', tag'), .ord f u b) d₂ = 0
      simp only [path1BoxA, Matrix.of_apply, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 1, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2]
      by_cases hz1 : ∃ h v, x₁ = S.lvl .zero h v <;> by_cases hz2 : ∃ h v, x₂ = S.lvl .zero h v
      · simp only [hz1, hz2, ↓reduceIte]; by_cases hf : fl' = 2
        · subst hf; simp [show ((2 : Fin 3) = 1) = False by decide]
        · simp [hf]
      · simp only [hz1, hz2, ↓reduceIte]; by_cases hf : fl' = 2
        · subst hf
          have h10 : LC.branchA2 S p θ (.ord f u b) x' x₁ = 0 ∨ LC.branchA2 S p θ (.ord f u b) x' x₂ = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
            · by_cases hx1 : xx' = .one
              · right; subst hx1; rcases S.lvl_or_unusedLvl x₂ with ⟨xx₂, hx₂, dx₂, rfl⟩ | ⟨_, rfl⟩
                · have hne : xx₂ ≠ .zero := fun h => hz2 ⟨hx₂, dx₂, by subst h; rfl⟩
                  simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
                · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
              · left; rcases hz1 with ⟨h₁, u₁, rfl⟩
                simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, hx1, Ne.symm hx1]
            · left; simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_left]
          rcases h10 with h0 | h0 <;> simp [h0]
        · simp [hf]
      · simp only [hz1, hz2, ↓reduceIte]; by_cases hf : fl' = 1
        · subst hf
          have h20 : LC.branchA2 S p θ (.ord f u b) x' x₁ = 0 ∨ singleDataOp S a p θ (.ord f u b) x' x₂ = 0 := by
            rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
            · by_cases hx1 : xx' = .one
              · left; subst hx1; rcases S.lvl_or_unusedLvl x₁ with ⟨xx₁, hx₁, dx₁, rfl⟩ | ⟨_, rfl⟩
                · have hne : xx₁ ≠ .zero := fun h => hz1 ⟨hx₁, dx₁, by subst h; rfl⟩
                  simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
                · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
              · right
                rcases S.lvl_or_unusedLvl x₂ with ⟨xx₂, _, _, rfl⟩ | ⟨_, rfl⟩
                · simp [singleDataOp, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hx1, Ne.symm hx1]
                · simp [singleDataOp, TC.Sectors.coreOp_apply_unusedLvl_right]
            · right; simp [singleDataOp, TC.Sectors.coreOp_apply_unusedLvl_left]
          rcases h20 with h0 | h0 <;> simp [h0]
        · simp [hf]
      · simp only [hz1, hz2, ↓reduceIte]; by_cases hf : fl' = 1
        · subst hf; simp [show ((1 : Fin 3) = 2) = False by decide]
        · simp [hf]
    | mark _ _ _ =>
      have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      simp only [path1BoxA, Matrix.conjTranspose_apply, Matrix.of_apply, eD, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 1, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2]
      by_cases hf : fl' = 1
      · subst hf; simp [show ((1 : Fin 3) = 2) = False by decide]
      · simp [hf]
    | bot =>
      have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      simp only [path1BoxA, Matrix.conjTranspose_apply, Matrix.of_apply, eD, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 1, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2]
      by_cases hf : fl' = 1
      · subst hf; simp [show ((1 : Fin 3) = 2) = False by decide]
      · simp [hf]
    | unused =>
      have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
      simp only [path1BoxA, Matrix.conjTranspose_apply, Matrix.of_apply, eD, hsym, hsym',
        show (path1EquivD D k).symm d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm.toFun d₁ = (x₁, 2, tag₁) from h1,
        show (path1EquivD D k).symm d₂ = (x₂, 1, tag₂) from h2,
        show (path1EquivD D k).symm.toFun d₂ = (x₂, 1, tag₂) from h2]
      by_cases hf : fl' = 1
      · subst hf; simp [show ((1 : Fin 3) = 2) = False by decide]
      · simp [hf]
  · -- (2, 2): plain `boxA2` on `fl' = 2` (if `.zero ∧ .ord`) or `fl' = 1` (else)!
    simp only [true_and, and_true]
    have hts : ∀ lab x', ∑ tag' : TC.Dat k,
        star (if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
        (if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) =
        if tag₁ = tag₂ then star (LC.branchA2 S p θ lab x' x₁) * LC.branchA2 S p θ lab x' x₂ else 0 :=
      fun lab x' => by
        rw [Finset.sum_eq_single tag₁]
        · by_cases h : tag₁ = tag₂ <;> simp [h]
        · intro t _ ht; simp [ht]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hsimp_22 : ∀ x' tag' lab,
        ∑ fl' : Fin 3,
          star (path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₁, 2, tag₁))) *
          path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₂, 2, tag₂)) =
        star (if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
        (if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) := fun x' tag' lab => by
      rw [Fin.sum_univ_three]
      cases lab with
      | ord f u b =>
        have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _; have hsym' : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _; simp only [path1BoxA, Matrix.of_apply, eD, hsym, hsym']
        by_cases hz1 : ∃ h v, x₁ = S.lvl .zero h v <;> by_cases hz2 : ∃ h v, x₂ = S.lvl .zero h v
        · simp [hz1, hz2]
        · simp [hz1, hz2]
          rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
          · by_cases hx1 : xx' = .one
            · subst hx1; rcases S.lvl_or_unusedLvl x₂ with ⟨xx₂, hx₂, dx₂, rfl⟩ | ⟨_, rfl⟩
              · have hne : xx₂ ≠ .zero := fun h => hz2 ⟨hx₂, dx₂, by subst h; rfl⟩
                simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
              · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
            · rcases hz1 with ⟨h₁, u₁, rfl⟩
              simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, hx1, Ne.symm hx1]
          · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_left]
        · simp [hz1, hz2]
          rcases S.lvl_or_unusedLvl x' with ⟨xx', _, _, rfl⟩ | ⟨_, rfl⟩
          · by_cases hx1 : xx' = .one
            · subst hx1; rcases S.lvl_or_unusedLvl x₁ with ⟨xx₁, hx₁, dx₁, rfl⟩ | ⟨_, rfl⟩
              · have hne : xx₁ ≠ .zero := fun h => hz1 ⟨hx₁, dx₁, by subst h; rfl⟩
                simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm]
              · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_right]
            · rcases hz2 with ⟨h₂, u₂, rfl⟩
              simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, hx1, Ne.symm hx1]
          · simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_unusedLvl_left]
        · simp [hz1, hz2]
      | mark _ _ _ =>
        have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
        have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
        simp only [path1BoxA, Matrix.of_apply, eD, hsym, hsym',
          show ((0 : Fin 3) = 1) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
          false_and, true_and, ↓reduceIte, star_zero, zero_mul, zero_add, add_zero]
      | bot =>
        have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
        have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
        simp only [path1BoxA, Matrix.of_apply, eD, hsym, hsym',
          show ((0 : Fin 3) = 1) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
          false_and, true_and, ↓reduceIte, star_zero, zero_mul, zero_add, add_zero]
      | unused =>
        have hsym : ∀ q, (path1EquivD D k).symm (path1EquivD D k q) = q := Equiv.symm_apply_apply _
        have hsym' : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
        simp only [path1BoxA, Matrix.of_apply, eD, hsym, hsym',
          show ((0 : Fin 3) = 1) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
          false_and, true_and, ↓reduceIte, star_zero, zero_mul, zero_add, add_zero]
    have hd1 : d₁ = eD (x₁, 2, tag₁) := eD.symm.injective (by simp [h1])
    have hd2 : d₂ = eD (x₂, 2, tag₂) := eD.symm.injective (by simp [h2])
    rw [hd1, hd2]; simp only [Matrix.conjTranspose_apply]
    have hreord : ∑ x' : Fin D, ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
          star (path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₁, 2, tag₁))) *
          path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₂, 2, tag₂)) =
        ∑ x' : Fin D, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k, ∑ fl' : Fin 3,
          star (path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₁, 2, tag₁))) *
          path1BoxA S p θ a (eD (x', fl', tag'), lab) (eD (x₂, 2, tag₂)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    rw [hreord]
    simp_rw [hsimp_22]
    have hsw : ∑ x' : Fin D, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
          star (if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
          (if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) =
        ∑ x' : Fin D, ∑ lab : LC.Lab2 k, ∑ tag' : TC.Dat k,
          star (if tag' = tag₁ then LC.branchA2 S p θ lab x' x₁ else 0) *
          (if tag' = tag₂ then LC.branchA2 S p θ lab x' x₂ else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    simp_rw [hts]
    by_cases ht : tag₁ = tag₂
    · simp only [ht, ↓reduceIte, and_true]; rw [Finset.sum_comm]; exact hboxA x₁ x₂
    · simp [ht]


private def path1BoxB (S : TC.Sectors k D) (θ : LC.Theta2 k) :
    Matrix (Fin (D * 3 * 2 ^ k) × LC.Lab2 k) (Fin (D * 3 * 2 ^ k)) ℂ :=
  let eD := path1EquivD D k
  Matrix.of fun ⟨d', lab⟩ d =>
    let ⟨x', fl', tag'⟩ := eD.symm d'
    let ⟨x, fl, tag⟩ := eD.symm d
    if fl' = fl ∧ tag' = tag then LC.branchB2 S θ lab x' x else 0

private theorem path1BoxB_iso (S : TC.Sectors k D) (θ : LC.Theta2 k) :
    (path1BoxB S θ)ᴴ * path1BoxB S θ = 1 := by
  let eD := path1EquivD D k
  ext d₁ d₂
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hre : ∀ (F : Fin (D * 3 * 2 ^ k) → ℂ), ∑ d', F d' = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
    fun F => (Equiv.sum_comp eD F).symm
  simp_rw [hre, Fintype.sum_prod_type]
  rcases h1 : eD.symm d₁ with ⟨x₁, fl₁, tag₁⟩
  rcases h2 : eD.symm d₂ with ⟨x₂, fl₂, tag₂⟩
  have hinj : (d₁ = d₂) ↔ (x₁ = x₂ ∧ fl₁ = fl₂ ∧ tag₁ = tag₂) := by
    rw [← eD.symm.injective.eq_iff, h1, h2]; simp
  rw [show (if d₁ = d₂ then (1 : ℂ) else 0) = if x₁ = x₂ ∧ fl₁ = fl₂ ∧ tag₁ = tag₂ then 1 else 0 by
    simp only [hinj]]
  have hfl_tag : ∀ x' : Fin D, ∑ fl' : Fin 3, ∑ tag' : TC.Dat k, ∑ lab : LC.Lab2 k,
        (path1BoxB S θ)ᴴ d₁ (eD (x', fl', tag'), lab) * path1BoxB S θ (eD (x', fl', tag'), lab) d₂ =
      ∑ lab : LC.Lab2 k,
        (path1BoxB S θ)ᴴ d₁ (eD (x', fl₁, tag₁), lab) * path1BoxB S θ (eD (x', fl₁, tag₁), lab) d₂ := fun x' => by
    rw [Finset.sum_eq_single fl₁]
    · rw [Finset.sum_eq_single tag₁]
      · intro tag' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [path1BoxB, eD, h1, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro fl' _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [path1BoxB, eD, h1, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hfl_tag]
  by_cases hft : fl₁ = fl₂ ∧ tag₁ = tag₂
  · rcases hft with ⟨rfl, rfl⟩
    have h0 := congrFun (congrFun (LC.boxB2_iso S θ) x₁) x₂
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h0
    have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
    simp only [path1BoxB, Matrix.conjTranspose_apply, Matrix.of_apply, eD, hsym,
      show (path1EquivD D k).symm.toFun d₁ = (x₁, fl₁, tag₁) from h1,
      show (path1EquivD D k).symm.toFun d₂ = (x₂, fl₁, tag₁) from h2,
      and_self, ↓reduceIte, true_and, and_true]
    refine (Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun lab _ => by
      simp [Matrix.conjTranspose_apply,
        show LC.boxB2 S θ (x', lab) x₁ = LC.branchB2 S θ lab x' x₁ from
          congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) lab) x') x₁,
        show LC.boxB2 S θ (x', lab) x₂ = LC.branchB2 S θ lab x' x₂ from
          congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) lab) x') x₂]).trans h0
  · simp only [show ¬ (x₁ = x₂ ∧ fl₁ = fl₂ ∧ tag₁ = tag₂) from fun h => hft ⟨h.2.1, h.2.2⟩, ↓reduceIte]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun lab _ => ?_
    have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
    change star (path1BoxB S θ (path1EquivD D k (x', fl₁, tag₁), lab) d₁) *
      path1BoxB S θ (path1EquivD D k (x', fl₁, tag₁), lab) d₂ = 0
    simp only [path1BoxB, Matrix.of_apply, hsym,
      show (path1EquivD D k).symm.toFun d₁ = (x₁, fl₁, tag₁) from h1,
      show (path1EquivD D k).symm.toFun d₂ = (x₂, fl₂, tag₂) from h2,
      and_self, ↓reduceIte, if_neg hft, mul_zero]

/-- Base protocol sharing `L, pattern, D', In', Out', Mem', Junk'` for the Path-1 Bell rewrite. -/
private def path1SchedOf (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (ch : Fin P.L) :
    (Σ' (pre : Matrix (Fin (D * 3 * 2 ^ k) × (P.Mem × TC.Dat k)) (Fin 2 × Fin D) ℂ)
        (mid : Fin P.L → CMatrix (Fin (D * 3 * 2 ^ k) × (P.Mem × TC.Dat k)))
        (post : Matrix (((Fin 2 × Fin D) × TC.Dat k) × (P.Junk × Fin 3 × TC.Dat k))
          (Fin (D * 3 * 2 ^ k) × (P.Mem × TC.Dat k)) ℂ),
        preᴴ * pre = 1 ∧ (∀ j, mid j ∈ Matrix.unitaryGroup _ ℂ) ∧ postᴴ * post = 1) := by
  let eD := path1EquivD D k
  let flInit : Fin 3 := if ch.val = 0 then 1 else 0
  let pre : Matrix (Fin (D * 3 * 2 ^ k) × (P.Mem × TC.Dat k)) (Fin 2 × Fin D) ℂ :=
    Matrix.of fun ⟨d', m', mt'⟩ xd =>
      let ⟨x', fl', tag'⟩ := eD.symm d'
      if fl' = flInit ∧ tag' = 0 ∧ mt' = 0 then P.pre (x', m') xd else 0
  -- Involution swapping `(fl = 0 ↔ 1)` at `j + 1 = ch` and additionally `(tag ↔ mt)` at `j = ch`.
  let sw (j : Fin P.L) (fl : Fin 3) (tag mt : TC.Dat k) : Fin 3 × TC.Dat k × TC.Dat k :=
    if j.val + 1 = ch.val then
      (match fl with | 0 => 1 | 1 => 0 | 2 => 2, tag, mt)
    else if j.val = ch.val then
      (match fl with | 0 => 1 | 1 => 0 | 2 => 2, mt, tag)
    else (fl, tag, mt)
  have hsw_inv : ∀ j fl tag mt,
      let q := sw j fl tag mt
      sw j q.1 q.2.1 q.2.2 = (fl, tag, mt) := fun j fl tag mt => by
    dsimp only [sw]
    split_ifs with h1 h2
    · fin_cases fl <;> rfl
    · fin_cases fl <;> rfl
    · rfl
  have hsw_eq : ∀ j fl' tag' mt' fl tag mt,
      (sw j fl tag mt = (fl', tag', mt')) ↔ (sw j fl' tag' mt' = (fl, tag, mt)) := fun j fl' tag' mt' fl tag mt =>
    ⟨fun h => by have := congrArg (fun q => sw j q.1 q.2.1 q.2.2) h; simpa only [hsw_inv] using this.symm,
     fun h => by have := congrArg (fun q => sw j q.1 q.2.1 q.2.2) h; simpa only [hsw_inv] using this.symm⟩
  let mid (j : Fin P.L) : CMatrix (Fin (D * 3 * 2 ^ k) × (P.Mem × TC.Dat k)) :=
    Matrix.of fun ⟨d', m', mt'⟩ ⟨d, m, mt⟩ =>
      let ⟨x', fl', tag'⟩ := eD.symm d'
      let ⟨x, fl, tag⟩ := eD.symm d
      if sw j fl tag mt = (fl', tag', mt') then P.mid j (x', m') (x, m) else 0
  let post : Matrix (((Fin 2 × Fin D) × TC.Dat k) × (P.Junk × Fin 3 × TC.Dat k))
      (Fin (D * 3 * 2 ^ k) × (P.Mem × TC.Dat k)) ℂ :=
    Matrix.of fun ⟨⟨y, b⟩, ⟨jk, fl', tag'⟩⟩ ⟨d, m, mt⟩ =>
      let ⟨x, fl, tag⟩ := eD.symm d
      if b = mt ∧ fl' = fl ∧ tag' = tag then P.post (y, jk) (x, m) else 0
  have hpre : preᴴ * pre = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hre : ∀ F : Fin (D * 3 * 2 ^ k) → ℂ, ∑ d, F d = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
      fun F => (Equiv.sum_comp eD F).symm
    simp_rw [hre, Fintype.sum_prod_type]
    have h0 := congrFun (congrFun P.pre_iso a) b
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single flInit]
    · simp only [pre, Matrix.conjTranspose_apply, Matrix.of_apply, eD.symm_apply_apply, true_and]
      rw [Finset.sum_eq_single 0]
      · refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_eq_single 0]
        · simp [Matrix.conjTranspose_apply]
        · intro mt' _ h; simp [h]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro tag' _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro fl' _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [pre, h]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmid : ∀ j : Fin P.L, mid j ∈ Matrix.unitaryGroup _ ℂ := fun j => by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨d₁, m₁, mt₁⟩ ⟨d₂, m₂, mt₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hre : ∀ F : Fin (D * 3 * 2 ^ k) → ℂ, ∑ d, F d = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
      fun F => (Equiv.sum_comp eD F).symm
    simp_rw [hre, Fintype.sum_prod_type]
    rcases h1 : eD.symm d₁ with ⟨x₁, fl₁, tag₁⟩
    rcases h2 : eD.symm d₂ with ⟨x₂, fl₂, tag₂⟩
    let q := sw j fl₁ tag₁ mt₁
    have hmid_h : ∀ a b, (mid j)ᴴ a b = star (mid j b a) := fun _ _ => rfl
    have heq_idx : ((d₁, m₁, mt₁) = (d₂, m₂, mt₂)) ↔ ((x₁, m₁) = (x₂, m₂) ∧ (fl₁, tag₁, mt₁) = (fl₂, tag₂, mt₂)) := by
      constructor
      · intro h; have hd := congrArg Prod.fst h; have hm := congrArg (fun z => z.2.1) h; have hmt := congrArg (fun z => z.2.2) h
        have hx := congrArg eD.symm hd; rw [h1, h2] at hx; simp at hx
        exact ⟨Prod.ext hx.1 hm, Prod.ext hx.2.1 (Prod.ext hx.2.2 hmt)⟩
      · rintro ⟨hx, hft⟩
        have hx1 : x₁ = x₂ := (Prod.mk.inj hx).1
        have hm1 : m₁ = m₂ := (Prod.mk.inj hx).2
        have hf1 : fl₁ = fl₂ := (Prod.mk.inj hft).1
        have ht1 : tag₁ = tag₂ := (Prod.mk.inj (Prod.mk.inj hft).2).1
        have hmt1 : mt₁ = mt₂ := (Prod.mk.inj (Prod.mk.inj hft).2).2
        refine Prod.ext (eD.symm.injective ?_) (Prod.ext hm1 hmt1)
        rw [h1, h2, hx1, hf1, ht1]
    rw [show (if (d₁, m₁, mt₁) = (d₂, m₂, mt₂) then (1 : ℂ) else 0) = if (x₁, m₁) = (x₂, m₂) ∧ (fl₁, tag₁, mt₁) = (fl₂, tag₂, mt₂) then 1 else 0 by simp only [heq_idx]]
    -- `mid j` preserves `sw`: sum over `(fl, tag, mt)` collapses to `q = sw j fl₁ tag₁ mt₁`!
    have hsum_eq : ∑ x : Fin D, ∑ fl : Fin 3, ∑ tag : TC.Dat k, ∑ m : P.Mem, ∑ mt : TC.Dat k,
          mid j (d₁, m₁, mt₁) (eD (x, fl, tag), m, mt) * (mid j)ᴴ (eD (x, fl, tag), m, mt) (d₂, m₂, mt₂) =
        if (fl₁, tag₁, mt₁) = (fl₂, tag₂, mt₂) then
          ∑ x : Fin D, ∑ m : P.Mem, P.mid j (x₁, m₁) (x, m) * (P.mid j)ᴴ (x, m) (x₂, m₂)
        else 0 := by
      have hterm : ∀ x fl tag m mt,
          mid j (d₁, m₁, mt₁) (eD (x, fl, tag), m, mt) * (mid j)ᴴ (eD (x, fl, tag), m, mt) (d₂, m₂, mt₂) =
          if (fl, tag, mt) = q ∧ (fl₁, tag₁, mt₁) = (fl₂, tag₂, mt₂) then
            P.mid j (x₁, m₁) (x, m) * (P.mid j)ᴴ (x, m) (x₂, m₂)
          else 0 := fun x fl tag m mt => by
        have hsym : ∀ p, (path1EquivD D k).symm.toFun (path1EquivD D k p) = p := Equiv.symm_apply_apply _
        simp only [mid, hmid_h, Matrix.of_apply, eD, hsym,
          show (path1EquivD D k).symm.toFun d₁ = (x₁, fl₁, tag₁) from h1,
          show (path1EquivD D k).symm.toFun d₂ = (x₂, fl₂, tag₂) from h2]
        by_cases ha : (fl, tag, mt) = q
        · have hsw1 : sw j fl tag mt = (fl₁, tag₁, mt₁) := by
            have h1' : fl = q.1 := congrArg Prod.fst ha
            have h2' : tag = q.2.1 := congrArg (fun z => z.2.1) ha
            have h3' : mt = q.2.2 := congrArg (fun z => z.2.2) ha
            rw [h1', h2', h3']; exact hsw_inv j fl₁ tag₁ mt₁
          by_cases hb : (fl₁, tag₁, mt₁) = (fl₂, tag₂, mt₂)
          · simp only [ha, hb, and_self, ↓reduceIte, hsw1, hsw1.trans hb, Matrix.conjTranspose_apply]
          · simp only [ha, hb, and_false, ↓reduceIte, hsw1,
              show sw j fl tag mt ≠ (fl₂, tag₂, mt₂) from fun h => hb (hsw1.symm.trans h), star_zero, mul_zero]
        · have hne1 : sw j fl tag mt ≠ (fl₁, tag₁, mt₁) := fun h =>
            ha (by have := hsw_inv j fl tag mt; rw [h] at this; exact this.symm)
          simp only [ha, false_and, ↓reduceIte, hne1, zero_mul]
      simp_rw [hterm]
      by_cases hft : (fl₁, tag₁, mt₁) = (fl₂, tag₂, mt₂)
      · simp only [hft, and_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single q.1]
        · rw [Finset.sum_eq_single q.2.1]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_eq_single q.2.2]
            · simp
            · intro mt _ h; simp [show (q.1, q.2.1, mt) ≠ q from fun he => h (congrArg (fun z => z.2.2) he)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro tag _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun mt _ => by
              simp [show (q.1, tag, mt) ≠ q from fun he => h (congrArg (fun z => z.2.1) he)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro fl _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by
              simp [show (fl, _, _) ≠ q from fun he => h (congrArg Prod.fst he)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hft]
    exact hsum_eq.trans (by
      by_cases hft : (fl₁, tag₁, mt₁) = (fl₂, tag₂, mt₂)
      · simp only [hft, and_true, ↓reduceIte]
        have h0 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (P.mid_unitary j)) (x₁, m₁)) (x₂, m₂)
        rwa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h0
      · simp [hft])
  have hpost : postᴴ * post = 1 := by
    ext ⟨d₁, m₁, mt₁⟩ ⟨d₂, m₂, mt₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rcases h1 : eD.symm d₁ with ⟨x₁, fl₁, tag₁⟩
    rcases h2 : eD.symm d₂ with ⟨x₂, fl₂, tag₂⟩
    have heq_idx : ((d₁, m₁, mt₁) = (d₂, m₂, mt₂)) ↔ ((x₁, m₁) = (x₂, m₂) ∧ (mt₁, fl₁, tag₁) = (mt₂, fl₂, tag₂)) := by
      constructor
      · intro h; have hd := congrArg Prod.fst h; have hm := congrArg (fun z => z.2.1) h; have hmt := congrArg (fun z => z.2.2) h
        have hx := congrArg eD.symm hd; rw [h1, h2] at hx; simp at hx
        exact ⟨Prod.ext hx.1 hm, Prod.ext hmt (Prod.ext hx.2.1 hx.2.2)⟩
      · rintro ⟨hx, hft⟩
        have hx1 : x₁ = x₂ := (Prod.mk.inj hx).1
        have hm1 : m₁ = m₂ := (Prod.mk.inj hx).2
        have hmt1 : mt₁ = mt₂ := (Prod.mk.inj hft).1
        have hf1 : fl₁ = fl₂ := (Prod.mk.inj (Prod.mk.inj hft).2).1
        have ht1 : tag₁ = tag₂ := (Prod.mk.inj (Prod.mk.inj hft).2).2
        refine Prod.ext (eD.symm.injective ?_) (Prod.ext hm1 hmt1)
        rw [h1, h2, hx1, hf1, ht1]
    rw [show (if (d₁, m₁, mt₁) = (d₂, m₂, mt₂) then (1 : ℂ) else 0) = if (x₁, m₁) = (x₂, m₂) ∧ (mt₁, fl₁, tag₁) = (mt₂, fl₂, tag₂) then 1 else 0 by simp only [heq_idx]]
    have h0 := congrFun (congrFun P.post_iso (x₁, m₁)) (x₂, m₂)
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h0
    simp_rw [Matrix.conjTranspose_apply]
    rw [← Fintype.sum_prod_type (f := fun (y : Fin 2 × Fin D) =>
      ∑ b : TC.Dat k, ∑ jk : P.Junk, ∑ fl' : Fin 3, ∑ tag' : TC.Dat k,
        star (post ((y, b), (jk, fl', tag')) (d₁, m₁, mt₁)) * post ((y, b), (jk, fl', tag')) (d₂, m₂, mt₂))]
    calc ∑ y : Fin 2 × Fin D, ∑ b : TC.Dat k, ∑ jk : P.Junk, ∑ fl' : Fin 3, ∑ tag' : TC.Dat k,
            star (post ((y, b), (jk, fl', tag')) (d₁, m₁, mt₁)) * post ((y, b), (jk, fl', tag')) (d₂, m₂, mt₂)
        = if (mt₁, fl₁, tag₁) = (mt₂, fl₂, tag₂) then
            ∑ y, ∑ jk, star (P.post (y, jk) (x₁, m₁)) * P.post (y, jk) (x₂, m₂)
          else 0 := by
          by_cases hft : (mt₁, fl₁, tag₁) = (mt₂, fl₂, tag₂)
          · simp only [hft, ↓reduceIte]
            rcases Prod.mk.inj hft with ⟨rfl, hft'⟩
            rcases Prod.mk.inj hft' with ⟨rfl, rfl⟩
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single mt₁]
            · refine Finset.sum_congr rfl fun jk _ => ?_
              rw [Finset.sum_eq_single fl₁]
              · rw [Finset.sum_eq_single tag₁]
                · simp [post, h1, h2]
                · intro t _ ht; simp [post, h1, h2, ht]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro fl _ hfl; refine Finset.sum_eq_zero fun _ _ => by simp [post, h1, h2, hfl]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [post, h1, h2, hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [hft, ↓reduceIte]
            refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ =>
              Finset.sum_eq_zero fun jk _ => Finset.sum_eq_zero fun fl' _ =>
              Finset.sum_eq_zero fun tag' _ => ?_
            by_cases ha : b = mt₁ ∧ fl' = fl₁ ∧ tag' = tag₁
            · have hb : ¬ (b = mt₂ ∧ fl' = fl₂ ∧ tag' = tag₂) := fun h => hft
                (Prod.ext (ha.1.symm.trans h.1) (Prod.ext (ha.2.1.symm.trans h.2.1) (ha.2.2.symm.trans h.2.2)))
              have h1' : post ((y, b), jk, fl', tag') (d₁, m₁, mt₁) = P.post (y, jk) (x₁, m₁) := by
                change (match eD.symm d₁ with
                  | (x', fl₀, tag₀) => if b = mt₁ ∧ fl' = fl₀ ∧ tag' = tag₀ then P.post (y, jk) (x', m₁) else 0) = _
                rw [h1]; exact if_pos ha
              have h2' : post ((y, b), jk, fl', tag') (d₂, m₂, mt₂) = 0 := by
                change (match eD.symm d₂ with
                  | (x', fl₀, tag₀) => if b = mt₂ ∧ fl' = fl₀ ∧ tag' = tag₀ then P.post (y, jk) (x', m₂) else 0) = _
                rw [h2]; exact if_neg hb
              rw [h1', h2', mul_zero]
            · have h1' : post ((y, b), jk, fl', tag') (d₁, m₁, mt₁) = 0 := by
                change (match eD.symm d₁ with
                  | (x', fl₀, tag₀) => if b = mt₁ ∧ fl' = fl₀ ∧ tag' = tag₀ then P.post (y, jk) (x', m₁) else 0) = _
                rw [h1]; exact if_neg ha
              rw [h1', star_zero, zero_mul]
      _ = if (x₁, m₁) = (x₂, m₂) ∧ (mt₁, fl₁, tag₁) = (mt₂, fl₂, tag₂) then 1 else 0 := by
          by_cases hft : (mt₁, fl₁, tag₁) = (mt₂, fl₂, tag₂)
          · simp only [hft, and_true, ↓reduceIte]; exact h0
          · simp [hft]
  exact ⟨pre, mid, post, hpre, hmid, hpost⟩

private theorem re_quad_Rv_bell_le_three_Cv_gen {D' : ℕ} {In' Out' : Type}
    [Fintype In'] [DecidableEq In'] [Fintype Out'] [DecidableEq Out']
    (P' : TC.Protocol D' In' Out') {R' : Type} [Fintype R'] [DecidableEq R']
    (oL' : TC.Lens (Out' × P'.Junk) (TC.Dat k)) (rL' : TC.Lens R' (TC.Dat k))
    (hoL' : oL'.Lawful) (hrL' : rL'.Lawful)
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P'.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (s : Fin P'.L) (hs : P'.pattern s = false) (r : SampleSeq P'.L des)
    {Y : TC.Addr P'.L} (hY : Y ≠ .slotOut s)
    (v : LC.OmegaOut P' R' (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P'.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' rL' hoL' hrL'
    (star v ⬝ᵥ
      ((ℛ.op1 (.slotOut s) (Rv des P'.pattern HP.a s r) *
          ℛ.bellAt Y (.slotOut s) *
          ℛ.op1 (.slotOut s) (Rv des P'.pattern HP.a s r)) *ᵥ v)).re ≤
      3 * (star v ⬝ᵥ
        ((ℛ.op1 (.slotOut s) (effWeight des P'.pattern HP.a .v s r) *
            ℛ.bellAt Y (.slotOut s) *
            ℛ.op1 (.slotOut s) (effWeight des P'.pattern HP.a .v s r)) *ᵥ v)).re := by
  intro ℛ
  have hCv_pd := Cv_posDef des P'.pattern HP.a s r
  have havg_ge : (1 + 2 * cs.lam)⁻¹ ≤ (avg (Cv des P'.pattern HP.a s r)).re :=
    avg_Ci_ge_high des P'.pattern HP hL .v s r
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hinv_le : ((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ ≤ 5 / 4 := by
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 + 2 * cs.lam)⁻¹) havg_ge
    rw [inv_inv] at h1; linarith
  have hsq_le : ((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ ^ 2 ≤ 3 := by
    have h0 : 0 ≤ ((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ := inv_nonneg.2 (re_avg_pos hCv_pd).le
    nlinarith
  have hRv_eq : Rv des P'.pattern HP.a s r =
      (((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ : ℂ) • Cv des P'.pattern HP.a s r := by
    simp [Rv, normWeight, Complex.ofReal_inv]
  have heff : effWeight des P'.pattern HP.a .v s r = Cv des P'.pattern HP.a s r := by
    simp [effWeight, hs, Cv]
  have hpsd : 0 ≤ (star v ⬝ᵥ
      ((ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r) *
          ℛ.bellAt Y (.slotOut s) *
          ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r)) *ᵥ v)).re := by
    have hK_h : (ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r))ᴴ =
        ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r) := by
      rw [TC.Regs.op1_conjTranspose, hCv_pd.isHermitian.eq]
    have hB_psd : (ℛ.bellAt Y (.slotOut s)).PosSemidef := by
      rw [TC.Regs.bellAt, show LC.bellProj (TC.Dat k) = (LC.bellProj (TC.Dat k))ᴴ * LC.bellProj (TC.Dat k) by
          rw [LC.bellProj_isHermitian.eq, LC.bellProj_mul_self],
        TC.Regs.op2_mul ℛ hY, ← TC.Regs.op2_conjTranspose ℛ hY]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hM := hB_psd.conjTranspose_mul_mul_same (ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r))
    rw [hK_h] at hM
    exact (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg v)).1
  rw [hRv_eq, heff, TC.Regs.op1_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right hsq_le hpsd


set_option maxHeartbeats 1200000 in
private theorem path1Summand_vec_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta2 k) (a : TC.Dat k) {ch : Fin P.L} (hch : P.pattern ch = false)
    (P_base : TC.Protocol (D * 3 * 2 ^ k) (Fin 2 × Fin D) ((Fin 2 × Fin D) × TC.Dat k))
    (hL_eq : P_base.L = P.L) (hpat_eq : P_base.pattern = hL_eq ▸ P.pattern)
    (r : SampleSeq P.L des) :
    let eD := path1EquivD D k
    let s := path1SchedOf (k := k) P ch
    let Q : TC.Protocol (D * 3 * 2 ^ k) (Fin 2 × Fin D) ((Fin 2 × Fin D) × TC.Dat k) :=
      { L := P.L, pattern := P.pattern, Mem := P.Mem × TC.Dat k, Junk := P.Junk × Fin 3 × TC.Dat k,
        pre := s.1, pre_iso := s.2.2.2.1, mid := s.2.1, mid_unitary := s.2.2.2.2.1,
        post := s.2.2.1, post_iso := s.2.2.2.2.2 }
    ∀ (y : Fin 2 × Fin D) (b : TC.Dat k) (jk : P.Junk)
      (rf : LC.Ref k) (e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      (devOut Q (LC.Ref k) (sampleDevice P.L des) r *ᵥ
        LC.runWith Q (path1BoxA S p θ a) (path1BoxB S θ)
          (fun _ => none)
          (LC.basisInput S false)) (((y, b), (jk, 0, 0)), rf, e) =
      postZetaSingleSample P S des p θ ch a b r ((y, jk), rf, e) := by
  -- Note: `fl = 0 ∧ tag = 0` after `mid' ch` tracks ONLY the `.ord f u b` outward path at slot `ch`!
  intro eD s Q y b jk rf e
  let VA := LC.boxA2 S p 0 0 0 θ
  let VB := LC.boxB2 S θ
  let VA' := path1BoxA S p θ a
  let VB' := path1BoxB S θ
  let ψ := LC.basisInput S false
  let H' (m : ℕ) := LC.historyWith Q (LC.slotOp Q (LC.Ref k) VA' VB') ψ m
  let H (b0 : TC.Dat k) (m : ℕ) := LC.historyWith P (LC.insOps P VA VB (LC.insAt P ch (singleSlotOp P S p θ ch a b0))) ψ m
  let H0 (m : ℕ) := LC.historyWith P (LC.slotOp P (LC.Ref k) VA VB) ψ m
  -- First show `H b0 m = H0 m` for `m ≤ ch.val`.
  have hH_pre : ∀ b0 m, m ≤ ch.val → H b0 m = H0 m := fun b0 m hm => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hlt : m < P.L := by omega
      have hne : (⟨m, hlt⟩ : Fin P.L) ≠ ch := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      dsimp only [H, H0]
      rw [LC.historyWith, dif_pos hlt, LC.historyWith, dif_pos hlt]
      rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne])]
      rw [show LC.historyWith P (LC.insOps P VA VB (LC.insAt P ch (singleSlotOp P S p θ ch a b0))) ψ m = H0 m from ih (by omega)]
  have hsym : ∀ q, (path1EquivD D k).symm.toFun (path1EquivD D k q) = q := Equiv.symm_apply_apply _
  have hVA'_0 : ∀ lab x' x (fl' : Fin 3) tag' tag,
      VA' (eD (x', fl', tag'), lab) (eD (x, 0, tag)) =
      if fl' = 0 ∧ tag' = tag then LC.branchA2 S p θ lab x' x else 0 := fun lab x' x fl' tag' tag => by
    simp only [VA', path1BoxA, Matrix.of_apply, eD, hsym]
  have hVA'_to0_ne : ∀ lab x' x (fl : Fin 3) tag' tag, fl ≠ 0 →
      VA' (eD (x', 0, tag'), lab) (eD (x, fl, tag)) = 0 := fun lab x' x fl tag' tag hfl => by
    fin_cases fl
    · exact (hfl rfl).elim
    · simp only [VA', path1BoxA, Matrix.of_apply, eD, hsym]
      cases lab <;> simp [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide]
    · simp only [VA', path1BoxA, Matrix.of_apply, eD, hsym]
      cases lab <;> simp [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide]
  have hVA'_1_to_1 : ∀ lab x' x tag' tag,
      VA' (eD (x', 1, tag'), lab) (eD (x, 1, tag)) =
      match lab with
      | .ord f u b0 => if tag' = tag + b0 then singleDataOp S a p θ (.ord f u b0) x' x else 0
      | _ => 0 := fun lab x' x tag' tag => by
    cases lab with
    | ord f u b0 =>
      simp only [VA', path1BoxA, Matrix.of_apply, eD, hsym]
      by_cases hz : ∃ h v, x = S.lvl .zero h v
      · simp only [hz, ↓reduceIte, true_and]
      · simp only [hz, ↓reduceIte, show ((1 : Fin 3) = 2) = False by decide, false_and]
        have hs0 : singleDataOp S a p θ (.ord f u b0) x' x = 0 := by
          rcases S.lvl_or_unusedLvl x with ⟨xx, hx, dx, rfl⟩ | ⟨_, rfl⟩
          · have hne : xx ≠ .zero := fun h => hz ⟨hx, dx, by subst h; rfl⟩
            simp only [singleDataOp, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
              mul_eq_zero_of_right _ ?_))
            rcases S.lvl_or_unusedLvl x' with ⟨xx', hx', dx', rfl⟩ | ⟨a', rfl⟩
            · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, hne, hne.symm,
                and_false, false_and, ↓reduceIte, zero_mul]
            · simp [TC.Sectors.coreOp_apply_unusedLvl_left]
          · simp [singleDataOp, TC.Sectors.coreOp_apply_unusedLvl_right]
        split_ifs <;> simp [hs0]
    | mark _ _ _ => simp only [VA', path1BoxA, Matrix.of_apply, eD, hsym, show ((1 : Fin 3) = 2) = False by decide, false_and, ↓reduceIte]
    | bot => simp only [VA', path1BoxA, Matrix.of_apply, eD, hsym, show ((1 : Fin 3) = 2) = False by decide, false_and, ↓reduceIte]
    | unused => simp only [VA', path1BoxA, Matrix.of_apply, eD, hsym, show ((1 : Fin 3) = 2) = False by decide, false_and, ↓reduceIte]
  have hVB'_eq : ∀ lab x' x (fl' fl : Fin 3) tag' tag,
      VB' (eD (x', fl', tag'), lab) (eD (x, fl, tag)) =
      if fl' = fl ∧ tag' = tag then LC.branchB2 S θ lab x' x else 0 := fun lab x' x fl' fl tag' tag => by
    simp only [VB', path1BoxB, Matrix.of_apply, eD, hsym]
  -- Track `H'` on the active `(fl, tag, mt)` subspace for all `m ≤ P.L`!
  have hinv_le : ∀ m ≤ ch.val, ∀ x fl tag m0 mt rf0 e0,
      H' m ((eD (x, fl, tag), m0, mt), rf0, e0) =
      if fl = (if m = ch.val then 1 else 0) ∧ tag = 0 ∧ mt = 0 then H0 m ((x, m0), rf0, e0) else 0 := by
    intro m hm
    induction m with
    | zero =>
      intro x fl tag m0 mt rf0 e0
      have hre : ∀ F : Fin (D * 3 * 2 ^ k) → ℂ, ∑ d, F d = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
        fun F => (Equiv.sum_comp eD F).symm
      dsimp only [H', H0]
      rw [LC.historyWith_zero, LC.historyWith_zero]
      have hsym1 : ∀ q, (path1EquivD D k).symm.1 (eD q) = q := Equiv.symm_apply_apply _
      have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
      simp only [LC.initVec, Q, path1SchedOf, Matrix.of_apply, hsym_e, hsym1]
      by_cases hc : fl = (if ch.val = 0 then 1 else 0) ∧ tag = 0 ∧ mt = 0
      · by_cases he0 : e0 = TC.Env.blank
        · have hc' : fl = (if 0 = ch.val then 1 else 0) ∧ tag = 0 ∧ mt = 0 :=
            ⟨by simpa only [eq_comm] using hc.1, hc.2.1, hc.2.2⟩
          simp only [he0, ↓reduceIte, if_pos hc']
          exact Finset.sum_congr rfl fun xd _ => by
            dsimp only [s, path1SchedOf]; simp only [Matrix.of_apply, hsym_e, hsym1, hc, and_self, ↓reduceIte]
        · simp [he0]
      · by_cases he0 : e0 = TC.Env.blank
        · have hc' : ¬ (fl = (if 0 = ch.val then 1 else 0) ∧ tag = 0 ∧ mt = 0) :=
            fun h => hc ⟨by simpa only [eq_comm] using h.1, h.2.1, h.2.2⟩
          simp only [he0, ↓reduceIte, if_neg hc']
          exact Finset.sum_eq_zero fun xd _ => by
            dsimp only [s, path1SchedOf]; simp only [Matrix.of_apply, hsym_e, hsym1, hc, ↓reduceIte, zero_mul]
        · simp [he0]
    | succ m ih =>
      intro x fl tag m0 mt rf0 e0
      have hlt : m < P.L := by omega
      have hne : (⟨m, hlt⟩ : Fin P.L) ≠ ch := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hfl0 : (if m = ch.val then (1 : Fin 3) else 0) = 0 := if_neg (by omega)
      have hre : ∀ F : Fin (D * 3 * 2 ^ k) → ℂ, ∑ d, F d = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
        fun F => (Equiv.sum_comp eD F).symm
      dsimp only [H', H0]; rw [LC.historyWith, dif_pos hlt, LC.historyWith, dif_pos hlt]
      rw [LC.midOp_mulVec_apply, LC.midOp_mulVec_apply]
      simp_rw [Fintype.sum_prod_type, hre, Fintype.sum_prod_type]
      -- Before `mid m`, slot `m` acts on `fl = 0, tag = 0, mt = 0`, preserving them!
      have hslot_0 : ∀ x' fl' tag' m' mt',
          (LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ *ᵥ H' m) ((eD (x', fl', tag'), m', mt'), rf0, e0) =
          if fl' = 0 ∧ tag' = 0 ∧ mt' = 0 then
            (LC.slotOp P (LC.Ref k) VA VB ⟨m, hlt⟩ *ᵥ H0 m) ((x', m'), rf0, e0)
          else 0 := fun x' fl' tag' m' mt' => by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m1 _ => Fintype.sum_prod_type _]
        rw [hre (fun d => ∑ m1 : Q.Mem, ∑ rf1 : LC.Ref k, ∑ e1 : TC.Env Q.L (LC.Lab2 k ⊕ LC.Lab2 k),
          LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', fl', tag'), m', mt'), rf0, e0)
            ((d, m1), rf1, e1) * H' m ((d, m1), rf1, e1))]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun x1 _ => Fintype.sum_prod_type _]
        rw [Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun fl1 _ =>
          Finset.sum_congr rfl fun tag1 _ => Fintype.sum_prod_type _]
        change ∑ x1 : Fin D, ∑ fl1 : Fin 3, ∑ tag1 : TC.Dat k, ∑ m1 : P.Mem, ∑ mt1 : TC.Dat k,
          ∑ rf1 : LC.Ref k, ∑ e1 : TC.Env Q.L (LC.Lab2 k ⊕ LC.Lab2 k),
            LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', fl', tag'), m', mt'), rf0, e0)
              ((eD (x1, fl1, tag1), m1, mt1), rf1, e1) * H' m ((eD (x1, fl1, tag1), m1, mt1), rf1, e1) = _
        have hfl_coll : ∀ x1 : Fin D, ∑ fl1 : Fin 3, ∑ tag1 : TC.Dat k, ∑ m1 : P.Mem, ∑ mt1 : TC.Dat k,
              ∑ rf1 : LC.Ref k, ∑ e1 : TC.Env Q.L (LC.Lab2 k ⊕ LC.Lab2 k),
              LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', fl', tag'), m', mt'), rf0, e0)
                ((eD (x1, fl1, tag1), m1, mt1), rf1, e1) * H' m ((eD (x1, fl1, tag1), m1, mt1), rf1, e1) =
            ∑ tag1 : TC.Dat k, ∑ m1 : P.Mem, ∑ mt1 : TC.Dat k,
              ∑ rf1 : LC.Ref k, ∑ e1 : TC.Env Q.L (LC.Lab2 k ⊕ LC.Lab2 k),
              LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', fl', tag'), m', mt'), rf0, e0)
                ((eD (x1, 0, tag1), m1, mt1), rf1, e1) * H' m ((eD (x1, 0, tag1), m1, mt1), rf1, e1) := fun x1 => by
          rw [Finset.sum_eq_single (0 : Fin 3)]
          · intro fl1 _ hfl1; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by
                rw [ih (by omega) x1 fl1 _ _ _ _ _, hfl0, if_neg (fun h => hfl1 h.1), mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        refine (Finset.sum_congr rfl fun x1 _ => hfl_coll x1).trans ?_
        -- Only `tag1 = 0, mt1 = 0` survive from `ih`!
        have hkeep : ∀ x1 tag1 m1 mt1 rf1 e1,
            LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', fl', tag'), m', mt'), rf0, e0)
              ((eD (x1, 0, tag1), m1, mt1), rf1, e1) * H' m ((eD (x1, 0, tag1), m1, mt1), rf1, e1) =
            if fl' = 0 ∧ tag' = 0 ∧ mt' = 0 ∧ tag1 = 0 ∧ mt1 = 0 then
              LC.slotOp P (LC.Ref k) VA VB ⟨m, hlt⟩ ((x', m'), rf0, e0) ((x1, m1), rf1, e1) * H0 m ((x1, m1), rf1, e1)
            else 0 := fun x1 tag1 m1 mt1 rf1 e1 => by
          rw [ih (by omega), hfl0]
          by_cases ht1 : tag1 = 0 ∧ mt1 = 0
          · rcases ht1 with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, true_and]
            simp only [LC.slotOp_apply, TC.Protocol.slotKraus, TC.Protocol.boxKraus]
            by_cases hc : m' = m1 ∧ rf0 = rf1 ∧ Function.update e0 ⟨m, hlt⟩ none = e1
            · by_cases hmt : mt' = 0
              · subst hmt; simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte, and_true]
                cases e0 ⟨m, hlt⟩ with
                | none => simp
                | some lab =>
                  rcases lab with l | l <;> cases hpat : P.pattern ⟨m, hlt⟩ <;>
                    simp [Q, hpat, hVA'_0, hVB'_eq,
                      show ∀ l' a b, TC.krausOf VA' l' a b = VA' (a, l') b from fun _ _ _ => rfl,
                      show ∀ l' a b, TC.krausOf VB' l' a b = VB' (a, l') b from fun _ _ _ => rfl,
                      show ∀ l' a b, TC.krausOf VA l' a b = LC.branchA2 S p θ l' a b from
                        fun l' a b => congrFun (congrFun (krausOf_boxA2_zero S p θ l') a) b,
                      show ∀ l' a b, VA (a, l') b = LC.branchA2 S p θ l' a b from
                        fun l' a b => congrFun (congrFun (krausOf_boxA2_zero S p θ l') a) b,
                      show ∀ l' a b, TC.krausOf VB l' a b = LC.branchB2 S θ l' a b from
                        fun l' a b => congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) l') a) b,
                      show ∀ l' a b, VB (a, l') b = LC.branchB2 S θ l' a b from
                        fun l' a b => congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) l') a) b]
                  all_goals (by_cases hf0 : fl' = 0 ∧ tag' = 0 <;> simp [hf0, eq_comm])
              · rw [if_neg (fun h => hmt (congrArg Prod.snd h.1)), zero_mul, if_neg (fun h => hmt h.2.2.1)]
            · have : ¬ ((m', mt') = (m1, 0) ∧ rf0 = rf1 ∧ Function.update e0 ⟨m, hlt⟩ none = e1) :=
                fun h => hc ⟨congrArg Prod.fst h.1, h.2.1, h.2.2⟩
              simp [hc, this]
          · simp [ht1]
        by_cases hfl0' : fl' = 0 ∧ tag' = 0 ∧ mt' = 0
        · rcases hfl0' with ⟨rfl, rfl, rfl⟩; simp only [and_self, ↓reduceIte]
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun m1 _ => Fintype.sum_prod_type _]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.sum_eq_single 0]
          swap
          · intro tag1 _ h; refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun mt1 _ =>
              Finset.sum_eq_zero fun rf1 _ => Finset.sum_eq_zero fun e1 _ => by
                rw [hkeep]; simp [h]
          swap; · intro h; exact (h (Finset.mem_univ _)).elim
          refine Finset.sum_congr rfl fun m1 _ => ?_
          rw [Finset.sum_eq_single 0]
          swap
          · intro mt1 _ h; exact Finset.sum_eq_zero fun rf1 _ => Finset.sum_eq_zero fun e1 _ => by
              rw [hkeep]; simp [h]
          swap; · intro h; exact (h (Finset.mem_univ _)).elim
          refine Finset.sum_congr rfl fun rf1 _ => Finset.sum_congr rfl fun e1 _ => by
            rw [hkeep]; simp
        · simp only [if_neg hfl0']
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              rw [hkeep]; rw [if_neg fun h => hfl0' ⟨h.1, h.2.1, h.2.2.1⟩]
      have hslot_rew : ∀ x' fl' tag' m' mt',
          Q.mid ⟨m, hlt⟩ (eD (x, fl, tag), m0, mt) (eD (x', fl', tag'), m', mt') *
            (LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ *ᵥ H' m) ((eD (x', fl', tag'), m', mt'), rf0, e0) =
          Q.mid ⟨m, hlt⟩ (eD (x, fl, tag), m0, mt) (eD (x', fl', tag'), m', mt') *
            (if fl' = 0 ∧ tag' = 0 ∧ mt' = 0 then
              (LC.slotOp P (LC.Ref k) VA VB ⟨m, hlt⟩ *ᵥ H0 m) ((x', m'), rf0, e0)
             else 0) := fun x' fl' tag' m' mt' => by rw [hslot_0]
      rw [Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun fl' _ =>
        Finset.sum_congr rfl fun tag' _ => (Fintype.sum_prod_type _).trans
          (Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun mt' _ => hslot_rew x' fl' tag' m' mt')]
      -- Collapse `fl' = 0, tag' = 0, mt' = 0`.
      by_cases hgoal : fl = (if m + 1 = ch.val then 1 else 0) ∧ tag = 0 ∧ mt = 0
      · rcases hgoal with ⟨rfl, rfl, rfl⟩; simp only [and_self, ↓reduceIte]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single (0 : Fin 3)]
        swap
        · intro fl' _ hfl'; refine Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hfl']
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_eq_single 0]
        swap
        · intro tag' _ h; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_eq_single 0]
        swap; · intro mt' _ h; simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
        have hsym1 : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
        simp only [Q, s, path1SchedOf, Matrix.of_apply, hsym_e, hsym1,
          show ¬ m = ch.val by omega, ↓reduceIte, and_self]
        by_cases hm1 : m + 1 = ch.val <;> simp [hm1] <;> exact Or.inl rfl
      · simp only [if_neg hgoal]
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun fl' _ =>
          Finset.sum_eq_zero fun tag' _ => Finset.sum_eq_zero fun m' _ =>
          Finset.sum_eq_zero fun mt' _ => ?_
        by_cases hft : fl' = 0 ∧ tag' = 0 ∧ mt' = 0
        · rcases hft with ⟨rfl, rfl, rfl⟩
          have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          have hsym1 : ∀ q, (path1EquivD D k).symm.toFun (eD q) = q := Equiv.symm_apply_apply _
          simp only [Q, s, path1SchedOf, Matrix.of_apply, hsym_e, hsym1,
            show ¬ m = ch.val by omega, ↓reduceIte, and_self]
          have hne' : (if m + 1 = ch.val then (1 : Fin 3) else 0, (0 : TC.Dat k), (0 : TC.Dat k)) ≠ (fl, tag, mt) := by
            intro h; apply hgoal; simp only [Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
          by_cases hm1 : m + 1 = ch.val
          · simp only [hm1, ↓reduceIte] at hne' ⊢
            rw [if_neg (fun h => hne' (by simp [h])), zero_mul]
          · simp only [hm1, ↓reduceIte] at hne' ⊢
            rw [if_neg (fun h => hne' (by simp [h])), zero_mul]
        · simp [hft]
  -- For `m > ch.val`, `H'` on `(fl = 0, tag = 0, mt = b0)` equals `H b0 m`!
  have hinv_gt : ∀ m, ch.val + 1 ≤ m → m ≤ P.L → ∀ x m0 b0 rf0 e0,
      H' m ((eD (x, 0, 0), m0, b0), rf0, e0) = H b0 m ((x, m0), rf0, e0) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      intro x m0 b0 rf0 e0
      have hre : ∀ F : Fin (D * 3 * 2 ^ k) → ℂ, ∑ d, F d = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
        fun F => (Equiv.sum_comp eD F).symm
      by_cases heq : m = ch.val
      · subst heq
        have hlt : ch.val < P.L := ch.isLt
        dsimp only [H', H]; rw [LC.historyWith, dif_pos hlt, LC.historyWith, dif_pos hlt]
        rw [LC.midOp_mulVec_apply, LC.midOp_mulVec_apply]
        simp_rw [Fintype.sum_prod_type, hre, Fintype.sum_prod_type]
        -- `mid ch` maps `(fl'=1, tag'=b0, mt'=0) ↔ (fl=0, tag=0, mt=b0)`!
        have hmid_ch : ∀ x' fl' tag' m' mt',
            Q.mid ch (eD (x, 0, 0), m0, b0) (eD (x', fl', tag'), m', mt') =
            if fl' = 1 ∧ tag' = b0 ∧ mt' = 0 then P.mid ch (x, m0) (x', m') else 0 := fun x' fl' tag' m' mt' => by
          have hsym1 : ∀ q, (path1EquivD D k).symm.1 (eD q) = q := Equiv.symm_apply_apply _
          have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          simp only [Q, s, path1SchedOf, Matrix.of_apply, hsym_e, hsym1,
            show ¬ (ch.val + 1 = ch.val) by omega, ↓reduceIte]
          by_cases hc : fl' = 1 ∧ tag' = b0 ∧ mt' = 0
          · rcases hc with ⟨rfl, rfl, rfl⟩; simp
          · have hne : (match fl' with | 0 => (1 : Fin 3) | 1 => 0 | 2 => 2, mt', tag') ≠ (0, 0, b0) := by
              intro h; simp only [Prod.mk.injEq] at h; apply hc
              exact ⟨by fin_cases fl' <;> simp_all, h.2.2, h.2.1⟩
            rw [if_neg hc, if_neg hne]
        have hmid_ch_rew : ∀ x' fl' tag' m' mt',
            Q.mid ⟨ch.val, hlt⟩ (eD (x, 0, 0), m0, b0) (eD (x', fl', tag'), m', mt') *
              (LC.slotOp Q (LC.Ref k) VA' VB' ⟨ch.val, hlt⟩ *ᵥ H' ch.val) ((eD (x', fl', tag'), m', mt'), rf0, e0) =
            (if fl' = 1 ∧ tag' = b0 ∧ mt' = 0 then P.mid ch (x, m0) (x', m') else 0) *
              (LC.slotOp Q (LC.Ref k) VA' VB' ⟨ch.val, hlt⟩ *ᵥ H' ch.val) ((eD (x', fl', tag'), m', mt'), rf0, e0) :=
          fun x' fl' tag' m' mt' => by rw [show (⟨ch.val, hlt⟩ : Fin P.L) = ch from rfl, hmid_ch]
        rw [Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun fl' _ =>
          Finset.sum_congr rfl fun tag' _ => (Fintype.sum_prod_type _).trans
            (Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun mt' _ => hmid_ch_rew x' fl' tag' m' mt')]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single (1 : Fin 3)]
        swap; · intro fl' _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_eq_single b0]
        swap; · intro tag' _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_eq_single 0]
        swap; · intro mt' _ h; simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [and_self, ↓reduceIte]; congr 1
        -- Now match `slotOp Q ch` on `(fl'=1, tag'=b0, mt'=0)` with `singleSlotOp P S p θ ch a b0` on `H0 ch`!
        rw [LC.insOps_of_eq_some P VA VB (show LC.insAt P ch (singleSlotOp P S p θ ch a b0) ch = some (singleSlotOp P S p θ ch a b0) by simp [LC.insAt])]
        rw [show LC.historyWith P (LC.insOps P VA VB (LC.insAt P ch (singleSlotOp P S p θ ch a b0))) ψ ch.val = H0 ch.val from hH_pre b0 ch.val le_rfl]
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m1 _ => Fintype.sum_prod_type _]
        rw [hre (fun d => ∑ m1 : Q.Mem, ∑ rf1 : LC.Ref k, ∑ e1 : TC.Env Q.L (LC.Lab2 k ⊕ LC.Lab2 k),
          LC.slotOp Q (LC.Ref k) VA' VB' ⟨ch.val, hlt⟩ ((eD (x', 1, b0), m', 0), rf0, e0)
            ((d, m1), rf1, e1) * H' ch.val ((d, m1), rf1, e1))]
        rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x1 _ => Fintype.sum_prod_type _,
          Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun fl1 _ =>
            Finset.sum_congr rfl fun tag1 _ => Fintype.sum_prod_type _]
        conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun m1 _ => Fintype.sum_prod_type _]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single (1 : Fin 3)]
        swap
        · intro fl1 _ h
          exact Finset.sum_eq_zero fun tag1 _ =>
            Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun mt1 _ =>
            Finset.sum_eq_zero fun rf1 _ => Finset.sum_eq_zero fun e1 _ => by
              rw [hinv_le ch.val le_rfl x1 fl1 tag1 m1 mt1 rf1 e1]; simp [h]
        swap
        · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_eq_single 0]
        swap
        · intro tag1 _ h
          exact Finset.sum_eq_zero fun m1 _ =>
            Finset.sum_eq_zero fun mt1 _ => Finset.sum_eq_zero fun rf1 _ =>
            Finset.sum_eq_zero fun e1 _ => by
              rw [hinv_le ch.val le_rfl x1 1 tag1 m1 mt1 rf1 e1]; simp [h]
        swap
        · intro h; exact (h (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun m1 _ => ?_
        rw [Finset.sum_eq_single 0]
        swap
        · intro mt1 _ h
          exact Finset.sum_eq_zero fun rf1 _ =>
            Finset.sum_eq_zero fun e1 _ => by
              rw [hinv_le ch.val le_rfl x1 1 0 m1 mt1 rf1 e1]; simp [h]
        swap
        · intro h; exact (h (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun rf1 _ => Finset.sum_congr rfl fun e1 _ => ?_
        rw [hinv_le ch.val le_rfl]; simp only [and_self, ↓reduceIte]
        congr 1
        simp only [LC.slotOp_apply, Q, hch, ↓reduceIte, singleSlotOp, Matrix.of_apply,
          TC.Protocol.slotKraus, TC.Protocol.boxKraus]
        by_cases hc : m' = m1 ∧ rf0 = rf1 ∧ Function.update e0 ch none = e1
        · simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte]
          cases e0 ch with
          | none => simp
          | some lab =>
            rcases lab with l | l
            · simp only [Option.elim_some, Sum.elim_inl, show ∀ l' x' x, TC.krausOf VA' l' x' x = VA' (x', l') x from fun _ _ _ => rfl, hVA'_1_to_1]
              cases l with
              | ord f u v1 => simp [zero_add, eq_comm]
              | mark _ _ _ => simp
              | bot => simp
              | unused => simp
            · simp
        · have : ¬ ((m', (0 : TC.Dat k)) = (m1, 0) ∧ rf0 = rf1 ∧ Function.update e0 ch none = e1) :=
            fun h => hc ⟨congrArg Prod.fst h.1, h.2.1, h.2.2⟩
          simp [hc, this]
      · -- `m > ch.val`: `mid m` preserves `(fl, tag, mt)`, and `VA'` never sends `fl ≠ 0` to `fl' = 0`!
        have hlt : m < P.L := by omega
        have hne : (⟨m, hlt⟩ : Fin P.L) ≠ ch := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        dsimp only [H', H]; rw [LC.historyWith, dif_pos hlt, LC.historyWith, dif_pos hlt]
        rw [LC.midOp_mulVec_apply, LC.midOp_mulVec_apply]
        simp_rw [Fintype.sum_prod_type, hre, Fintype.sum_prod_type]
        have hmid_gt : ∀ x' fl' tag' m' mt',
            Q.mid ⟨m, hlt⟩ (eD (x, 0, 0), m0, b0) (eD (x', fl', tag'), m', mt') =
            if fl' = 0 ∧ tag' = 0 ∧ mt' = b0 then P.mid ⟨m, hlt⟩ (x, m0) (x', m') else 0 := by
          intro x' fl' tag' m' mt'
          have hsym1 : ∀ q, (path1EquivD D k).symm.1 (eD q) = q := Equiv.symm_apply_apply _
          have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
          simp only [Q, s, path1SchedOf, Matrix.of_apply, hsym_e, hsym1,
            show ¬ (m + 1 = ch.val) by omega, show ¬ (m = ch.val) by omega, ↓reduceIte]
          by_cases hc : fl' = 0 ∧ tag' = 0 ∧ mt' = b0
          · rcases hc with ⟨rfl, rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
          · rw [if_neg hc]
            refine if_neg fun h => hc ?_
            simp only [Prod.mk.injEq] at h; exact ⟨h.1, h.2.1, h.2.2⟩
        have hmid_gt_rew : ∀ x' fl' tag' m' mt',
            Q.mid ⟨m, hlt⟩ (eD (x, 0, 0), m0, b0) (eD (x', fl', tag'), m', mt') *
              (LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ *ᵥ H' m) ((eD (x', fl', tag'), m', mt'), rf0, e0) =
            (if fl' = 0 ∧ tag' = 0 ∧ mt' = b0 then P.mid ⟨m, hlt⟩ (x, m0) (x', m') else 0) *
              (LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ *ᵥ H' m) ((eD (x', fl', tag'), m', mt'), rf0, e0) :=
          fun x' fl' tag' m' mt' => by rw [hmid_gt]
        rw [Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun fl' _ =>
          Finset.sum_congr rfl fun tag' _ => (Fintype.sum_prod_type _).trans
            (Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun mt' _ => hmid_gt_rew x' fl' tag' m' mt')]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single (0 : Fin 3)]
        swap; · intro fl' _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_eq_single 0]
        swap; · intro tag' _ h; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_eq_single b0]
        swap; · intro mt' _ h; simp [h]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [and_self, ↓reduceIte]; congr 1
        rw [LC.insOps_of_eq_none P VA VB (by simp [LC.insAt, hne])]
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m1 _ => Fintype.sum_prod_type _]
        rw [hre (fun d => ∑ m1 : Q.Mem, ∑ rf1 : LC.Ref k, ∑ e1 : TC.Env Q.L (LC.Lab2 k ⊕ LC.Lab2 k),
          LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', 0, 0), m', b0), rf0, e0)
            ((d, m1), rf1, e1) * H' m ((d, m1), rf1, e1))]
        rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x1 _ => Fintype.sum_prod_type _,
          Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun fl1 _ =>
            Finset.sum_congr rfl fun tag1 _ => Fintype.sum_prod_type _]
        conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun m1 _ => Fintype.sum_prod_type _]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single (0 : Fin 3)]
        swap
        · intro fl1 _ hfl1; refine Finset.sum_eq_zero fun tag1 _ =>
            Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun mt1 _ =>
            Finset.sum_eq_zero fun rf1 _ => Finset.sum_eq_zero fun e1 _ => ?_
          have h0 : LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', 0, 0), m', b0), rf0, e0)
              ((eD (x1, fl1, tag1), m1, mt1), rf1, e1) = 0 := by
            simp only [LC.slotOp_apply, TC.Protocol.slotKraus, TC.Protocol.boxKraus]
            split_ifs
            · cases e0 ⟨m, hlt⟩ with
              | none => rfl
              | some lab =>
                rcases lab with l | l <;> cases Q.pattern ⟨m, hlt⟩ <;>
                  simp [show ∀ l' a b, TC.krausOf VA' l' a b = VA' (a, l') b from fun _ _ _ => rfl,
                    show ∀ l' a b, TC.krausOf VB' l' a b = VB' (a, l') b from fun _ _ _ => rfl,
                    hVA'_to0_ne _ _ _ _ _ _ hfl1, hVB'_eq, Ne.symm hfl1]
            · rfl
          rw [h0, zero_mul]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_eq_single 0]
        swap
        · intro tag1 _ htag1; refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun mt1 _ =>
            Finset.sum_eq_zero fun rf1 _ => Finset.sum_eq_zero fun e1 _ => ?_
          have h0 : LC.slotOp Q (LC.Ref k) VA' VB' ⟨m, hlt⟩ ((eD (x', 0, 0), m', b0), rf0, e0)
              ((eD (x1, 0, tag1), m1, mt1), rf1, e1) = 0 := by
            simp only [LC.slotOp_apply, TC.Protocol.slotKraus, TC.Protocol.boxKraus]
            split_ifs
            · cases e0 ⟨m, hlt⟩ with
              | none => rfl
              | some lab =>
                rcases lab with l | l <;> cases Q.pattern ⟨m, hlt⟩ <;>
                  simp [show ∀ l' a b, TC.krausOf VA' l' a b = VA' (a, l') b from fun _ _ _ => rfl,
                    show ∀ l' a b, TC.krausOf VB' l' a b = VB' (a, l') b from fun _ _ _ => rfl,
                    hVA'_0, hVB'_eq, Ne.symm htag1]
            · rfl
          rw [h0, zero_mul]
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun m1 _ => ?_
        rw [Finset.sum_eq_single b0]
        swap
        · intro mt1 _ hmt1; refine Finset.sum_eq_zero fun rf1 _ => Finset.sum_eq_zero fun e1 _ => ?_
          simp only [LC.slotOp_apply, mul_eq_zero]
          split_ifs with h
          · exact (hmt1 (congrArg Prod.snd h.1).symm).elim
          · exact Or.inl rfl
        swap; · intro h; exact (h (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun rf1 _ => Finset.sum_congr rfl fun e1 _ => ?_
        rw [ih (by omega) (by omega)]; congr 1
        simp only [LC.slotOp_apply, Q, TC.Protocol.slotKraus, TC.Protocol.boxKraus]
        by_cases hc : m' = m1 ∧ rf0 = rf1 ∧ Function.update e0 ⟨m, hlt⟩ none = e1
        · simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte]
          cases e0 ⟨m, hlt⟩ with
          | none => simp
          | some lab =>
            rcases lab with l | l <;> cases P.pattern ⟨m, hlt⟩ <;>
              simp [show ∀ l' a b, TC.krausOf VA' l' a b = VA' (a, l') b from fun _ _ _ => rfl,
                show ∀ l' a b, TC.krausOf VB' l' a b = VB' (a, l') b from fun _ _ _ => rfl,
                show ∀ l' a b, TC.krausOf VA l' a b = LC.branchA2 S p θ l' a b from
                  fun l' a b => congrFun (congrFun (krausOf_boxA2_zero S p θ l') a) b,
                show ∀ l' a b, LC.branchA2 S p θ l' a b = VA (a, l') b from
                  fun l' a b => (congrFun (congrFun (krausOf_boxA2_zero S p θ l') a) b).symm,
                show ∀ l' a b, TC.krausOf VB l' a b = LC.branchB2 S θ l' a b from
                  fun l' a b => congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) l') a) b,
                show ∀ l' a b, LC.branchB2 S θ l' a b = VB (a, l') b from
                  fun l' a b => (congrFun (congrFun (congrFun (LC.krausOf_boxB2 S θ) l') a) b).symm,
                hVA'_0, hVB'_eq]
        · have : ¬ ((m', b0) = (m1, b0) ∧ rf0 = rf1 ∧ Function.update e0 ⟨m, hlt⟩ none = e1) :=
            fun h => hc ⟨congrArg Prod.fst h.1, h.2.1, h.2.2⟩
          simp [hc, this]
  -- Finish through `post` and `devOut`!
  have hrun_eq : ∀ y' b' jk' rf' e',
      LC.runWith Q VA' VB' (fun _ => none) ψ (((y', b'), (jk', 0, 0)), rf', e') =
      LC.runWith P VA VB (LC.insAt P ch (singleSlotOp P S p θ ch a b')) ψ ((y', jk'), rf', e') := by
    intro y' b' jk' rf' e'
    have hre : ∀ F : Fin (D * 3 * 2 ^ k) → ℂ, ∑ d, F d = ∑ p : Fin D × Fin 3 × TC.Dat k, F (eD p) :=
      fun F => (Equiv.sum_comp eD F).symm
    simp only [LC.runWith, LC.finalWith, LC.postOp_mulVec_apply, Fintype.sum_prod_type, hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsym1 : ∀ q, (path1EquivD D k).symm.1 (eD q) = q := Equiv.symm_apply_apply _
    have hsym_e : ∀ q, (path1EquivD D k).symm (eD q) = q := Equiv.symm_apply_apply _
    rw [Finset.sum_eq_single (0 : Fin 3)]
    swap
    · intro fl' _ h
      exact Finset.sum_eq_zero fun tag' _ =>
        Finset.sum_eq_zero fun m0 _ => by
          have hq : Q.post ((y', b'), jk', 0, 0) (eD (x, fl', tag'), m0) = 0 := by
            dsimp only [Q, s, path1SchedOf]; simp only [Matrix.of_apply, hsym_e, hsym1]
            exact if_neg fun hc => h hc.2.1.symm
          rw [hq, zero_mul]
    swap
    · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_eq_single 0]
    swap
    · intro tag' _ h
      exact Finset.sum_eq_zero fun m0 _ => by
        have hq : Q.post ((y', b'), jk', 0, 0) (eD (x, 0, tag'), m0) = 0 := by
          dsimp only [Q, s, path1SchedOf]; simp only [Matrix.of_apply, hsym_e, hsym1]
          exact if_neg fun hc => h hc.2.2.symm
        rw [hq, zero_mul]
    swap
    · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [Finset.sum_eq_single b']
    swap
    · intro mt' _ h; simp [Q, s, path1SchedOf, hsym_e, hsym1, h.symm]
    swap
    · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Q, s, path1SchedOf, Matrix.of_apply, hsym_e, hsym1, and_self, ↓reduceIte]
    exact congrArg (P.post (y', jk') (x, m0) * ·) (hinv_gt P.L ch.isLt le_rfl x m0 b' rf' e')
  simp only [postZetaSingleSample, devOut, sampleDevice, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hcoll : ∀ {Out' : Type} [Fintype Out'] [DecidableEq Out'] (o : Out') (rf0 : LC.Ref k)
      (f : Out' × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      ∑ x : Out' × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (if o = x.1 ∧ rf0 = x.2.1 then ∏ j, regKraus des (r j) (e j) (x.2.2 j) else 0) * f x =
      ∑ e' : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
        (∏ j, regKraus des (r j) (e j) (e' j)) * f (o, rf0, e') := fun o rf0 f => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single rf0]
      · exact Finset.sum_congr rfl fun _ _ => by simp
      · intro rf' _ h; exact Finset.sum_eq_zero fun _ _ => by simp [h.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro o' _ h; exact Finset.sum_eq_zero fun _ _ => by simp [h.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcoll ((y, b), (jk, 0, 0)) rf, hcoll (y, jk) rf]
  exact Finset.sum_congr rfl fun e' _ => by rw [hrun_eq y b jk rf e']

set_option maxHeartbeats 800000 in
private theorem parseval_w_ab {k : ℕ} {α : Type*} [Fintype α]
    (zL : LC.PIdx k → α → ℂ) :
    let w (a b : TC.Dat k) (x : α) : ℂ := ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ L : LC.PIdx k, LC.pauli L a b * zL L x
    ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ x : α, ‖w a b x‖ ^ 2 =
      ((2 : ℝ) ^ k)⁻¹ * ∑ L : LC.PIdx k, ∑ x : α, ‖zL L x‖ ^ 2 := by
  intro w
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hsq, ← Complex.re_sum]
  have hEq : ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ x : α, star (w a b x) * w a b x =
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * ∑ L : LC.PIdx k, ∑ x : α, star (zL L x) * zL L x := by
    have htr : ∀ L₁ L₂ : LC.PIdx k,
        ∑ a : TC.Dat k, ∑ b : TC.Dat k, star (LC.pauli L₁ a b) * LC.pauli L₂ a b =
        if L₁ = L₂ then (2 ^ k : ℂ) else 0 := fun L₁ L₂ => by
      have h0 := LC.trace_pauli_mul L₁ L₂
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at h0
      rw [← h0, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hh := congrFun (congrFun (LC.pauli_isHermitian L₁).eq a) b
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh ⊢
      rw [hh]
    have hstar2 : star ((2 : ℝ) ^ k : ℂ)⁻¹ = ((2 : ℝ) ^ k : ℂ)⁻¹ := by simp
    have hpt : ∀ a b x, star (w a b x) * w a b x =
        ∑ L₁ : LC.PIdx k, ∑ L₂ : LC.PIdx k,
          ((2 : ℝ) ^ k : ℂ)⁻¹ * (star (LC.pauli L₁ a b) * star (zL L₁ x)) *
            (((2 : ℝ) ^ k : ℂ)⁻¹ * (LC.pauli L₂ a b * zL L₂ x)) := fun a b x => by
      dsimp only [w]
      rw [star_mul', hstar2, star_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun L₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L₂ _ => ?_
      rw [star_mul']
    simp_rw [hpt]
    calc ∑ a, ∑ b, ∑ x, ∑ L₁, ∑ L₂,
            ((2 : ℝ) ^ k : ℂ)⁻¹ * (star (LC.pauli L₁ a b) * star (zL L₁ x)) *
              (((2 : ℝ) ^ k : ℂ)⁻¹ * (LC.pauli L₂ a b * zL L₂ x))
        = (((2 : ℝ) ^ k : ℂ)⁻¹ * ((2 : ℝ) ^ k : ℂ)⁻¹) *
            ∑ x, ∑ L₁, ∑ L₂, (∑ a, ∑ b, star (LC.pauli L₁ a b) * LC.pauli L₂ a b) *
              (star (zL L₁ x) * zL L₂ x) := by
          rw [Finset.mul_sum]
          have h1 : ∀ f : TC.Dat k → TC.Dat k → α → LC.PIdx k → LC.PIdx k → ℂ,
              ∑ a, ∑ b, ∑ x, ∑ L₁, ∑ L₂, f a b x L₁ L₂ =
              ∑ x, ∑ L₁, ∑ L₂, ∑ a, ∑ b, f a b x L₁ L₂ := fun f => by
            trans ∑ a, ∑ x, ∑ b, ∑ L₁, ∑ L₂, f a b x L₁ L₂; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans ∑ x, ∑ a, ∑ b, ∑ L₁, ∑ L₂, f a b x L₁ L₂; · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ a, ∑ L₁, ∑ b, ∑ L₂, f a b x L₁ L₂; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans ∑ L₁, ∑ a, ∑ b, ∑ L₂, f a b x L₁ L₂; · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun L₁ _ => ?_
            trans ∑ a, ∑ L₂, ∑ b, f a b x L₁ L₂; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact Finset.sum_comm
          rw [h1]; refine Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L₁ _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L₂ _ => by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = (((2 : ℝ) ^ k : ℂ)⁻¹ * ((2 : ℝ) ^ k : ℂ)⁻¹) * (2 ^ k : ℂ) *
            ∑ L, ∑ x, star (zL L x) * zL L x := by
          simp_rw [htr, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            ← Finset.mul_sum]
          rw [← mul_assoc, Finset.sum_comm]
      _ = _ := by
          have hne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by exact_mod_cast h2pos.ne'
          push_cast; field_simp [hne]
  rw [hEq, Complex.re_ofReal_mul]

end Path1BellHelpers

private abbrev path1BaseProt (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (ch0 : Fin P.L) :
    TC.Protocol (D * 3 * 2 ^ k) (Fin 2 × Fin D) ((Fin 2 × Fin D) × TC.Dat k) :=
  let s0 := path1SchedOf (k := k) P ch0
  { L := P.L, pattern := P.pattern, Mem := P.Mem × TC.Dat k, Junk := P.Junk × Fin 3 × TC.Dat k,
    pre := s0.1, pre_iso := s0.2.2.2.1, mid := s0.2.1, mid_unitary := s0.2.2.2.2.1,
    post := s0.2.2.1, post_iso := s0.2.2.2.2.2 }

open Classical in
set_option maxHeartbeats 3000000 in
private theorem path1_bell_hpt_sr (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hlam : cs.lam ≤ 1 / 1024) (ch0 : Fin P.L)
    (zL : LC.PIdx k → SampleSeq P.L des → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (w_ab : TC.Dat k → TC.Dat k → SampleSeq P.L des → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hzL_pauli : ∀ a b r, ∑ L : LC.PIdx k, LC.pauli L a b • zL L r = (2 ^ k : ℂ) • w_ab a b r)
    (w_a : TC.Dat k → SampleSeq P.L des →
      LC.OmegaOut (path1BaseProt (k := k) P ch0) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hwa_eq : ∀ a r y b jk fl tag rf e,
      w_a a r (((y, b), (jk, fl, tag)), rf, e) =
      if fl = 0 ∧ tag = 0 then w_ab a b r ((y, jk), rf, e) else 0)
    (hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k)
    (s : Fin P.L) (hs : P.pattern s = false) (r : SampleSeq P.L des) (hr : r s = none) :
    let ℛ := uvOutRegs P S
    let P_base := path1BaseProt (k := k) P ch0
    let oL' : TC.Lens (((Fin 2 × Fin D) × TC.Dat k) × (P.Junk × Fin 3 × TC.Dat k)) (TC.Dat k) :=
      TC.Lens.fst (TC.Lens.snd TC.Lens.whole)
    let hoL' : oL'.Lawful := TC.Lens.Lawful.whole.snd.fst
    let ℛ' := TC.Regs.cfg (L := P_base.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' (uvRefDataLens k)
      hoL' TC.Lens.Lawful.whole.fst.snd
    ∑ ω, ‖(ordSideOp P (LC.Ref k) k s *ᵥ
      ∑ L : LC.PIdx k, ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r (LC.pauli L)) *ᵥ zL L r) ω‖ ^ 2 ≤
    (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k *
      ∑ a : TC.Dat k, (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
        ((ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r) *
            ℛ'.bellAt .out (.slotOut s) *
            ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r)) *ᵥ
          (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re := by
  intro ℛ P_base oL' hoL' ℛ'
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  let R := Rv des P.pattern HP.a s r
  have hR_h : R.IsHermitian := by
    simp only [R, Rv, normWeight, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (Cv_posDef des P.pattern HP.a s r).isHermitian.eq, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hR_n : ‖R‖ ≤ 5 / 2 := (norm_Rv_le des P.pattern HP.a HP.a_pos.le hlam0.le hbd s r).trans (by linarith)
  have hcomm_o : ∀ M, Commute (ordSideOp P (LC.Ref k) k s) (ℛ.op1 (.slotOut s) M) := fun M => by
    let f : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun c =>
      match ordPart c with | some (b, _, _, _) => if b = P.pattern s then 1 else 0 | none => 0
    have ho_eq : ordPairOp (k := k) (P.pattern s) 1 = Matrix.diagonal f := ordPairOp_one_eq_diagonal _
    dsimp only [ℛ, uvOutRegs]
    rw [ordSideOp, ho_eq, ← lift_envRegOpRE, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp)]
    change Commute (liftRE P (envRegOpRE s (Matrix.diagonal f))) (liftRE P ((uvRefEnvRegs P.L k).op1 (.slotOut s) M))
    rw [Commute, SemiconjBy, ← liftRE_mul_eq, ← liftRE_mul_eq]
    apply congrArg (liftRE P); ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    rw [envRegOpRE_diagonal_eq_p1, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : (uvRefEnvRegs P.L k).op1 (.slotOut s) M (r₁, e₁) (r₂, e₂) = 0; · simp [h0]
    · dsimp only [uvRefEnvRegs] at h0 ⊢
      rw [op1_env_slotOut_entry (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd s M] at h0; split_ifs at h0
      · cases h1 : e₁ s with
        | none => simp [optOutGet, TC.Lens.option, h1] at h0
        | some x =>
          cases h2 : e₂ s with
          | none => simp [optOutGet, TC.Lens.option, h2] at h0
          | some y =>
            rcases x with x | x <;> rcases y with y | y <;> (try cases x) <;> (try cases y) <;>
              simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, f, ordPart, h1, h2] at h0 ⊢
      · exact (h0 rfl).elim
  have hfac : ordSideOp P (LC.Ref k) k s *ᵥ
        ∑ L : LC.PIdx k, ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r (LC.pauli L)) *ᵥ zL L r =
      (2 ^ k : ℂ) • (ℛ.op1 (.slotOut s) R *ᵥ
        ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ
            (ℛ.op1 (.slotOut s) R *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ w_ab a b r))) := by
    have hpauli_mat : ∀ L : LC.PIdx k, LC.pauli L = ∑ a, ∑ b, LC.pauli L a b • Matrix.single a b (1 : ℂ) :=
      fun L => by
        ext x y; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single x]
        · simp
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => ha h.1)
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Matrix.mulVec_sum]
    calc ∑ L : LC.PIdx k, ordSideOp P (LC.Ref k) k s *ᵥ (ℛ.op1 (.slotOut s) (R * LC.pauli L * R) *ᵥ zL L r)
        = ∑ L : LC.PIdx k, ℛ.op1 (.slotOut s) R *ᵥ
            (∑ a, ∑ b, LC.pauli L a b • (ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ
              (ℛ.op1 (.slotOut s) R *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ zL L r)))) := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Matrix.mulVec_mulVec, (hcomm_o _).eq, ← Matrix.mulVec_mulVec,
            TC.Regs.op1_mul, TC.Regs.op1_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          congr 1; conv_lhs => rw [hpauli_mat L]
          simp_rw [TC.Regs.op1_sum, TC.Regs.op1_smul, Matrix.sum_mulVec, Matrix.smul_mulVec]
      _ = ℛ.op1 (.slotOut s) R *ᵥ ∑ a, ∑ b, ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ
            (ℛ.op1 (.slotOut s) R *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ
              (∑ L : LC.PIdx k, LC.pauli L a b • zL L r))) := by
          rw [← Matrix.mulVec_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
      _ = _ := by
          simp_rw [hzL_pauli, Matrix.mulVec_smul, ← Finset.smul_sum]
          rw [Matrix.mulVec_smul]
  have hdrop : ∑ ω, ‖(ordSideOp P (LC.Ref k) k s *ᵥ
        ∑ L : LC.PIdx k, ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r (LC.pauli L)) *ᵥ zL L r) ω‖ ^ 2 ≤
      (25 / 4 : ℝ) * (4 : ℝ) ^ k * ∑ ω, ‖(∑ a : TC.Dat k, ∑ b : TC.Dat k,
        ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ
          (ℛ.op1 (.slotOut s) R *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ w_ab a b r))) ω‖ ^ 2 := by
    rw [hfac]
    let inner := ∑ a : TC.Dat k, ∑ b : TC.Dat k,
      ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ
        (ℛ.op1 (.slotOut s) R *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ w_ab a b r))
    have hsm : ∑ ω, ‖((2 ^ k : ℂ) • (ℛ.op1 (.slotOut s) R *ᵥ inner)) ω‖ ^ 2 =
        (4 : ℝ) ^ k * ∑ ω, ‖(ℛ.op1 (.slotOut s) R *ᵥ inner) ω‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_pow, Complex.norm_ofNat,
          ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [hsm]
    have hnR : ‖ℛ.op1 (.slotOut s) R‖ ^ 2 ≤ 25 / 4 := by
      have := (LAppBellWordsAux.norm_op1_le ℛ (.slotOut s) R).trans hR_n
      nlinarith [norm_nonneg (ℛ.op1 (.slotOut s) R)]
    calc (4 : ℝ) ^ k * ∑ ω, ‖(ℛ.op1 (.slotOut s) R *ᵥ inner) ω‖ ^ 2
        ≤ (4 : ℝ) ^ k * (‖ℛ.op1 (.slotOut s) R‖ ^ 2 * ∑ ω, ‖inner ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (TC.sum_norm_sq_mulVec_le _ _) h4pos.le
      _ ≤ (4 : ℝ) ^ k * ((25 / 4 : ℝ) * ∑ ω, ‖inner ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnR (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h4pos.le
      _ = (25 / 4 : ℝ) * (4 : ℝ) ^ k * ∑ ω, ‖inner ω‖ ^ 2 := by ring
  -- Evaluate the `a`-orthogonal sum and match `ℛ'.bellAt .out (.slotOut s)`!
  let E0 := Finset.univ.filter fun e₀ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => e₀ s = none
  let Skel0 := Finset.univ.filter fun sk : Option (LC.Lab2 k ⊕ LC.Lab2 k) => optOutGet sk = some 0
  have heq_bell : ∑ ω, ‖(∑ a : TC.Dat k, ∑ b : TC.Dat k,
        ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ
          (ℛ.op1 (.slotOut s) R *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ w_ab a b r))) ω‖ ^ 2 =
      (2 : ℝ) ^ k * ∑ a : TC.Dat k, (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
        ((ℛ'.op1 (.slotOut s) R * ℛ'.bellAt .out (.slotOut s) * ℛ'.op1 (.slotOut s) R) *ᵥ
          (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re := by
    -- For each `ω`, `op1 (.slotOut s) (single a b 1)` selects `a = optOutGet (ω.2.2 s)`!
    let u (a b : TC.Dat k) := ℛ.op1 (.slotOut s) R *ᵥ (ordSideOp P (LC.Ref k) k s *ᵥ w_ab a b r)
    have hsel : ∀ ω, (∑ a : TC.Dat k, ∑ b : TC.Dat k, ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ u a b) ω =
        match optOutGet (ω.2.2 s) with
        | some a => ∑ b : TC.Dat k, u a b (ω.1, ω.2.1, Function.update ω.2.2 s (optOutSet (ω.2.2 s) b))
        | none => 0 := fun ω => by
      rw [Finset.sum_apply]
      have hterm : ∀ a b, (ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ u a b) ω =
          if optOutGet (ω.2.2 s) = some a then u a b (ω.1, ω.2.1, Function.update ω.2.2 s (optOutSet (ω.2.2 s) b)) else 0 :=
        fun a b => by
          dsimp only [ℛ, uvOutRegs]
          rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp)]
          change (liftRE P ((uvRefEnvRegs P.L k).op1 (.slotOut s) (Matrix.single a b 1)) *ᵥ u a b) ω = _
          rw [liftRE_eq_mulVec_p1_p1]
          have hslot_e : ∀ r₁ e₁, (uvRefEnvRegs P.L k).op1 (.slotOut s) (Matrix.single a b 1) ω.2 (r₁, e₁) =
              if ω.2.1 = r₁ ∧ Function.update ω.2.2 s none = Function.update e₁ s none then
                match optOutGet (ω.2.2 s), optOutGet (e₁ s) with
                | some a', some b' =>
                  if optOutSet (ω.2.2 s) 0 = optOutSet (e₁ s) 0 ∧ a' = a ∧ b' = b then 1 else 0
                | _, _ => 0
              else 0 := fun r₁ e₁ => by
            dsimp only [uvRefEnvRegs]
            rw [op1_env_slotOut_entry (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd s]
            split_ifs with hc
            · have hite : ∀ (Q : Prop) [Decidable Q] (v1 v2 : TC.Dat k),
                  (if Q then if a = v1 ∧ b = v2 then (1 : ℂ) else 0 else 0) =
                  if Q ∧ v1 = a ∧ v2 = b then 1 else 0 := fun Q _ v1 v2 => by
                by_cases hQ : Q <;> by_cases h1 : a = v1 <;> by_cases h2 : b = v2 <;>
                  simp [hQ, h1, h2, eq_comm]
              cases he : ω.2.2 s <;> cases he1 : e₁ s <;>
                simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, he, he1, Matrix.single_apply]
              rename_i l l1
              rcases l with l | l <;> rcases l1 with l1 | l1 <;> (try cases l) <;> (try cases l1) <;>
                simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, Matrix.single_apply, hite, and_assoc]
            · rfl
          simp_rw [hslot_e]
          cases hg : optOutGet (ω.2.2 s) with
          | none => refine Finset.sum_eq_zero fun ⟨r₁, e₁⟩ _ => by split_ifs <;> simp
          | some a₀ =>
            rw [Finset.sum_eq_single (ω.2.1, Function.update ω.2.2 s (optOutSet (ω.2.2 s) b))]
            · have hupd : Function.update (Function.update ω.2.2 s (optOutSet (ω.2.2 s) b)) s none =
                  Function.update ω.2.2 s none := Function.update_idem _ _ _
              have hgs : optOutGet (optOutSet (ω.2.2 s) b) = some b := by
                cases he : ω.2.2 s with
                | none => simp [optOutGet, TC.Lens.option, he] at hg
                | some l => rcases l with l | l <;> (try cases l) <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, he] at hg ⊢
              have hss : optOutSet (optOutSet (ω.2.2 s) b) 0 = optOutSet (ω.2.2 s) 0 := optOutSet_set _ _ _
              simp only [hupd, Function.update_self, hgs, hss, and_self, true_and, ↓reduceIte]
              by_cases ha : a₀ = a <;> simp [ha]
            · intro ⟨r₁, e₁⟩ _ hne
              split_ifs with hc
              · cases h1 : optOutGet (e₁ s) with
                | none => simp
                | some b₁ =>
                  by_cases hcond : optOutSet (ω.2.2 s) 0 = optOutSet (e₁ s) 0 ∧ a₀ = a ∧ b₁ = b
                  · exfalso; apply hne; refine Prod.ext hc.1.symm (funext fun j => ?_)
                    by_cases hj : j = s
                    · rw [hj]; simp only [Function.update_self]
                      calc e₁ s = optOutSet (optOutSet (e₁ s) 0) b₁ := by rw [optOutSet_set, optOutSet_get _ _ h1]
                        _ = optOutSet (optOutSet (ω.2.2 s) 0) b := by rw [← hcond.1, hcond.2.2]
                        _ = optOutSet (ω.2.2 s) b := optOutSet_set _ _ _
                    · simpa [Function.update_of_ne hj] using (congrFun hc.2 j).symm
                  · dsimp only; rw [if_neg hcond, zero_mul]
              · rw [zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl fun a _ => (Finset.sum_apply ω Finset.univ _).trans
        (Finset.sum_congr rfl fun b _ => hterm a b)]
      cases optOutGet (ω.2.2 s) <;> simp
    have hLHS : ∑ ω, ‖(∑ a : TC.Dat k, ∑ b : TC.Dat k, ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ u a b) ω‖ ^ 2 =
        ∑ a : TC.Dat k, ∑ y : Fin 2 × Fin D, ∑ jk : P.Junk, ∑ rf : LC.Ref k,
          ∑ e₀ ∈ E0, ∑ sk ∈ Skel0,
            ‖∑ b : TC.Dat k, u a b ((y, jk), rf, Function.update e₀ s (optOutSet sk b))‖ ^ 2 := by
      have hLHS_exp : ∑ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
          ‖(∑ a, ∑ b, ℛ.op1 (.slotOut s) (Matrix.single a b 1) *ᵥ u a b) ω‖ ^ 2 =
        ∑ y : Fin 2 × Fin D, ∑ jk : P.Junk, ∑ rf : LC.Ref k, ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          ‖match optOutGet (e s) with
           | some a => ∑ b, u a b ((y, jk), rf, Function.update e s (optOutSet (e s) b))
           | none => 0‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun jk _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun rf _ => Finset.sum_congr rfl fun e _ => by rw [hsel]
      rw [hLHS_exp]
      let Senv := E0.biUnion fun e₀ => (Skel0 ×ˢ (Finset.univ : Finset (TC.Dat k))).image
        fun q => Function.update e₀ s (optOutSet q.1 q.2)
      have hsub : ∀ y jk rf,
          ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
            ‖match optOutGet (e s) with
             | some a => ∑ b, u a b ((y, jk), rf, Function.update e s (optOutSet (e s) b))
             | none => 0‖ ^ 2 =
          ∑ e₀ ∈ E0, ∑ sk ∈ Skel0, ∑ a : TC.Dat k,
            ‖∑ b, u a b ((y, jk), rf, Function.update e₀ s (optOutSet sk b))‖ ^ 2 := fun y jk rf => by
        rw [← Finset.sum_subset (Finset.subset_univ Senv)]
        · rw [Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
            change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.1 he1 with ⟨⟨sk₁, a₁⟩, _, rfl⟩
            rcases Finset.mem_image.1 he2 with ⟨⟨sk₂, a₂⟩, _, heq⟩
            apply hne; funext j; by_cases hj : j = s
            · subst hj; rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
            · simpa [Function.update_of_ne hj] using congrFun heq.symm j]
          refine Finset.sum_congr rfl fun e₀ _ => ?_
          have hinj : Set.InjOn (fun q : Option (LC.Lab2 k ⊕ LC.Lab2 k) × TC.Dat k => Function.update e₀ s (optOutSet q.1 q.2))
              ((Skel0 ×ˢ (Finset.univ : Finset (TC.Dat k)) : Finset _) : Set _) := by
            rintro ⟨sk₁, a₁⟩ h1 ⟨sk₂, a₂⟩ h2 he
            have hse := congrFun he s; simp only [Function.update_self] at hse
            have hg1 := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
            have hg2 := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2
            have hget : ∀ (sk : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (a : TC.Dat k), optOutGet sk = some 0 → optOutGet (optOutSet sk a) = some a := fun sk a hg => by
              cases sk with | none => simp [optOutGet, TC.Lens.option] at hg | some l => rcases l with l | l <;> (try cases l) <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hg ⊢
            have ha := Option.some.inj ((hget sk₁ a₁ hg1).symm.trans ((congrArg optOutGet hse).trans (hget sk₂ a₂ hg2)))
            have hs0 : ∀ (sk : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (a : TC.Dat k), optOutGet sk = some 0 → optOutSet (optOutSet sk a) 0 = sk := fun sk a hg => by
              rw [optOutSet_set]
              cases sk with
              | none => simp [optOutGet, TC.Lens.option] at hg
              | some l =>
                rcases l with l | l
                · cases l <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hg ⊢ <;> exact hg.symm
                · cases l <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hg ⊢ <;> exact hg.symm
            exact Prod.ext ((hs0 sk₁ a₁ hg1).symm.trans ((congrArg (fun c => optOutSet c 0) hse).trans (hs0 sk₂ a₂ hg2))) ha
          rw [Finset.sum_image hinj, Finset.sum_product]
          refine Finset.sum_congr rfl fun sk hsk => Finset.sum_congr rfl fun a _ => ?_
          have hgsk := (Finset.mem_filter.1 hsk).2
          have hget : optOutGet (optOutSet sk a) = some a := by
            cases sk with | none => simp [optOutGet, TC.Lens.option] at hgsk | some l => rcases l with l | l <;> (try cases l) <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hgsk ⊢
          simp only [Function.update_self, hget, Function.update_idem, optOutSet_set]
        · intro e _ hnot
          cases hg : optOutGet (e s) with
          | none => simp
          | some a =>
            exfalso; apply hnot
            refine Finset.mem_biUnion.2 ⟨Function.update e s none,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
              Finset.mem_image.2 ⟨(optOutSet (e s) 0, a), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                cases he : e s with | none => simp [optOutGet, TC.Lens.option, he] at hg | some l => rcases l with l | l <;> (try cases l) <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, he] at hg ⊢⟩,
                Finset.mem_univ _⟩, by
                funext j
                by_cases hj : j = s
                · subst hj; simp [optOutSet_set, optOutSet_get _ _ hg]
                · simp [Function.update_of_ne hj]⟩⟩
      have hsub_all : ∑ y : Fin 2 × Fin D, ∑ jk : P.Junk, ∑ rf : LC.Ref k,
            ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ‖match optOutGet (e s) with
               | some a => ∑ b, u a b ((y, jk), rf, Function.update e s (optOutSet (e s) b))
               | none => 0‖ ^ 2 =
          ∑ y : Fin 2 × Fin D, ∑ jk : P.Junk, ∑ rf : LC.Ref k,
            ∑ e₀ ∈ E0, ∑ sk ∈ Skel0, ∑ a : TC.Dat k,
              ‖∑ b, u a b ((y, jk), rf, Function.update e₀ s (optOutSet sk b))‖ ^ 2 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun jk _ =>
          Finset.sum_congr rfl fun rf _ => hsub y jk rf
      rw [hsub_all]
      -- Move `∑ a` to the outermost position.
      calc ∑ y, ∑ jk, ∑ rf, ∑ e₀ ∈ E0, ∑ sk ∈ Skel0, ∑ a, _
          = ∑ y, ∑ jk, ∑ rf, ∑ e₀ ∈ E0, ∑ a, ∑ sk ∈ Skel0, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ jk, ∑ rf, ∑ a, ∑ e₀ ∈ E0, ∑ sk ∈ Skel0, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ jk, ∑ a, ∑ rf, ∑ e₀ ∈ E0, ∑ sk ∈ Skel0, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ a, ∑ jk, ∑ rf, ∑ e₀ ∈ E0, ∑ sk ∈ Skel0, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ y, ∑ jk, ∑ rf, ∑ e₀ ∈ E0, ∑ sk ∈ Skel0, _ := Finset.sum_comm
    rw [hLHS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    -- Evaluate `star (ordSideOp P_base s *ᵥ w_a a r) ⬝ᵥ (op1 R * bellAt .out (.slotOut s) * op1 R *ᵥ ...)`!
    let wa_vec := ℛ'.op1 (.slotOut s) R *ᵥ (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r)
    have hbell_eq : (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
          ((ℛ'.op1 (.slotOut s) R * ℛ'.bellAt .out (.slotOut s) * ℛ'.op1 (.slotOut s) R) *ᵥ
            (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re =
        ((2 : ℝ) ^ k)⁻¹ * ∑ y : Fin 2 × Fin D, ∑ jk : P.Junk, ∑ rf : LC.Ref k,
          ∑ e₀ ∈ E0, ∑ sk ∈ Skel0,
            ‖∑ b : TC.Dat k, u a b ((y, jk), rf, Function.update e₀ s (optOutSet sk b))‖ ^ 2 := by
      have hwa_u : ∀ y b jk fl tag rf e,
          wa_vec (((y, b), (jk, fl, tag)), rf, e) =
          if fl = 0 ∧ tag = 0 then u a b ((y, jk), rf, e) else 0 := fun y b jk fl tag rf e => by
        have ho_eq : ∀ y' b' jk' fl' tag' rf' e',
            (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) (((y', b'), (jk', fl', tag')), rf', e') =
            if fl' = 0 ∧ tag' = 0 then (ordSideOp P (LC.Ref k) k s *ᵥ w_ab a b' r) ((y', jk'), rf', e') else 0 := by
          intro y' b' jk' fl' tag' rf' e'
          simp only [ordSideOp, ordPairOp_one_eq_diagonal, envRegOp_diagonal_eqA, Matrix.mulVec_diagonal]
          rw [hwa_eq]; by_cases hft : fl' = 0 ∧ tag' = 0 <;> simp [hft, P_base, path1BaseProt]
        dsimp only [wa_vec, u]
        dsimp only [ℛ', ℛ, uvOutRegs]
        have hop1 : (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' (uvRefDataLens k) hoL' TC.Lens.Lawful.whole.fst.snd).op1 (.slotOut s) R =
            (1 : CMatrix (((Fin 2 × Fin D) × TC.Dat k) × (P.Junk × Fin 3 × TC.Dat k))) ⊗ₖ
              (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).op1 (.slotOut s) R := by
          ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
          change (TC.cfgLens oL' (uvRefDataLens k) (.slotOut s)).op R (x₁, r₁) (x₂, r₂) = _
          rw [TC.cfgLens_of_ne_out oL' (uvRefDataLens k) (by simp), TC.Lens.op_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Regs.op1_apply]
          dsimp only [TC.Lens.link, TC.Lens.snd, TC.Regs.refEnv]
          by_cases hx : x₁ = x₂
          · subst hx; simp only [↓reduceIte, one_mul]
            cases h1 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₁ <;>
              cases h2 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₂ <;>
              simp [Prod.mk.injEq, h1, h2]
          · simp only [hx, ↓reduceIte, zero_mul]
            cases h1 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₁ <;>
              cases h2 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₂ <;>
              simp [Prod.mk.injEq, hx, h1, h2]
        have hop2 : (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd).op1 (.slotOut s) R =
            (1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ
              (TC.Regs.refEnv (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd).op1 (.slotOut s) R := by
          ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
          change (TC.cfgLens (uvOutDataLens S) (uvRefDataLens k) (.slotOut s)).op R (x₁, r₁) (x₂, r₂) = _
          rw [TC.cfgLens_of_ne_out (uvOutDataLens S) (uvRefDataLens k) (by simp), TC.Lens.op_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, TC.Regs.op1_apply]
          dsimp only [TC.Lens.link, TC.Lens.snd, TC.Regs.refEnv]
          by_cases hx : x₁ = x₂
          · subst hx; simp only [↓reduceIte, one_mul]
            cases h1 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₁ <;>
              cases h2 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₂ <;>
              simp [Prod.mk.injEq, h1, h2]
          · simp only [hx, ↓reduceIte, zero_mul]
            cases h1 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₁ <;>
              cases h2 : (TC.refEnvLens (uvRefDataLens k) (.slotOut s)).get r₂ <;>
              simp [Prod.mk.injEq, hx, h1, h2]
        rw [hop1, hop2]
        have hkr : ∀ {X : Type} [Fintype X] [DecidableEq X]
            (A : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
            (v : X × (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) → ℂ)
            (x : X) (re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
            (((1 : CMatrix X) ⊗ₖ A) *ᵥ v) (x, re) = ∑ re', A re re' * v (x, re') := by
          intro X _ _ A v x re
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'; simp [Ne.symm hx']
          · intro h; exact (h (Finset.mem_univ _)).elim
        by_cases hft : fl = 0 ∧ tag = 0
        · rcases hft with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [hkr, hkr]
          exact Finset.sum_congr rfl fun re _ => by rw [ho_eq]; simp
        · simp only [hft, ↓reduceIte]
          rw [hkr]
          exact Finset.sum_eq_zero fun re _ => by rw [ho_eq]; simp [hft]
      have hK_h : (ℛ'.op1 (.slotOut s) R)ᴴ = ℛ'.op1 (.slotOut s) R := by rw [TC.Regs.op1_conjTranspose, hR_h.eq]
      rw [show star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
            ((ℛ'.op1 (.slotOut s) R * ℛ'.bellAt .out (.slotOut s) * ℛ'.op1 (.slotOut s) R) *ᵥ
              (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r)) =
          star wa_vec ⬝ᵥ (ℛ'.bellAt .out (.slotOut s) *ᵥ wa_vec) by
        simp only [wa_vec, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hK_h,
          ← Matrix.mulVec_mulVec]]
      have hbell_sq : (star wa_vec ⬝ᵥ (ℛ'.bellAt .out (.slotOut s) *ᵥ wa_vec)).re =
          ((2 : ℝ) ^ k)⁻¹ * ∑ y, ∑ jk, ∑ rf, ∑ e₀ ∈ E0, ∑ sk ∈ Skel0,
            ‖∑ b : TC.Dat k, wa_vec (((y, b), (jk, 0, 0)), rf, Function.update e₀ s (optOutSet sk b))‖ ^ 2 := by
        have hP := show ℛ'.bellAt .out (.slotOut s) = (ℛ'.bellAt .out (.slotOut s))ᴴ * ℛ'.bellAt .out (.slotOut s) by
          rw [TC.Regs.bellAt, TC.Regs.op2_conjTranspose ℛ' (by simp), ← TC.Regs.op2_mul ℛ' (by simp),
            LC.bellProj_isHermitian.eq, LC.bellProj_mul_self]
        rw [hP, show (star wa_vec ⬝ᵥ ((ℛ'.bellAt .out (.slotOut s))ᴴ * ℛ'.bellAt .out (.slotOut s)) *ᵥ wa_vec).re =
            ∑ ω, ‖(ℛ'.bellAt .out (.slotOut s) *ᵥ wa_vec) ω‖ ^ 2 from (TC.sum_norm_sq_mulVec_eq _ _).symm]
        have hact : ∀ y b jk fl tag rf e,
            (ℛ'.bellAt .out (.slotOut s) *ᵥ wa_vec) (((y, b), (jk, fl, tag)), rf, e) =
            match optOutGet (e s) with
            | some v => if b = v then ((2 : ℝ) ^ k : ℂ)⁻¹ *
                ∑ b' : TC.Dat k, wa_vec (((y, b'), (jk, fl, tag)), rf, Function.update e s (optOutSet (e s) b'))
                else 0
            | none => 0 := by
          intro y b jk fl tag rf e
          have hgo : ∀ y' b' jk' fl' tag' rf' e',
              (ℛ'.lens .out).get (((y', b'), (jk', fl', tag')), rf', e') = some b' :=
            fun _ _ _ _ _ _ _ => rfl
          have hgs' : ∀ y' b' jk' fl' tag' rf' e',
              (ℛ'.lens (.slotOut s)).get (((y', b'), (jk', fl', tag')), rf', e') = optOutGet (e' s) :=
            fun _ _ _ _ _ _ _ => rfl
          have hso : ∀ y' b' jk' fl' tag' rf' e' v',
              (ℛ'.lens .out).set (((y', b'), (jk', fl', tag')), rf', e') v' =
                (((y', v'), (jk', fl', tag')), rf', e') :=
            fun _ _ _ _ _ _ _ _ => rfl
          have hss' : ∀ y' b' jk' fl' tag' rf' e' v',
              (ℛ'.lens (.slotOut s)).set (((y', b'), (jk', fl', tag')), rf', e') v' =
                (((y', b'), (jk', fl', tag')), rf', Function.update e' s (optOutSet (e' s) v')) :=
            fun _ _ _ _ _ _ _ _ => rfl
          have hgp : ∀ y' b' jk' fl' tag' rf' e',
              ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).get (((y', b'), (jk', fl', tag')), rf', e') =
                (optOutGet (e' s)).map fun w => (b', w) := by
            intro y' b' jk' fl' tag' rf' e'
            simp only [TC.Lens.pair, hgo, hgs', Option.bind_some]
          have hsp : ∀ y' b' jk' fl' tag' rf' e' w,
              (optOutGet (e' s)).isSome = true →
              ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).set (((y', b'), (jk', fl', tag')), rf', e') w =
                (((y', w.1), (jk', fl', tag')), rf', Function.update e' s (optOutSet (e' s) w.2)) := by
            intro y' b' jk' fl' tag' rf' e' w hsome
            simp only [TC.Lens.pair, hgo, hgs', Option.isSome_some, hsome, and_self, ↓reduceIte, hss', hso]
          rw [TC.Regs.bellAt, TC.Regs.op2]
          simp only [Matrix.mulVec, dotProduct, TC.Lens.op_apply]
          cases hg : optOutGet (e s) with
          | none =>
            refine Finset.sum_eq_zero fun x _ => by
              simp [TC.Lens.link, hgp, hg]
          | some v =>
            let emb (b' : TC.Dat k) := (((y, b'), (jk, fl, tag)), rf, Function.update e s (optOutSet (e s) b'))
            have hg1 : ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).get (((y, b), (jk, fl, tag)), rf, e) = some (b, v) := by
              simp [hgp, hg]
            have hsome : (optOutGet (e s)).isSome = true := by simp [hg]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image fun b1 _ b2 _ he => congrArg (fun z => z.1.1.2) he]
              by_cases hbv : b = v
              · subst hbv; simp only [↓reduceIte, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b' _ => ?_
                have hgs : optOutGet (optOutSet (e s) b') = some b' := by
                  rw [optOutGet_set, hg]; rfl
                have hg2 : ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).get (emb b') = some (b', b') := by
                  simp [emb, hgp, hgs]
                have hset : ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).set (((y, b), (jk, fl, tag)), rf, e) (b', b') = emb b' :=
                  hsp y b jk fl tag rf e (b', b') hsome
                simp [emb, TC.Lens.link, hg1, hg2, hset, LC.bellProj_apply]
              · simp only [hbv, ↓reduceIte]
                refine Finset.sum_eq_zero fun b' _ => ?_
                have hgs : optOutGet (optOutSet (e s) b') = some b' := by
                  rw [optOutGet_set, hg]; rfl
                have hg2 : ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).get (emb b') = some (b', b') := by
                  simp [emb, hgp, hgs]
                have hset : ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).set (((y, b), (jk, fl, tag)), rf, e) (b', b') = emb b' :=
                  hsp y b jk fl tag rf e (b', b') hsome
                simp [TC.Lens.link, hg1, hg2, hset, LC.bellProj_apply, hbv]
            · intro x _ hnot
              simp only [TC.Lens.link, hg1]
              cases hg2 : ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).get x with
              | none => simp
              | some w =>
                by_cases hset : ((ℛ'.lens .out).pair (ℛ'.lens (.slotOut s))).set (((y, b), (jk, fl, tag)), rf, e) w = x
                · by_cases hww : w.1 = w.2
                  · exfalso; apply hnot; refine Finset.mem_image.2 ⟨w.1, Finset.mem_univ _, ?_⟩
                    rw [← hset, hsp y b jk fl tag rf e w hsome, hww]
                  · simp [hset, LC.bellProj_apply, hww]
                · simp [hset]
        have hact_exp : ∑ ω, ‖(ℛ'.bellAt .out (.slotOut s) *ᵥ wa_vec) ω‖ ^ 2 =
            ∑ y, ∑ b : TC.Dat k, ∑ jk : P.Junk, ∑ fl : Fin 3, ∑ tag : TC.Dat k,
              ∑ rf : LC.Ref k, ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ‖match optOutGet (e s) with
               | some v => if b = v then ((2 : ℝ) ^ k : ℂ)⁻¹ *
                   ∑ b', wa_vec (((y, b'), (jk, fl, tag)), rf, Function.update e s (optOutSet (e s) b'))
                   else 0
               | none => 0‖ ^ 2 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun jk _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun fl _ => Finset.sum_congr rfl fun tag _ => ?_
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun rf _ => Finset.sum_congr rfl fun e _ => by rw [hact]
        rw [hact_exp]
        -- Collapse `b = v`, `fl = 0`, `tag = 0`, factor `((2^k)⁻¹)^2 * 2^k = (2^k)⁻¹`!
        have hnorm_b : ∀ y jk rf e,
            ∑ b : TC.Dat k, ∑ fl : Fin 3, ∑ tag : TC.Dat k,
              ‖match optOutGet (e s) with
               | some v => if b = v then ((2 : ℝ) ^ k : ℂ)⁻¹ *
                   ∑ b', wa_vec (((y, b'), (jk, fl, tag)), rf, Function.update e s (optOutSet (e s) b'))
                   else 0
               | none => 0‖ ^ 2 =
            match optOutGet (e s) with
            | some _ => ((2 : ℝ) ^ k)⁻¹ ^ 2 *
                ‖∑ b', wa_vec (((y, b'), (jk, 0, 0)), rf, Function.update e s (optOutSet (e s) b'))‖ ^ 2
            | none => 0 := fun y jk rf e => by
          cases optOutGet (e s) with
          | none => simp
          | some v =>
            rw [Finset.sum_eq_single v]
            · simp only [↓reduceIte]
              rw [Finset.sum_eq_single 0]
              · rw [Finset.sum_eq_single 0]
                · simp only [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_real, Real.norm_ofNat]
                · intro tag _ h; simp [hwa_u, h]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro fl _ h; exact Finset.sum_eq_zero fun _ _ => by simp [hwa_u, h]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro b _ hb; simp [hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
        let Senv := E0.biUnion fun e₀ => (Skel0 ×ˢ (Finset.univ : Finset (TC.Dat k))).image
          fun q => Function.update e₀ s (optOutSet q.1 q.2)
        have hsub_e : ∀ y jk rf,
            ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (match optOutGet (e s) with
               | some _ => ((2 : ℝ) ^ k)⁻¹ ^ 2 *
                   ‖∑ b', wa_vec (((y, b'), (jk, 0, 0)), rf, Function.update e s (optOutSet (e s) b'))‖ ^ 2
               | none => 0) =
            ((2 : ℝ) ^ k)⁻¹ * ∑ e₀ ∈ E0, ∑ sk ∈ Skel0,
              ‖∑ b', wa_vec (((y, b'), (jk, 0, 0)), rf, Function.update e₀ s (optOutSet sk b'))‖ ^ 2 := fun y jk rf => by
          rw [← Finset.sum_subset (Finset.subset_univ Senv)]
          · rw [Finset.sum_biUnion fun e₁ h1 e₂ h2 hne => by
              change Disjoint _ _; rw [Finset.disjoint_left]; intro e he1 he2
              rcases Finset.mem_image.1 he1 with ⟨⟨sk₁, a₁⟩, _, rfl⟩
              rcases Finset.mem_image.1 he2 with ⟨⟨sk₂, a₂⟩, _, heq⟩
              apply hne; funext j; by_cases hj : j = s
              · subst hj; rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
              · simpa [Function.update_of_ne hj] using congrFun heq.symm j]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₀ _ => ?_
            have hinj : Set.InjOn (fun q : Option (LC.Lab2 k ⊕ LC.Lab2 k) × TC.Dat k => Function.update e₀ s (optOutSet q.1 q.2))
                ((Skel0 ×ˢ (Finset.univ : Finset (TC.Dat k)) : Finset _) : Set _) := by
              rintro ⟨sk₁, a₁⟩ h1 ⟨sk₂, a₂⟩ h2 he
              have hse := congrFun he s; simp only [Function.update_self] at hse
              have hg1 := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
              have hg2 := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2
              have hget : ∀ (sk : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (a : TC.Dat k), optOutGet sk = some 0 → optOutGet (optOutSet sk a) = some a := fun sk a hg => by
                cases sk with | none => simp [optOutGet, TC.Lens.option] at hg | some l => rcases l with l | l <;> (try cases l) <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hg ⊢
              have ha := Option.some.inj ((hget sk₁ a₁ hg1).symm.trans ((congrArg optOutGet hse).trans (hget sk₂ a₂ hg2)))
              have hs0 : ∀ (sk : Option (LC.Lab2 k ⊕ LC.Lab2 k)) (a : TC.Dat k), optOutGet sk = some 0 → optOutSet (optOutSet sk a) 0 = sk := fun sk a hg => by
                rw [optOutSet_set]
                cases sk with
                | none => simp [optOutGet, TC.Lens.option] at hg
                | some l =>
                  rcases l with l | l
                  · cases l <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hg ⊢ <;> exact hg.symm
                  · cases l <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hg ⊢ <;> exact hg.symm
              exact Prod.ext ((hs0 sk₁ a₁ hg1).symm.trans ((congrArg (fun c => optOutSet c 0) hse).trans (hs0 sk₂ a₂ hg2))) ha
            rw [Finset.sum_image hinj, Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun sk hsk => ?_
            have hgsk := (Finset.mem_filter.1 hsk).2
            have hget : ∀ a, optOutGet (optOutSet sk a) = some a := fun a => by
              cases sk with | none => simp [optOutGet, TC.Lens.option] at hgsk | some l => rcases l with l | l <;> (try cases l) <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField] at hgsk ⊢
            simp_rw [Function.update_self, hget, Function.update_idem, optOutSet_set,
              Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [h2pos.ne']
          · intro e _ hnot
            cases hg : optOutGet (e s) with
            | none => simp
            | some v =>
              exfalso; apply hnot
              refine Finset.mem_biUnion.2 ⟨Function.update e s none,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩,
                Finset.mem_image.2 ⟨(optOutSet (e s) 0, v), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                  cases he : e s with | none => simp [optOutGet, TC.Lens.option, he] at hg | some l => rcases l with l | l <;> (try cases l) <;> simp [optOutGet, optOutSet, TC.Lens.option, TC.Lens.sum, TC.HasData.outField, LC.Lab2.vField, he] at hg ⊢⟩,
                  Finset.mem_univ _⟩, by
                  funext j
                  by_cases hj : j = s
                  · subst hj; simp [optOutSet_set, optOutSet_get _ _ hg]
                  · simp [Function.update_of_ne hj]⟩⟩
        -- Reorder `∑ y, ∑ b, ∑ jk, ∑ fl, ∑ tag, ∑ rf, ∑ e` → `∑ y, ∑ jk, ∑ rf, ∑ e, ∑ b, ∑ fl, ∑ tag`!
        have hreord_b : ∑ y, ∑ b : TC.Dat k, ∑ jk : P.Junk, ∑ fl : Fin 3, ∑ tag : TC.Dat k, ∑ rf : LC.Ref k, ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ‖match optOutGet (e s) with
               | some v => if b = v then ((2 : ℝ) ^ k : ℂ)⁻¹ *
                   ∑ b', wa_vec (((y, b'), (jk, fl, tag)), rf, Function.update e s (optOutSet (e s) b'))
                   else 0
               | none => 0‖ ^ 2 =
            ∑ y, ∑ jk : P.Junk, ∑ rf : LC.Ref k, ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              ∑ b : TC.Dat k, ∑ fl : Fin 3, ∑ tag : TC.Dat k,
                ‖match optOutGet (e s) with
                 | some v => if b = v then ((2 : ℝ) ^ k : ℂ)⁻¹ *
                     ∑ b', wa_vec (((y, b'), (jk, fl, tag)), rf, Function.update e s (optOutSet (e s) b'))
                     else 0
                 | none => 0‖ ^ 2 := by
          let F : (Fin 2 × Fin D) → TC.Dat k → P.Junk → Fin 3 → TC.Dat k → LC.Ref k → TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) → ℝ :=
            fun y b jk fl tag rf e =>
              ‖match optOutGet (e s) with
               | some v => if b = v then ((2 : ℝ) ^ k : ℂ)⁻¹ *
                   ∑ b', wa_vec (((y, b'), (jk, fl, tag)), rf, Function.update e s (optOutSet (e s) b'))
                   else 0
               | none => 0‖ ^ 2
          change (∑ y, ∑ b, ∑ jk, ∑ fl, ∑ tag, ∑ rf, ∑ e, F y b jk fl tag rf e) =
            ∑ y, ∑ jk, ∑ rf, ∑ e, ∑ b, ∑ fl, ∑ tag, F y b jk fl tag rf e
          refine Finset.sum_congr rfl fun y _ => ?_
          calc ∑ b, ∑ jk, ∑ fl, ∑ tag, ∑ rf, ∑ e, F y b jk fl tag rf e
              = ∑ jk, ∑ b, ∑ fl, ∑ tag, ∑ rf, ∑ e, F y b jk fl tag rf e := Finset.sum_comm
            _ = ∑ jk, ∑ rf, ∑ e, ∑ b, ∑ fl, ∑ tag, F y b jk fl tag rf e :=
              Finset.sum_congr rfl fun jk _ =>
              calc ∑ b, ∑ fl, ∑ tag, ∑ rf, ∑ e, F y b jk fl tag rf e
                  = ∑ b, ∑ fl, ∑ rf, ∑ tag, ∑ e, F y b jk fl tag rf e :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ b, ∑ rf, ∑ fl, ∑ tag, ∑ e, F y b jk fl tag rf e :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ rf, ∑ b, ∑ fl, ∑ tag, ∑ e, F y b jk fl tag rf e := Finset.sum_comm
                _ = ∑ rf, ∑ e, ∑ b, ∑ fl, ∑ tag, F y b jk fl tag rf e :=
                    Finset.sum_congr rfl fun rf _ =>
                    calc ∑ b, ∑ fl, ∑ tag, ∑ e, F y b jk fl tag rf e
                        = ∑ b, ∑ fl, ∑ e, ∑ tag, F y b jk fl tag rf e :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = ∑ b, ∑ e, ∑ fl, ∑ tag, F y b jk fl tag rf e :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = ∑ e, ∑ b, ∑ fl, ∑ tag, F y b jk fl tag rf e := Finset.sum_comm
        rw [hreord_b]
        rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun jk _ =>
          Finset.sum_congr rfl fun rf _ => Finset.sum_congr rfl fun e _ => hnorm_b y jk rf e]
        rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun jk _ =>
          Finset.sum_congr rfl fun rf _ => hsub_e y jk rf]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
      refine hbell_sq.trans (congrArg (((2 : ℝ) ^ k)⁻¹ * ·) ?_)
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun jk _ =>
        Finset.sum_congr rfl fun rf _ => Finset.sum_congr rfl fun e₀ _ =>
        Finset.sum_congr rfl fun sk _ => congrArg (fun z => ‖z‖ ^ 2)
          (Finset.sum_congr rfl fun b _ => by rw [hwa_u]; simp)
    rw [hbell_eq, ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
  exact hdrop.trans_eq (by rw [heq_bell]; ring)

private theorem re_quad_Rv_bell_le_three_Cv_dec {D' : ℕ} {In' Out' : Type}
    [Fintype In'] [DecidableEq In'] [Fintype Out'] [DecidableEq Out']
    (P' : TC.Protocol D' In' Out') {R' : Type} [Fintype R'] [DecidableEq R']
    (oL' : TC.Lens (Out' × P'.Junk) (TC.Dat k)) (rL' : TC.Lens R' (TC.Dat k))
    (hoL' : oL'.Lawful) (hrL' : rL'.Lawful)
    (d : DecidableEq (LC.OmegaOut P' R' (LC.Lab2 k) (LC.Lab2 k)))
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P'.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (s : Fin P'.L) (hs : P'.pattern s = false) (r : SampleSeq P'.L des)
    {Y : TC.Addr P'.L} (hY : Y ≠ .slotOut s)
    (v : LC.OmegaOut P' R' (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    let ℛ := TC.Regs.cfg (L := P'.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' rL' hoL' hrL'
    (star v ⬝ᵥ
      ((@TC.Regs.op1 _ d _ _ ℛ (.slotOut s) (Rv des P'.pattern HP.a s r) *
          @TC.Regs.bellAt _ d _ _ ℛ Y (.slotOut s) *
          @TC.Regs.op1 _ d _ _ ℛ (.slotOut s) (Rv des P'.pattern HP.a s r)) *ᵥ v)).re ≤
      3 * (star v ⬝ᵥ
        ((@TC.Regs.op1 _ d _ _ ℛ (.slotOut s) (effWeight des P'.pattern HP.a .v s r) *
            @TC.Regs.bellAt _ d _ _ ℛ Y (.slotOut s) *
            @TC.Regs.op1 _ d _ _ ℛ (.slotOut s) (effWeight des P'.pattern HP.a .v s r)) *ᵥ v)).re := by
  intro ℛ
  letI : DecidableEq (LC.OmegaOut P' R' (LC.Lab2 k) (LC.Lab2 k)) := d
  have hCv_pd := Cv_posDef des P'.pattern HP.a s r
  have havg_ge : (1 + 2 * cs.lam)⁻¹ ≤ (avg (Cv des P'.pattern HP.a s r)).re :=
    avg_Ci_ge_high des P'.pattern HP hL .v s r
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hinv_le : ((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ ≤ 5 / 4 := by
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 + 2 * cs.lam)⁻¹) havg_ge
    rw [inv_inv] at h1; linarith
  have hsq_le : ((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ ^ 2 ≤ 3 := by
    have h0 : 0 ≤ ((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ := inv_nonneg.2 (re_avg_pos hCv_pd).le
    nlinarith
  have hRv_eq : Rv des P'.pattern HP.a s r =
      (((avg (Cv des P'.pattern HP.a s r)).re)⁻¹ : ℂ) • Cv des P'.pattern HP.a s r := by
    simp [Rv, normWeight, Complex.ofReal_inv]
  have heff : effWeight des P'.pattern HP.a .v s r = Cv des P'.pattern HP.a s r := by
    simp [effWeight, hs, Cv]
  have hpsd : 0 ≤ (star v ⬝ᵥ
      ((ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r) *
          ℛ.bellAt Y (.slotOut s) *
          ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r)) *ᵥ v)).re := by
    have hK_h : (ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r))ᴴ =
        ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r) := by
      rw [TC.Regs.op1_conjTranspose, hCv_pd.isHermitian.eq]
    have hB_psd : (ℛ.bellAt Y (.slotOut s)).PosSemidef := by
      rw [TC.Regs.bellAt, show LC.bellProj (TC.Dat k) = (LC.bellProj (TC.Dat k))ᴴ * LC.bellProj (TC.Dat k) by
          rw [LC.bellProj_isHermitian.eq, LC.bellProj_mul_self],
        TC.Regs.op2_mul ℛ hY, ← TC.Regs.op2_conjTranspose ℛ hY]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hM := hB_psd.conjTranspose_mul_mul_same (ℛ.op1 (.slotOut s) (Cv des P'.pattern HP.a s r))
    rw [hK_h] at hM
    exact (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg v)).1
  rw [hRv_eq, heff, TC.Regs.op1_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right hsq_le hpsd

set_option maxHeartbeats 4000000 in
/-- **Path-1 matrix-unit Bell bound for `derivDG_A`** (`sampling.tex` lines 675–680): changing
basis from `LC.pauli L` to `√n |a⟩⟨b|`, realizing each `a`-slice via an auxiliary protocol `P'`
with output copy `Out' = Out × TC.Dat k`, and applying `LAppCoherent.coherent_counts_weighted_bell`
(`K = 255`, `q = 0`, `Y = .out`) gives
`∑_{s ∈ A} ∑_{r, r s = none} ‖o_s ∑_L D_s(L) z_L(r)‖² ≤ (10⁷ / λ) N³ b²`. -/
theorem derivDG_A_lt_path1_bell_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 1024)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta2 k) :
    let ℛ := uvOutRegs P S
    let zL (L : LC.PIdx k) (r : SampleSeq P.L des) :
        LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.L => P.pattern i = false),
        postZetaPauliSample P S des p θ i L r
    ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
        ∑ ω, ‖(ordSideOp P (LC.Ref k) k s *ᵥ
          ∑ L : LC.PIdx k,
            ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r (LC.pauli L)) *ᵥ zL L r) ω‖ ^ 2 ≤
      ((10 : ℝ) ^ 7 / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by
  intro ℛ zL
  let Aset : Finset (Fin P.L) := Finset.univ.filter fun i : Fin P.L => P.pattern i = false
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hb0 : 0 < HP.b := HP.b_pos
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h4_eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hL : P.L ≤ 2 * HP.m := by
    have := hc.countA_le; have := hc.countB_le
    have hsum : Aset.card + (Finset.univ.filter fun i : Fin P.L => P.pattern i = true).card = P.L := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => by simp [h1] at h2)]
      have : Aset ∪ Finset.univ.filter (fun i : Fin P.L => P.pattern i = true) = Finset.univ := by
        ext i; simp [Aset]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hA_c : Aset.card = P.countA := rfl
    have hB_c : (Finset.univ.filter fun i : Fin P.L => P.pattern i = true).card = P.countB := rfl
    have hlm := HP.ℓ_le_m; omega
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    rw [HP.hm] at hL'; rw [TC.HighParams.a, TC.HighParams.T₀]
    calc (cs.lam / (HP.b * (2 : ℝ) ^ k)) * (P.L : ℝ)
        ≤ (cs.lam / (HP.b * (2 : ℝ) ^ k)) * (2 * (HP.b * (4 : ℝ) ^ k)) := by gcongr
      _ = 2 * cs.lam * (2 : ℝ) ^ k := by rw [h4_eq]; field_simp [hb0.ne', h2pos.ne']
  by_cases hAne : Aset.Nonempty
  swap
  · have hAempty : Aset = ∅ := Finset.not_nonempty_iff_eq_empty.1 hAne
    have hAz : ∀ L r, zL L r = 0 := fun L r => by
      dsimp only [zL]
      rw [show Finset.univ.filter (fun i : Fin P.L => P.pattern i = false) = ∅ from hAempty]
      simp
    simp only [hAz, Matrix.mulVec_zero, Finset.sum_const_zero, Pi.zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  obtain ⟨ch0, hch0⟩ := hAne
  -- Define `w_ab a b r := ∑ ch ∈ Aset, postZetaSingleSample P S des p θ ch a b r`.
  let w_ab (a b : TC.Dat k) (r : SampleSeq P.L des) :
      LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
    ∑ ch ∈ Aset, postZetaSingleSample P S des p θ ch a b r
  have hzL_pauli : ∀ a b r,
      ∑ L : LC.PIdx k, LC.pauli L a b • zL L r = (2 ^ k : ℂ) • w_ab a b r := fun a b r => by
    simp only [zL, Finset.smul_sum]; rw [Finset.sum_comm]; simp only [w_ab, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ch hch =>
      sum_pauli_postZetaPauliSample_eq P S des p θ (Finset.mem_filter.1 hch).2 a b r
  have hw_eq_inv : ∀ a b r ω,
      w_ab a b r ω = ((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ L : LC.PIdx k, LC.pauli L a b * zL L r ω := by
    intro a b r ω
    have h := congrFun (hzL_pauli a b r) ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    have hne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by exact_mod_cast h2pos.ne'
    have h' : (2 ^ k : ℂ) = ((2 : ℝ) ^ k : ℂ) := by push_cast; rfl
    rw [h'] at h
    exact (inv_mul_cancel_left₀ hne (w_ab a b r ω)).symm.trans (congrArg (((2 : ℝ) ^ k : ℂ)⁻¹ * ·) h.symm)
  -- Bound `∑_L ∑_r ‖zL L r‖² ≤ 4^k * |Aset|` via `postZetaPauliSample_orth_and_norm`.
  have hzL_norm : ∀ L : LC.PIdx k,
      ∑ r : SampleSeq P.L des, ∑ ω, ‖zL L r ω‖ ^ 2 ≤ (Aset.card : ℝ) := fun L => by
    obtain ⟨horth, hnorm⟩ := postZetaPauliSample_orth_and_norm P S des hp θ L
    have hsq : ∀ v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
        ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [zL, hsq, star_sum, sum_dotProduct, dotProduct_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    have hdiag : ∑ i₁ ∈ Aset, ∑ r : SampleSeq P.L des, ∑ i₂ ∈ Aset,
          (star (postZetaPauliSample P S des p θ i₁ L r) ⬝ᵥ
            postZetaPauliSample P S des p θ i₂ L r).re =
        ∑ i₁ ∈ Aset, ∑ r : SampleSeq P.L des,
          ∑ ω, ‖postZetaPauliSample P S des p θ i₁ L r ω‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i₁ hi1 => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i₁]
      · exact Finset.sum_congr rfl fun r _ => (hsq _).symm
      · intro i₂ hi2 hne
        have hi1A := (Finset.mem_filter.1 hi1).2; have hi2A := (Finset.mem_filter.1 hi2).2
        rcases lt_or_gt_of_ne (fun he : (i₁ : ℕ) = (i₂ : ℕ) => hne (Fin.ext he.symm)) with hlt | hgt
        · rw [← Complex.re_sum, horth i₁ i₂ hi1A hi2A hlt, Complex.zero_re]
        · have hsw : ∑ r, (star (postZetaPauliSample P S des p θ i₁ L r) ⬝ᵥ
                postZetaPauliSample P S des p θ i₂ L r).re =
              (∑ r, star (postZetaPauliSample P S des p θ i₂ L r) ⬝ᵥ
                postZetaPauliSample P S des p θ i₁ L r).re := by
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            have hc := Complex.conj_re (star (postZetaPauliSample P S des p θ i₁ L r) ⬝ᵥ
              postZetaPauliSample P S des p θ i₂ L r)
            rw [← hc]
            congr 1
            rw [← Complex.star_def, star_dotProduct, star_star, dotProduct_comm]
          rw [hsw, horth i₂ i₁ hi2A hi1A hgt, Complex.zero_re]
      · intro h; exact (h hi1).elim
    rw [hdiag]
    exact (Finset.sum_le_sum fun i hi => hnorm i (Finset.mem_filter.1 hi).2).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl)
  have hw_norm_tot : ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ r : SampleSeq P.L des, ∑ ω, ‖w_ab a b r ω‖ ^ 2 ≤
      (2 : ℝ) ^ k * (Aset.card : ℝ) := by
    have hp := parseval_w_ab (fun L (p : SampleSeq P.L des × LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) =>
      zL L p.1 p.2)
    have hL_eq : ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ r, ∑ ω, ‖w_ab a b r ω‖ ^ 2 =
        ((2 : ℝ) ^ k)⁻¹ * ∑ L : LC.PIdx k, ∑ r, ∑ ω, ‖zL L r ω‖ ^ 2 := by
      have hl : ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ r, ∑ ω, ‖w_ab a b r ω‖ ^ 2 =
          ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ p : SampleSeq P.L des × LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            ‖((2 : ℝ) ^ k : ℂ)⁻¹ * ∑ L, LC.pauli L a b * zL L p.1 p.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ω _ => by rw [hw_eq_inv]
      have hr : ∑ L : LC.PIdx k, ∑ p : SampleSeq P.L des × LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            ‖zL L p.1 p.2‖ ^ 2 = ∑ L : LC.PIdx k, ∑ r, ∑ ω, ‖zL L r ω‖ ^ 2 :=
        Finset.sum_congr rfl fun L _ => Fintype.sum_prod_type _
      exact (hl.trans hp).trans (congrArg _ hr)
    rw [hL_eq]
    have hcard : (Fintype.card (LC.PIdx k) : ℝ) = (4 : ℝ) ^ k := by
      have h1 : Fintype.card (LC.PIdx k) = 2 ^ k * 2 ^ k := by simp
      rw [h1, ← sq]; exact_mod_cast h4_eq.symm
    calc ((2 : ℝ) ^ k)⁻¹ * ∑ L : LC.PIdx k, ∑ r, ∑ ω, ‖zL L r ω‖ ^ 2
        ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ _L : LC.PIdx k, (Aset.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L _ => hzL_norm L) (by positivity)
      _ = ((2 : ℝ) ^ k)⁻¹ * ((4 : ℝ) ^ k * (Aset.card : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = (2 : ℝ) ^ k * (Aset.card : ℝ) := by rw [h4_eq]; field_simp [h2pos.ne']
  -- Build the base protocol `P_base` (same `L, pattern, D', In', Out', Junk'`) and `ξ a ch`.
  let P_base := path1BaseProt (k := k) P ch0
  let junkProj : CMatrix (P.Junk × Fin 3 × TC.Dat k) :=
    Matrix.diagonal fun j => if j.2.1 = 0 ∧ j.2.2 = 0 then 1 else 0
  have hjunk_n : ‖junkProj‖ ≤ 1 := by
    refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
    simp only [junkProj, Matrix.mulVec_diagonal, one_pow, one_mul]
    exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  let mkSched (ch : Fin P.L) : SameSched P_base :=
    let sc := path1SchedOf (k := k) P ch
    { Mem := P.Mem × TC.Dat k, Junk := P.Junk × Fin 3 × TC.Dat k,
      pre := sc.1, pre_iso := sc.2.2.2.1, mid := sc.2.1, mid_unitary := sc.2.2.2.2.1,
      post := sc.2.2.1, post_iso := sc.2.2.2.2.2 }
  letI : DecidableEq (TC.Cfg (((Fin 2 × Fin D) × TC.Dat k) × P.Junk × Fin 3 × TC.Dat k) (LC.Ref k) P_base.L (LC.Lab2 k ⊕ LC.Lab2 k)) := Classical.decEq _
  let ξ (a : TC.Dat k) (ch : Fin P.L) : CoherentSummand P_base (LC.Ref k) des :=
    { sched := mkSched ch, VA := path1BoxA S p θ a, VB := path1BoxB S θ,
      hA := path1BoxA_iso S hp θ a, hB := path1BoxB_iso S θ,
      ψ := LC.basisInput S false, hψ := LC.basisInput_norm S false,
      junkOp := junkProj, hjunk := hjunk_n, postOp := fun _ => 1,
      normBound := 1, hnormBound_nonneg := zero_le_one, hpost_norm := fun _ => TC.norm_one_le,
      badSlots := ∅, hpost_comm := fun _ _ _ _ => Commute.one_left _ }
  let w_a (a : TC.Dat k) (r : SampleSeq P.L des) := ∑ ch ∈ Aset, (ξ a ch).vec r
  have hξ_vec : ∀ a ch (hch : ch ∈ Aset) r y b jk fl tag rf e,
      (ξ a ch).vec r (((y, b), (jk, fl, tag)), rf, e) =
      if fl = 0 ∧ tag = 0 then postZetaSingleSample P S des p θ ch a b r ((y, jk), rf, e) else 0 := by
    intro a ch hch r y b jk fl tag rf e
    dsimp only [CoherentSummand.vec, ξ]
    rw [Matrix.one_mulVec]
    simp only [junkMap, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Matrix.one_apply, junkProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (((y, b), (jk, fl, tag)), rf, e)]
    swap; · intro ⟨⟨o', j'⟩, re'⟩ _ hne
            by_cases h1 : (y, b) = o'
            · by_cases h2 : (jk, fl, tag) = j'
              · have h3 : (rf, e) ≠ re' := fun h3 => hne (by subst h1 h2 h3; rfl)
                rw [if_neg h3, mul_zero, zero_mul]
              · rw [if_neg h2, mul_zero, zero_mul, zero_mul]
            · rw [if_neg h1, zero_mul, zero_mul, zero_mul]
    swap; · intro h; exact (h (Finset.mem_univ _)).elim
    by_cases hft : fl = 0 ∧ tag = 0
    · simp only [hft, and_self, ↓reduceIte, one_mul, mul_one]
      have hrec : recFinal (mkSched ch).toProtocol des (path1BoxA S p θ a) (path1BoxB S θ)
          (LC.basisInput S false) r (((y, b), (jk, 0, 0)), rf, e) =
          postZetaSingleSample P S des p θ ch a b r ((y, jk), rf, e) := by
        rw [recFinal, devFinal_eq]
        exact path1Summand_vec_eq P S des hp θ a (Finset.mem_filter.1 hch).2 P_base rfl rfl r y b jk rf e
      exact hrec
    · simp [hft]
  have hwa_eq : ∀ a r y b jk fl tag rf e,
      w_a a r (((y, b), (jk, fl, tag)), rf, e) =
      if fl = 0 ∧ tag = 0 then w_ab a b r ((y, jk), rf, e) else 0 := by
    intro a r y b jk fl tag rf e
    simp only [w_a, Finset.sum_apply, w_ab]
    by_cases hft : fl = 0 ∧ tag = 0
    · simp only [hft, ↓reduceIte]
      exact Finset.sum_congr rfl fun ch hch => by simpa [hft] using hξ_vec a ch hch r y b jk fl tag rf e
    · simp only [hft, ↓reduceIte]
      exact Finset.sum_eq_zero fun ch hch => by simpa [hft] using hξ_vec a ch hch r y b jk fl tag rf e
  have hwa_norm : ∑ a : TC.Dat k, ∑ r : SampleSeq P.L des, ∑ ω, ‖w_a a r ω‖ ^ 2 =
      ∑ a : TC.Dat k, ∑ b : TC.Dat k, ∑ r : SampleSeq P.L des, ∑ ω, ‖w_ab a b r ω‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ r, ∑ ω, ‖w_a a r ω‖ ^ 2
        = ∑ r, ∑ b : TC.Dat k, ∑ ω, ‖w_ab a b r ω‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          calc ∑ ω, ‖w_a a r ω‖ ^ 2
              = ∑ oj, ∑ re, ‖w_a a r (oj, re)‖ ^ 2 := Fintype.sum_prod_type _
            _ = ∑ o, ∑ j, ∑ re, ‖w_a a r ((o, j), re)‖ ^ 2 := Fintype.sum_prod_type _
            _ = ∑ y, ∑ b, ∑ j, ∑ re, ‖w_a a r (((y, b), j), re)‖ ^ 2 := Fintype.sum_prod_type _
            _ = ∑ b, ∑ y, ∑ j, ∑ re, ‖w_a a r (((y, b), j), re)‖ ^ 2 := Finset.sum_comm
            _ = ∑ b, ∑ ω, ‖w_ab a b r ω‖ ^ 2 := by
                refine Finset.sum_congr rfl fun b _ => ?_
                have hR : ∑ ω, ‖w_ab a b r ω‖ ^ 2 =
                    ∑ y, ∑ jk, ∑ re : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k), ‖w_ab a b r ((y, jk), re)‖ ^ 2 := by
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                rw [hR]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun jk _ => ?_
                rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 3)]
                swap
                · intro fl _ hfl
                  exact Finset.sum_eq_zero fun tag _ =>
                    Finset.sum_eq_zero fun re _ => by
                      rw [hwa_eq a r y b jk fl tag re.1 re.2, if_neg (fun h => hfl h.1)]
                      simp
                swap
                · intro h; exact (h (Finset.mem_univ _)).elim
                rw [Finset.sum_eq_single 0]
                swap
                · intro tag _ htag
                  exact Finset.sum_eq_zero fun re _ => by
                    rw [hwa_eq a r y b jk 0 tag re.1 re.2, if_neg (fun h => htag h.2)]
                    simp
                swap
                · intro h; exact (h (Finset.mem_univ _)).elim
                exact Finset.sum_congr rfl fun re _ => by
                  rw [hwa_eq a r y b jk 0 0 re.1 re.2, if_pos ⟨rfl, rfl⟩]
      _ = ∑ b : TC.Dat k, ∑ r, ∑ ω, ‖w_ab a b r ω‖ ^ 2 := Finset.sum_comm
  -- Configure `ℛ'` on `P_base` with `oL' = Out'.2`, `rL' = uvRefDataLens k`, `Y = .out`.
  let oL' : TC.Lens (((Fin 2 × Fin D) × TC.Dat k) × (P.Junk × Fin 3 × TC.Dat k)) (TC.Dat k) :=
    TC.Lens.fst (TC.Lens.snd TC.Lens.whole)
  have hoL' : oL'.Lawful := TC.Lens.Lawful.whole.snd.fst
  let ℛ' := TC.Regs.cfg (L := P_base.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' (uvRefDataLens k)
    hoL' TC.Lens.Lawful.whole.fst.snd
  have hpt_sr : ∀ s ∈ Aset, ∀ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
      ∑ ω, ‖(ordSideOp P (LC.Ref k) k s *ᵥ
        ∑ L : LC.PIdx k, ℛ.op1 (.slotOut s) (Ds des P.pattern HP.a s r (LC.pauli L)) *ᵥ zL L r) ω‖ ^ 2 ≤
      (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k *
        ∑ a : TC.Dat k, (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
          ((ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r) *
              ℛ'.bellAt .out (.slotOut s) *
              ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r)) *ᵥ
            (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re :=
    fun s hs r hr => path1_bell_hpt_sr P S des HP hlam ch0 zL w_ab hzL_pauli w_a hwa_eq hbd
      s (Finset.mem_filter.1 hs).2 r (Finset.mem_filter.1 hr).2
  -- Sum over `s ∈ Aset`, `r` (`r s = none`), apply `re_quad_Rv_bell_le_three_Cv_gen` + `coherent_counts_weighted_bell`!
  let mask : Fin P_base.L → Bool := fun s => decide (P_base.pattern s = false)
  have hsingle_a : ∀ a : TC.Dat k,
      ∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
        (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
          ((ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r) *
              ℛ'.bellAt .out (.slotOut s) *
              ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r)) *ᵥ
            (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re ≤
      3 * ((73 / cs.lam) * HP.b * (∑ r, ∑ ω, ‖w_a a r ω‖ ^ 2) +
        976 * (Aset.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b)) := fun a => by
    let term : Fin P_base.L → SampleSeq P_base.L des → ℝ := fun s r =>
      (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
        ((ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r) *
            ℛ'.bellAt .out (.slotOut s) *
            ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r)) *ᵥ
          (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re
    have hsw : (∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), term s r) =
        ∑ r : SampleSeq P.L des, ∑ s ∈ Finset.univ.filter (fun s : Fin P_base.L => mask s = true ∧ r s = none), term s r := by
      simp_rw [Aset, Finset.sum_filter]
      have h1 : (∑ s : Fin P.L, if P.pattern s = false then ∑ r : SampleSeq P.L des, if r s = none then term s r else 0 else 0) =
          ∑ s : Fin P.L, ∑ r : SampleSeq P.L des, if P.pattern s = false ∧ r s = none then term s r else 0 :=
        Finset.sum_congr rfl fun s _ => by by_cases h : P.pattern s = false <;> simp [h]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
        by_cases h1' : P.pattern s = false <;> by_cases h2 : r s = none <;> simp [mask, P_base, h1', h2]
    rw [hsw]
    have hdom : ∑ r : SampleSeq P.L des, ∑ s ∈ Finset.univ.filter (fun s : Fin P_base.L => mask s = true ∧ r s = none),
          (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
            ((ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r) *
                ℛ'.bellAt .out (.slotOut s) *
                ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r)) *ᵥ
              (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re ≤
        3 * ∑ r : SampleSeq P.L des, ∑ s ∈ Finset.univ.filter (fun s : Fin P_base.L => mask s = true ∧ r s = none),
          (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
            ((ℛ'.op1 (.slotOut s) (effWeight des P_base.pattern HP.a .v s r) *
                ℛ'.bellAt .out (.slotOut s) *
                ℛ'.op1 (.slotOut s) (effWeight des P_base.pattern HP.a .v s r)) *ᵥ
              (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs => ?_
      have hms : P_base.pattern s = false := by
        simpa [mask] using (Finset.mem_filter.1 hs).2.1
      exact re_quad_Rv_bell_le_three_Cv_dec P_base oL' (uvRefDataLens k) hoL'
        TC.Lens.Lawful.whole.fst.snd
        (Classical.decEq (TC.Cfg (((Fin 2 × Fin D) × TC.Dat k) × P.Junk × Fin 3 × TC.Dat k) (LC.Ref k) P_base.L (LC.Lab2 k ⊕ LC.Lab2 k)))
        des HP hL (by linarith) s hms r (Y := .out) (by simp)
        (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r)
    have hcoh := coherent_counts_weighted_bell P_base oL' (uvRefDataLens k) hoL'
      TC.Lens.Lawful.whole.fst.snd des HP hL (K := 255) (by norm_num) (by linarith)
      .v mask (fun i hi => by simp [mask, inList] at hi ⊢)
      (Y := .out) (fun _ _ => ⟨by simp, by simp⟩)
      Aset (ξ a) (q := 0) (fun _ _ => by simp [ξ])
    have hW : (Aset.card : ℝ) * ∑ ch ∈ Aset, (ξ a ch).normBound ^ 2 = (Aset.card : ℝ) ^ 2 := by
      have : ∀ ch, (ξ a ch).normBound = 1 := fun _ => rfl; simp [this, sq]
    have hc1 : (32 / cs.lam + 104 * 255 + 12080 + 32 * (0 : ℝ)) * HP.b ≤ (73 / cs.lam) * HP.b :=
      mul_le_mul_of_nonneg_right
        (by rw [le_div_iff₀ hlam0, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hlam0.ne']; linarith)
        hb0.le
    rw [hW] at hcoh
    have hcoh' : ∑ r : SampleSeq P.L des, ∑ s ∈ Finset.univ.filter (fun s : Fin P_base.L => mask s = true ∧ r s = none),
          (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
            ((ℛ'.op1 (.slotOut s) (effWeight des P_base.pattern HP.a .v s r) *
                ℛ'.bellAt .out (.slotOut s) *
                ℛ'.op1 (.slotOut s) (effWeight des P_base.pattern HP.a .v s r)) *ᵥ
              (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re ≤
        (32 / cs.lam + 104 * 255 + 12080 + 32 * (0 : ℝ)) * HP.b * (∑ r, ∑ ω, ‖w_a a r ω‖ ^ 2) +
          976 * (Aset.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b) := by
      dsimp only [listAddr, Nat.cast_zero] at hcoh
      have hqd : ∀ (d₁ d₂ : DecidableEq (LC.OmegaOut P_base (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)))
          (s : Fin P_base.L) (M : CMatrix (TC.Dat k))
          (v : LC.OmegaOut P_base (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
          (star v ⬝ᵥ ((@TC.Regs.op1 _ d₁ _ _ ℛ' (.slotOut s) M *
              @TC.Regs.bellAt _ d₁ _ _ ℛ' .out (.slotOut s) *
              @TC.Regs.op1 _ d₁ _ _ ℛ' (.slotOut s) M) *ᵥ v)).re =
          (star v ⬝ᵥ ((@TC.Regs.op1 _ d₂ _ _ ℛ' (.slotOut s) M *
              @TC.Regs.bellAt _ d₂ _ _ ℛ' .out (.slotOut s) *
              @TC.Regs.op1 _ d₂ _ _ ℛ' (.slotOut s) M) *ᵥ v)).re :=
        fun d₁ d₂ _ _ _ => by cases Subsingleton.elim d₁ d₂; rfl
      refine (le_of_eq ?_).trans (hcoh.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr (by ext i; simp) fun s _ =>
          hqd _ _ s (effWeight des P_base.pattern HP.a .v s r) (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r)
      · dsimp only [w_a]
        simp only [Nat.cast_zero]
        refine congrArg₂ (· + ·) (congrArg _ ?_) (by rfl)
        exact Finset.sum_congr (by ext r; simp) fun r _ =>
          Finset.sum_congr (by ext ω; simp) fun ω _ => by
            simp only [Finset.sum_apply]
    exact hdom.trans (mul_le_mul_of_nonneg_left (hcoh'.trans (add_le_add
      (mul_le_mul_of_nonneg_right hc1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      le_rfl)) (by norm_num))
  have hexp : Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ (64 * HP.b ^ 6)⁻¹ := by
    have hs := Real.sum_le_exp_of_nonneg (x := 6 * HP.b) (by positivity) 7
    have ht' : (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) ≤
        ∑ j ∈ Finset.range 7, (6 * HP.b) ^ j / (Nat.factorial j : ℝ) :=
      Finset.single_le_sum (f := fun j : ℕ => (6 * HP.b) ^ j / (Nat.factorial j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.2 (by decide))
    have h64 : 64 * HP.b ^ 6 ≤ (6 * HP.b) ^ 6 / (Nat.factorial 6 : ℝ) := by
      have : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [this]; nlinarith [pow_nonneg hb0.le 6]
    have h1 : Real.exp (-(255 / 32 : ℝ) * HP.b) ≤ Real.exp (-(6 * HP.b)) :=
      Real.exp_le_exp.2 (by nlinarith [hb0])
    exact h1.trans (by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (h64.trans (ht'.trans hs)))
  have hA_le : (Aset.card : ℝ) ≤ HP.b * (4 : ℝ) ^ k := by
    calc (Aset.card : ℝ) ≤ (HP.m : ℝ) := by exact_mod_cast hc.countA_le
      _ = HP.b * (4 : ℝ) ^ k := HP.hm
  have h4_le_b2 : (4 : ℝ) ^ k ≤ HP.b ^ 2 := HP.N_le_b_sq
  calc ∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), _
      ≤ ∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k *
            ∑ a : TC.Dat k, (star (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r) ⬝ᵥ
              ((ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r) *
                  ℛ'.bellAt .out (.slotOut s) *
                  ℛ'.op1 (.slotOut s) (Rv des P_base.pattern HP.a s r)) *ᵥ
                (ordSideOp P_base (LC.Ref k) k s *ᵥ w_a a r))).re :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun r hr => hpt_sr s hs r hr
    _ = (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k *
          ∑ a : TC.Dat k, ∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), _ := by
        calc ∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
              (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k * _
            = ∑ s ∈ Aset, (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k *
                ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), _ :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k *
                ∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), _ :=
              (Finset.mul_sum _ _ _).symm
          _ = _ := by
              congr 1
              calc ∑ s ∈ Aset, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), ∑ a : TC.Dat k, _
                  = ∑ s ∈ Aset, ∑ a : TC.Dat k, ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none), _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
    _ ≤ (25 / 4 : ℝ) * (4 : ℝ) ^ k * (2 : ℝ) ^ k *
          ∑ a : TC.Dat k, (3 * ((73 / cs.lam) * HP.b * (∑ r, ∑ ω, ‖w_a a r ω‖ ^ 2) +
            976 * (Aset.card : ℝ) ^ 2 * Real.exp (-(255 / 32 : ℝ) * HP.b))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hsingle_a a) (by positivity)
    _ = (25 * 3 * 73 / 4 / cs.lam) * (4 : ℝ) ^ k * (2 : ℝ) ^ k * HP.b *
          (∑ a : TC.Dat k, ∑ r, ∑ ω, ‖w_a a r ω‖ ^ 2) +
        (25 * 3 * 976 / 4) * ((4 : ℝ) ^ k) ^ 2 * (Aset.card : ℝ) ^ 2 *
          Real.exp (-(255 / 32 : ℝ) * HP.b) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [h4_eq]; ring
    _ ≤ (25 * 3 * 73 / 4 / cs.lam) * (4 : ℝ) ^ k * (2 : ℝ) ^ k * HP.b *
          ((2 : ℝ) ^ k * (HP.b * (4 : ℝ) ^ k)) +
        18300 * ((4 : ℝ) ^ k) ^ 2 * (HP.b * (4 : ℝ) ^ k) ^ 2 * (64 * HP.b ^ 6)⁻¹ := by
        refine add_le_add ?_ ?_
        · gcongr; exact hwa_norm.le.trans (hw_norm_tot.trans (mul_le_mul_of_nonneg_left hA_le h2pos.le))
        · have hc : (25 * 3 * 976 / 4 : ℝ) = 18300 := by norm_num
          rw [hc]; gcongr
    _ = ((5475 / 4) / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 +
        (18300 / 64) * ((4 : ℝ) ^ k) ^ 4 * (HP.b ^ 4)⁻¹ := by
        rw [h4_eq]; field_simp [hb0.ne']; ring
    _ ≤ ((5475 / 4) / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 +
        (286 / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by
        refine add_le_add le_rfl ?_
        have h44 : ((4 : ℝ) ^ k) ^ 4 * (HP.b ^ 4)⁻¹ ≤ ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by
          calc ((4 : ℝ) ^ k) ^ 4 * (HP.b ^ 4)⁻¹
              = ((4 : ℝ) ^ k) ^ 3 * ((4 : ℝ) ^ k * (HP.b ^ 4)⁻¹) := by ring
            _ ≤ ((4 : ℝ) ^ k) ^ 3 * (HP.b ^ 2 * 1) := by
                gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
            _ = ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by ring
        have h1l : (18300 / 64 : ℝ) ≤ 286 / cs.lam := by rw [le_div_iff₀ hlam0]; linarith
        calc (18300 / 64 : ℝ) * ((4 : ℝ) ^ k) ^ 4 * (HP.b ^ 4)⁻¹
            = (18300 / 64 : ℝ) * (((4 : ℝ) ^ k) ^ 4 * (HP.b ^ 4)⁻¹) := by ring
          _ ≤ (286 / cs.lam) * (((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2) :=
              mul_le_mul h1l h44 (by positivity) (by positivity)
          _ = (286 / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by ring
    _ ≤ ((10 : ℝ) ^ 7 / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by
        have hc : (5475 / 4 + 286 : ℝ) ≤ (10 : ℝ) ^ 7 := by norm_num
        calc ((5475 / 4) / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 +
              (286 / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2
            = ((5475 / 4 + 286 : ℝ) / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by ring
          _ ≤ ((10 : ℝ) ^ 7 / cs.lam) * ((4 : ℝ) ^ k) ^ 3 * HP.b ^ 2 := by gcongr

end LAppDerivGAAux

/-- **Orthogonality across `A`-slots under `x_s`** (mirror of
`LAppOutputNormsA.sum_normSq_B_orth_eq`): for any family `A₀ s r` supported on slots `≤ s`,
depending only on samples strictly before `s`, and commuting with `flipOrdAOpCfg s`,
`slotSignOpCfg s`, and `ordPairOp false 1` at every `A`-slot `s`, all cross terms `s₁ ≠ s₂`
vanish upon summing over `r`, and `x_s² = 1` on `o_s`. -/
theorem sum_normSq_A_orth_eq {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1) (θ : LC.Theta2 k)
    (ψ : In × R → ℂ)
    (A₀ : Fin P.L → SampleSeq P.L des → CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    (hdep : ∀ s : Fin P.L, P.pattern s = false → Records.DependsBefore s (A₀ s))
    (hsupp : ∀ s r, P.pattern s = false → SuppLERE (s : ℕ) (A₀ s r))
    (hflip : ∀ s r, P.pattern s = false →
      Commute (flipOrdAOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s) (liftRunRE P (A₀ s r)))
    (hsign : ∀ s r, P.pattern s = false →
      Commute (slotSignOpCfg (k := k) (X := Fin D × P.Mem) (R := R) s) (liftRunRE P (A₀ s r)))
    (hord : ∀ s r, P.pattern s = false →
      Commute (envRegOp (X := Fin D × P.Mem) (R := R) s (ordPairOp false 1))
        (liftRunRE P (A₀ s r))) :
    let v := LC.final P (LC.boxA2 S p 0 0 0 θ) VB ψ
    ∑ r : SampleSeq P.L des, ∑ ω,
        ‖((∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            liftRE P (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) * A₀ s r)) *ᵥ
          (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false),
        ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des => r s = none),
          ∑ ω, ‖((liftRE P (envRegOpRE s (ordPairOp false 1) * A₀ s r)) *ᵥ
            (devOut P R (sampleDevice P.L des) r *ᵥ v)) ω‖ ^ 2 :=
  LAppDerivGAAux.sum_normSq_A_orth_eq_of_suppLE P S des hp VB hB θ ψ A₀ hdep hsupp hflip hsign hord

end

end Indefinite.LApp
