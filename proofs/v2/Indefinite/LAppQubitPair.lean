import Indefinite.LAppQubitPairA
import Indefinite.QCTests
import Indefinite.TCBernstein2
import Indefinite.TCDiamondOps

/-!
# The two-box qubit bound, steps (1)–(3): tests and the mixed coefficient (`LAppQubitPair`)

Tier C module, the separate-budget version of Proposition 8 (`[S2]`) up to the mixed
coefficient.  The generic two-box tree algebra (`pathOp2`, `pv2`, `lowerOpB`, `raiseOpB`,
`crossOp`, `crossAdj`, `gramForm2`, `pcoef`) is in `Indefinite/LAppQubitPairA.lean`, imported here;
consumers import this file only.

**Plan.** Tier C outline Part 5.10, row `LAppQubitPair` ("[S2] steps 1–3.  Bit-flip
families with `r_A`, `r_B`; time-ordered cross operator `T` (FL37); mixed coefficient
`≥ 1 − C·M_A·M_B·ε`"), resolution R25 (generalise the QC track to two Kraus families; the QC
files are not edited), P51 (the time order of `T`, needed for `⟨v₀|T|h⟩ = 0` in step (6)) and
X11 (the bivariate Bernstein inequality, `TC.bivariate_mixed_sub_complex`);
lower-bound appendix outline §5.5 (`bitFlipKraus`, `bitFlip_complete`, `Tree.crossOp`,
`leak_small`, `swap_close`, `error_poly`, `mixed_coefficient`) and the route of `[S2]` in Part 2,
steps (1)–(3), with E7 and FL37.  Consumer: `LAppQubitPairTilt` (`[S2]` steps (4)–(9),
`qubit_pair_lower`).

**Paper.** Appendix A (`sec:bitprecision`, proof of Proposition 8): "`‖b‖ ≤ √(2ε)`,
`‖c - X_C a‖ ≤ 2√ε`", "give the two environment states overlap `r e^{iφ}`. This preserves isometry
since `K_0†K_1 = 0`", and the coefficient `2 Re⟨v₀|X_C T|v₀⟩`.  Appendix F (`app:separate`): "use
the qubit channels of Appendix A with independent overlaps `r_A, r_B` and a common phase. The
ideal expectation of `X_C` on input 0 is `r_A r_B` ... The two trigonometric degrees are at most
`m, ℓ`, so Bernstein's inequality in each variable bounds the error by `4mℓε`."

## Setting

As in the QC track, the circuit receives only the target:
`tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)`.  Its error against the switch with control
`|+⟩`, on the Bell pair with an untouched reference, is `simErr` (one box) or `simErr2` (box `A`
= `KA ⊗ id_M`, box `B` = `KB ⊗ id_M`).  `v₀ = tree.pv (liftK M (Kb d)) (eb hd 0)` and
`v₁ = tree.pv (liftK M (Kb d)) (eb hd 1)` are the path vectors at `r_A = r_B = 0`, where the two
boxes coincide.  A circuit `T` of Theorem 6 (it receives control and target;
`TC.simulationError`) becomes such a tree by preparing the control: `plusTree T` makes the same
calls per box (`boxCalls_plusTree`) with no larger error (`simErr2_plusTree_le`).

## Main statements

* `bitFlipKraus d r φ = ovKraus d (r e^{iφ})` and `bitFlip_complete`.
* `pinner_lowerOpB`, `pinner_crossOp` (`T† = crossAdj`), `lowerOpB_fib`, `raiseOpB_fib`,
  `crossOp_fib`, `crossAdj_fib`, and `cross_chain_identity` (the identity of step (8)).
* `simErr2`, `simErr2_self`, `simErr2_test`; `coh_switch2` (the switch value) and
  `test_coherence2` ("the ideal expectation of `X_C` on input 0": `Re(z_A z̄_B)` up to `4ε`), and
  `coherence_gram` (the same after Gram insertion).
* `plusInstrument`, `plusTree`, `boxCalls_plusTree`, `simErr2_plusTree_le`.
* Step (1): `leak_small : ‖b‖ ≤ 2√ε`, `swap_close : ‖X_C a - c‖ ≤ 2√(2ε)`.
* Steps (2)–(3): `error_poly` (the phase-averaged error is a polynomial of degree `≤ M_A` in
  `r_A` and `≤ M_B` in `r_B`, within `4ε` of `r_A r_B` on `[-1,1]²`, with `r_A r_B` coefficient
  `2 Re⟨v₀|X_C T|v₀⟩`), `mixed_coefficient : 1 - 4 C_B² M_A M_B ε ≤ 2 Re⟨v₀|X_C T|v₀⟩`, and
  `mixed_coefficient_plus`, the same for a circuit of Theorem 6 and `TC.simulationError`.

The constants follow the normalisation of the QC tests (`test_leak`: `‖b‖² ≤ 4ε`;
`test_swap`: `‖X_C a - c‖² ≤ 8ε`), not the paper's.  The phase average uses the two phases
`φ = 0, π/2` (`pcoef_two_phase`); `C = 4 C_B² = 2500`.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT ICO.BudgetQueryTree

namespace Indefinite.LApp
noncomputable section

/-! ### The bit-flip families -/

/-- The bit-flip channel `D_{r,φ}` of the two-box argument: Kraus pair `K₀ + r e^{iφ} K₁`,
`√(1 - r²) K₁` with `K₀ = |1⟩⟨0|`, `K₁ = |0⟩⟨1| + P`, i.e. the environment Gram matrix
`[[1, r e^{iφ}], [r e^{-iφ}, 1]]` on `(K₀, K₁)` (`ovMix_gram`).  It is the QC overlap family
`ovKraus d z` at `z = r e^{iφ}`; box `A` uses `r_A`, box `B` uses `r_B`, with a common `φ`. -/
def bitFlipKraus (d : ℕ) (r φ : ℝ) : Fin 2 → CMatrix (Fin d) :=
  ovKraus d ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))

/-- "This preserves isometry since `K₀†K₁ = 0`" (for `d ≥ 2` and `|r| ≤ 1`). -/
theorem bitFlip_complete {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : |r| ≤ 1) (φ : ℝ) :
    ∑ j, (bitFlipKraus d r φ j)ᴴ * bitFlipKraus d r φ j = 1 := by
  refine ovKraus_complete hd ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hr

/-! ### The cross operator: adjoint, fibre matrices, the chain identity -/

namespace LAppQubitPairAux

private theorem mulVec_add_ite {X Y : Type*} [Fintype Y] (A : Matrix X Y ℂ) (c : Prop)
    [Decidable c] (x y : Y → ℂ) :
    A *ᵥ (x + if c then y else 0) = A *ᵥ x + if c then A *ᵥ y else 0 := by
  split_ifs
  · exact Matrix.mulVec_add A x y
  · simp only [add_zero]

end LAppQubitPairAux

section cross
variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
variable {q : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- `(∑_{t ∈ box c} W_t)† = ∑_{t ∈ box c} W_t†`. -/
theorem pinner_lowerOpB {W : Type} [Fintype W] (c : Bool) (tree : Tree H O q B)
    (f g : tree.Path → W → ℂ) :
    pinner f (lowerOpB c tree g) = pinner (raiseOpB c tree f) g := by
  induction tree with
  | stop after =>
    show ∑ π, star (f π) ⬝ᵥ (0 : W → ℂ) = ∑ π, star (0 : W → ℂ) ⬝ᵥ g π
    simp only [dotProduct_zero, star_zero, zero_dotProduct, Finset.sum_const_zero]
  | query b after ih =>
    by_cases h : b = c
    · rw [LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.lowerOpB_up0_eq h, LAppQubitPairAux.lowerOpB_up1,
        LAppQubitPairAux.raiseOpB_up0, LAppQubitPairAux.raiseOpB_up1_eq h,
        pinner_add_right, pinner_add_left, ih, ih]
      ring
    · rw [LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.lowerOpB_up0_ne h, LAppQubitPairAux.lowerOpB_up1,
        LAppQubitPairAux.raiseOpB_up0, LAppQubitPairAux.raiseOpB_up1_ne h, ih, ih]
  | node I next ih =>
    rw [pinner_node, pinner_node]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LAppQubitPairAux.lowerOpB_node_slice, LAppQubitPairAux.raiseOpB_node_slice]
    exact ih l _ _

/-- `T† = crossAdj`: the adjoint of the time-ordered cross operator. -/
theorem pinner_crossOp {W : Type} [Fintype W] (tree : Tree H O q B) (f g : tree.Path → W → ℂ) :
    pinner f (crossOp tree g) = pinner (crossAdj tree f) g := by
  induction tree with
  | stop after =>
    show ∑ π, star (f π) ⬝ᵥ (0 : W → ℂ) = ∑ π, star (0 : W → ℂ) ⬝ᵥ g π
    simp only [dotProduct_zero, star_zero, zero_dotProduct, Finset.sum_const_zero]
  | query b after ih =>
    rw [LAppQubitPairAux.pinner_query2, LAppQubitPairAux.pinner_query2,
        LAppQubitPairAux.crossOp_up0, LAppQubitPairAux.crossOp_up1 rfl,
        LAppQubitPairAux.crossAdj_up0 rfl, LAppQubitPairAux.crossAdj_up1,
        pinner_add_right, pinner_add_left, ih, ih, pinner_lowerOpB]
    ring
  | node I next ih =>
    rw [pinner_node, pinner_node]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LAppQubitPairAux.crossOp_node_slice, LAppQubitPairAux.crossAdj_node_slice]
    exact ih l _ _

/-- The lowering commutes with matrices acting on the fibre. -/
theorem lowerOpB_fib {X Y : Type} [Fintype X] [Fintype Y] (c : Bool) (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) :
    lowerOpB c tree (fib A f) = fib A (lowerOpB c tree f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show lowerOpB c after (fib A (fun π' : after.Path => f (j, π'))) π +
        (if b = c ∧ j.down = 0 then A *ᵥ f (ULift.up 1, π) else 0) =
      A *ᵥ (lowerOpB c after (fun π' : after.Path => f (j, π')) π +
        if b = c ∧ j.down = 0 then f (ULift.up 1, π) else 0)
    rw [ih, LAppQubitPairAux.mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show lowerOpB c (next l) (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ lowerOpB c (next l) (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

/-- The raising commutes with matrices acting on the fibre. -/
theorem raiseOpB_fib {X Y : Type} [Fintype X] [Fintype Y] (c : Bool) (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) :
    raiseOpB c tree (fib A f) = fib A (raiseOpB c tree f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show raiseOpB c after (fib A (fun π' : after.Path => f (j, π'))) π +
        (if b = c ∧ j.down = 1 then A *ᵥ f (ULift.up 0, π) else 0) =
      A *ᵥ (raiseOpB c after (fun π' : after.Path => f (j, π')) π +
        if b = c ∧ j.down = 1 then f (ULift.up 0, π) else 0)
    rw [ih, LAppQubitPairAux.mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show raiseOpB c (next l) (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ raiseOpB c (next l) (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

/-- `T` commutes with matrices acting on the fibre. -/
theorem crossOp_fib {X Y : Type} [Fintype X] [Fintype Y] (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) :
    crossOp tree (fib A f) = fib A (crossOp tree f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show crossOp after (fib A (fun π' : after.Path => f (j, π'))) π +
        (if j.down = 1 then lowerOpB (!b) after (fib A (fun π' : after.Path => f (ULift.up 0, π'))) π
          else 0) =
      A *ᵥ (crossOp after (fun π' : after.Path => f (j, π')) π +
        if j.down = 1 then lowerOpB (!b) after (fun π' : after.Path => f (ULift.up 0, π')) π else 0)
    rw [ih, lowerOpB_fib, LAppQubitPairAux.mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show crossOp (next l) (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ crossOp (next l) (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

/-- `T†` commutes with matrices acting on the fibre. -/
theorem crossAdj_fib {X Y : Type} [Fintype X] [Fintype Y] (tree : Tree H O q B)
    (A : Matrix X Y ℂ) (f : tree.Path → Y → ℂ) :
    crossAdj tree (fib A f) = fib A (crossAdj tree f) := by
  induction tree with
  | stop after =>
    funext π
    exact (Matrix.mulVec_zero A).symm
  | query b after ih =>
    funext p
    obtain ⟨j, π⟩ := p
    show crossAdj after (fib A (fun π' : after.Path => f (j, π'))) π +
        (if j.down = 0 then raiseOpB (!b) after (fib A (fun π' : after.Path => f (ULift.up 1, π'))) π
          else 0) =
      A *ᵥ (crossAdj after (fun π' : after.Path => f (j, π')) π +
        if j.down = 0 then raiseOpB (!b) after (fun π' : after.Path => f (ULift.up 1, π')) π else 0)
    rw [ih, raiseOpB_fib, LAppQubitPairAux.mulVec_add_ite]
    all_goals rfl
  | node I next ih =>
    funext p
    obtain ⟨l, π⟩ := p
    show crossAdj (next l) (fib A (fun π' : (next l).Path => f (Sigma.mk l π'))) π =
      A *ᵥ crossAdj (next l) (fun π' : (next l).Path => f (Sigma.mk l π')) π
    rw [ih l]
    all_goals rfl

/-- **The identity of step (8)** for the cross operator (two-box `Tree.chain_identity`).  For a
Hermitian fibre matrix `P` commuting with `Y` and `⟨f, T h⟩ = 0`:
`⟨f, Y T f⟩ = ⟨T† f, Y P f - P h⟩ - ⟨(1 - P) f, T h⟩ + ⟨(1 - P) f, Y T f⟩`.  (In the application
`Y = X_C`, `P = tgt0` projects the target onto `|0⟩`, `f = v₀` and `h = v₁'(0)`.) -/
theorem cross_chain_identity {X : Type} [Fintype X] [DecidableEq X] (tree : Tree H O q B)
    (Y P : Matrix X X ℂ) (hP : Pᴴ = P) (hYP : Y * P = P * Y) (f h : tree.Path → X → ℂ)
    (hfh : pinner f (crossOp tree h) = 0) :
    pinner f (fib Y (crossOp tree f)) =
      pinner (crossAdj tree f) (fib Y (fib P f) - fib P h) -
          pinner (fib (1 - P) f) (crossOp tree h) +
        pinner (fib (1 - P) f) (fib Y (crossOp tree f)) := by
  have hfib_one : ∀ g : tree.Path → X → ℂ, fib (1 : Matrix X X ℂ) g = g := fun g => by
    funext π
    simp only [fib, Matrix.one_mulVec]
  have hfib_sub : ∀ (A A' : Matrix X X ℂ) (g : tree.Path → X → ℂ),
      fib (A - A') g = fib A g - fib A' g := fun A A' g => by
    funext π
    simp only [fib, Pi.sub_apply, Matrix.sub_mulVec]
  have hP1 : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  have t1 : pinner (crossAdj tree f) (fib Y (fib P f) - fib P h) =
      pinner f (fib Y (fib P (crossOp tree f))) - pinner f (fib P (crossOp tree h)) := by
    rw [pinner_sub_right, ← pinner_crossOp, ← pinner_crossOp, crossOp_fib, crossOp_fib,
      crossOp_fib]
  have t2 : pinner (fib (1 - P) f) (crossOp tree h) = -pinner f (fib P (crossOp tree h)) := by
    rw [pinner_fib, hP1, hfib_sub, hfib_one, pinner_sub_right, hfh, zero_sub]
  have t3 : pinner (fib (1 - P) f) (fib Y (crossOp tree f)) =
      pinner f (fib Y (crossOp tree f)) - pinner f (fib P (fib Y (crossOp tree f))) := by
    rw [pinner_fib, hP1, hfib_sub, hfib_one, pinner_sub_right]
  have t4 : fib Y (fib P (crossOp tree f)) = fib P (fib Y (crossOp tree f)) := by
    rw [fib_fib, fib_fib, hYP]
  rw [t1, t2, t3, t4]
  ring

end cross

/-! ### The two-box error and its tests -/

section tests
variable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}

private theorem star_dot_self_local {X : Type*} [Fintype X] (v : X → ℂ) :
    star v ⬝ᵥ v = ((vsq v : ℝ) : ℂ) := by
  simp only [dotProduct, vsq, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun x _ => Complex.conj_mul' (v x)

private theorem val_eq_zero_iff_local (hd : 2 ≤ d) (t : Fin d) : (t : ℕ) = 0 ↔ t = lvl hd 0 := by
  rw [Fin.ext_iff, lvl_val]; rfl

private theorem val_eq_one_iff_local (hd : 2 ≤ d) (t : Fin d) : (t : ℕ) = 1 ↔ t = lvl hd 1 := by
  rw [Fin.ext_iff, lvl_val]; rfl

private theorem mulVec_eb_local {X : Type*} (hd : 2 ≤ d) (A : Matrix X (Fin d) ℂ) (a : Fin 2)
    (x : X) : (A *ᵥ eb hd a) x = A x (lvl hd a) := by
  simp only [eb, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem eb_apply_local (hd : 2 ≤ d) (a : Fin 2) (t : Fin d) :
    eb hd a t = if t = lvl hd a then 1 else 0 := by
  simp [eb, Pi.single_apply]

private theorem K0_e0_local (hd : 2 ≤ d) : K0 d *ᵥ eb hd 0 = eb hd 1 := by
  funext t
  rw [mulVec_eb_local, eb_apply_local]
  by_cases h : t = lvl hd 1
  · rw [if_pos h, h]; simp [K0, lvl_val]
  · rw [if_neg h]
    have h' : (t : ℕ) ≠ 1 := fun h'' => h ((val_eq_one_iff_local hd t).mp h'')
    simp [K0, h']

private theorem K0_e1_local (hd : 2 ≤ d) : K0 d *ᵥ eb hd 1 = 0 := by
  funext t
  rw [mulVec_eb_local, Pi.zero_apply]
  simp only [K0, Matrix.of_apply, lvl_val]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem K1_e0_local (hd : 2 ≤ d) : K1 d *ᵥ eb hd 0 = 0 := by
  funext t
  rw [mulVec_eb_local, Pi.zero_apply]
  simp only [K1, Matrix.of_apply, lvl_val, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem K1_e1_local (hd : 2 ≤ d) : K1 d *ᵥ eb hd 1 = eb hd 0 := by
  funext t
  rw [mulVec_eb_local, eb_apply_local]
  by_cases h : t = lvl hd 0
  · rw [if_pos h, h]; simp [K1, lvl_val]
  · rw [if_neg h]
    simp only [K1, Matrix.of_apply]
    rw [if_neg]
    rintro (⟨h1, -⟩ | ⟨h2, h3⟩)
    · exact h ((val_eq_zero_iff_local hd t).mp h1)
    · rw [h3, lvl_val] at h2; exact absurd h2 (by decide)

private theorem ov0_e0_local (hd : 2 ≤ d) (z : ℂ) : ovKraus d z 0 *ᵥ eb hd 0 = eb hd 1 := by
  simp [ovKraus, Matrix.add_mulVec, Matrix.smul_mulVec, K0_e0_local hd, K1_e0_local hd]

private theorem ov1_e0_local (hd : 2 ≤ d) (z : ℂ) : ovKraus d z 1 *ᵥ eb hd 0 = 0 := by
  simp [ovKraus, Matrix.smul_mulVec, K1_e0_local hd]

private theorem ov0_e1_local (hd : 2 ≤ d) (z : ℂ) : ovKraus d z 0 *ᵥ eb hd 1 = z • eb hd 0 := by
  simp [ovKraus, Matrix.add_mulVec, Matrix.smul_mulVec, K0_e1_local hd, K1_e1_local hd]

private theorem ov1_e1_local (hd : 2 ≤ d) (z : ℂ) :
    ovKraus d z 1 *ᵥ eb hd 1 = (((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)) • eb hd 0 := by
  simp [ovKraus, Matrix.smul_mulVec, K1_e1_local hd]

private def pairVec_local (A B : Fin d → ℂ) : Fin 2 × Fin d → ℂ :=
  fun x => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if x.1 = 0 then A x.2 else B x.2)

private theorem pairVec_zero_local (A B : Fin d → ℂ) (t : Fin d) :
    pairVec_local A B (0, t) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * A t := by
  simp [pairVec_local]

private theorem pairVec_one_local (A B : Fin d → ℂ) (t : Fin d) :
    pairVec_local A B (1, t) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * B t := by
  simp [pairVec_local]

private theorem switchKraus_mulVec_local (U V : CMatrix (Fin d)) (v : Fin d → ℂ) :
    ICO.EmbeddedSwitch.switchKraus U V *ᵥ v = pairVec_local (V *ᵥ (U *ᵥ v)) (U *ᵥ (V *ᵥ v)) := by
  funext x
  rw [ICO.EmbeddedSwitch.switchKraus, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [pairVec_local]
  congr 1
  by_cases h : x.1 = 0 <;> simp [Matrix.mulVec, dotProduct, ICO.EmbeddedSwitch.orderedPair, h]

private theorem ctrlX_mulVec_zero_local (u : Fin 2 × Fin d → ℂ) (t : Fin d) :
    (ctrlX d *ᵥ u) (0, t) = u (1, t) := by
  simp [ctrlX, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem ctrlX_mulVec_one_local (u : Fin 2 × Fin d → ℂ) (t : Fin d) :
    (ctrlX d *ᵥ u) (1, t) = u (0, t) := by
  simp [ctrlX, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem coh_pair_local (A B : Fin d → ℂ) :
    star (pairVec_local A B) ⬝ᵥ (ctrlX d *ᵥ pairVec_local A B) =
      (1 / 2 : ℂ) * (star A ⬝ᵥ B + star B ⬝ᵥ A) := by
  have hc : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    ctrlX_mulVec_zero_local, ctrlX_mulVec_one_local, pairVec_zero_local, pairVec_one_local,
    star_mul', mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by linear_combination (star (A t) * B t) * hc
  · exact Finset.sum_congr rfl fun t _ => by linear_combination (star (B t) * A t) * hc

private def join_local {O : Type*} (u0 u1 : O → ℂ) : O × Fin 2 → ℂ :=
  fun x => if x.2 = 0 then u0 x.1 else u1 x.1

private theorem bellVec_eq_join_local {O κ : Type} (hd : 2 ≤ d) (A : κ → Matrix O (Fin d) ℂ)
    (k : κ) : bellVec hd A k = join_local (A k *ᵥ eb hd 0) (A k *ᵥ eb hd 1) := by
  funext ⟨o, r⟩
  fin_cases r <;> simp [bellVec, join_local, mulVec_eb_local]

private def sliceOp_local {O : Type*} (A : Matrix O O ℂ) : Matrix (O × Fin 2) (O × Fin 2) ℂ :=
  Matrix.of fun x y => if x.2 = 0 ∧ y.2 = 0 then A x.1 y.1 else 0

private theorem sliceOp_form_local {O : Type*} [Fintype O] (A : Matrix O O ℂ) (u0 u1 : O → ℂ) :
    star (join_local u0 u1) ⬝ᵥ (sliceOp_local A *ᵥ join_local u0 u1) = star u0 ⬝ᵥ (A *ᵥ u0) := by
  have hm : sliceOp_local A *ᵥ join_local u0 u1 = join_local (A *ᵥ u0) 0 := by
    funext ⟨o, r⟩
    fin_cases r <;>
      simp [sliceOp_local, join_local, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  rw [hm]
  simp [dotProduct, join_local, Fintype.sum_prod_type]

private theorem sliceCtrlX_contr (d : ℕ) :
    (sliceOp_local (ctrlX d))ᴴ * sliceOp_local (ctrlX d) ≤ 1 := by
  have hH : (sliceOp_local (ctrlX d))ᴴ = sliceOp_local (ctrlX d) := by
    ext x y
    simp only [Matrix.conjTranspose_apply, sliceOp_local, Matrix.of_apply]
    by_cases h : x.2 = 0 ∧ y.2 = 0
    · have h' : y.2 = 0 ∧ x.2 = 0 := ⟨h.2, h.1⟩
      rw [if_pos h, if_pos h']
      have := congrFun (congrFun (fibre_facts (d := d)).1 x.1) y.1
      simpa only [Matrix.conjTranspose_apply] using this
    · have h' : ¬ (y.2 = 0 ∧ x.2 = 0) := fun h' => h ⟨h'.2, h'.1⟩
      rw [if_neg h, if_neg h', star_zero]
  have hsq : sliceOp_local (ctrlX d) * sliceOp_local (ctrlX d) =
      Matrix.diagonal fun x : (Fin 2 × Fin d) × Fin 2 => if x.2 = 0 then (1 : ℂ) else 0 := by
    ext ⟨⟨c, s⟩, r⟩ ⟨⟨c', s'⟩, r'⟩
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]
    fin_cases r <;> fin_cases r' <;> fin_cases c <;> fin_cases c' <;>
      simp [sliceOp_local, ctrlX]
  rw [hH, hsq, Matrix.le_iff]
  have hsub : (1 : CMatrix ((Fin 2 × Fin d) × Fin 2)) -
      Matrix.diagonal (fun x : (Fin 2 × Fin d) × Fin 2 => if x.2 = 0 then (1 : ℂ) else 0) =
      Matrix.diagonal fun x => if x.2 = 0 then (0 : ℂ) else 1 := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1; funext x; split_ifs <;> simp
  rw [hsub, Matrix.posSemidef_diagonal_iff]
  intro x; split_ifs <;> simp

/-- The error of the two-box qubit argument: the trace distance between the circuit, with box
`A` = `KA ⊗ id_M` and box `B` = `KB ⊗ id_M`, and the switch with control `|+⟩`
(`plusSwitchChannel KA KB`), both next to the identity on the reference, on the Bell pair.  With
`KA = KB` it is the QC error `simErr` (`simErr2_self`). -/
def simErr2 (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (KA KB : Fin 2 → CMatrix (Fin d)) (hA : ∑ j, (KA j)ᴴ * KA j = 1)
    (hB : ∑ j, (KB j)ᴴ * KB j = 1) : ℝ :=
  (((tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) KA hA)
        (ICO.AllChannelDilation.oracleChannel (M := M) KB hB)).prod
      (Channel.idChannel (Fin 2))).applyState (qcBell d hd)).normalizedTraceDistance
    (((plusSwitchChannel KA KB hA hB).prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd))

theorem simErr2_self (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1) :
    simErr2 hd tree K K hK hK = simErr hd tree K hK := rfl

/-- `bell_test` for the circuit and the switch of `simErr2`: the circuit's Kraus operators are its
two-box path operators (`channel_map_eq_ofKraus2`), the switch's are
`switchKraus (KA i) (KB j)`. -/
theorem simErr2_test (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (KA KB : Fin 2 → CMatrix (Fin d)) (hA : ∑ j, (KA j)ᴴ * KA j = 1)
    (hB : ∑ j, (KB j)ᴴ * KB j = 1) (E : CMatrix ((Fin 2 × Fin d) × Fin 2)) (hE : Eᴴ * E ≤ 1) :
    ‖(∑ π, star (bellVec hd (pathOp2 (liftK M KA) (liftK M KB) tree) π) ⬝ᵥ
          (E *ᵥ bellVec hd (pathOp2 (liftK M KA) (liftK M KB) tree) π)) -
        ∑ ij : Fin 2 × Fin 2,
          star (bellVec hd (fun ij : Fin 2 × Fin 2 =>
              ICO.EmbeddedSwitch.switchKraus (KA ij.1) (KB ij.2)) ij) ⬝ᵥ
            (E *ᵥ bellVec hd (fun ij : Fin 2 × Fin 2 =>
              ICO.EmbeddedSwitch.switchKraus (KA ij.1) (KB ij.2)) ij)‖ ≤
      4 * simErr2 hd tree KA KB hA hB := by
  unfold simErr2
  refine bell_test hd _ _ _ _ ?_ ?_ E hE
  · exact channel_map_eq_ofKraus2 (liftK M KA) (liftK M KB) (by rfl) (by rfl) tree
  · rfl

/-- The switch side of the coherence test with two boxes: `⟨X_C⟩ = Re(z_A z̄_B)` on input `|0⟩`.
Only the Kraus pair `(0, 0)` contributes: `K^B_0 K^A_0 |0⟩ = z_B |0⟩`, `K^A_0 K^B_0 |0⟩ = z_A |0⟩`
(two-box version of the computation `coh_switch` of the QC tests). -/
theorem coh_switch2 (hd : 2 ≤ d) (zA zB : ℂ) :
    ∑ ij : Fin 2 × Fin 2,
        star (ICO.EmbeddedSwitch.switchKraus (ovKraus d zA ij.1) (ovKraus d zB ij.2) *ᵥ
            eb hd 0) ⬝ᵥ
          (ctrlX d *ᵥ (ICO.EmbeddedSwitch.switchKraus (ovKraus d zA ij.1) (ovKraus d zB ij.2) *ᵥ
            eb hd 0)) = (zA * star zB + star zA * zB) / 2 := by
  have he : star (eb hd 0) ⬝ᵥ eb hd 0 = 1 := by
    rw [star_dot_self_local, vsq_eb, Complex.ofReal_one]
  simp only [switchKraus_mulVec_local, coh_pair_local, Fintype.sum_prod_type,
    Fin.sum_univ_two, ov0_e0_local hd, ov1_e0_local hd, ov0_e1_local hd,
    ov1_e1_local hd, Matrix.mulVec_zero, star_zero, zero_dotProduct, dotProduct_zero,
    star_smul, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, mul_one, add_zero, mul_zero]
  ring

/-- **Coherence with two boxes** ("The ideal expectation of `X_C` on input 0 is `r_A r_B`"): with
the overlap families `ovKraus d z_A` in box `A` and `ovKraus d z_B` in box `B`, the circuit
reproduces `⟨X_C⟩ = Re(z_A z̄_B)` on input `|0⟩` up to `4ε`.  (Route, as `test_coherence`:
`simErr2_test` with `E = X_C ⊗ |0⟩⟨0|_R`; the circuit side is the reference-`0` slice of the
Bell vectors, `pinner v₀ (X_C v₀)`, the switch side is `coh_switch2`.) -/
theorem test_coherence2 (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {ε : ℝ} {zA zB : ℂ} (hzA : ‖zA‖ ≤ 1) (hzB : ‖zB‖ ≤ 1)
    (hε : simErr2 hd tree (ovKraus d zA) (ovKraus d zB) (ovKraus_complete hd hzA)
      (ovKraus_complete hd hzB) ≤ ε) :
    ‖pinner (pv2 (liftK M (ovKraus d zA)) (liftK M (ovKraus d zB)) tree (eb hd 0))
        (fib (ctrlX d) (pv2 (liftK M (ovKraus d zA)) (liftK M (ovKraus d zB)) tree (eb hd 0))) -
      (zA * star zB + star zA * zB) / 2‖ ≤ 4 * ε := by
  have key := simErr2_test hd tree (ovKraus d zA) (ovKraus d zB)
    (ovKraus_complete hd hzA) (ovKraus_complete hd hzB)
    (sliceOp_local (ctrlX d)) (sliceCtrlX_contr d)
  have h1 : ∀ π,
      star (bellVec hd (pathOp2 (liftK M (ovKraus d zA)) (liftK M (ovKraus d zB)) tree) π) ⬝ᵥ
        (sliceOp_local (ctrlX d) *ᵥ
          bellVec hd (pathOp2 (liftK M (ovKraus d zA)) (liftK M (ovKraus d zB)) tree) π) =
      star (pv2 (liftK M (ovKraus d zA)) (liftK M (ovKraus d zB)) tree (eb hd 0) π) ⬝ᵥ
        (ctrlX d *ᵥ pv2 (liftK M (ovKraus d zA)) (liftK M (ovKraus d zB)) tree (eb hd 0) π) := by
    intro π
    rw [bellVec_eq_join_local, sliceOp_form_local]
    rfl
  have h2 : ∀ ij : Fin 2 × Fin 2,
      star (bellVec hd (fun ij : Fin 2 × Fin 2 =>
          ICO.EmbeddedSwitch.switchKraus (ovKraus d zA ij.1) (ovKraus d zB ij.2)) ij) ⬝ᵥ
        (sliceOp_local (ctrlX d) *ᵥ bellVec hd (fun ij : Fin 2 × Fin 2 =>
          ICO.EmbeddedSwitch.switchKraus (ovKraus d zA ij.1) (ovKraus d zB ij.2)) ij) =
      star (ICO.EmbeddedSwitch.switchKraus (ovKraus d zA ij.1) (ovKraus d zB ij.2) *ᵥ eb hd 0) ⬝ᵥ
        (ctrlX d *ᵥ (ICO.EmbeddedSwitch.switchKraus (ovKraus d zA ij.1) (ovKraus d zB ij.2) *ᵥ
          eb hd 0)) := by
    intro ij
    rw [bellVec_eq_join_local, sliceOp_form_local]
  simp only [h1, h2, coh_switch2 hd zA zB] at key
  exact key.trans (by linarith)

/-- The coherence test after inserting the Gram matrices (`gram_identity2` with `ovMix`): the
Gram form with `α_A = z_A`, `β_A = z̄_A`, `α_B = z_B`, `β_B = z̄_B`, on `v₀` and `X_C v₀`, is within
`4ε` of `Re(z_A z̄_B)`. -/
theorem coherence_gram (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {ε : ℝ} {zA zB : ℂ} (hzA : ‖zA‖ ≤ 1) (hzB : ‖zB‖ ≤ 1)
    (hε : simErr2 hd tree (ovKraus d zA) (ovKraus d zB) (ovKraus_complete hd hzA)
      (ovKraus_complete hd hzB) ≤ ε) :
    ‖gramForm2 zA (star zA) zB (star zB) tree (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (tree.pv (liftK M (Kb d)) (eb hd 0))) -
      (zA * star zB + star zA * zB) / 2‖ ≤ 4 * ε := by
  obtain ⟨hA00, hA11, hA01, hA10⟩ := ovMix_gram hzA
  obtain ⟨hB00, hB11, hB01, hB10⟩ := ovMix_gram hzB
  have h := gram_identity2 (liftK M (Kb d)) (liftK M (ovKraus d zA)) (liftK M (ovKraus d zB))
    (ovMix zA) (ovMix zB) (fun j => liftK_ovKraus_eq M zA j) (fun j => liftK_ovKraus_eq M zB j)
    hA00 hA11 hB00 hB11 (ctrlX d) tree (eb hd 0) (eb hd 0)
  rw [hA01, hA10, hB01, hB10] at h
  rw [← h]
  exact test_coherence2 hd tree hzA hzB hε

end tests

/-! ### Circuits that receive the control -/

namespace LAppQubitPairAux

/-- `plusEncode d : |t⟩ ↦ |+⟩|t⟩` is an isometry (the proof of `LC.plusEncode_isometry`). -/
theorem plusEncode_isometry (d : ℕ) : (plusEncode d)ᴴ * plusEncode d = 1 := by
  have h1 : switchKrausFull (1 : CMatrix (Fin d)) 1 = 1 := by
    rw [SimulationEdgesAux.switchKrausFull_eq_ctrlBlock, Matrix.mul_one,
      SimulationEdgesAux.ctrlBlock_one]
  have h2 : ICO.EmbeddedSwitch.switchKraus (1 : CMatrix (Fin d)) 1 = plusEncode d := by
    rw [← SimulationEdgesAux.switchKrausFull_mul_plusEncode, h1, Matrix.one_mul]
  have h3 := embeddedSwitchKraus_complete (fun _ : Unit => (1 : CMatrix (Fin d)))
    (fun _ : Unit => (1 : CMatrix (Fin d))) (by simp) (by simp)
  simpa [h2] using h3

end LAppQubitPairAux

/-- The preparation `|t⟩ ↦ |+⟩|t⟩` of the control, as an instrument with one outcome. -/
def plusInstrument (d : ℕ) :
    ICO.InstrumentCompression.Instrument (Fin d) (Fin 2 × Fin d) Unit where
  op := fun _ => plusEncode d
  complete := by
    rw [Fintype.sum_unique]
    exact LAppQubitPairAux.plusEncode_isometry d

section plus
variable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}

/-- A circuit `T` of Theorem 6 (it receives the control and the target) with the control
prepared in `|+⟩`: a circuit of the QC setting, which receives only the target. -/
def plusTree (T : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) :
    Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d) :=
  ICO.BudgetQueryTree.Tree.node (plusInstrument d) (fun _ : Unit => T)

/-- Preparing the control makes no call. -/
@[simp] theorem boxCalls_plusTree (b : Bool)
    (T : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) :
    TC.boxCalls b (plusTree T) = TC.boxCalls b T := by
  simp [plusTree]

/-- **Preparing the control does not increase the error**: the Bell-pair error of `plusTree T`
is at most the diamond error `½‖QC[A,B] - SW[A,B]‖_◇` of `T`.  (Both channels of `simErr2` are
those of `TC.simulationError` precomposed with `plusEncode` (`fullSwitch_prepare_plus`); then
`TC.td_le_diamond_of_embedding` with the reference `Fin 2` embedded in the input
`Fin 2 × Fin d`.) -/
theorem simErr2_plusTree_le [NeZero d] (hd : 2 ≤ d)
    (T : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) (KA KB : Fin 2 → CMatrix (Fin d))
    (hA : ∑ j, (KA j)ᴴ * KA j = 1) (hB : ∑ j, (KB j)ᴴ * KB j = 1) :
    simErr2 hd (plusTree T) KA KB hA hB ≤ TC.simulationError T KA KB hA hB := by
  let oA := ICO.AllChannelDilation.oracleChannel (M := M) KA hA
  let oB := ICO.AllChannelDilation.oracleChannel (M := M) KB hB
  let Φ : Channel (Fin 2 × Fin d) (Fin 2 × Fin d) := T.channel oA oB
  let Ψ : Channel (Fin 2 × Fin d) (Fin 2 × Fin d) := fullSwitchChannel KA KB hA hB
  let P : Channel (Fin d) (Fin 2 × Fin d) :=
    TC.isoChannel (plusEncode d) (LAppQubitPairAux.plusEncode_isometry d)
  have hPmap : P.map = MatrixMap.ofKraus fun _ : Unit => plusEncode d :=
    TC.isoChannel_map (plusEncode d) (LAppQubitPairAux.plusEncode_isometry d)
  have hΦ : (plusTree T).channel oA oB = Φ.comp P := by
    apply TC.channel_ext
    apply LinearMap.ext
    intro X
    change (∑ l : Unit, Φ.map.comp (ICO.InstrumentCompression.branchMap (plusInstrument d) l)) X =
      Φ.map (P.map X)
    rw [LinearMap.sum_apply, Fintype.sum_unique, LinearMap.comp_apply,
      ICO.InstrumentCompression.branchMap_apply, TC.isoChannel_apply]
    rfl
  have hΨ : plusSwitchChannel KA KB hA hB = Ψ.comp P := by
    apply TC.channel_ext
    rw [plusSwitchChannel_map, ← fullSwitch_prepare_plus KA KB hA hB, ← hPmap]
    rfl
  let ι : Fin 2 ↪ Fin 2 × Fin d :=
    ⟨fun i => (i, ⟨0, NeZero.pos d⟩), fun _ _ h => (Prod.mk.inj h).1⟩
  let ω : State ((Fin 2 × Fin d) × Fin 2) := (P.prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd)
  unfold simErr2 TC.simulationError
  change State.normalizedTraceDistance
      ((((plusTree T).channel oA oB).prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd))
      (((plusSwitchChannel KA KB hA hB).prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd)) ≤
    Φ.diamondTraceDistance Ψ
  rw [hΦ, hΨ, TC.prod_comp_id, TC.prod_comp_id, Channel.applyState_comp, Channel.applyState_comp]
  exact TC.td_le_diamond_of_embedding ι Φ Ψ ω

end plus

/-! ### Step (1): leakage and exchange -/

section steps
variable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}

/-- **Leakage** ("`‖b‖ ≤ √(2ε)`", here `≤ 2√ε`): for `v₀ = |0⟩a + |1⟩b` (first factor the
output target bit), the part `b` of `v₀` off target `|0⟩` is small (`test_leak`). -/
theorem leak_small (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : simErr hd tree (Kb d) (Kb_complete hd) ≤ ε) :
    pnorm (fib (1 - tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0))) ≤ 2 * Real.sqrt ε := by
  have h := test_leak hd tree hε
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  calc pnorm (fib (1 - tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0)))
      ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt ε := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

/-- **Exchange** ("`‖c - X_C a‖ ≤ 2√ε`", here `≤ 2√(2ε)`): `a = tgt0 v₀` and `c`, the target-`|1⟩`
part of `v₁ = |1⟩c + |0⟩e` moved to target `|0⟩` (`shift10`), agree up to the control flip
(`test_swap`). -/
theorem swap_close (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) {ε : ℝ}
    (hε : simErr hd tree (Kb d) (Kb_complete hd) ≤ ε) :
    pnorm (fib (ctrlX d) (fib (tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0))) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1))) ≤ 2 * Real.sqrt (2 * ε) := by
  have h := test_swap hd tree hε
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  calc pnorm (fib (ctrlX d) (fib (tgt0 d) (tree.pv (liftK M (Kb d)) (eb hd 0))) -
        fib (shift10 d) (tree.pv (liftK M (Kb d)) (eb hd 1)))
      ≤ Real.sqrt (4 * (2 * ε)) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 * Real.sqrt (2 * ε) := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

/-! ### Steps (2)–(3): the error polynomial and the mixed coefficient -/

/-- **The error polynomial** (steps (2)–(3)).  If the circuit simulates every pair of overlap
families (box `A`: `ovKraus d z_A`, box `B`: `ovKraus d z_B`, `|z_A|, |z_B| ≤ 1`) with error at most
`ε`, and every path calls box `A` at most `M_A` times and box `B` at most `M_B` times, then there
is a coefficient array `p` such that `E(r_A, r_B) = ∑_{a ≤ M_A, b ≤ M_B} p_{ab} r_A^a r_B^b` stays
within `4ε` of the ideal `r_A r_B` on `[-1,1]²`, and its `r_A r_B` coefficient is
`2 Re⟨v₀|X_C T|v₀⟩` with the time-ordered cross operator `T = crossOp`.
(Route: `E` is the average over the phases `φ = 0, π/2` of the Gram form
`gramForm2 (r_A e^{iφ}) (r_A e^{-iφ}) (r_B e^{iφ}) (r_B e^{-iφ}) v₀ (X_C v₀)` (`coherence_gram` with
`z_A = r_A e^{iφ}`, `z_B = r_B e^{iφ}`, so `Re(z_A z̄_B) = r_A r_B`); `p_{ab} = (pcoef 1 1 a b +
pcoef i (-i) a b)/2` by `gramForm2_expand`; `pcoef_two_phase`, `crossOp_fib` and `X_C† = X_C`
give `p_{11} = ⟨v₀, T X_C v₀⟩ + ⟨T v₀, X_C v₀⟩ = 2 Re⟨v₀|X_C T|v₀⟩`.) -/
theorem error_poly (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {MA MB : ℕ} (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB) {ε : ℝ}
    (hε : ∀ (zA zB : ℂ) (hzA : ‖zA‖ ≤ 1) (hzB : ‖zB‖ ≤ 1),
      simErr2 hd tree (ovKraus d zA) (ovKraus d zB) (ovKraus_complete hd hzA)
        (ovKraus_complete hd hzB) ≤ ε) :
    ∃ p : ℕ → ℕ → ℂ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ‖∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
            p a b * (x : ℂ) ^ a * (y : ℂ) ^ b - (x : ℂ) * (y : ℂ)‖ ≤ 4 * ε) ∧
      p 1 1 = ((2 * (pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (crossOp tree (tree.pv (liftK M (Kb d)) (eb hd 0))))).re : ℝ) : ℂ) := by
  let v₀ := tree.pv (liftK M (Kb d)) (eb hd 0)
  let p : ℕ → ℕ → ℂ := fun a b =>
    (pcoef 1 1 tree a b v₀ (fib (ctrlX d) v₀) +
      pcoef Complex.I (-Complex.I) tree a b v₀ (fib (ctrlX d) v₀)) / 2
  refine ⟨p, ?_, ?_⟩
  · intro x hx y hy
    have hxn : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact hx
    have hyn : ‖(y : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact hy
    have hxIn : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one]
      exact hxn
    have hyIn : ‖(y : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one]
      exact hyn
    have h1 := coherence_gram hd tree hxn hyn (hε (x : ℂ) (y : ℂ) hxn hyn)
    have h2 := coherence_gram hd tree hxIn hyIn (hε _ _ hxIn hyIn)
    have hsx : star (x : ℂ) = (x : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsy : star (y : ℂ) = (y : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsxI : star ((x : ℂ) * Complex.I) = (x : ℂ) * (-Complex.I) := by
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hsyI : star ((y : ℂ) * Complex.I) = (y : ℂ) * (-Complex.I) := by
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hid1 : ((x : ℂ) * (y : ℂ) + (x : ℂ) * (y : ℂ)) / 2 = (x : ℂ) * (y : ℂ) := by ring
    have hid2 : ((x : ℂ) * Complex.I * ((y : ℂ) * (-Complex.I)) +
        (x : ℂ) * (-Complex.I) * ((y : ℂ) * Complex.I)) / 2 = (x : ℂ) * (y : ℂ) := by
      linear_combination -(x : ℂ) * (y : ℂ) * Complex.I_sq
    have h1' : ‖gramForm2 ((x : ℂ) * 1) ((x : ℂ) * 1) ((y : ℂ) * 1) ((y : ℂ) * 1)
        tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ)‖ ≤ 4 * ε := by
      rw [hsx, hsy, hid1] at h1
      simpa only [mul_one] using h1
    have h2' : ‖gramForm2 ((x : ℂ) * Complex.I) ((x : ℂ) * (-Complex.I))
        ((y : ℂ) * Complex.I) ((y : ℂ) * (-Complex.I))
        tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ)‖ ≤ 4 * ε := by
      rw [hsxI, hsyI, hid2] at h2
      exact h2
    have hsum : ∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
          p a b * (x : ℂ) ^ a * (y : ℂ) ^ b - (x : ℂ) * (y : ℂ) =
        ((gramForm2 ((x : ℂ) * 1) ((x : ℂ) * 1) ((y : ℂ) * 1) ((y : ℂ) * 1)
            tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ)) +
          (gramForm2 ((x : ℂ) * Complex.I) ((x : ℂ) * (-Complex.I))
            ((y : ℂ) * Complex.I) ((y : ℂ) * (-Complex.I))
            tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ))) / 2 := by
      rw [gramForm2_expand 1 1 (x : ℂ) (y : ℂ) tree hA hB,
        gramForm2_expand Complex.I (-Complex.I) (x : ℂ) (y : ℂ) tree hA hB]
      have havg : ∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
            p a b * (x : ℂ) ^ a * (y : ℂ) ^ b =
          ((∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
              (x : ℂ) ^ a * (y : ℂ) ^ b * pcoef 1 1 tree a b v₀ (fib (ctrlX d) v₀)) +
            (∑ a ∈ Finset.range (MA + 1), ∑ b ∈ Finset.range (MB + 1),
              (x : ℂ) ^ a * (y : ℂ) ^ b *
                pcoef Complex.I (-Complex.I) tree a b v₀ (fib (ctrlX d) v₀))) / 2 := by
        simp only [p, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [havg]
      ring
    rw [hsum, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc ‖(gramForm2 ((x : ℂ) * 1) ((x : ℂ) * 1) ((y : ℂ) * 1) ((y : ℂ) * 1)
              tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ)) +
            (gramForm2 ((x : ℂ) * Complex.I) ((x : ℂ) * (-Complex.I))
              ((y : ℂ) * Complex.I) ((y : ℂ) * (-Complex.I))
              tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ))‖ / 2
        ≤ (‖gramForm2 ((x : ℂ) * 1) ((x : ℂ) * 1) ((y : ℂ) * 1) ((y : ℂ) * 1)
              tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ)‖ +
            ‖gramForm2 ((x : ℂ) * Complex.I) ((x : ℂ) * (-Complex.I))
              ((y : ℂ) * Complex.I) ((y : ℂ) * (-Complex.I))
              tree v₀ (fib (ctrlX d) v₀) - (x : ℂ) * (y : ℂ)‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (4 * ε + 4 * ε) / 2 := by linarith
      _ = 4 * ε := by ring
  · show (pcoef 1 1 tree 1 1 v₀ (fib (ctrlX d) v₀) +
        pcoef Complex.I (-Complex.I) tree 1 1 v₀ (fib (ctrlX d) v₀)) / 2 =
      ((2 * (pinner v₀ (fib (ctrlX d) (crossOp tree v₀))).re : ℝ) : ℂ)
    rw [pcoef_two_phase, crossOp_fib]
    have hconj : pinner (crossOp tree v₀) (fib (ctrlX d) v₀) =
        star (pinner v₀ (fib (ctrlX d) (crossOp tree v₀))) := by
      rw [pinner_conj, pinner_fib, (fibre_facts (d := d)).1]
    rw [hconj, Complex.star_def, Complex.add_conj]
    push_cast
    ring

/-- **The mixed coefficient** (steps (2)–(3), "Bernstein's inequality in each variable bounds the
error by `4mℓε`"): `2 Re⟨v₀|X_C T|v₀⟩ ≥ 1 - 4 C_B² M_A M_B ε` (`error_poly` and the bivariate
Bernstein inequality `TC.bivariate_mixed_sub_complex` with `S = 4ε`). -/
theorem mixed_coefficient (hd : 2 ≤ d) (tree : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {MA MB : ℕ} (hMA : 1 ≤ MA) (hMB : 1 ≤ MB)
    (hA : TC.boxCalls false tree ≤ MA) (hB : TC.boxCalls true tree ≤ MB) {ε : ℝ}
    (hε : ∀ (zA zB : ℂ) (hzA : ‖zA‖ ≤ 1) (hzB : ‖zB‖ ≤ 1),
      simErr2 hd tree (ovKraus d zA) (ovKraus d zB) (ovKraus_complete hd hzA)
        (ovKraus_complete hd hzB) ≤ ε) :
    1 - 4 * LC.C_B ^ 2 * (MA : ℝ) * MB * ε ≤
      2 * (pinner (tree.pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (crossOp tree (tree.pv (liftK M (Kb d)) (eb hd 0))))).re := by
  obtain ⟨p, hp, h11⟩ := error_poly hd tree hA hB hε
  have hb := TC.bivariate_mixed_sub_complex hMA hMB p hp
  rw [h11] at hb
  have h1 := (Complex.abs_re_le_norm _).trans hb
  rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at h1
  have h2 := (abs_le.mp h1).1
  linarith

/-- `mixed_coefficient` for a circuit `T` of Theorem 6 (control and target), with the hypothesis
on `TC.simulationError`: `v₀` is the path vector of `plusTree T`. -/
theorem mixed_coefficient_plus [NeZero d] (hd : 2 ≤ d)
    (T : Tree (Fin d × M) (Fin 2 × Fin d) q (Fin 2 × Fin d)) {MA MB : ℕ} (hMA : 1 ≤ MA)
    (hMB : 1 ≤ MB) (hA : TC.boxCalls false T ≤ MA) (hB : TC.boxCalls true T ≤ MB) {ε : ℝ}
    (hε : ∀ (zA zB : ℂ) (hzA : ‖zA‖ ≤ 1) (hzB : ‖zB‖ ≤ 1),
      TC.simulationError T (ovKraus d zA) (ovKraus d zB) (ovKraus_complete hd hzA)
        (ovKraus_complete hd hzB) ≤ ε) :
    1 - 4 * LC.C_B ^ 2 * (MA : ℝ) * MB * ε ≤
      2 * (pinner ((plusTree T).pv (liftK M (Kb d)) (eb hd 0))
        (fib (ctrlX d) (crossOp (plusTree T) ((plusTree T).pv (liftK M (Kb d)) (eb hd 0))))).re :=
  mixed_coefficient hd (plusTree T) hMA hMB (by rw [boxCalls_plusTree]; exact hA)
    (by rw [boxCalls_plusTree]; exact hB)
    (fun zA zB hzA hzB => (simErr2_plusTree_le hd T _ _ _ _).trans (hε zA zB hzA hzB))

end steps

end
end Indefinite.LApp
