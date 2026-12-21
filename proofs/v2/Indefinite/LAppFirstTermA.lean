import Indefinite.LAppWeightsDef
import Indefinite.LAppInvCompression
import Indefinite.LAppLeg
import Indefinite.LAppSymExt

/-!
# First term of `eq:splitweights`, part A: tensor-power and Gaussian bounds (`LAppFirstTermA`)

First, self-contained part of the Tier C module `LAppFirstTerm` (row `LAppFirstTerm` of
Tier C outline Part 5.7, Lemma 9 chain), split at a lemma boundary
(Tier C outline 3.2).  Consumers (`LAppRetained`) import
only `Indefinite.LAppFirstTerm`, which imports and re-exports this file.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:lost` (lines 142–158):
* On the `m` earlier `C`-tagged inputs `I_i` (`i < s`), let `H(g) = I + λ Y(g)` with
  `Y(g) = g g† / h` (`h = n = 2^k`, `N = h² = 4^k`).
* By `eq:transfer` (`LAppTransfer`) and `eq:moments` (`LAppGaussMoments`), the transferred weight
  `R = [(I + λ ∑_{i < m} Φ_{c, i})⁻¹]^{T_c}` compressed to the symmetric extension differs from
  `𝒯(H)⁻¹` by at most `λ` in operator norm.
* By `eq:invcompression` (`LAppInvCompression`) and `𝒯(Y²) − 𝒯(Y)² = 𝒯(Y)`,
  `0 ⪯ 𝒯(H⁻¹) − 𝒯(H)⁻¹ ⪯ (λ / 2) I`, which gives (using `0 ⪯ I − 𝒯(H)⁻¹ ⪯ I` so
  `(I − 𝒯(H)⁻¹)² ⪯ I − 𝒯(H)⁻¹` and `(X + Y)² ⪯ 2 X² + 2 Y²`)
  `(I − R)² ⪯ 2 𝒯(I − H⁻¹) + (λ + 2 λ²) I` (`⪯ 2 𝒯(I − H⁻¹) + 3 λ I` for `λ ≤ 1`).
* For a contraction `E₀` (`‖E₀‖ ≤ 1`), `X(g) = E₀ᵀ (I − H(g)⁻¹) (E₀ᵀ)ᴴ` is a positive contraction
  with `Tr X(g) ≤ λ Tr Y(g)` and `𝒯(Tr Y / h) = (1 + m / h²) I`; applying `eq:leg` (`LAppLeg`,
  second leg `I_s`) pointwise in `g` and compressing gives the tensor-level bound
  `‖V† E₀ᵀ (I − R) Q_a‖² ≤ 2 (λ (1 + m / N) + a / N) + (λ + 2 λ²) (1 + a / N)`.

**Plan.**  Tier C outline Part 5.7 (row `LAppFirstTerm`: imports `LAppWeightsDef`,
`LAppInvCompression`, `LAppLeg`, `LAppSymExt`), Part 6 (X1, X9), P28; lower-bound appendix outline
claim `[L18]` steps (1)–(5), flag FL12 (explicit transfer from the symmetric extension), and §5.3
entry `LAppFirstTerm` (`norm_R_sub_Tinv_le`, `one_sub_Rs_sq_le`).

## Contents

* **Tensor-power return register model:** `tpCoordLens`, `retRegs`, `retResolventSites`,
  `retTransferSites`, `retDenomSites`, `gaussH`, and their invariance, positivity and transfer
  properties (`retRegs_Ssum`, `retRegs_ptAt_out`, `retTransferSites_bounds`,
  `norm_retTransferSites_sub_inv_le`, `symExtComp_retDenomSites`, `symExtComp_retDenomSites_inv`).
* **Plan `[L18]` (2)–(4) on the symmetric extension:** **`norm_R_sub_Tinv_le`**,
  **`one_sub_Rs_sq_le`**, `one_sub_Rs_sq_le_three`.
* **Second-leg lifts and `[L18]` (5) on tensor powers:** `firstTermConst`, `firstTermConst_le`,
  `liftLegB`, `liftLegBSym` (with unital `*`-homomorphism lemmas), **`first_term_gauss_le`**,
  **`first_term_tensor_le`**, **`norm_first_term_tensor_sq_le`**.

## Conventions

* `k : ℕ` is the number of qubits (`TC.Dat k = Fin k → Fin 2`, nonempty for all `k`, card `2^k`,
  `N = 4^k`).  `m : ℕ` is the number of earlier `C`-tagged inputs (`m = 0` allowed).
* `E₀ᵀ` acts on the second center leg `B` (`I_s`), while the first center leg `A` (`R`) and the
  outward joint list `ι → A × B` are spectators under `liftLegB` and `liftLegBSym`.
* The operator `V = insertVE ι (A × B) _` maps `HoleIdx → FullIdx`; `Vᴴ` maps `FullIdx → HoleIdx`
  (matching `braPair` in `LAppTestsLow`).  The sector projection `Q_a` on `FullIdx` satisfies
  `Q_a V = Q_a V P_a` (adjoint of `insertVE_conjTranspose_mapsTo`).
* Loewner order `open scoped MatrixOrder`; L2 operator norm `open scoped Matrix.Norms.L2Operator`.

## Proof routes

* `tpCoordLens_lawful`, `tpCoordLens_indep`, `retRegs`: direct from `QIT.tensorPowerEquiv`,
  `Function.update_idem`, `Function.update_eq_self`, `Function.update_comm`, and
  `TC.Lens.indep_empty` / `TC.Lens.indep_fst_snd`.
* `retRegs_Ssum`, `retRegs_ptAt_out`: entrywise from `TC.Regs.bellAt`, `LC.bellProj_apply`,
  `siteOp_apply`, `bellSites`, and `TC.Regs.ptAt` (since `(retRegs k m).lens .out` is total).
* `retTransferSites_bounds`, `norm_retTransferSites_sub_inv_le`: apply `transfer_bounds` and
  `norm_transferWeight_sub_le` (`LAppTransfer`) to `retRegs k m`, `Y = .out`,
  `P = Finset.univ.image TC.Addr.slotIn`, using `retRegs_Ssum` and `retRegs_ptAt_out`.
* `symExtComp_retDenomSites`: `symExtComp_add`, `symExtComp_one`, `symExtComp_smul`,
  `symExtComp_partialTransposeA`, `symExtComp_bellSites`, `gaussT_one_add_smul`
  (`gaussTIntegrable_gaussY`), `gaussT_Y`.  For `symExtComp_retDenomSites_inv`, apply
  `symExtComp_inv` with `(posDef_of_scalar_le one_pos h1).isUnit` from `one_le_transferDenom`.
* `norm_R_sub_Tinv_le`: rewrite via `symExtComp_retDenomSites_inv` and `← symExtComp_sub`, then
  apply `norm_symExtComp_le` and `norm_retTransferSites_sub_inv_le`.
* `one_sub_Rs_sq_le`: write `X = 1 - A⁻¹`, `Y = A⁻¹ - R` with `A = gaussT m (gaussH lam)` and
  `R = symExtComp (retTransferSites k m lam)`.  Both `X, Y` are Hermitian, so
  `(1 - R)² = (X + Y)² ≤ 2 X² + 2 Y²` (difference `(X - Y)² ⪰ 0`).  Since `A ≥ 1`, `0 ≤ X ≤ 1`,
  hence `X² ≤ X = gaussT m (1 - H⁻¹) + (gaussT m H⁻¹ - A⁻¹) ≤ gaussT m (1 - H⁻¹) + (lam / 2) • 1`
  by `gaussT_inv_sub_inv_one_add_smul` (with `hvar := (gaussT_Y_sq m).le`, `gaussY_posSemidef`,
  `gaussTIntegrable_gaussY`, `gaussTIntegrable_gaussY_sq`).  By `norm_R_sub_Tinv_le`,
  `Y² ≤ lam² • 1`.  Combine.  (`one_sub_Rs_sq_le_three`: `lam² ≤ lam` for `0 ≤ lam ≤ 1`.)
* `first_term_gauss_le`: for each `g`, `X g = E₀ᵀ (1 - H(g)⁻¹) (E₀ᵀ)ᴴ` satisfies `0 ≤ X g ≤ 1`
  (since `‖E₀ᵀ‖ = ‖E₀‖ ≤ 1` and `0 ≤ 1 - H(g)⁻¹ ≤ 1`) and
  `(X g).trace.re ≤ (1 - H(g)⁻¹).trace.re ≤ lam * (gaussY g).trace.re` (from cyclicity of trace
  with `(E₀ᵀ)ᴴ E₀ᵀ ≤ 1`, and `lam • Y - (1 - (1 + lam • Y)⁻¹) = (lam • Y)(1 + lam • Y)⁻¹(lam • Y) ≥ 0`).
  Apply `hPB.leg_snd_le` pointwise with `c = 1` and `F g = vecMulVec (gaussQ m g) (star (gaussQ m g))`,
  take quadratic forms and integrate against `cgaussPi (B × B)`, then evaluate
  `gaussTs m (fun g => lam * (gaussY g).trace / |B| + a / (|A| |B|))` via `gaussTs_trace_gaussD`.
* `first_term_tensor_le`: conjugate `one_sub_Rs_sq_le` by `E₀ᵀ ⊗ₖ 1` (`TC.conjTranspose_mul_mul_le`,
  `gaussT_const_mul`, `gaussT_mul_const`, `E₀ᵀ (E₀ᵀ)ᴴ ≤ 1`), lift via `liftLegBSym`, conjugate by
  `P_a' V'ᴴ` and `V' P_a'`, apply `first_term_gauss_le` and `hPB.sectorProj_mul_gram_mul_sectorProj_le`,
  then transfer back through `symExtComp_center_mul` and `symExtComp_le_symExtComp_iff` (FL12,
  reindexing `FullIdx ι (A × B) ≃ (A × (ι → A × B)) × B`).
* `norm_first_term_tensor_sq_le`: let `M = Vᴴ * liftLegB (E₀ᵀ (1 - R)) * Q_a`.  Since `Q_a`
  commutes with `liftLegB` and `Vᴴ * Q_a = P_a * Vᴴ * Q_a` (adjoint of
  `insertVE_conjTranspose_mapsTo`), `M * Mᴴ = P_a * Vᴴ * Q_a * X * Q_a * V * P_a ≤ P_a * Vᴴ * X * V * P_a`
  for the PSD `X = liftLegB (E₀ᵀ (1 - R)² (E₀ᵀ)ᴴ)` commuting with `Q_a`.  Apply
  `first_term_tensor_le` and `P_a ≤ 1`, then `‖M‖² = ‖M * Mᴴ‖ ≤ K`.

Private helpers go in the namespace `Indefinite.LApp.LAppFirstTermAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Tensor-power return register model (`[L18]` (1)–(2)) -/

section TensorModel

/-- Coordinate lens extracting the `i`-th site of `TensorPower (TC.Dat k) m`. -/
def tpCoordLens (k m : ℕ) (i : Fin m) : TC.Lens (TensorPower (TC.Dat k) m) (TC.Dat k) where
  get w := some (QIT.tensorPowerEquiv m w i)
  set w v := (QIT.tensorPowerEquiv m).symm (Function.update (QIT.tensorPowerEquiv m w) i v)

theorem tpCoordLens_lawful (k m : ℕ) (i : Fin m) : (tpCoordLens k m i).Lawful where
  get_set w v := by simp [tpCoordLens]
  set_set w v v' := by simp [tpCoordLens]
  set_get w v h := by
    simp only [tpCoordLens, Option.some.injEq] at h ⊢
    subst h
    simp
  set_of_get_eq_none w v h := by simp [tpCoordLens] at h

theorem tpCoordLens_indep (k m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    (tpCoordLens k m i).Indep (tpCoordLens k m j) where
  get_left_set_right w v := by simp [tpCoordLens, hij]
  get_right_set_left w v := by simp [tpCoordLens, hij.symm]
  set_comm w v v' := by
    simp only [tpCoordLens, Equiv.apply_symm_apply]
    congr 1
    exact Function.update_comm hij.symm v' v (QIT.tensorPowerEquiv m w)

/-- Register layout on `TC.Dat k × TensorPower (TC.Dat k) m`: center `I_s` at `.out` and the `m`
earlier inputs `I_i` at `.slotIn i`. -/
def retRegs (k m : ℕ) : TC.Regs (TC.Dat k × TensorPower (TC.Dat k) m) m k where
  lens
    | .out => (TC.Lens.whole (V := TC.Dat k)).fst
    | .ref => TC.Lens.empty
    | .slotIn i => (tpCoordLens k m i).snd
    | .slotOut _ => TC.Lens.empty
  lawful
    | .out => TC.Lens.Lawful.whole.fst
    | .ref => TC.Lens.Lawful.empty
    | .slotIn i => (tpCoordLens_lawful k m i).snd
    | .slotOut _ => TC.Lens.Lawful.empty
  indep a b hab := by
    cases a <;> cases b
    · exact absurd rfl hab
    · exact (TC.Lens.indep_empty _).symm
    · exact TC.Lens.indep_fst_snd _ _
    · exact (TC.Lens.indep_empty _).symm
    · exact TC.Lens.indep_empty _
    · exact absurd rfl hab
    · exact TC.Lens.indep_empty _
    · exact TC.Lens.indep_empty _
    · exact (TC.Lens.indep_fst_snd _ _).symm
    · exact (TC.Lens.indep_empty _).symm
    · exact (tpCoordLens_indep k m (fun h => hab (by rw [h]))).snd
    · exact (TC.Lens.indep_empty _).symm
    · exact TC.Lens.indep_empty _
    · exact TC.Lens.indep_empty _
    · exact TC.Lens.indep_empty _
    · exact TC.Lens.indep_empty _

/-- Resolvent `K = (1 + λ ∑_{i < m} Φ_{c, i})⁻¹` on `TC.Dat k × TensorPower (TC.Dat k) m`. -/
def retResolventSites (k m : ℕ) (lam : ℝ) :
    CMatrix (TC.Dat k × TensorPower (TC.Dat k) m) :=
  (1 + (lam : ℂ) • bellSites (c := TC.Dat k) m)⁻¹

/-- Transferred weight `R = K^{T_c}` on `TC.Dat k × TensorPower (TC.Dat k) m` (`[L18]` (1)). -/
def retTransferSites (k m : ℕ) (lam : ℝ) :
    CMatrix (TC.Dat k × TensorPower (TC.Dat k) m) :=
  QIT.partialTransposeA (retResolventSites k m lam)

/-- Denominator `1 + λ (1 + S^{T_c})` of `eq:transfer` on `TC.Dat k × TensorPower (TC.Dat k) m`. -/
def retDenomSites (k m : ℕ) (lam : ℝ) :
    CMatrix (TC.Dat k × TensorPower (TC.Dat k) m) :=
  1 + (lam : ℂ) • (1 + QIT.partialTransposeA (bellSites (c := TC.Dat k) m))

/-- The integrand `H(g) = 1 + λ Y(g)` of `[L18]` (`weights.tex` line 143). -/
def gaussH {B : Type*} [Fintype B] [DecidableEq B] (lam : ℝ) (g : B × B → ℂ) : CMatrix B :=
  1 + (lam : ℂ) • gaussY (c := B) g

namespace LAppFirstTermAux

private theorem tpCoordLens_get_eq {k m : ℕ} (i : Fin m) (w : TensorPower (TC.Dat k) m) :
    (tpCoordLens k m i).get w = some (QIT.tensorPowerEquiv m w i) := rfl

private theorem tpCoordLens_set_eq {k m : ℕ} (i : Fin m) (w : TensorPower (TC.Dat k) m)
    (v : TC.Dat k) :
    (tpCoordLens k m i).set w v =
      (QIT.tensorPowerEquiv m).symm (Function.update (QIT.tensorPowerEquiv m w) i v) := rfl

private theorem retRegs_bellAt_apply (k m : ℕ) (i : Fin m)
    (x₁ x₂ : TC.Dat k) (w₁ w₂ : TensorPower (TC.Dat k) m) :
    (retRegs k m).bellAt .out (.slotIn i) (x₁, w₁) (x₂, w₂) =
      (Fintype.card (TC.Dat k) : ℂ)⁻¹ *
        if (∀ s, s ≠ i → QIT.tensorPowerEquiv m w₁ s = QIT.tensorPowerEquiv m w₂ s) ∧
            x₁ = QIT.tensorPowerEquiv m w₁ i ∧ x₂ = QIT.tensorPowerEquiv m w₂ i then 1 else 0 := by
  have hlink : (((retRegs k m).lens .out).pair ((retRegs k m).lens (.slotIn i))).link
        (x₁, w₁) (x₂, w₂) =
      if ∀ s, s ≠ i → QIT.tensorPowerEquiv m w₁ s = QIT.tensorPowerEquiv m w₂ s then
        some ((x₁, QIT.tensorPowerEquiv m w₁ i), (x₂, QIT.tensorPowerEquiv m w₂ i))
      else none := by
    rw [TC.Lens.link]
    have hget : ∀ (x : TC.Dat k) (w : TensorPower (TC.Dat k) m),
        (((retRegs k m).lens .out).pair ((retRegs k m).lens (.slotIn i))).get (x, w) =
          some (x, QIT.tensorPowerEquiv m w i) := by
      intro x w; rfl
    have hset : (((retRegs k m).lens .out).pair ((retRegs k m).lens (.slotIn i))).set
          (x₁, w₁) (x₂, QIT.tensorPowerEquiv m w₂ i) =
        (x₂, (QIT.tensorPowerEquiv m).symm
          (Function.update (QIT.tensorPowerEquiv m w₁) i (QIT.tensorPowerEquiv m w₂ i))) := by
      rfl
    rw [hget, hget]
    simp only [hset]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h s hs
      have h2 := congrFun (congrArg (QIT.tensorPowerEquiv m) (congrArg Prod.snd h)) s
      simpa [Function.update_of_ne hs] using h2
    · intro h
      refine Prod.ext rfl ((QIT.tensorPowerEquiv m).injective (funext fun s => ?_))
      rw [Equiv.apply_symm_apply]
      by_cases hs : s = i
      · subst hs; simp
      · simp [Function.update_of_ne hs, h s hs]
  rw [TC.Regs.bellAt, TC.Regs.op2_apply, hlink]
  by_cases hrest : ∀ s, s ≠ i → QIT.tensorPowerEquiv m w₁ s = QIT.tensorPowerEquiv m w₂ s
  · rw [if_pos hrest, Option.elim_some, LC.bellProj_apply]
    have hiff : (∀ (s : Fin m), s ≠ i → QIT.tensorPowerEquiv m w₁ s = QIT.tensorPowerEquiv m w₂ s) ∧
        x₁ = QIT.tensorPowerEquiv m w₁ i ∧ x₂ = QIT.tensorPowerEquiv m w₂ i ↔
        x₁ = QIT.tensorPowerEquiv m w₁ i ∧ x₂ = QIT.tensorPowerEquiv m w₂ i :=
      ⟨fun h => h.2, fun h => ⟨hrest, h⟩⟩
    rw [if_congr hiff rfl rfl]
    by_cases h1 : x₁ = QIT.tensorPowerEquiv m w₁ i <;>
      by_cases h2 : x₂ = QIT.tensorPowerEquiv m w₂ i <;> simp [h1, h2]
  · simp [hrest]

private theorem norm_transpose_le {B : Type*} [Fintype B] [DecidableEq B] (E₀ : Matrix B B ℂ) :
    ‖E₀ᵀ‖ ≤ ‖E₀‖ := by
  refine TC.norm_le_of_sum_norm_sq_le (norm_nonneg E₀) fun v => ?_
  have h1 : ∀ i : B, ‖(E₀ᵀ *ᵥ v) i‖ = ‖(E₀ᴴ *ᵥ star v) i‖ := by
    intro i
    have heq : (E₀ᵀ *ᵥ v) i = star ((E₀ᴴ *ᵥ star v) i) := by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        star_sum, star_mul']
    rw [heq, norm_star]
  have h2 : ∑ i, ‖(E₀ᵀ *ᵥ v) i‖ ^ 2 = ∑ i, ‖(E₀ᴴ *ᵥ star v) i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [h1 i]
  have h3 : ∑ i, ‖star v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, norm_star]
  calc ∑ i, ‖(E₀ᵀ *ᵥ v) i‖ ^ 2
      = ∑ i, ‖(E₀ᴴ *ᵥ star v) i‖ ^ 2 := h2
    _ ≤ ‖E₀ᴴ‖ ^ 2 * ∑ i, ‖star v i‖ ^ 2 := TC.sum_norm_sq_mulVec_le E₀ᴴ (star v)
    _ = ‖E₀‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, h3]

private theorem posSemidef_sub_inv_of_scalar_le {B : Type*} [Fintype B] [DecidableEq B]
    {Y : Matrix B B ℂ} (hY : Y.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ (1 : Matrix B B ℂ) - (1 + (lam : ℂ) • Y)⁻¹ ∧
      (1 : Matrix B B ℂ) - (1 + (lam : ℂ) • Y)⁻¹ ≤ 1 ∧
      (1 : Matrix B B ℂ) - (1 + (lam : ℂ) • Y)⁻¹ ≤ (lam : ℂ) • Y := by
  have hH1 : ((1 : ℝ) : ℂ) • (1 : Matrix B B ℂ) ≤ 1 + (lam : ℂ) • Y := by
    rw [Complex.ofReal_one, one_smul]
    exact le_add_of_nonneg_right (hY.smul (Complex.zero_le_real.mpr hlam)).nonneg
  have hpd := posDef_of_scalar_le one_pos hH1
  have hdet : IsUnit (1 + (lam : ℂ) • Y).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hinv_le : (1 + (lam : ℂ) • Y)⁻¹ ≤ 1 := by
    have h := LC.inv_le_of_scalar_le one_pos hH1
    simpa only [inv_one, Complex.ofReal_one, one_smul] using h
  have hinv_0 : 0 ≤ (1 + (lam : ℂ) • Y)⁻¹ := hpd.inv.posSemidef.nonneg
  refine ⟨sub_nonneg.mpr hinv_le, sub_le_self 1 hinv_0, ?_⟩
  rw [Matrix.le_iff]
  set A : Matrix B B ℂ := (lam : ℂ) • Y
  have hA0 : A.PosSemidef := hY.smul (Complex.zero_le_real.mpr hlam)
  have hAh : Aᴴ = A := hA0.isHermitian.eq
  have h1A : (1 + A) * (1 + A)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + A) hdet
  have hcomm : Commute A (1 + A)⁻¹ :=
    commute_nonsing_inv ((Commute.one_right A).add_right (Commute.refl A))
  have hsub : A - (1 - (1 + A)⁻¹) = A * (1 + A)⁻¹ * A := by
    have h1 : 1 - (1 + A)⁻¹ = A * (1 + A)⁻¹ := by
      calc 1 - (1 + A)⁻¹
          = (1 + A) * (1 + A)⁻¹ - (1 + A)⁻¹ := by rw [h1A]
        _ = (1 + A - 1) * (1 + A)⁻¹ := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = A * (1 + A)⁻¹ := by rw [add_sub_cancel_left]
    rw [h1]
    calc A - A * (1 + A)⁻¹
        = A * (1 - (1 + A)⁻¹) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = A * (A * (1 + A)⁻¹) := by rw [h1]
      _ = A * ((1 + A)⁻¹ * A) := by rw [hcomm.eq]
      _ = A * (1 + A)⁻¹ * A := by rw [← Matrix.mul_assoc]
  rw [hsub, show A * (1 + A)⁻¹ * A = Aᴴ * (1 + A)⁻¹ * A by rw [hAh]]
  exact hpd.inv.posSemidef.conjTranspose_mul_mul_same A

private theorem trace_conj_le_of_le_one {B : Type*} [Fintype B] [DecidableEq B]
    {P E : Matrix B B ℂ} (hP : P.PosSemidef) (hE : Eᴴ * E ≤ 1) :
    (E * P * Eᴴ).trace.re ≤ P.trace.re := by
  let R := psdSqrt P
  have hRh : Rᴴ = R := (psdSqrt_pos P).isHermitian.eq
  have hRR : R * Rᴴ = P := by rw [hRh]; exact psdSqrt_mul_self_of_posSemidef hP
  have hsub : (1 - Eᴴ * E).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hE)
  have htr : ((1 - Eᴴ * E) * P).trace.re ≥ 0 := by
    rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Rᴴ]
    have hpsd := hsub.mul_mul_conjTranspose_same Rᴴ
    rw [Matrix.conjTranspose_conjTranspose] at hpsd
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      simpa only [Matrix.diag_apply, Matrix.mul_assoc] using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
  have heq : (E * P * Eᴴ).trace = (Eᴴ * E * P).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [heq]
  have hdiff : ((1 - Eᴴ * E) * P).trace.re = P.trace.re - (Eᴴ * E * P).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  linarith

private theorem isHermitian_sq_le_of_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℂ} (hY : Y.IsHermitian) {r : ℝ} (hr : 0 ≤ r) (hnorm : ‖Y‖ ≤ r) :
    Y ^ 2 ≤ ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have hY2h : (Y ^ 2).IsHermitian := by
    change (Y ^ 2)ᴴ = Y ^ 2; rw [sq, Matrix.conjTranspose_mul, hY.eq]
  have hY2n : ‖Y ^ 2‖ ≤ r ^ 2 := by
    calc ‖Y ^ 2‖ = ‖Y * Y‖ := by rw [sq]
      _ ≤ ‖Y‖ * ‖Y‖ := Matrix.l2_opNorm_mul Y Y
      _ ≤ r * r := mul_le_mul hnorm hnorm (norm_nonneg Y) hr
      _ = r ^ 2 := (sq r).symm
  refine (LAppLegAux.isHermitian_le_norm_smul_one hY2h).trans ?_
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hY2n))

private theorem add_sq_le_two_mul_sq_add {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X + Y) ^ 2 ≤ (2 : ℂ) • X ^ 2 + (2 : ℂ) • Y ^ 2 := by
  rw [Matrix.le_iff]
  have heq : (2 : ℂ) • X ^ 2 + (2 : ℂ) • Y ^ 2 - (X + Y) ^ 2 = (X - Y)ᴴ * (X - Y) := by
    rw [Matrix.conjTranspose_sub, hX.eq, hY.eq, sq, sq, sq]
    rw [two_smul, two_smul]
    noncomm_ring
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem gaussTIntegrable_const_mul_mul_const {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] {m : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable m f) (A B : Matrix Z Z ℂ) :
    GaussTIntegrable m (fun g => A * f g * B) := by
  intro i j p p'
  have heq : (fun g => (A * f g * B) i j * (gaussQ m g p * starRingEnd ℂ (gaussQ m g p'))) =
      fun g => ∑ x : Z, ∑ y : Z, (A i x * B y j) *
        (f g x y * (gaussQ m g p * starRingEnd ℂ (gaussQ m g p'))) := by
    funext g
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [heq]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun x _ =>
    MeasureTheory.integrable_finsetSum Finset.univ fun y _ => (hf x y p p').const_mul _

private theorem gaussTIntegrable_one_sub {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] {m : ℕ} {f : (ι → ℂ) → Matrix Z Z ℂ}
    (hf : GaussTIntegrable m f) :
    GaussTIntegrable m (fun g => (1 : Matrix Z Z ℂ) - f g) := by
  intro i j p p'
  have h1 := gaussTIntegrable_const (ι := ι) m (1 : Matrix Z Z ℂ) i j p p'
  have h2 := hf i j p p'
  have heq : (fun g => ((1 : Matrix Z Z ℂ) - f g) i j *
        (gaussQ m g p * starRingEnd ℂ (gaussQ m g p'))) =
      fun g => (1 : Matrix Z Z ℂ) i j * (gaussQ m g p * starRingEnd ℂ (gaussQ m g p')) -
        f g i j * (gaussQ m g p * starRingEnd ℂ (gaussQ m g p')) := by
    funext g; simp [sub_mul]
  rw [heq]
  exact h1.sub h2

private theorem continuous_gaussY_apply {B : Type*} [Fintype B] [DecidableEq B] (i j : B) :
    Continuous (fun g : B × B → ℂ => gaussY g i j) := by
  have heq : (fun g : B × B → ℂ => gaussY g i j) =
      fun g => (Fintype.card B : ℂ)⁻¹ * ∑ α : B, g (i, α) * starRingEnd ℂ (g (j, α)) := by
    funext g; rw [gaussY_apply, gaussD_apply]
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum _ fun α _ =>
    (continuous_apply (i, α)).mul (Complex.continuous_conj.comp (continuous_apply (j, α))))

private theorem scalar_smul_one_le_one {B : Type*} [Fintype B] [DecidableEq B]
    {r : ℝ} (hr : r ≤ 1) :
    ((r : ℝ) : ℂ) • (1 : Matrix B B ℂ) ≤ 1 := by
  rw [Matrix.le_iff]
  have heq : (1 : Matrix B B ℂ) - ((r : ℝ) : ℂ) • (1 : Matrix B B ℂ) =
      ((1 - r : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [heq]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hr))

private theorem half_smul_one_le_gaussH {B : Type*} [Fintype B] [DecidableEq B]
    {lam : ℝ} (hlam : 0 ≤ lam) (g : B × B → ℂ) :
    ((1 / 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ) ≤ gaussH lam g :=
  (scalar_smul_one_le_one (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
    (le_add_of_nonneg_right ((gaussY_posSemidef g).smul (Complex.zero_le_real.mpr hlam)).nonneg)

private theorem aesm_gaussH_apply {B : Type*} [Fintype B] [DecidableEq B] (lam : ℝ) (z z' : B) :
    MeasureTheory.AEStronglyMeasurable (fun g : B × B → ℂ => gaussH lam g z z')
      (cgaussPi (B × B)) := by
  have h : (fun g : B × B → ℂ => gaussH lam g z z') =
      fun g => (1 : Matrix B B ℂ) z z' + (lam : ℂ) * gaussY g z z' := by
    funext g; simp [gaussH]
  rw [h]
  exact MeasureTheory.aestronglyMeasurable_const.add
    ((continuous_gaussY_apply z z').aestronglyMeasurable.const_mul _)

private theorem mul_conjTranspose_le_one_of_norm_le_one {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : ‖M‖ ≤ 1) : M * Mᴴ ≤ 1 := by
  have hnorm : ‖M * Mᴴ‖ ≤ 1 := by
    calc ‖M * Mᴴ‖ ≤ ‖M‖ * ‖Mᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖M‖ * ‖M‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 * 1 := mul_le_mul hM hM (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact (LAppLegAux.isHermitian_le_norm_smul_one
    (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian).trans
    (scalar_smul_one_le_one hnorm)

private theorem conjTranspose_mul_le_one_of_norm_le_one {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : ‖M‖ ≤ 1) : Mᴴ * M ≤ 1 := by
  have h := mul_conjTranspose_le_one_of_norm_le_one (M := Mᴴ)
    (by rwa [Matrix.l2_opNorm_conjTranspose])
  rwa [Matrix.conjTranspose_conjTranspose] at h

private theorem gaussTsIntegrable_trace_gaussD {B : Type*} [Fintype B] [DecidableEq B] (m : ℕ) :
    GaussTsIntegrable m (fun g : B × B → ℂ => (gaussD g).trace) := by
  intro p p'
  have heq : (fun g : B × B → ℂ => (gaussD g).trace *
        (gaussQ m g p * starRingEnd ℂ (gaussQ m g p'))) =
      fun g => ∑ i : B, gaussD g i i * (gaussQ m g p * starRingEnd ℂ (gaussQ m g p')) := by
    funext g; simp [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  rw [heq]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
    gaussTsIntegrable_gaussD_apply m i i p p'

private theorem nullProj_eq_of_isHermitian_idem {α : Type*} [Fintype α] [DecidableEq α]
    {A Q : CMatrix α} (hA : A.IsHermitian) (hQh : Q.IsHermitian) (hQp : Q * Q = Q)
    (hiff : ∀ v : α → ℂ, Q *ᵥ v = v ↔ A *ᵥ v = 0) :
    nullProj A = Q := by
  have hPQ : Q * nullProj A = nullProj A := Matrix.ext_of_mulVec_single fun i => by
    have hfix : A *ᵥ (nullProj A *ᵥ Pi.single i 1) = 0 := by
      rw [Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec]
    simpa [Matrix.mulVec_mulVec] using (hiff _).mpr hfix
  have hQP : nullProj A * Q = Q := Matrix.ext_of_mulVec_single fun i => by
    have hfix : Q *ᵥ (Q *ᵥ Pi.single i 1) = Q *ᵥ Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hQp]
    have hA0 : A *ᵥ (Q *ᵥ Pi.single i 1) = 0 := (hiff _).mp hfix
    simpa [Matrix.mulVec_mulVec] using (nullProj_mulVec_eq_self_iff hA _).mpr hA0
  have hPQ' := congrArg Matrix.conjTranspose hPQ
  rw [Matrix.conjTranspose_mul, (nullProj_isHermitian A).eq, hQh.eq] at hPQ'
  rw [← hPQ', hQP]

private theorem nullProj_one_kron {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix β} (hA : A.IsHermitian) :
    nullProj ((1 : CMatrix α) ⊗ₖ A) = (1 : CMatrix α) ⊗ₖ nullProj A := by
  have hslice : ∀ (M : CMatrix β) (v : α × β → ℂ) (x : α) (y : β),
      (((1 : CMatrix α) ⊗ₖ M) *ᵥ v) (x, y) = (M *ᵥ fun y' => v (x, y')) y := by
    intro M v x y
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct]
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.kroneckerMap_apply, hx'.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  refine nullProj_eq_of_isHermitian_idem
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq])
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (nullProj_isHermitian A).eq])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, nullProj_mul_self])
    fun v => ⟨fun hv => funext fun ⟨x, y⟩ => by
        have hx : nullProj A *ᵥ (fun y' => v (x, y')) = fun y' => v (x, y') := funext fun y' => by
          simpa [hslice] using congrFun hv (x, y')
        rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mp hx]; rfl,
      fun hv => funext fun ⟨x, y⟩ => by
        have hx : A *ᵥ (fun y' => v (x, y')) = 0 := funext fun y' => by
          simpa [hslice] using congrFun hv (x, y')
        rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mpr hx]⟩

private theorem nullProj_kron_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix α} (hA : A.IsHermitian) :
    nullProj (A ⊗ₖ (1 : CMatrix β)) = nullProj A ⊗ₖ (1 : CMatrix β) := by
  have hslice : ∀ (M : CMatrix α) (v : α × β → ℂ) (x : α) (y : β),
      ((M ⊗ₖ (1 : CMatrix β)) *ᵥ v) (x, y) = (M *ᵥ fun x' => v (x', y)) x := by
    intro M v x y
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun x' _ => Finset.sum_eq_single y (fun y' _ hy' => by
      simp [Matrix.kroneckerMap_apply, hy'.symm])
      (fun h => absurd (Finset.mem_univ y) h)]
    simp [Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct]
  refine nullProj_eq_of_isHermitian_idem
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA.eq])
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (nullProj_isHermitian A).eq])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, nullProj_mul_self])
    fun v => ⟨fun hv => funext fun ⟨x, y⟩ => by
        have hy : nullProj A *ᵥ (fun x' => v (x', y)) = fun x' => v (x', y) := funext fun x' => by
          simpa [hslice] using congrFun hv (x', y)
        rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mp hy]; rfl,
      fun hv => funext fun ⟨x, y⟩ => by
        have hy : A *ᵥ (fun x' => v (x', y)) = 0 := funext fun x' => by
          simpa [hslice] using congrFun hv (x', y)
        rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mpr hy]⟩

private theorem fullSitesE_sectorProj_eq_kron {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (t : Bool) (a : ℕ) (S : Finset ι) :
    (fullSitesE ι V E).sectorProj t a S =
      ((1 : Matrix V V ℂ) ⊗ₖ (SiteFamily.tensor ι V).sectorProj t a S) ⊗ₖ (1 : Matrix E E ℂ) := by
  have hN : (fullSitesE ι V E).Nsym t (a + 1) S =
      ((1 : Matrix V V ℂ) ⊗ₖ (SiteFamily.tensor ι V).Nsym t (a + 1) S) ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def]
    have hRHS : ((1 : Matrix V V ℂ) ⊗ₖ ∑ T ∈ S.powersetCard (a + 1), (SiteFamily.tensor ι V).symProjAt t T) ⊗ₖ
        (1 : Matrix E E ℂ) =
        ∑ T ∈ S.powersetCard (a + 1),
          ((1 : Matrix V V ℂ) ⊗ₖ (SiteFamily.tensor ι V).symProjAt t T) ⊗ₖ (1 : Matrix E E ℂ) := by
      ext ⟨⟨v₁, x₁⟩, e₁⟩ ⟨⟨v₂, x₂⟩, e₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hRHS]
    refine Finset.sum_congr rfl fun T _ => ?_
    ext ⟨⟨v₁, x₁⟩, e₁⟩ ⟨⟨v₂, x₂⟩, e₂⟩
    simp only [SiteFamily.symProjAt, TC.Lens.op_apply, Matrix.kroneckerMap_apply]
    have hget : ∀ (v : V) (x : ι → V) (e : E),
        ((fullSitesE ι V E).lensOn T).get ((v, x), e) = ((SiteFamily.tensor ι V).lensOn T).get x :=
      fun _ _ _ => rfl
    have hset : ∀ (v : V) (x : ι → V) (e : E) (g : T → V),
        ((fullSitesE ι V E).lensOn T).set ((v, x), e) g =
          ((v, ((SiteFamily.tensor ι V).lensOn T).set x g), e) := by
      intro v x e g
      have hwrite : ∀ (l : List T) (x' : ι → V),
          l.foldr (fun (i : T) q => ((fullSitesE ι V E).lens i.1).set q (g i)) ((v, x'), e) =
            ((v, l.foldr (fun (i : T) y => ((SiteFamily.tensor ι V).lens i.1).set y (g i)) x'), e) := by
        intro l x'; induction l with
        | nil => rfl
        | cons i tl ih => simp only [List.foldr_cons, ih]; rfl
      simp only [SiteFamily.lensOn, SiteFamily.writeOn]
      have hcond : (∀ i : T, (((fullSitesE ι V E).lens i.1).get ((v, x), e)).isSome = true) ↔
          (∀ i : T, (((SiteFamily.tensor ι V).lens i.1).get x).isSome = true) := Iff.rfl
      by_cases hc : ∀ i : T, (((SiteFamily.tensor ι V).lens i.1).get x).isSome = true
      · rw [if_pos (hcond.mpr hc), if_pos hc]; exact hwrite T.attach.toList x
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    have hlink : ((fullSitesE ι V E).lensOn T).link ((v₁, x₁), e₁) ((v₂, x₂), e₂) =
        if v₁ = v₂ ∧ e₁ = e₂ then ((SiteFamily.tensor ι V).lensOn T).link x₁ x₂ else none := by
      simp only [TC.Lens.link, hget]
      cases ((SiteFamily.tensor ι V).lensOn T).get x₁ <;>
        cases ((SiteFamily.tensor ι V).lensOn T).get x₂ <;> simp
      rename_i g₁ g₂
      rw [hset]
      by_cases hve : v₁ = v₂ ∧ e₁ = e₂
      · rcases hve with ⟨rfl, rfl⟩; simp
      · simp only [hve, if_false, ite_eq_right_iff]
        intro heq; exact absurd ⟨congrArg (fun p => p.1.1) heq, congrArg Prod.snd heq⟩ hve
    rw [hlink]
    by_cases hv : v₁ = v₂ <;> by_cases he : e₁ = e₂ <;> simp [hv, he, Matrix.one_apply]
  have hNh := (SiteFamily.tensor ι V).Nsym_isHermitian t (a + 1) S
  have hNh1 : ((1 : Matrix V V ℂ) ⊗ₖ (SiteFamily.tensor ι V).Nsym t (a + 1) S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hNh.eq]
  rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def, hN, nullProj_kron_one hNh1,
    nullProj_one_kron hNh]

private theorem holeSitesE_Nsym_eq_kron {ι V F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (t : Bool) (a : ℕ) (S : Finset ι) :
    (holeSitesE ι V F).Nsym t (a + 1) S =
      (Matrix.of fun (p q : HoleIdx ι V) =>
        (holeSitesE ι V Unit).Nsym t (a + 1) S (p, ()) (q, ())) ⊗ₖ (1 : Matrix F F ℂ) := by
  rw [SiteFamily.Nsym_def]
  have hRHS : (Matrix.of fun (p q : HoleIdx ι V) =>
        (holeSitesE ι V Unit).Nsym t (a + 1) S (p, ()) (q, ())) ⊗ₖ (1 : Matrix F F ℂ) =
      ∑ T ∈ S.powersetCard (a + 1),
        (Matrix.of fun p q => (holeSitesE ι V Unit).symProjAt t T (p, ()) (q, ())) ⊗ₖ
          (1 : Matrix F F ℂ) := by
    ext ⟨h₁, f₁⟩ ⟨h₂, f₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, SiteFamily.Nsym_def,
      Matrix.sum_apply, Finset.sum_mul]
  rw [hRHS]
  refine Finset.sum_congr rfl fun T _ => ?_
  ext ⟨h₁, f₁⟩ ⟨h₂, f₂⟩
  simp only [SiteFamily.symProjAt, TC.Lens.op_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply]
  have hget : ∀ (h : HoleIdx ι V) (f : F),
      ((holeSitesE ι V F).lensOn T).get (h, f) =
        ((holeSitesE ι V Unit).lensOn T).get (h, ()) := fun _ _ => rfl
  have hset : ∀ (h : HoleIdx ι V) (f : F) (g : T → V),
      ((holeSitesE ι V F).lensOn T).set (h, f) g =
        ((((holeSitesE ι V Unit).lensOn T).set (h, ()) g).1, f) := by
    intro h f g
    have hwrite : ∀ (l : List T) (h' : HoleIdx ι V),
        l.foldr (fun (i : T) q => ((holeSitesE ι V F).lens i.1).set q (g i)) (h', f) =
          ((l.foldr (fun (i : T) q => ((holeSitesE ι V Unit).lens i.1).set q (g i))
            (h', ())).1, f) := by
      intro l h'; induction l with
      | nil => rfl
      | cons i tl ih => simp only [List.foldr_cons, ih]; rfl
    simp only [SiteFamily.lensOn, SiteFamily.writeOn]
    have hcond : (∀ i : T, (((holeSitesE ι V F).lens i.1).get (h, f)).isSome = true) ↔
        (∀ i : T, (((holeSitesE ι V Unit).lens i.1).get (h, ())).isSome = true) := Iff.rfl
    by_cases hc : ∀ i : T, (((holeSitesE ι V Unit).lens i.1).get (h, ())).isSome = true
    · rw [if_pos (hcond.mpr hc), if_pos hc]; exact hwrite T.attach.toList h
    · rw [if_neg (mt hcond.mp hc), if_neg hc]
  have hlink : ((holeSitesE ι V F).lensOn T).link (h₁, f₁) (h₂, f₂) =
      if f₁ = f₂ then ((holeSitesE ι V Unit).lensOn T).link (h₁, ()) (h₂, ()) else none := by
    simp only [TC.Lens.link, hget]
    cases ((holeSitesE ι V Unit).lensOn T).get (h₁, ()) <;>
      cases ((holeSitesE ι V Unit).lensOn T).get (h₂, ()) <;> simp
    rename_i g₁ g₂
    rw [hset]
    by_cases hf : f₁ = f₂
    · subst hf; simp only [if_true, Prod.mk.injEq, and_true]
      refine if_congr ⟨fun h => Prod.ext h rfl, fun h => congrArg Prod.fst h⟩ rfl rfl
    · simp [hf]
  rw [hlink]
  by_cases hf : f₁ = f₂ <;> simp [hf]

private theorem holeSitesE_sectorProj_eq_kron {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (t : Bool) (a : ℕ) (S : Finset ι) :
    (holeSitesE ι V E).sectorProj t a S =
      (Matrix.of fun (p q : HoleIdx ι V) =>
        (holeSitesE ι V Unit).sectorProj t a S (p, ()) (q, ())) ⊗ₖ (1 : Matrix E E ℂ) := by
  set N₀ : CMatrix (HoleIdx ι V) :=
    Matrix.of fun p q => (holeSitesE ι V Unit).Nsym t (a + 1) S (p, ()) (q, ())
  have hN₀h : N₀.IsHermitian := by
    ext p q
    simpa [N₀, Matrix.conjTranspose_apply] using
      congrFun (congrFun ((holeSitesE ι V Unit).Nsym_isHermitian t (a + 1) S).eq (p, ())) (q, ())
  have hUnit : ∀ p q, (holeSitesE ι V Unit).sectorProj t a S (p, ()) (q, ()) = nullProj N₀ p q := by
    intro p q
    rw [SiteFamily.sectorProj_def, holeSitesE_Nsym_eq_kron (F := Unit), nullProj_kron_one hN₀h]
    simp [Matrix.kroneckerMap_apply]
  rw [SiteFamily.sectorProj_def, holeSitesE_Nsym_eq_kron (F := E), nullProj_kron_one hN₀h]
  congr 1; ext p q; exact (hUnit p q).symm

end LAppFirstTermAux

theorem retRegs_Ssum (k m : ℕ) :
    Ssum (retRegs k m) .out (Finset.univ.image (TC.Addr.slotIn : Fin m → TC.Addr m)) =
      bellSites (c := TC.Dat k) m := by
  rw [Ssum, Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
  ext ⟨x₁, w₁⟩ ⟨x₂, w₂⟩
  rw [Matrix.sum_apply, bellSites, Matrix.smul_apply, smul_eq_mul]
  simp_rw [LAppFirstTermAux.retRegs_bellAt_apply, ← Finset.mul_sum]
  congr 1
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, siteSum, siteOp_apply]
  rw [Finset.sum_eq_single x₁]
  · rw [Finset.sum_eq_single x₂]
    · simp only [Matrix.single_apply_same, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hrest : ∀ s, s ≠ i → QIT.tensorPowerEquiv m w₁ s = QIT.tensorPowerEquiv m w₂ s
      · rw [if_pos hrest]
        by_cases h1 : QIT.tensorPowerEquiv m w₁ i = x₁ <;>
          by_cases h2 : QIT.tensorPowerEquiv m w₂ i = x₂ <;>
          simp [h1, h2, @eq_comm _ x₁, @eq_comm _ x₂]; exact hrest
      · rw [if_neg hrest]
        simp only [hrest, false_and, if_false]
    · intro b _ hb
      simp [Matrix.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ x₂) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [Matrix.single_apply, ha]
  · intro h; exact absurd (Finset.mem_univ x₁) h

theorem retRegs_ptAt_out (k m : ℕ) (X : CMatrix (TC.Dat k × TensorPower (TC.Dat k) m)) :
    (retRegs k m).ptAt .out X = QIT.partialTransposeA X := by
  ext ⟨x₁, w₁⟩ ⟨x₂, w₂⟩
  rw [(retRegs k m).ptAt_apply_of_get (u := x₁) (u' := x₂) rfl rfl X, QIT.partialTransposeA_apply]
  rfl

theorem sitePermInvariant_retResolventSites (k m : ℕ) (lam : ℝ) :
    SitePermInvariant (retResolventSites k m lam) :=
  (SitePermInvariant.one.add ((sitePermInvariant_bellSites m).smul (lam : ℂ))).inv

theorem sitePermInvariant_retTransferSites (k m : ℕ) (lam : ℝ) :
    SitePermInvariant (retTransferSites k m lam) :=
  (sitePermInvariant_retResolventSites k m lam).partialTransposeA

theorem sitePermInvariant_retDenomSites (k m : ℕ) (lam : ℝ) :
    SitePermInvariant (retDenomSites k m lam) :=
  SitePermInvariant.one.add
    ((SitePermInvariant.one.add (sitePermInvariant_bellSites m).partialTransposeA).smul (lam : ℂ))

theorem retTransferSites_bounds (k m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ retTransferSites k m lam ∧
      retTransferSites k m lam ≤ ((1 + lam : ℝ) : ℂ) • 1 := by
  have h := transfer_bounds (retRegs k m) (Y := .out)
    (P := Finset.univ.image (TC.Addr.slotIn : Fin m → TC.Addr m)) hlam (by simp)
  simpa only [transferWeight, bellResolvent, retRegs_Ssum, retRegs_ptAt_out,
    retTransferSites, retResolventSites] using h

theorem retTransferSites_isHermitian (k m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (retTransferSites k m lam).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (retTransferSites_bounds k m hlam).1).isHermitian

theorem one_le_retDenomSites (k m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 : CMatrix (TC.Dat k × TensorPower (TC.Dat k) m)) ≤ retDenomSites k m lam := by
  have h := one_le_transferDenom (retRegs k m) (Y := .out)
    (P := Finset.univ.image (TC.Addr.slotIn : Fin m → TC.Addr m)) hlam (by simp)
  simpa only [retRegs_Ssum, retRegs_ptAt_out, retDenomSites] using h

theorem norm_retTransferSites_sub_inv_le (k m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖retTransferSites k m lam - (retDenomSites k m lam)⁻¹‖ ≤ lam := by
  have h := norm_transferWeight_sub_le (retRegs k m) (Y := .out)
    (P := Finset.univ.image (TC.Addr.slotIn : Fin m → TC.Addr m)) hlam (by simp)
  simpa only [transferWeight, bellResolvent, retRegs_Ssum, retRegs_ptAt_out,
    retTransferSites, retResolventSites, retDenomSites] using h

theorem symExtComp_retDenomSites (k m : ℕ) (lam : ℝ) :
    symExtComp (retDenomSites k m lam) = gaussT m (gaussH (B := TC.Dat k) lam) := by
  rw [retDenomSites, symExtComp_add, symExtComp_one, symExtComp_smul, symExtComp_add,
    symExtComp_one, symExtComp_partialTransposeA, symExtComp_bellSites, ← gaussT_Y]
  exact (gaussT_one_add_smul (gaussTIntegrable_gaussY m) (lam : ℂ)).symm

theorem symExtComp_retDenomSites_inv (k m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    symExtComp (retDenomSites k m lam)⁻¹ = (gaussT m (gaussH (B := TC.Dat k) lam))⁻¹ := by
  have h1 : (1 : CMatrix (TC.Dat k × TensorPower (TC.Dat k) m)) ≤ retDenomSites k m lam :=
    one_le_retDenomSites k m hlam
  have hpd : (retDenomSites k m lam).PosDef :=
    posDef_of_scalar_le one_pos (by simpa only [Complex.ofReal_one, one_smul] using h1)
  rw [symExtComp_inv (sitePermInvariant_retDenomSites k m lam)
      ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
    symExtComp_retDenomSites]

/-! ### `[L18]` (2)–(4) on the symmetric extension -/

/-- **Plan `norm_R_sub_Tinv_le`** (`[L18]` (2)): on the symmetric extension,
`‖R − 𝒯(H)⁻¹‖ ≤ λ` for `H = 1 + λ Y` and `λ ≥ 0`. -/
theorem norm_R_sub_Tinv_le (k m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖symExtComp (retTransferSites k m lam) - (gaussT m (gaussH (B := TC.Dat k) lam))⁻¹‖ ≤ lam := by
  rw [← symExtComp_retDenomSites_inv k m hlam, ← symExtComp_sub]
  exact (norm_symExtComp_le _).trans (norm_retTransferSites_sub_inv_le k m hlam)

/-- **Plan `one_sub_Rs_sq_le`** (`[L18]` (4), general `λ ≥ 0`): on the symmetric extension,
`(1 − R)² ⪯ 2 𝒯(1 − H⁻¹) + (λ + 2 λ²) 1` (since `0 ⪯ 1 − 𝒯(H)⁻¹ ⪯ 1` implies
`(1 − 𝒯(H)⁻¹)² ⪯ 1 − 𝒯(H)⁻¹`). -/
theorem one_sub_Rs_sq_le (k m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 - symExtComp (retTransferSites k m lam)) ^ 2 ≤
      (2 : ℂ) • gaussT m (fun g => 1 - (gaussH (B := TC.Dat k) lam g)⁻¹) +
        ((lam + 2 * lam ^ 2 : ℝ) : ℂ) • 1 := by
  set H : (TC.Dat k × TC.Dat k → ℂ) → CMatrix (TC.Dat k) := gaussH lam
  set A : CMatrix (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) m) := gaussT m H
  set R : CMatrix (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) m) :=
    symExtComp (retTransferSites k m lam)
  set X := (1 : CMatrix (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) m)) - A⁻¹
  set Y := A⁻¹ - R
  have hYint : GaussTIntegrable m (gaussY (c := TC.Dat k)) := gaussTIntegrable_gaussY m
  have hY2int : GaussTIntegrable m (fun g : TC.Dat k × TC.Dat k → ℂ => gaussY g ^ 2) :=
    gaussTIntegrable_gaussY_sq m
  have hYm : ∀ z z' : TC.Dat k,
      MeasureTheory.AEStronglyMeasurable (fun g : TC.Dat k × TC.Dat k → ℂ => gaussY g z z')
        (cgaussPi (TC.Dat k × TC.Dat k)) :=
    fun z z' => (LAppFirstTermAux.continuous_gaussY_apply z z').aestronglyMeasurable
  have hHhalf : ∀ g : TC.Dat k × TC.Dat k → ℂ,
      ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ H g :=
    LAppFirstTermAux.half_smul_one_le_gaussH hlam
  have hHmeas : ∀ z z' : TC.Dat k,
      MeasureTheory.AEStronglyMeasurable (fun g : TC.Dat k × TC.Dat k → ℂ => H g z z')
        (cgaussPi (TC.Dat k × TC.Dat k)) :=
    LAppFirstTermAux.aesm_gaussH_apply lam
  have hHinv_int : GaussTIntegrable m (fun g => (H g)⁻¹) :=
    gaussTIntegrable_inv hHmeas (by norm_num : (0 : ℝ) < 1 / 2) hHhalf
  have hA_eq : A = 1 + (lam : ℂ) • gaussT m (gaussY (c := TC.Dat k)) :=
    gaussT_one_add_smul hYint (lam : ℂ)
  have hA1 : ((1 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) m)) ≤ A := by
    rw [Complex.ofReal_one, one_smul, hA_eq]
    exact le_add_of_nonneg_right
      ((gaussT_posSemidef hYint gaussY_posSemidef).smul (Complex.zero_le_real.mpr hlam)).nonneg
  have hApd : A.PosDef := posDef_of_scalar_le one_pos hA1
  have hAinv0 : 0 ≤ A⁻¹ := hApd.inv.posSemidef.nonneg
  have hAinv1 : A⁻¹ ≤ 1 := by
    have h := LC.inv_le_of_scalar_le one_pos hA1
    simpa only [inv_one, Complex.ofReal_one, one_smul] using h
  have hX0 : 0 ≤ X := sub_nonneg.mpr hAinv1
  have hX1 : X ≤ 1 := sub_le_self 1 hAinv0
  have hXh : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hX0).isHermitian
  have hRh : R.IsHermitian := symExtComp_isHermitian (retTransferSites_isHermitian k m hlam)
  have hYh : Y.IsHermitian := hApd.inv.isHermitian.sub hRh
  have hXsq_le_X : X ^ 2 ≤ X := by
    rw [Matrix.le_iff]
    have hsub : X - X ^ 2 = X * (1 - X) := by rw [Matrix.mul_sub, Matrix.mul_one, sq]
    rw [hsub]
    have hcomm : Commute X (1 - X) := (Commute.one_right X).sub_right (Commute.refl X)
    exact Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hX0 (sub_nonneg.mpr hX1) hcomm)
  have hinv_diff : gaussT m (fun g => (H g)⁻¹) - A⁻¹ ≤ ((lam / 2 : ℝ) : ℂ) • 1 := by
    have h := (gaussT_inv_sub_inv_one_add_smul hYm hYint hY2int gaussY_posSemidef hlam
      (gaussT_Y_sq m).le).2
    simpa only [H, gaussH, hA_eq] using h
  have hX_le : X ≤ gaussT m (fun g => 1 - (H g)⁻¹) + ((lam / 2 : ℝ) : ℂ) • 1 := by
    have hsplit : X = gaussT m (fun g => 1 - (H g)⁻¹) + (gaussT m (fun g => (H g)⁻¹) - A⁻¹) := by
      rw [gaussT_sub (gaussTIntegrable_const m 1) hHinv_int, gaussT_one]
      simp only [X]; abel
    rw [hsplit]
    exact add_le_add le_rfl hinv_diff
  have hYnorm : ‖Y‖ ≤ lam := by
    have heq : Y = -(R - A⁻¹) := by simp [Y]
    rw [heq, norm_neg]
    exact norm_R_sub_Tinv_le k m hlam
  have hYsq : Y ^ 2 ≤ ((lam ^ 2 : ℝ) : ℂ) • 1 :=
    LAppFirstTermAux.isHermitian_sq_le_of_norm_le hYh hlam hYnorm
  have h1R : 1 - R = X + Y := by simp [X, Y]
  calc (1 - R) ^ 2
      = (X + Y) ^ 2 := by rw [h1R]
    _ ≤ (2 : ℂ) • X ^ 2 + (2 : ℂ) • Y ^ 2 :=
        LAppFirstTermAux.add_sq_le_two_mul_sq_add hXh hYh
    _ ≤ (2 : ℂ) • (gaussT m (fun g => 1 - (H g)⁻¹) + ((lam / 2 : ℝ) : ℂ) • 1) +
          (2 : ℂ) • (((lam ^ 2 : ℝ) : ℂ) • 1) := by
        refine add_le_add ?_ ?_
        · rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp (hXsq_le_X.trans hX_le)).smul (by norm_num)
        · rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp hYsq).smul (by norm_num)
    _ = (2 : ℂ) • gaussT m (fun g => 1 - (H g)⁻¹) + ((lam + 2 * lam ^ 2 : ℝ) : ℂ) • 1 := by
        rw [smul_add, add_assoc, smul_smul, smul_smul, ← add_smul]
        congr 2; push_cast; ring

/-- Low-range form (`0 ≤ λ ≤ 1`) of `one_sub_Rs_sq_le`:
`(1 − R)² ⪯ 2 𝒯(1 − H⁻¹) + 3 λ 1`. -/
theorem one_sub_Rs_sq_le_three (k m : ℕ) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - symExtComp (retTransferSites k m lam)) ^ 2 ≤
      (2 : ℂ) • gaussT m (fun g => 1 - (gaussH (B := TC.Dat k) lam g)⁻¹) +
        ((3 * lam : ℝ) : ℂ) • 1 := by
  refine (one_sub_Rs_sq_le k m hl0).trans ?_
  rw [Matrix.le_iff]
  have h : (2 : ℂ) • gaussT m (fun g => 1 - (gaussH (B := TC.Dat k) lam g)⁻¹) +
        ((3 * lam : ℝ) : ℂ) • 1 -
      ((2 : ℂ) • gaussT m (fun g => 1 - (gaussH (B := TC.Dat k) lam g)⁻¹) +
        ((lam + 2 * lam ^ 2 : ℝ) : ℂ) • 1) =
      ((2 * lam - 2 * lam ^ 2 : ℝ) : ℂ) • 1 := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, ← Complex.ofReal_sub]
    congr 2; ring
  rw [h]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by nlinarith))

end TensorModel

/-! ### Second-leg lifts and `[L18]` (5) on tensor powers -/

section TensorFirstTerm

/-- Explicit constant in the tensor-level `[L18]` bound:
`2 (λ (1 + m / h²) + a / h²) + (λ + 2 λ²) (1 + a / h²)`. -/
def firstTermConst (lam : ℝ) (m a h : ℕ) : ℝ :=
  2 * (lam * (1 + (m : ℝ) / (h : ℝ) ^ 2) + (a : ℝ) / (h : ℝ) ^ 2) +
    (lam + 2 * lam ^ 2) * (1 + (a : ℝ) / (h : ℝ) ^ 2)

theorem firstTermConst_nonneg {lam : ℝ} (hl0 : 0 ≤ lam) (m a h : ℕ) :
    0 ≤ firstTermConst lam m a h := by
  unfold firstTermConst; positivity

theorem firstTermConst_le {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {m a k : ℕ}
    (hm : m ≤ 2 * 4 ^ k) :
    firstTermConst lam m a (2 ^ k) ≤ 9 * (lam + (a : ℝ) / (4 : ℝ) ^ k) := by
  have hN : ((2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
    push_cast
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hNpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hm' : (m : ℝ) / (4 : ℝ) ^ k ≤ 2 := (div_le_iff₀ hNpos).mpr (by exact_mod_cast hm)
  have ha0 : 0 ≤ (a : ℝ) / (4 : ℝ) ^ k := by positivity
  have hsq : lam ^ 2 ≤ lam := by nlinarith
  unfold firstTermConst
  rw [hN]
  nlinarith

/-- Lift an operator on `(B, TensorPower B m)` (center leg `I_s` and earlier return inputs) to
`FullIdx ι (A × B) × TensorPower B m`, acting as the identity on `A` (`R`) and `ι → A × B`. -/
def liftLegB (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A] [DecidableEq B] (m : ℕ)
    (M : Matrix (B × TensorPower B m) (B × TensorPower B m) ℂ) :
    Matrix (FullIdx ι (A × B) × TensorPower B m) (FullIdx ι (A × B) × TensorPower B m) ℂ :=
  Matrix.of fun p q =>
    if p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 then M (p.1.1.2, p.2) (q.1.1.2, q.2) else 0

/-- Lift an operator on `(B, Sym^m(B × B))` to `FullIdx ι (A × B) × TensorPowerProfile (B × B) m`,
acting as the identity on `A` (`R`) and `ι → A × B`. -/
def liftLegBSym (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A] [Fintype B]
    [DecidableEq B] (m : ℕ)
    (M : Matrix (B × TensorPowerProfile (B × B) m) (B × TensorPowerProfile (B × B) m) ℂ) :
    Matrix (FullIdx ι (A × B) × TensorPowerProfile (B × B) m)
      (FullIdx ι (A × B) × TensorPowerProfile (B × B) m) ℂ :=
  Matrix.of fun p q =>
    if p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 then M (p.1.1.2, p.2) (q.1.1.2, q.2) else 0

theorem liftLegB_one (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A] [DecidableEq B]
    (m : ℕ) : liftLegB ι A B m 1 = 1 := by
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, w₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, w₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂ <;> by_cases hb : b₁ = b₂ <;>
    by_cases hw : w₁ = w₂ <;> simp [liftLegB, Matrix.one_apply, hr, hx, hb, hw]

theorem liftLegB_mul (ι A B : Type) [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (m : ℕ)
    (M N : Matrix (B × TensorPower B m) (B × TensorPower B m) ℂ) :
    liftLegB ι A B m (M * N) = liftLegB ι A B m M * liftLegB ι A B m N := by
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, w₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, w₂⟩
  simp only [liftLegB, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : r₁ = r₂ ∧ x₁ = x₂
  · rcases h with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    symm
    rw [Finset.sum_eq_single r₁ (fun r _ hr => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun w _ => by simp [Ne.symm hr])
      (fun h => absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single x₁ (fun x _ hx => Finset.sum_eq_zero fun w _ => by simp [Ne.symm hx])
      (fun h => absurd (Finset.mem_univ _) h)]
    exact Finset.sum_congr rfl fun w _ => by simp
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : r₁ = r ∧ x₁ = x
    · have h2 : ¬ (r = r₂ ∧ x = x₂) := fun h2 => h ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      simp [h2]
    · simp [h1]

theorem liftLegB_conjTranspose (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A]
    [DecidableEq B] (m : ℕ) (M : Matrix (B × TensorPower B m) (B × TensorPower B m) ℂ) :
    (liftLegB ι A B m M)ᴴ = liftLegB ι A B m Mᴴ := by
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, w₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, w₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂ <;>
    simp [liftLegB, Matrix.conjTranspose_apply, hr, hx, eq_comm]

theorem liftLegB_kronecker_one (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A]
    [DecidableEq B] (m : ℕ) (M : Matrix B B ℂ) :
    liftLegB ι A B m (M ⊗ₖ (1 : Matrix (TensorPower B m) (TensorPower B m) ℂ)) =
      centerOp ι (A × B) (TensorPower B m) ((1 : Matrix A A ℂ) ⊗ₖ M) 1 := by
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, w₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, w₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂ <;> by_cases hw : w₁ = w₂ <;>
    simp [liftLegB, centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hr, hx, hw]

theorem liftLegBSym_one (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A] [Fintype B]
    [DecidableEq B] (m : ℕ) : liftLegBSym ι A B m 1 = 1 := by
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, p₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, p₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂ <;> by_cases hb : b₁ = b₂ <;>
    by_cases hp : p₁ = p₂ <;> simp [liftLegBSym, Matrix.one_apply, hr, hx, hb, hp]

theorem liftLegBSym_add (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A] [Fintype B]
    [DecidableEq B] (m : ℕ)
    (M N : Matrix (B × TensorPowerProfile (B × B) m) (B × TensorPowerProfile (B × B) m) ℂ) :
    liftLegBSym ι A B m (M + N) = liftLegBSym ι A B m M + liftLegBSym ι A B m N := by
  ext p q
  by_cases h : p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 <;> simp [liftLegBSym, h]

theorem liftLegBSym_smul (ι A B : Type) [Fintype ι] [DecidableEq ι] [DecidableEq A] [Fintype B]
    [DecidableEq B] (m : ℕ) (c : ℂ)
    (M : Matrix (B × TensorPowerProfile (B × B) m) (B × TensorPowerProfile (B × B) m) ℂ) :
    liftLegBSym ι A B m (c • M) = c • liftLegBSym ι A B m M := by
  ext p q
  by_cases h : p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 <;> simp [liftLegBSym, h]

theorem liftLegBSym_mono (ι A B : Type) [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (m : ℕ)
    {M N : Matrix (B × TensorPowerProfile (B × B) m) (B × TensorPowerProfile (B × B) m) ℂ}
    (hMN : M ≤ N) : liftLegBSym ι A B m M ≤ liftLegBSym ι A B m N := by
  rw [Matrix.le_iff] at hMN ⊢
  have hsub : liftLegBSym ι A B m N - liftLegBSym ι A B m M = liftLegBSym ι A B m (N - M) := by
    ext p q; by_cases h : p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 <;> simp [liftLegBSym, h]
  rw [hsub]
  have hH : (liftLegBSym ι A B m (N - M)).IsHermitian := by
    ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, p₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, p₂⟩
    by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂
    · subst hr; subst hx
      simpa [liftLegBSym, Matrix.conjTranspose_apply] using
        congrFun (congrFun hMN.isHermitian.eq (b₁, p₁)) (b₂, p₂)
    · simp [liftLegBSym, Matrix.conjTranspose_apply, hr, hx, Ne.symm hx]
    · simp [liftLegBSym, Matrix.conjTranspose_apply, hr, hx, Ne.symm hr]
    · simp [liftLegBSym, Matrix.conjTranspose_apply, hr, hx, Ne.symm hr]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have hq : star v ⬝ᵥ (liftLegBSym ι A B m (N - M) *ᵥ v) =
      ∑ r : A, ∑ x : ι → A × B,
        star (fun q : B × TensorPowerProfile (B × B) m => v (((r, q.1), x), q.2)) ⬝ᵥ
          ((N - M) *ᵥ fun q : B × TensorPowerProfile (B × B) m => v (((r, q.1), x), q.2)) := by
    simp only [dotProduct, Matrix.mulVec, liftLegBSym, Matrix.of_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    trans ∑ b : B, ∑ x : ι → A × B, ∑ p : TensorPowerProfile (B × B) m,
        star (v (((r, b), x), p)) *
          ∑ b' : B, ∑ p' : TensorPowerProfile (B × B) m,
            (N - M) (b, p) (b', p') * v (((r, b'), x), p')
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun p _ => ?_
      congr 1
      rw [Finset.sum_eq_single r (fun r' _ hr' => Finset.sum_eq_zero fun b' _ =>
        Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun p' _ => by simp [Ne.symm hr'])
        (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun p' _ => by simp [Ne.symm hx'])
        (fun h => absurd (Finset.mem_univ _) h)]
      exact Finset.sum_congr rfl fun p' _ => by simp
    · rw [Finset.sum_comm]
  rw [hq]
  exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun x _ => hMN.dotProduct_mulVec_nonneg _

namespace LAppFirstTermAux

private theorem liftLegB_symExtComp_eq {ι A B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (m : ℕ)
    (M : Matrix (B × TensorPower B m) (B × TensorPower B m) ℂ) :
    symExtComp (liftLegB ι A B m M) = liftLegBSym ι A B m (symExtComp M) := by
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, p₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, p₂⟩
  rw [symExtComp_apply, liftLegBSym, Matrix.of_apply]
  by_cases h : r₁ = r₂ ∧ x₁ = x₂
  · rw [if_pos h, symExtComp_apply]
    congr 1; ext w₁ w₂; simp [centerBlock, liftLegB, h]
  · rw [if_neg h]
    have h0 : centerBlock (liftLegB ι A B m M) ((r₁, b₁), x₁) ((r₂, b₂), x₂) = 0 := by
      ext w₁ w₂; simp [centerBlock, liftLegB, h]
    rw [h0, symLegComp, legLift]
    simp [Matrix.submatrix_zero]

private theorem sitePermInvariant_liftLegB {ι A B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (m : ℕ)
    {M : Matrix (B × TensorPower B m) (B × TensorPower B m) ℂ}
    (hM : SitePermInvariant M) :
    SitePermInvariant (liftLegB ι A B m M) :=
  sitePermInvariant_iff.mpr fun σ ⟨⟨r₁, b₁⟩, x₁⟩ w₁ ⟨⟨r₂, b₂⟩, x₂⟩ w₂ => by
    simp only [liftLegB, Matrix.of_apply]
    split_ifs
    · exact hM.apply σ b₁ w₁ b₂ w₂
    · rfl

private theorem fullSectorProj_commute_liftLegB {ι A B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (m a : ℕ)
    (M : Matrix (B × TensorPower B m) (B × TensorPower B m) ℂ) :
    Commute
      ((fullSitesE ι (A × B) (TensorPower B m)).sectorProj false a Finset.univ)
      (liftLegB ι A B m M) := by
  change (fullSitesE ι (A × B) (TensorPower B m)).sectorProj false a Finset.univ *
      liftLegB ι A B m M =
    liftLegB ι A B m M * (fullSitesE ι (A × B) (TensorPower B m)).sectorProj false a Finset.univ
  rw [fullSitesE_sectorProj_eq_kron]
  set Q := (SiteFamily.tensor ι (A × B)).sectorProj false a Finset.univ
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, w₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, w₂⟩
  have hL : ((((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Q) ⊗ₖ
        (1 : Matrix (TensorPower B m) (TensorPower B m) ℂ)) *
      liftLegB ι A B m M) (((r₁, b₁), x₁), w₁) (((r₂, b₂), x₂), w₂) =
      if r₁ = r₂ then Q x₁ x₂ * M (b₁, w₁) (b₂, w₂) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∀ c : A × B, ∑ x : ι → A × B, ∑ w : TensorPower B m,
        (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Q) ⊗ₖ
          (1 : Matrix (TensorPower B m) (TensorPower B m) ℂ)) (((r₁, b₁), x₁), w₁) ((c, x), w) *
        liftLegB ι A B m M ((c, x), w) (((r₂, b₂), x₂), w₂) =
        if c = (r₁, b₁) then
          if r₁ = r₂ then Q x₁ x₂ * M (b₁, w₁) (b₂, w₂) else 0
        else 0 := by
      intro c
      by_cases hc : c = (r₁, b₁)
      · subst hc; rw [if_pos rfl]
        rw [Finset.sum_eq_single x₂ (fun x _ hx => Finset.sum_eq_zero fun w _ => by
          simp [liftLegB, hx]) (fun h => absurd (Finset.mem_univ x₂) h)]
        rw [Finset.sum_eq_single w₁ (fun w _ hw => by
          simp [Matrix.kroneckerMap_apply, Ne.symm hw])
          (fun h => absurd (Finset.mem_univ w₁) h)]
        by_cases hr : r₁ = r₂ <;> simp [hr, liftLegB, Matrix.kroneckerMap_apply]
      · rw [if_neg hc]
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun w _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hc]
    simp_rw [h1]
    rw [Finset.sum_eq_single (r₁, b₁) (fun c _ hc => by simp [hc])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hR : (liftLegB ι A B m M *
      (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Q) ⊗ₖ
        (1 : Matrix (TensorPower B m) (TensorPower B m) ℂ))) (((r₁, b₁), x₁), w₁) (((r₂, b₂), x₂), w₂) =
      if r₁ = r₂ then Q x₁ x₂ * M (b₁, w₁) (b₂, w₂) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∀ c : A × B, ∑ x : ι → A × B, ∑ w : TensorPower B m,
        liftLegB ι A B m M (((r₁, b₁), x₁), w₁) ((c, x), w) *
        (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Q) ⊗ₖ
          (1 : Matrix (TensorPower B m) (TensorPower B m) ℂ)) ((c, x), w) (((r₂, b₂), x₂), w₂) =
        if c = (r₂, b₂) then
          if r₁ = r₂ then Q x₁ x₂ * M (b₁, w₁) (b₂, w₂) else 0
        else 0 := by
      intro c
      by_cases hc : c = (r₂, b₂)
      · subst hc; rw [if_pos rfl]
        rw [Finset.sum_eq_single x₁ (fun x _ hx => Finset.sum_eq_zero fun w _ => by
          simp [liftLegB, hx.symm]) (fun h => absurd (Finset.mem_univ x₁) h)]
        rw [Finset.sum_eq_single w₂ (fun w _ hw => by
          simp [Matrix.kroneckerMap_apply, hw])
          (fun h => absurd (Finset.mem_univ w₂) h)]
        by_cases hr : r₁ = r₂ <;> simp [hr, liftLegB, Matrix.kroneckerMap_apply, mul_comm]
      · rw [if_neg hc]
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun w _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hc]
    simp_rw [h1]
    rw [Finset.sum_eq_single (r₂, b₂) (fun c _ hc => by simp [hc])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rw [hL, hR]

private theorem liftLegBSym_isHermitian {ι A B : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] [Fintype B] [DecidableEq B] (m : ℕ)
    {M : Matrix (B × TensorPowerProfile (B × B) m) (B × TensorPowerProfile (B × B) m) ℂ}
    (hM : M.IsHermitian) : (liftLegBSym ι A B m M).IsHermitian := by
  ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, p₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, p₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hx : x₁ = x₂
  · subst hr; subst hx
    simpa [liftLegBSym, Matrix.conjTranspose_apply] using
      congrFun (congrFun hM.eq (b₁, p₁)) (b₂, p₂)
  · simp [liftLegBSym, Matrix.conjTranspose_apply, hr, hx, Ne.symm hx]
  · simp [liftLegBSym, Matrix.conjTranspose_apply, hr, hx, Ne.symm hr]
  · simp [liftLegBSym, Matrix.conjTranspose_apply, hr, hx, Ne.symm hr]

private theorem gaussTsIntegrable_scaled_trace {B : Type*} [Fintype B] [DecidableEq B] (m : ℕ)
    (c : ℂ) : GaussTsIntegrable m (fun g : B × B → ℂ => c * (gaussD g).trace) :=
  fun p p' => ((gaussTsIntegrable_trace_gaussD m p p').const_mul c).congr
    (MeasureTheory.ae_of_all _ fun _ => by ring)

private theorem quad_sandwich {β : Type*} [Fintype β]
    (A : Matrix β β ℂ) (M : Matrix β β ℂ) (v : β → ℂ) (hA : Aᴴ = A) :
    star v ⬝ᵥ ((A * M * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by
  calc star v ⬝ᵥ ((A * M * A) *ᵥ v)
      = star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v) := by rw [hA]
    _ = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec]

private theorem quad_conj {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β α ℂ) (M : Matrix β β ℂ) (v : α → ℂ) :
    star v ⬝ᵥ ((Aᴴ * M * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec]

private theorem complex_integral_re {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f : α → ℂ} (hf : MeasureTheory.Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

end LAppFirstTermAux

set_option maxHeartbeats 400000 in
/-- **`[L18]` (5), Gaussian term** (`eq:leg` pointwise in `g` and compressed): for any contraction
`E₀` on `B`, `λ ≥ 0`, and `X(g) = E₀ᵀ (1 − H(g)⁻¹) (E₀ᵀ)ᴴ`,
`P_a V† 𝒯(X) V P_a ⪯ (λ (1 + m / |B|²) + a / (|A| |B|)) P_a`. -/
theorem first_term_gauss_le {a : ℕ} (ι A B : Type) [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B] (hPB : PortBoundAt a)
    (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : Matrix B B ℂ} (hE : ‖E₀‖ ≤ 1) :
    (holeSitesE ι (A × B) (TensorPowerProfile (B × B) m)).sectorProj false a Finset.univ *
        ((insertVE ι (A × B) (TensorPowerProfile (B × B) m))ᴴ *
          liftLegBSym ι A B m
            (gaussT m fun g : B × B → ℂ => E₀ᵀ * (1 - (gaussH lam g)⁻¹) * (E₀ᵀ)ᴴ) *
          insertVE ι (A × B) (TensorPowerProfile (B × B) m)) *
        (holeSitesE ι (A × B) (TensorPowerProfile (B × B) m)).sectorProj false a Finset.univ ≤
      ((lam * (1 + (m : ℝ) / (Fintype.card B : ℝ) ^ 2) +
          (a : ℝ) / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) •
        (holeSitesE ι (A × B) (TensorPowerProfile (B × B) m)).sectorProj false a Finset.univ := by
  set E := TensorPowerProfile (B × B) m
  set P := (holeSitesE ι (A × B) E).sectorProj false a Finset.univ
  set V := insertVE ι (A × B) E
  set X : (B × B → ℂ) → Matrix B B ℂ := fun g => E₀ᵀ * (1 - (gaussH lam g)⁻¹) * (E₀ᵀ)ᴴ
  set F : (B × B → ℂ) → Matrix E E ℂ := fun g => Matrix.vecMulVec (gaussQ m g) (star (gaussQ m g))
  set cR : ℝ := lam * (1 + (m : ℝ) / (Fintype.card B : ℝ) ^ 2) +
    (a : ℝ) / (Fintype.card A * Fintype.card B)
  have hE0T : ‖E₀ᵀ‖ ≤ 1 := (LAppFirstTermAux.norm_transpose_le E₀).trans hE
  have hE0T_mul : E₀ᵀ * (E₀ᵀ)ᴴ ≤ 1 := LAppFirstTermAux.mul_conjTranspose_le_one_of_norm_le_one hE0T
  have hE0T_conj : (E₀ᵀ)ᴴ * E₀ᵀ ≤ 1 := LAppFirstTermAux.conjTranspose_mul_le_one_of_norm_le_one hE0T
  have hX0 : ∀ g, 0 ≤ X g := fun g => by
    have h := (LAppFirstTermAux.posSemidef_sub_inv_of_scalar_le (gaussY_posSemidef g) hlam).1
    exact Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp h).mul_mul_conjTranspose_same E₀ᵀ)
  have hX1 : ∀ g, X g ≤ ((1 : ℝ) : ℂ) • (1 : Matrix B B ℂ) := fun g => by
    rw [Complex.ofReal_one, one_smul]
    have h := (LAppFirstTermAux.posSemidef_sub_inv_of_scalar_le (gaussY_posSemidef g) hlam).2.1
    have hc : E₀ᵀ * (1 - (gaussH lam g)⁻¹) * (E₀ᵀ)ᴴ ≤ E₀ᵀ * 1 * (E₀ᵀ)ᴴ := by
      have h' := TC.conjTranspose_mul_mul_le h (E₀ᵀ)ᴴ
      simpa only [Matrix.conjTranspose_conjTranspose] using h'
    exact hc.trans (by simpa only [Matrix.mul_one] using hE0T_mul)
  have hXtr : ∀ g, (X g).trace.re ≤ lam * (gaussY g).trace.re := fun g => by
    have h := LAppFirstTermAux.posSemidef_sub_inv_of_scalar_le (gaussY_posSemidef g) hlam
    have h1 := LAppFirstTermAux.trace_conj_le_of_le_one (Matrix.nonneg_iff_posSemidef.mp h.1) hE0T_conj
    have h2 : (1 - (gaussH lam g)⁻¹).trace.re ≤ ((lam : ℂ) • gaussY g).trace.re := by
      have hsub := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h.2.2)
      have hnn : 0 ≤ (((lam : ℂ) • gaussY g) - (1 - (gaussH lam g)⁻¹)).trace.re := by
        rw [Matrix.trace, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp (hsub.diag_nonneg (i := i))).1
      rw [Matrix.trace_sub, Complex.sub_re] at hnn
      linarith
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h2
    exact h1.trans h2
  have hF0 : ∀ g, 0 ≤ F g := fun g =>
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star (gaussQ m g))
  have hHmeas := LAppFirstTermAux.aesm_gaussH_apply (B := B) lam
  have hHhalf := LAppFirstTermAux.half_smul_one_le_gaussH (B := B) hlam
  have hXint : GaussTIntegrable m X :=
    LAppFirstTermAux.gaussTIntegrable_const_mul_mul_const
      (LAppFirstTermAux.gaussTIntegrable_one_sub
        (gaussTIntegrable_inv hHmeas (by norm_num) hHhalf)) E₀ᵀ (E₀ᵀ)ᴴ
  have hPh : Pᴴ = P := ((holeSitesE ι (A × B) E).sectorProj_isHermitian false a Finset.univ).eq
  have hPP : P * P = P := (holeSitesE ι (A × B) E).sectorProj_mul_self false a Finset.univ
  have hL_herm : (P * (Vᴴ * liftLegBSym ι A B m (gaussT m X) * V) * P).IsHermitian := by
    have hL_h := LAppFirstTermAux.liftLegBSym_isHermitian (ι := ι) (A := A) m
      (gaussT_isHermitian fun g => (Matrix.nonneg_iff_posSemidef.mp (hX0 g)).isHermitian)
    change (P * (Vᴴ * liftLegBSym ι A B m (gaussT m X) * V) * P)ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh, hL_h.eq,
      Matrix.mul_assoc]
  have hR_herm : ((cR : ℂ) • P).IsHermitian := by
    change ((cR : ℂ) • P)ᴴ = _; rw [Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hPh]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hR_herm.sub hL_herm) fun v => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · set u : FullIdx ι (A × B) × E → ℂ := V *ᵥ (P *ᵥ v)
    set w : HoleIdx ι (A × B) × E → ℂ := P *ᵥ v
    have hM_int : ∀ (M : (B × B → ℂ) → Matrix (FullIdx ι (A × B) × E) (FullIdx ι (A × B) × E) ℂ),
        (∀ i j, MeasureTheory.Integrable (fun g => M g i j) (cgaussPi (B × B))) →
        star u ⬝ᵥ ((Matrix.of fun i j => ∫ g, M g i j ∂cgaussPi (B × B)) *ᵥ u) =
          ∫ g, star u ⬝ᵥ (M g *ᵥ u) ∂cgaussPi (B × B) := by
      intro M hM
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ => ((hM i j).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ => ((hM i j).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun j _ => by
        rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
    have hL_eq_mat : liftLegBSym ι A B m (gaussT m X) =
        Matrix.of fun i j => ∫ g, centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) i j
          ∂cgaussPi (B × B) := by
      ext ⟨⟨⟨r₁, b₁⟩, x₁⟩, p₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, p₂⟩
      by_cases h : r₁ = r₂ ∧ x₁ = x₂
      · rcases h with ⟨rfl, rfl⟩
        simp [liftLegBSym, gaussT_apply, centerOp, F, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      · have h0 : ∀ g, centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g)
            (((r₁, b₁), x₁), p₁) (((r₂, b₂), x₂), p₂) = 0 := fun g => by
          by_cases hr : r₁ = r₂
          · have hx : x₁ ≠ x₂ := fun hx => h ⟨hr, hx⟩
            simp [centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hx]
          · simp [centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hr]
        simp [liftLegBSym, h, h0]
    have hL_int : ∀ i j, MeasureTheory.Integrable
        (fun g => centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) i j) (cgaussPi (B × B)) := by
      rintro ⟨⟨⟨r₁, b₁⟩, x₁⟩, p₁⟩ ⟨⟨⟨r₂, b₂⟩, x₂⟩, p₂⟩
      by_cases h : r₁ = r₂ ∧ x₁ = x₂
      · rcases h with ⟨rfl, rfl⟩
        simpa [centerOp, F, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def] using hXint b₁ b₂ p₁ p₂
      · have h0 : (fun g => centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g)
            (((r₁, b₁), x₁), p₁) (((r₂, b₂), x₂), p₂)) = 0 := funext fun g => by
          by_cases hr : r₁ = r₂
          · have hx : x₁ ≠ x₂ := fun hx => h ⟨hr, hx⟩
            simp [centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hx]
          · simp [centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hr]
        rw [h0]; exact MeasureTheory.integrable_zero _ _ _
    have hLHS : (star v ⬝ᵥ ((P * (Vᴴ * liftLegBSym ι A B m (gaussT m X) * V) * P) *ᵥ v)).re =
        ∫ g, (star w ⬝ᵥ ((Vᴴ * centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) * V) *ᵥ w)).re
          ∂cgaussPi (B × B) := by
      have hq : star v ⬝ᵥ ((P * (Vᴴ * liftLegBSym ι A B m (gaussT m X) * V) * P) *ᵥ v) =
          star u ⬝ᵥ (liftLegBSym ι A B m (gaussT m X) *ᵥ u) := by
        calc star v ⬝ᵥ ((P * (Vᴴ * liftLegBSym ι A B m (gaussT m X) * V) * P) *ᵥ v)
            = star w ⬝ᵥ ((Vᴴ * liftLegBSym ι A B m (gaussT m X) * V) *ᵥ w) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← hPh, ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec, hPh]
          _ = star u ⬝ᵥ (liftLegBSym ι A B m (gaussT m X) *ᵥ u) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec]
      rw [hq, hL_eq_mat, hM_int _ hL_int]
      have hCi : MeasureTheory.Integrable
          (fun g => star u ⬝ᵥ (centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) *ᵥ u))
          (cgaussPi (B × B)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ((hL_int i j).mul_const _).const_mul _
      rw [LAppFirstTermAux.complex_integral_re hCi]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun g => ?_)
      exact congrArg Complex.re (LAppFirstTermAux.quad_conj V _ w).symm
    set sR : (B × B → ℂ) → ℝ := fun g =>
      lam * (gaussD g).trace.re / (Fintype.card B : ℝ) ^ 2 +
        (a : ℝ) / (Fintype.card A * Fintype.card B)
    set sC : (B × B → ℂ) → ℂ := fun g =>
      ((lam : ℂ) / (Fintype.card B : ℂ) ^ 2) * (gaussD g).trace +
        (((a : ℝ) / (Fintype.card A * Fintype.card B) : ℝ) : ℂ)
    have hs_eq : ∀ g, (sC g).re = sR g := fun g => by
      have hc : (lam : ℂ) / (Fintype.card B : ℂ) ^ 2 = ((lam / (Fintype.card B : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      simp only [sC, sR, hc, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    have hs1_int := LAppFirstTermAux.gaussTsIntegrable_scaled_trace (B := B) m
      ((lam : ℂ) / (Fintype.card B : ℂ) ^ 2)
    have hs_int : GaussTsIntegrable m sC := hs1_int.add (gaussTsIntegrable_const m _)
    have hD_eval : gaussTs m sC = (cR : ℂ) • (1 : Matrix E E ℂ) := by
      rw [show sC = fun g => ((lam : ℂ) / (Fintype.card B : ℂ) ^ 2) * (gaussD g).trace +
          (((a : ℝ) / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) from rfl,
        gaussTs_add hs1_int (gaussTsIntegrable_const m _), gaussTs_const_mul, gaussTs_trace_gaussD,
        gaussTs_const, smul_smul, ← add_smul]
      congr 1
      have hBne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [cR]
      push_cast
      field_simp [hBne]
    have hRHS_eq : (star v ⬝ᵥ (((cR : ℂ) • P) *ᵥ v)).re =
        ∫ g, sR g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) _ ℂ) ⊗ₖ F g) *ᵥ w)).re
          ∂cgaussPi (B × B) := by
      have hqw : star v ⬝ᵥ (((cR : ℂ) • P) *ᵥ v) =
          star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) _ ℂ) ⊗ₖ gaussTs m sC) *ᵥ w) := by
        rw [hD_eval, Matrix.kronecker_smul, Matrix.one_kronecker_one,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        congr 1
        calc star v ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ ((Pᴴ * P) *ᵥ v) := by rw [hPh, hPP]
          _ = star w ⬝ᵥ w := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      have h1F_int : ∀ i j, MeasureTheory.Integrable
          (fun g => sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) i j) (cgaussPi (B × B)) := by
        rintro ⟨h₁, p₁⟩ ⟨h₂, p₂⟩
        by_cases hh : h₁ = h₂
        · subst hh
          simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, F, Matrix.vecMulVec_apply,
            Pi.star_apply, Complex.star_def] using hs_int p₁ p₂
        · have h0 : (fun g => sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) (h₁, p₁) (h₂, p₂)) = 0 :=
            funext fun g => by simp [Matrix.kroneckerMap_apply, hh]
          rw [h0]; exact MeasureTheory.integrable_zero _ _ _
      have hC_int : MeasureTheory.Integrable
          (fun g => sC g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) *ᵥ w)))
          (cgaussPi (B × B)) := by
        have heq : (fun g => sC g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) *ᵥ w))) =
            fun g => ∑ i, ∑ j, star (w i) * ((sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) i j) * w j) := by
          funext g
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        exact MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ((h1F_int i j).mul_const _).const_mul _
      have hmat : ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ gaussTs m sC) =
          Matrix.of fun i j => ∫ g, sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) i j
            ∂cgaussPi (B × B) := by
        ext ⟨h₁, p₁⟩ ⟨h₂, p₂⟩
        by_cases hh : h₁ = h₂
        · subst hh
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, gaussTs_apply, F,
            Matrix.vecMulVec_apply, Pi.star_apply]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hh]
      have hpull : star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ gaussTs m sC) *ᵥ w) =
          ∫ g, sC g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) *ᵥ w))
            ∂cgaussPi (B × B) := by
        rw [hmat]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        trans ∫ g, ∑ i, ∑ j, star (w i) *
            ((sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) i j) * w j)
            ∂cgaussPi (B × B)
        · rw [MeasureTheory.integral_finsetSum _ fun i _ =>
            MeasureTheory.integrable_finsetSum _ fun j _ => ((h1F_int i j).mul_const _).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [MeasureTheory.integral_finsetSum _ fun j _ => ((h1F_int i j).mul_const _).const_mul _]
          refine Finset.sum_congr rfl fun j _ => by
            rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
            rfl
        · congr 1; funext g
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [Pi.star_apply]; ring
      rw [hqw, hpull, LAppFirstTermAux.complex_integral_re hC_int]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun g => ?_)
      have hF_im : (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) _ ℂ) ⊗ₖ F g) *ᵥ w)).im = 0 := by
        have hpsd := (Matrix.PosSemidef.one (n := HoleIdx ι (A × B)) (R := ℂ)).kronecker
          (Matrix.nonneg_iff_posSemidef.mp (hF0 g))
        exact (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg w)).2.symm
      dsimp only
      rw [Complex.mul_re, hF_im, mul_zero, sub_zero, hs_eq g]
    have hpt : ∀ g,
        (star w ⬝ᵥ ((Vᴴ * centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) * V) *ᵥ w)).re ≤
          sR g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) _ ℂ) ⊗ₖ F g) *ᵥ w)).re := by
      intro g
      have hleg := hPB.leg_snd_le ι A B E (hX0 g) (hX1 g) (hF0 g)
      have hle_q := (Matrix.le_iff.mp hleg).re_dotProduct_nonneg v
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hle_q
      have hLw := LAppFirstTermAux.quad_sandwich P
        (Vᴴ * centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) * V) v hPh
      have hRw := LAppFirstTermAux.quad_sandwich P
        ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) v hPh
      rw [hLw, hRw] at hle_q
      have hFw0 : 0 ≤ (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) _ ℂ) ⊗ₖ F g) *ᵥ w)).re :=
        (Complex.nonneg_iff.mp
          (((Matrix.PosSemidef.one (n := HoleIdx ι (A × B)) (R := ℂ)).kronecker
            (Matrix.nonneg_iff_posSemidef.mp (hF0 g))).dotProduct_mulVec_nonneg w)).1
      have hcoeff : (X g).trace.re / Fintype.card B + a * 1 / (Fintype.card A * Fintype.card B) ≤ sR g := by
        have hYtr : (gaussY g).trace.re = (gaussD g).trace.re / Fintype.card B := by
          rw [gaussY, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
            ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
        have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
        have := div_le_div_of_nonneg_right (hXtr g) hBpos.le
        rw [hYtr] at this
        have heq : lam * ((gaussD g).trace.re / Fintype.card B) / Fintype.card B =
            lam * (gaussD g).trace.re / (Fintype.card B : ℝ) ^ 2 := by ring
        rw [heq] at this
        simp only [sR, mul_one]
        linarith
      exact hle_q.trans (mul_le_mul_of_nonneg_right hcoeff hFw0)
    have hL_re_int : MeasureTheory.Integrable
        (fun g => (star w ⬝ᵥ ((Vᴴ * centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) * V) *ᵥ w)).re)
        (cgaussPi (B × B)) := by
      have hCi : MeasureTheory.Integrable
          (fun g => star u ⬝ᵥ (centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) *ᵥ u))
          (cgaussPi (B × B)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ((hL_int i j).mul_const _).const_mul _
      have heq : (fun g => (star w ⬝ᵥ ((Vᴴ * centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) * V) *ᵥ w)).re) =
          fun g => (star u ⬝ᵥ (centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X g) (F g) *ᵥ u)).re :=
        funext fun g => congrArg Complex.re (LAppFirstTermAux.quad_conj V _ w)
      rw [heq]
      exact Complex.reCLM.integrable_comp hCi
    have hR_re_int : MeasureTheory.Integrable
        (fun g => sR g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) _ ℂ) ⊗ₖ F g) *ᵥ w)).re)
        (cgaussPi (B × B)) := by
      have h1F_int : ∀ i j, MeasureTheory.Integrable
          (fun g => sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) i j) (cgaussPi (B × B)) := by
        rintro ⟨h₁, p₁⟩ ⟨h₂, p₂⟩
        by_cases hh : h₁ = h₂
        · subst hh
          simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, F, Matrix.vecMulVec_apply,
            Pi.star_apply, Complex.star_def] using hs_int p₁ p₂
        · have h0 : (fun g => sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) (h₁, p₁) (h₂, p₂)) = 0 :=
            funext fun g => by simp [Matrix.kroneckerMap_apply, hh]
          rw [h0]; exact MeasureTheory.integrable_zero _ _ _
      have hCi : MeasureTheory.Integrable
          (fun g => sC g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) *ᵥ w)))
          (cgaussPi (B × B)) := by
        have heq : (fun g => sC g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) *ᵥ w))) =
            fun g => ∑ i, ∑ j, star (w i) * ((sC g * ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) i j) * w j) := by
          funext g; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        exact MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ((h1F_int i j).mul_const _).const_mul _
      have hre : MeasureTheory.Integrable
          (fun g => (sC g * (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) *ᵥ w))).re)
          (cgaussPi (B × B)) := Complex.reCLM.integrable_comp hCi
      refine hre.congr (MeasureTheory.ae_of_all _ fun g => ?_)
      have hF_im : (star w ⬝ᵥ (((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F g) *ᵥ w)).im = 0 := by
        have hpsd := (Matrix.PosSemidef.one (n := HoleIdx ι (A × B)) (R := ℂ)).kronecker
          (Matrix.nonneg_iff_posSemidef.mp (hF0 g))
        exact (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg w)).2.symm
      dsimp only
      rw [Complex.mul_re, hF_im, mul_zero, sub_zero, hs_eq g]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, hLHS, hRHS_eq]
    exact MeasureTheory.integral_mono hL_re_int hR_re_int hpt
  · have h' := (hR_herm.sub hL_herm).im_star_dotProduct_mulVec_self v
    rw [RCLike.im_to_complex] at h'
    exact h'.symm

local instance instDecidableEqHoleIdxDat (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) : DecidableEq (HoleIdx ι (TC.Dat k × TC.Dat k)) :=
  haveI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  haveI : ∀ i : ι, DecidableEq ({j : ι // j ≠ i} → TC.Dat k × TC.Dat k) :=
    fun _ => Fintype.decidablePiFintype
  inferInstance

local instance instDecidableEqFullIdxDat (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) : DecidableEq (FullIdx ι (TC.Dat k × TC.Dat k)) :=
  haveI : DecidableEq (TC.Dat k) := Fintype.decidablePiFintype
  haveI : DecidableEq (ι → TC.Dat k × TC.Dat k) := Fintype.decidablePiFintype
  inferInstance

set_option maxHeartbeats 400000 in
/-- **`[L18]` (5), tensor-level Loewner bound** (transfer from the symmetric extension, FL12):
on `HoleIdx ι (Dat k × Dat k) × TensorPower (Dat k) m`,
`P_a V† E₀ᵀ (1 − R)² (E₀ᵀ)ᴴ V P_a ⪯ firstTermConst λ m a 2^k • P_a`. -/
theorem first_term_tensor_le {k : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι] {a : ℕ}
    (hPB : PortBoundAt a) (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) :
    (holeSitesE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)).sectorProj false a
        Finset.univ *
      ((insertVE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m))ᴴ *
        liftLegB ι (TC.Dat k) (TC.Dat k) m
          ((E₀ᵀ ⊗ₖ (1 : CMatrix (TensorPower (TC.Dat k) m))) *
            (1 - retTransferSites k m lam) ^ 2 *
            ((E₀ᵀ)ᴴ ⊗ₖ (1 : CMatrix (TensorPower (TC.Dat k) m)))) *
        insertVE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)) *
      (holeSitesE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)).sectorProj false a
        Finset.univ ≤
      ((firstTermConst lam m a (2 ^ k) : ℝ) : ℂ) •
        (holeSitesE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)).sectorProj false a
          Finset.univ := by
  let B := TC.Dat k
  let E := TensorPower B m
  let E' := TensorPowerProfile (B × B) m
  let P₀ := (holeSitesE ι (B × B) Unit).sectorProj false a Finset.univ
  let V₀ := insertVE ι (B × B) Unit
  let P := (holeSitesE ι (B × B) E).sectorProj false a Finset.univ
  let V := insertVE ι (B × B) E
  let P' := (holeSitesE ι (B × B) E').sectorProj false a Finset.univ
  let V' := insertVE ι (B × B) E'
  let P_base : Matrix (HoleIdx ι (B × B)) (HoleIdx ι (B × B)) ℂ :=
    Matrix.of fun p q => P₀ (p, ()) (q, ())
  let V_base : Matrix (FullIdx ι (B × B)) (HoleIdx ι (B × B)) ℂ := insertV ι (B × B)
  have hP_kron : P = P_base ⊗ₖ (1 : Matrix E E ℂ) :=
    LAppFirstTermAux.holeSitesE_sectorProj_eq_kron false a Finset.univ
  have hP'_kron : P' = P_base ⊗ₖ (1 : Matrix E' E' ℂ) :=
    LAppFirstTermAux.holeSitesE_sectorProj_eq_kron false a Finset.univ
  have hV_kron : V = V_base ⊗ₖ (1 : Matrix E E ℂ) := rfl
  have hV'_kron : V' = V_base ⊗ₖ (1 : Matrix E' E' ℂ) := rfl
  let T : CMatrix (B × E) :=
    (E₀ᵀ ⊗ₖ (1 : CMatrix E)) * (1 - retTransferSites k m lam) ^ 2 *
      ((E₀ᵀ)ᴴ ⊗ₖ (1 : CMatrix E))
  have hTinv : SitePermInvariant T :=
    ((sitePermInvariant_kronecker_one E₀ᵀ).mul
      ((SitePermInvariant.one.sub (sitePermInvariant_retTransferSites k m lam)).pow 2)).mul
      (sitePermInvariant_kronecker_one (E₀ᵀ)ᴴ)
  have hL_inv : SitePermInvariant (P * (Vᴴ * liftLegB ι B B m T * V) * P) := by
    rw [hP_kron, hV_kron, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hrew : (P_base ⊗ₖ (1 : CMatrix E)) *
        ((V_baseᴴ ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T * (V_base ⊗ₖ (1 : CMatrix E))) *
        (P_base ⊗ₖ (1 : CMatrix E)) =
        ((P_base * V_baseᴴ) ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T *
        ((V_base * P_base) ⊗ₖ (1 : CMatrix E)) := by
      calc (P_base ⊗ₖ (1 : CMatrix E)) *
            ((V_baseᴴ ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T * (V_base ⊗ₖ (1 : CMatrix E))) *
            (P_base ⊗ₖ (1 : CMatrix E))
          = ((P_base ⊗ₖ (1 : CMatrix E)) * (V_baseᴴ ⊗ₖ (1 : CMatrix E))) * liftLegB ι B B m T *
              ((V_base ⊗ₖ (1 : CMatrix E)) * (P_base ⊗ₖ (1 : CMatrix E))) := by
            simp only [Matrix.mul_assoc]
        _ = ((P_base * V_baseᴴ) ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T *
              ((V_base * P_base) ⊗ₖ (1 : CMatrix E)) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hrew]
    refine sitePermInvariant_iff.mpr fun σ h₁ w₁ h₂ w₂ => ?_
    have hstep : ∀ (w w' : E),
        (((P_base * V_baseᴴ) ⊗ₖ (1 : Matrix E E ℂ)) * liftLegB ι B B m T *
          ((V_base * P_base) ⊗ₖ (1 : Matrix E E ℂ))) (h₁, w) (h₂, w') =
        ∑ y : FullIdx ι (B × B), ∑ z : FullIdx ι (B × B),
          (P_base * V_baseᴴ) h₁ z * liftLegB ι B B m T (z, w) (y, w') * (V_base * P_base) y h₂ := by
      intro w w'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single w' (fun x _ hx => by simp [Matrix.kroneckerMap_apply, hx])
        (fun h => absurd (Finset.mem_univ w') h)]
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.mul_apply,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul, Finset.sum_eq_single w (fun x _ hx => by simp [Matrix.kroneckerMap_apply, Ne.symm hx])
        (fun h => absurd (Finset.mem_univ w) h)]
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    rw [hstep, hstep]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [(LAppFirstTermAux.sitePermInvariant_liftLegB m hTinv).apply]
  have hR_inv : SitePermInvariant (((firstTermConst lam m a (2 ^ k) : ℝ) : ℂ) • P) := by
    rw [hP_kron]; exact (sitePermInvariant_kronecker_one P_base).smul _
  rw [← symExtComp_le_symExtComp_iff hL_inv hR_inv]
  have hsymL : symExtComp (P * (Vᴴ * liftLegB ι B B m T * V) * P) =
      P' * (V'ᴴ * liftLegBSym ι B B m (symExtComp T) * V') * P' := by
    rw [hP_kron, hV_kron, hP'_kron, hV'_kron, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have h1 : (P_base ⊗ₖ (1 : CMatrix E)) *
        ((V_baseᴴ ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T * (V_base ⊗ₖ (1 : CMatrix E))) *
        (P_base ⊗ₖ (1 : CMatrix E)) =
        ((P_base * V_baseᴴ) ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T *
        ((V_base * P_base) ⊗ₖ (1 : CMatrix E)) := by
      calc (P_base ⊗ₖ (1 : CMatrix E)) *
            ((V_baseᴴ ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T * (V_base ⊗ₖ (1 : CMatrix E))) *
            (P_base ⊗ₖ (1 : CMatrix E))
          = ((P_base ⊗ₖ (1 : CMatrix E)) * (V_baseᴴ ⊗ₖ (1 : CMatrix E))) * liftLegB ι B B m T *
              ((V_base ⊗ₖ (1 : CMatrix E)) * (P_base ⊗ₖ (1 : CMatrix E))) := by
            simp only [Matrix.mul_assoc]
        _ = ((P_base * V_baseᴴ) ⊗ₖ (1 : CMatrix E)) * liftLegB ι B B m T *
              ((V_base * P_base) ⊗ₖ (1 : CMatrix E)) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have h2 : (P_base ⊗ₖ (1 : CMatrix E')) *
        ((V_baseᴴ ⊗ₖ (1 : CMatrix E')) * liftLegBSym ι B B m (symExtComp T) * (V_base ⊗ₖ (1 : CMatrix E'))) *
        (P_base ⊗ₖ (1 : CMatrix E')) =
        ((P_base * V_baseᴴ) ⊗ₖ (1 : CMatrix E')) * liftLegBSym ι B B m (symExtComp T) *
        ((V_base * P_base) ⊗ₖ (1 : CMatrix E')) := by
      calc (P_base ⊗ₖ (1 : CMatrix E')) *
            ((V_baseᴴ ⊗ₖ (1 : CMatrix E')) * liftLegBSym ι B B m (symExtComp T) * (V_base ⊗ₖ (1 : CMatrix E'))) *
            (P_base ⊗ₖ (1 : CMatrix E'))
          = ((P_base ⊗ₖ (1 : CMatrix E')) * (V_baseᴴ ⊗ₖ (1 : CMatrix E'))) * liftLegBSym ι B B m (symExtComp T) *
              ((V_base ⊗ₖ (1 : CMatrix E')) * (P_base ⊗ₖ (1 : CMatrix E'))) := by
            simp only [Matrix.mul_assoc]
        _ = ((P_base * V_baseᴴ) ⊗ₖ (1 : CMatrix E')) * liftLegBSym ι B B m (symExtComp T) *
              ((V_base * P_base) ⊗ₖ (1 : CMatrix E')) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [h1, h2, symExtComp_center_mul, LAppFirstTermAux.liftLegB_symExtComp_eq]
  have hsymR : symExtComp (((firstTermConst lam m a (2 ^ k) : ℝ) : ℂ) • P) =
      ((firstTermConst lam m a (2 ^ k) : ℝ) : ℂ) • P' := by
    rw [hP_kron, hP'_kron, symExtComp_smul, symExtComp_kronecker_one]
  rw [hsymL, hsymR]
  have hsymT : symExtComp T =
      (E₀ᵀ ⊗ₖ (1 : CMatrix E')) * (1 - symExtComp (retTransferSites k m lam)) ^ 2 *
        ((E₀ᵀ)ᴴ ⊗ₖ (1 : CMatrix E')) := by
    simp only [T]
    rw [symExtComp_mul_of_left (sitePermInvariant_kronecker_one E₀ᵀ |>.mul
        ((SitePermInvariant.one.sub (sitePermInvariant_retTransferSites k m lam)).pow 2)),
      symExtComp_mul_of_left (sitePermInvariant_kronecker_one E₀ᵀ),
      symExtComp_kronecker_one, symExtComp_kronecker_one,
      symExtComp_pow (SitePermInvariant.one.sub (sitePermInvariant_retTransferSites k m lam)) 2,
      symExtComp_sub, symExtComp_one]
  have hHmeas := LAppFirstTermAux.aesm_gaussH_apply (B := B) lam
  have hHhalf := LAppFirstTermAux.half_smul_one_le_gaussH (B := B) hlam
  have h1Hinv_int : GaussTIntegrable m (fun g : B × B → ℂ => 1 - (gaussH lam g)⁻¹) :=
    LAppFirstTermAux.gaussTIntegrable_one_sub (gaussTIntegrable_inv hHmeas (by norm_num) hHhalf)
  have hE0T : ‖E₀ᵀ‖ ≤ 1 := (LAppFirstTermAux.norm_transpose_le E₀).trans hE
  have hE0T_mul : E₀ᵀ * (E₀ᵀ)ᴴ ≤ 1 := LAppFirstTermAux.mul_conjTranspose_le_one_of_norm_le_one hE0T
  have hsymT_le : symExtComp T ≤
      (2 : ℂ) • gaussT m (fun g : B × B → ℂ => E₀ᵀ * (1 - (gaussH lam g)⁻¹) * (E₀ᵀ)ᴴ) +
        ((lam + 2 * lam ^ 2 : ℝ) : ℂ) • 1 := by
    rw [hsymT]
    have h1 := TC.conjTranspose_mul_mul_le (one_sub_Rs_sq_le k m hlam) ((E₀ᵀ)ᴴ ⊗ₖ (1 : CMatrix E'))
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] at h1
    refine h1.trans ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← gaussT_const_mul h1Hinv_int E₀ᵀ,
      ← gaussT_mul_const (by
        simpa only [Matrix.mul_one] using
          LAppFirstTermAux.gaussTIntegrable_const_mul_mul_const h1Hinv_int E₀ᵀ 1) (E₀ᵀ)ᴴ]
    refine add_le_add le_rfl ?_
    rw [Matrix.le_iff, ← smul_sub]
    have hsub : (1 : CMatrix (B × E')) - (E₀ᵀ * (E₀ᵀ)ᴴ) ⊗ₖ (1 : CMatrix E') =
        (1 - E₀ᵀ * (E₀ᵀ)ᴴ) ⊗ₖ (1 : CMatrix E') := by
      ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hb : b₁ = b₂ <;> by_cases he : e₁ = e₂ <;> simp [hb, he]
    rw [hsub]
    exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hE0T_mul)).kronecker
      Matrix.PosSemidef.one).smul (Complex.zero_le_real.mpr (by positivity))
  have hlift_le := liftLegBSym_mono ι B B m hsymT_le
  rw [liftLegBSym_add, liftLegBSym_smul, liftLegBSym_smul, liftLegBSym_one] at hlift_le
  have hconj := TC.conjTranspose_mul_mul_le hlift_le (V' * P')
  have hPh : P'ᴴ = P' := ((holeSitesE ι (B × B) E').sectorProj_isHermitian false a Finset.univ).eq
  rw [Matrix.conjTranspose_mul, hPh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hconj
  refine (by simpa only [Matrix.mul_assoc] using hconj :
      P' * (V'ᴴ * liftLegBSym ι B B m (symExtComp T) * V') * P' ≤
        (2 : ℂ) • (P' * (V'ᴴ * liftLegBSym ι B B m
            (gaussT m fun g : B × B → ℂ => E₀ᵀ * (1 - (gaussH lam g)⁻¹) * (E₀ᵀ)ᴴ) * V') * P') +
          ((lam + 2 * lam ^ 2 : ℝ) : ℂ) • (P' * (V'ᴴ * V') * P')).trans ?_
  have hg := first_term_gauss_le ι B B hPB m hlam hE
  have hp := hPB.sectorProj_mul_gram_mul_sectorProj_le ι (B × B) E'
  have h1 : (2 : ℂ) • (P' * (V'ᴴ * liftLegBSym ι B B m
        (gaussT m fun g : B × B → ℂ => E₀ᵀ * (1 - (gaussH lam g)⁻¹) * (E₀ᵀ)ᴴ) * V') * P') ≤
      (2 : ℂ) • (((lam * (1 + (m : ℝ) / (Fintype.card B : ℝ) ^ 2) +
          (a : ℝ) / (Fintype.card B * Fintype.card B) : ℝ) : ℂ) • P') := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hg).smul (by norm_num)
  have h2 : ((lam + 2 * lam ^ 2 : ℝ) : ℂ) • (P' * (V'ᴴ * V') * P') ≤
      ((lam + 2 * lam ^ 2 : ℝ) : ℂ) •
        (((1 + (a : ℝ) / Fintype.card (B × B) : ℝ) : ℂ) • P') := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hp).smul (Complex.zero_le_real.mpr (by positivity))
  refine (add_le_add h1 h2).trans_eq ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  have hcardB : Fintype.card B = 2 ^ k := TC.card_dat k
  simp only [firstTermConst, Fintype.card_prod, hcardB]
  push_cast
  ring

set_option maxHeartbeats 400000 in
/-- **`[L18]` (5), tensor-level operator-norm form**: with `Q_a` the full-list sector projection
of first row at most `a`,
`‖V† E₀ᵀ (1 − R) Q_a‖² ≤ firstTermConst λ m a 2^k` (at most `9 (λ + a / 4^k)` when `λ ≤ 1` and
`m ≤ 2 · 4^k`, by `firstTermConst_le`). -/
theorem norm_first_term_tensor_sq_le {k : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι] {a : ℕ}
    (hPB : PortBoundAt a) (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {E₀ : CMatrix (TC.Dat k)}
    (hE : ‖E₀‖ ≤ 1) :
    ‖(insertVE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m))ᴴ *
        liftLegB ι (TC.Dat k) (TC.Dat k) m
          ((E₀ᵀ ⊗ₖ (1 : CMatrix (TensorPower (TC.Dat k) m))) *
            (1 - retTransferSites k m lam)) *
        (fullSitesE ι (TC.Dat k × TC.Dat k) (TensorPower (TC.Dat k) m)).sectorProj false a
          Finset.univ‖ ^ 2 ≤
      firstTermConst lam m a (2 ^ k) := by
  let B := TC.Dat k
  let E := TensorPower B m
  let P := (holeSitesE ι (B × B) E).sectorProj false a Finset.univ
  let Q := (fullSitesE ι (B × B) E).sectorProj false a Finset.univ
  let V := insertVE ι (B × B) E
  let T : CMatrix (B × E) := (E₀ᵀ ⊗ₖ (1 : CMatrix E)) * (1 - retTransferSites k m lam)
  let M := Vᴴ * liftLegB ι B B m T * Q
  have hPh : Pᴴ = P := ((holeSitesE ι (B × B) E).sectorProj_isHermitian false a Finset.univ).eq
  have hQh : Qᴴ = Q := ((fullSitesE ι (B × B) E).sectorProj_isHermitian false a Finset.univ).eq
  have hPP : P * P = P := (holeSitesE ι (B × B) E).sectorProj_mul_self false a Finset.univ
  have hQQ : Q * Q = Q := (fullSitesE ι (B × B) E).sectorProj_mul_self false a Finset.univ
  have hVQ : P * Vᴴ * Q = Vᴴ * Q := by
    apply Matrix.ext_of_mulVec_single; intro i
    have hmem : Matrix.toEuclideanLin (Vᴴ * Q) (WithLp.toLp 2 (Pi.single i 1)) ∈
        holeSectorE ι (B × B) E false a := by
      have hq : Matrix.toEuclideanLin Q (WithLp.toLp 2 (Pi.single i 1)) ∈
          fullSectorE ι (B × B) E false a := by
        rw [fullSectorE, ← (fullSitesE ι (B × B) E).range_sectorProj]
        exact ⟨_, rfl⟩
      have h := insertVE_conjTranspose_mapsTo (ι := ι) (V := B × B) E false a hq
      simpa only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h
    rw [holeSectorE, ← (holeSitesE ι (B × B) E).range_sectorProj] at hmem
    obtain ⟨w, hw⟩ := hmem
    have hfix : P *ᵥ ((Vᴴ * Q) *ᵥ Pi.single i 1) = (Vᴴ * Q) *ᵥ Pi.single i 1 := by
      have hw' : P *ᵥ w.ofLp = (Vᴴ * Q) *ᵥ Pi.single i 1 := congrArg WithLp.ofLp hw
      rw [← hw', Matrix.mulVec_mulVec, hPP]
    simpa only [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hfix
  have hcommT := LAppFirstTermAux.fullSectorProj_commute_liftLegB (ι := ι) (A := B) (B := B) m a T
  have hcommTT := LAppFirstTermAux.fullSectorProj_commute_liftLegB (ι := ι) (A := B) (B := B) m a
    (T * Tᴴ)
  have hM_eq : M = P * Vᴴ * Q * liftLegB ι B B m T * Q := by
    calc M = Vᴴ * (liftLegB ι B B m T * Q) := by simp [M, Matrix.mul_assoc]
      _ = Vᴴ * ((Q * Q) * liftLegB ι B B m T) := by rw [hQQ, hcommT.eq]
      _ = (Vᴴ * Q) * (liftLegB ι B B m T * Q) := by
          simp only [Matrix.mul_assoc]; rw [← hcommT.eq]
      _ = P * Vᴴ * Q * liftLegB ι B B m T * Q := by
          rw [← hVQ]; simp only [Matrix.mul_assoc]
  have hTT_eq : T * Tᴴ =
      (E₀ᵀ ⊗ₖ (1 : CMatrix E)) * (1 - retTransferSites k m lam) ^ 2 *
        ((E₀ᵀ)ᴴ ⊗ₖ (1 : CMatrix E)) := by
    have h1Rh : (1 - retTransferSites k m lam)ᴴ = 1 - retTransferSites k m lam :=
      (Matrix.isHermitian_one.sub (retTransferSites_isHermitian k m hlam)).eq
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, h1Rh, sq, Matrix.mul_assoc]
  have hMM : M * Mᴴ = P * (Vᴴ * (Q * liftLegB ι B B m (T * Tᴴ) * Q) * V) * P := by
    calc M * Mᴴ
        = (P * Vᴴ * Q * liftLegB ι B B m T * Q) *
            (Qᴴ * (liftLegB ι B B m T)ᴴ * Qᴴ * V * Pᴴ) := by
          conv_lhs => rw [hM_eq]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = P * (Vᴴ * (Q * (liftLegB ι B B m T * (Q * Q) * liftLegB ι B B m Tᴴ) * Q) * V) * P := by
          rw [hPh, hQh, liftLegB_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = P * (Vᴴ * (Q * (Q * liftLegB ι B B m (T * Tᴴ)) * Q) * V) * P := by
          rw [hQQ]
          have hmid : liftLegB ι B B m T * Q * liftLegB ι B B m Tᴴ =
              Q * liftLegB ι B B m (T * Tᴴ) := by
            rw [hcommT.symm.eq, Matrix.mul_assoc, ← liftLegB_mul]
          rw [hmid]
      _ = P * (Vᴴ * (Q * liftLegB ι B B m (T * Tᴴ) * Q) * V) * P := by
          rw [← Matrix.mul_assoc Q Q, hQQ]
  have hQXQ_le : Q * liftLegB ι B B m (T * Tᴴ) * Q ≤ liftLegB ι B B m (T * Tᴴ) := by
    have hXpsd : (liftLegB ι B B m (T * Tᴴ)).PosSemidef := by
      rw [liftLegB_mul, ← liftLegB_conjTranspose]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    rw [Matrix.le_iff]
    set X := liftLegB ι B B m (T * Tᴴ)
    have hsub : X - Q * X * Q = (1 - Q)ᴴ * X * (1 - Q) := by
      have hc : Q * X = X * Q := hcommTT.eq
      calc X - Q * X * Q
          = X - Q * X := by rw [Matrix.mul_assoc, hcommTT.symm.eq, ← Matrix.mul_assoc, hQQ]
        _ = (1 - Q) * X * (1 - Q) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.sub_mul, Matrix.mul_assoc, hc.symm, ← Matrix.mul_assoc,
              hQQ]
            abel
        _ = (1 - Q)ᴴ * X * (1 - Q) := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
    rw [hsub]
    exact hXpsd.conjTranspose_mul_mul_same (1 - Q)
  have hMM_le : M * Mᴴ ≤ ((firstTermConst lam m a (2 ^ k) : ℝ) : ℂ) • 1 := by
    rw [hMM]
    have h1 := TC.conjTranspose_mul_mul_le hQXQ_le (V * P)
    rw [Matrix.conjTranspose_mul, hPh] at h1
    refine (by simpa only [Matrix.mul_assoc] using h1 :
        P * (Vᴴ * (Q * liftLegB ι B B m (T * Tᴴ) * Q) * V) * P ≤
          P * (Vᴴ * liftLegB ι B B m (T * Tᴴ) * V) * P).trans ?_
    rw [hTT_eq]
    refine (first_term_tensor_le ι hPB m hlam hE).trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    have hPle : P ≤ 1 := TC.isProj_le_one
      ((holeSitesE ι (B × B) E).sectorProj_isHermitian false a Finset.univ) hPP
    exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hPle)).smul
      (Complex.zero_le_real.mpr (firstTermConst_nonneg hlam m a (2 ^ k)))
  have hsq_eq : ‖M‖ ^ 2 = ‖M * Mᴴ‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose M, ← Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ,
      Matrix.conjTranspose_conjTranspose]
  rw [hsq_eq]
  have h0 : 0 ≤ M * Mᴴ := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_self_mul_conjTranspose M)
  have hK0 : 0 ≤ firstTermConst lam m a (2 ^ k) := firstTermConst_nonneg hlam m a (2 ^ k)
  exact TC.norm_le_of_le_le (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian hK0
    (le_trans (neg_nonpos.mpr (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hK0)).nonneg) h0)
    hMM_le

end TensorFirstTerm

end

end Indefinite.LApp
