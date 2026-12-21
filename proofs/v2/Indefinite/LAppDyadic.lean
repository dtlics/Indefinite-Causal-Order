import Indefinite.LAppDyadicA

/-!
# Dyadic step `eq:dyadic` and scale combination (`LAppDyadic`, `[L19]`)

Tier C module `LAppDyadic` (row `LAppDyadic` of Tier C outline Part 5.7, Lemma 9 chain).
The first, self-contained part `LAppDyadicA` (constants `Cd`, `CdSum`, `dyadicD`, **`dyadic_sum`**,
dyadic interval combinatorics, **`dyadicPieces`**, `KsetMid`, `ΔMid`, **`Δ`**, **`one_sub_Kt_eq`**,
**`Δ_le`**, `sum_ΔMid_scale_le`, `avAt_ref_ΔMid_le`, `norm_ptAt_ref_ΔMid_le`, `braPairVec`,
`restJointHoleProj`) is imported and re-exported; consumers (`LAppRetained`) import this file only.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:lost` (lines 172–209, `eq:dyadic`):
* For a left sibling `J` (with prefix `A` before `J`) and its right sibling `R` (lengths at most
  `ℓ`), `V` inserting the two Bell pairs on `R` with center `(R_reg, I_s)`, and `G` projecting onto
  the one-hole sectors whose remaining sites in `R` have first row at most `a_ℓ = jointRow n ℓ`,
  with `θ = λ / y`:
  `‖G V† Δ_J V G‖ ≤ C_d d_ℓ`, `d_ℓ = λ ℓ / (y N) + min {ℓ / N, θ + (a_ℓ + 1) / N}`.
* Short intervals (`[L19]`(2)–(3)): diagonal blocks equal `av_R Δ_J ⪯ θ (1 + θ)² |J| / N`;
  off-diagonal blocks `(t₁, t₂)` are submatrices of `N⁻¹ Δ_J^{T_R}`, each of norm at most
  `(1 + θ) / N`, giving `O(θ ℓ / N + ℓ / N)` by Schur's test.
* Long intervals (`[L19]`(4)): apply the symmetric extension (E11) and Gaussian representation
  (`LAppGaussMoments`, `LAppInvCompression`) independently to the `P`-tagged sites of `A` and of
  `J`.  With `H₁ = 1 + θ(Y₁ᵀ - 1)` and `H₂ = 1 + θ(Y₁ᵀ - 1) + θ(Y₂ᵀ - 1)` (both `⪰ 1/2` for
  `λ ≤ 1/4`), each compressed inverse lies within `8 θ² (1 + r_i / N)` of the resolvent;
  `H₁⁻¹ - H₂⁻¹ + 8 θ • 1` lies in `[0, 4 • 1]` and has compressed normalized trace
  `≤ 2 θ r₂ / N + 16 θ`.  Applying `eq:leg` (`LAppLeg.PortBoundAt.leg_fst_le`) pointwise and
  integrating yields `2 θ ℓ / N + 24 θ + 6 a_ℓ / N`.
* Combining scales (`[L19]`(5)–(6)): for `x` in the full-list typical sectors of every dyadic right
  sibling, `‖V† Δ_J x‖² ≤ ‖G V† Δ_J V G‖ ⟨Δ_J⟩_x`, the disjoint decreases at each scale sum to at
  most `I`, and Minkowski over scales with `dyadic_sum` yields the full bound.

**Plan.**  Tier C outline Part 5.7 (row `LAppDyadic`: imports `LAppWeightsDef`,
`LAppLeg`, `LAppInvCompression`, `LAppExceptional`; consumer `LAppRetained`), Part 3.2 (split
rule), P28 (FL11), P29 (FL24); lower-bound appendix outline `[L19]` (Parts 1.B and 2.B) and §5.3 entry
`LAppDyadic` (`dyadicPieces`, `one_sub_Kt_eq`, `Δ_le`, `dyadic_step`, `dyadic_sum`).

## Contents

* **Short-interval bound (`[L19]`(2)–(3)):** `norm_braPairVec_ΔMid_le`.
* **Tensor-power long-interval core (`[L19]`(4)):** `bellSitesLeft`, `bellSitesRight`,
  `bellRes2Diff`, `liftFirstCenter`, `avgFirst`, and **`long_interval_tensor_le`**.
* **Long-interval bound (`[L19]`(4)):** `dyadic_long_step`.
* **Main dyadic step (`[L19]`, FL24):** **`dyadic_step`** and `dyadic_step_Δ`.
* **Combining scales (`[L19]`(5)–(6), for `LAppRetained`):** `dyadic_scale_step` and
  **`sum_normSq_braPair_one_sub_K_le`**.

## Proof routes

* `norm_braPairVec_ΔMid_le`: split `M = braPairVec R * ΔMid A J θ * (braPairVec R)ᴴ` into its
  diagonal (`t₁ = t₂`) and off-diagonal (`t₁ ≠ t₂`) block parts on `RestCfg × R`.
  * Diagonal block `(t, t)`: entrywise, `∑_{u, i}` collapses to `avAt .ref (ΔMid A J θ)` (zero
    where `env'' t ≠ none`), whose norm is at most `θ (1 + θ)² |J| / N` by `avAt_ref_ΔMid_le`.
  * Off-diagonal block `(t₁, t₂)` (`t₁ ≠ t₂`): since `t₁, t₂ ∉ A ∪ J`, `ω₁''` must have
    `t₁ = none`, `t₂ = tagP i₂ u` and `ω₂''` must have `t₂ = none`, `t₁ = tagP i₁ u`; the entry is
    `N⁻¹ • (ptAt .ref (ΔMid A J θ)) (φ₁ ω₁'') (φ₂ ω₂'')` for injective maps `φ₁, φ₂` clearing
    `t₂` resp. `t₁`.  Hence `‖M_{t₁, t₂}‖ ≤ N⁻¹ ‖ptAt .ref ΔMid‖ ≤ (1 + θ) / N`
    (`norm_ptAt_ref_ΔMid_le`, `TC.sum_norm_sq_mulVec_le`).
  * Block Schur test (Cauchy–Schwarz over `t₂ ≠ t₁`) bounds the off-diagonal norm by
    `(1 + θ) |R| / N`.
* `long_interval_tensor_le`:
  1. Transfer by `symExtComp` twice (first on `r₁`, then on `r₂`, via `symExtComp_le_symExtComp_iff`
     and `symExtComp_center_mul`), noting `bellRes2Diff` is invariant under both site-permutation
     groups and `V, P_a` act on disjoint registers.
  2. Set `H₁(g₁) = (1 - θ) • 1 + θ • (gaussY g₁)ᵀ` and
     `H₂(g₁, g₂) = (1 - 2θ) • 1 + θ • (gaussY g₁)ᵀ + θ • (gaussY g₂)ᵀ` (`0 < θ = lam / y ≤ 1/4`,
     so `H₁ ⪰ 1/2`, `H₂ ⪰ 1/2`).
  3. Apply `gaussT_inv_sub_inv_le_of_var_le` and `inv_gaussT_le_gaussT_inv` (`c = 1/2`, `c³ = 1/8`)
     with `gaussT_const_add_smul`, `gaussT_sq_sub_sq_const_add_smul`, `gaussT_Yt`, `gaussT_Yt_sq`:
     for `K₁` the error is `≤ 8 θ² (1 + r₁ / N)`; for `K₂` compress over `g₂` first (error
     `≤ 8 θ² (1 + r₂ / N)`) and then over `g₁` (error `≤ 8 θ² (1 + r₁ / N)`).  Since
     `r₁ + r₂ ≤ 2 y N`, `y ≥ 1`, `lam ≤ 1/4`, we have `8 θ² (2 + (r₁ + r₂) / N) ≤ 32 lam θ ≤ 8 θ`
     and `8 θ² (1 + r₁ / N) ≤ 8 θ`.
  4. Since `H₁ ⪰ 1/2`, `H₂ ≥ H₁ - θ • 1 ≥ (1 - 2θ) • H₁`, so `H₂⁻¹ ≤ (1 - 2θ)⁻¹ • H₁⁻¹`, giving
     `H₂⁻¹ - H₁⁻¹ ≤ 4 θ • H₁⁻¹ ≤ 8 θ • 1`.  Thus `X(g₁, g₂) = H₁⁻¹ - H₂⁻¹ + 8 θ • 1` satisfies
     `0 ≤ X ≤ 4 • 1` pointwise.
  5. Apply `hPB.leg_fst_le` pointwise to `X(g₁, g₂)` and the rank-1 PSD spectator
     `|q₁(g₁)⟩⟨q₁(g₁)| ⊗ |q₂(g₂)⟩⟨q₂(g₂)|`, integrate quadratic forms over `g₂` then `g₁`
     (`gaussT_eq_integral_gaussBra`, `integrable_gaussT_inner`), bound
     `avgFirst (𝒯₁(𝒯₂(X))) ≤ (2 θ r₂ / N + 16 θ) • 1` from `hdiag` and step 3, and bound the `K₂`
     compression error using `hPB.sectorProj_mul_gram_mul_sectorProj_le` (`8 θ (1 + a / N) ≤
     8 θ + 2 a / N`).
* `dyadic_long_step`: decompose `MidCfg` and `RestCfg × R` orthogonally by the `P`-tagged subsets
  `(U₁, U₂, U_R)` of `(A, J, R)` and the fixed values on `A ∪ J ∪ R \ (U₁ ∪ U₂ ∪ U_R)` (preserved
  by `ΔMid`, `braPairVec`, `restJointHoleProj`); on each block `U_R` nonempty, `braPairVec` matches
  `insertVE U_R (Dat k × Dat k) E`, `restJointHoleProj` matches `holeSitesE.sectorProj` (absent
  tags kill `symProjAt`), `ΔMid` matches `bellRes2Diff (Dat k) U₁.card U₂.card θ`, and `hdiag`
  comes from `avAt_ref_ΔMid_le` applied to `(U₁, U₂)`; apply `long_interval_tensor_le`.
* `dyadic_step`: `min` of `norm_braPairVec_ΔMid_le` (via `norm_restJointHoleProj_le`) and
  `dyadic_long_step`, with `Cd = 24`.  `dyadic_step_Δ`: split `J = ∅` vs `J.Nonempty`.
* `dyadic_scale_step`: set `y = ΔMid A J (lam / y) *ᵥ x`, note `y = midJointSectorProj *ᵥ y`
  (`ΔMid_commute_midJointSectorProj`), apply `braPairVec_mul_midJointSectorProj`, write
  `‖G V† Δ x‖² = ⟪√Δ x, (√Δ V G V† √Δ) (√Δ x)⟫ ≤ ‖√Δ V G V† √Δ‖ ⟨Δ⟩_x`, use
  `‖M Mᴴ‖ = ‖Mᴴ M‖` with `M = √Δ V G`, and invoke `dyadic_step`.
* `sum_normSq_braPair_one_sub_K_le`: expand `1 - K_t` by `one_sub_weightK_eq_sum_dyadic`, apply
  Minkowski in `⊕_{t ∈ S} RestCfg` over `j ∈ Finset.range p`, use `dyadicRight_pairwise_disjoint`,
  `dyadic_scale_step`, `sum_ΔMid_scale_le`, and finish with `dyadic_sum`.

Private helpers go in the namespace `Indefinite.LApp.LAppDyadicAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Short-interval bound (`[L19]`(2)–(3)) -/

section ShortStep

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

namespace LAppDyadicAux

private theorem KsetMid_commute_of_commute' {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (A : Finset (Fin P.L)) (θ : ℝ) {X : CMatrix (MidCfg P k κ)}
    (hX : ∀ j ∈ A, Commute (LtMid P k κ j) X) :
    Commute (KsetMid P k κ A θ) X := by
  have h1 : Commute (1 + (θ : ℂ) • ∑ j ∈ A, LtMid P k κ j) X :=
    (Commute.one_left X).add_left ((Commute.sum_left A (fun j => LtMid P k κ j) X hX).smul_left (θ : ℂ))
  exact (commute_nonsing_inv h1.symm).symm

private theorem update_none_eq_self' {α β : Type*} [DecidableEq α] {f : α → Option β} {a : α}
    (ha : f a = none) : Function.update f a none = f := by
  funext s
  by_cases h : s = a
  · rw [h, Function.update_self, ha]
  · rw [Function.update_of_ne h]

private theorem norm_entry_le_norm' {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := TC.sum_norm_sq_mulVec_le A (Pi.single j (1 : ℂ))
  have h1 : ‖A i j‖ ^ 2 ≤ ∑ i' : m, ‖(A *ᵥ Pi.single j (1 : ℂ)) i'‖ ^ 2 := by
    have heq : (A *ᵥ Pi.single j (1 : ℂ)) i = A i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← heq]
    exact Finset.single_le_sum (f := fun i' => ‖(A *ᵥ Pi.single j (1 : ℂ)) i'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j' : n, ‖(Pi.single j (1 : ℂ) : n → ℂ) j'‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  rw [h2, mul_one] at h
  exact le_of_sq_le_sq (h1.trans h) (norm_nonneg A)

private theorem re_star_dotProduct_self' {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem kronecker_sum_right' {α β γ δ ε : Type*} [Fintype γ]
    (A : Matrix α β ℂ) (f : γ → Matrix δ ε ℂ) :
    A ⊗ₖ (∑ x : γ, f x) = ∑ x : γ, A ⊗ₖ f x := by
  ext ⟨a, d⟩ ⟨b, e⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kronecker_smul_right' {α β δ ε : Type*}
    (c : ℂ) (A : Matrix α β ℂ) (B : Matrix δ ε ℂ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext ⟨a, d⟩ ⟨b, e⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem kronecker_sub_right' {α β δ ε : Type*}
    (A : Matrix α β ℂ) (B₁ B₂ : Matrix δ ε ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨a, d⟩ ⟨b, e⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

private theorem kronecker_sub_left' {α β δ ε : Type*}
    (A₁ A₂ : Matrix α β ℂ) (B : Matrix δ ε ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨a, d⟩ ⟨b, e⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

private theorem submatrix_add' {α β γ δ : Type*} (f : α → γ) (g : β → δ) (A B : Matrix γ δ ℂ) :
    (A + B).submatrix f g = A.submatrix f g + B.submatrix f g := rfl

private theorem submatrix_smul' {α β γ δ : Type*} (f : α → γ) (g : β → δ) (c : ℂ) (A : Matrix γ δ ℂ) :
    (c • A).submatrix f g = c • A.submatrix f g := rfl

private theorem submatrix_sub' {α β γ δ : Type*} (f : α → γ) (g : β → δ) (A B : Matrix γ δ ℂ) :
    (A - B).submatrix f g = A.submatrix f g - B.submatrix f g := rfl

private theorem isHermitian_real_smul_one {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (((c : ℂ) • (1 : CMatrix α))).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm]
  split_ifs <;> simp

private theorem measurable_inv_entry_of_continuous {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [Fintype β] [DecidableEq β]
    {f : α → CMatrix β} (hf : Continuous f) (i j : β) :
    Measurable fun x => (f x)⁻¹ i j := by
  have hcont_entry : ∀ a b : β, Continuous fun x => f x a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hf)
  have hdet_cont : ∀ g : α → CMatrix β, (∀ a b, Continuous fun x => g x a b) →
      Continuous fun x => (g x).det := fun g hg => by
    have hEq : (fun x => (g x).det) = fun x =>
        ∑ σ : Equiv.Perm β, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a, g x (σ a) a :=
      funext fun x => by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun a _ => hg (σ a) a)
  have hadj : Continuous fun x => (f x).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine hdet_cont (fun x => (f x).updateRow j (Pi.single i 1)) fun a b => ?_
    by_cases ha : a = j
    · subst ha; simp [Matrix.updateRow_self]; exact continuous_const
    · simp [Matrix.updateRow_ne ha]; exact hcont_entry a b
  have hdet : Continuous fun x => (f x).det := hdet_cont f hcont_entry
  have hEq : (fun x => (f x)⁻¹ i j) = fun x => (f x).det⁻¹ * (f x).adjugate i j :=
    funext fun x => by rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hEq]
  exact hdet.measurable.inv.mul hadj.measurable

private theorem ΔMid_preserves_env {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] {A J : Finset (Fin P.L)} (θ : ℝ) {s : Fin P.L}
    (hs : s ∉ A ∪ J) (ω₁ ω₂ : MidCfg P k κ) (hn : ΔMid P k κ A J θ ω₁ ω₂ ≠ 0) :
    ω₁.2.2 s = ω₂.2.2 s := by
  have hK : ∀ (B : Finset (Fin P.L)), s ∉ B →
      ∀ u₁ u₂ : MidCfg P k κ, KsetMid P k κ B θ u₁ u₂ ≠ 0 → u₁.2.2 s = u₂.2.2 s := by
    intro B hsB
    have hcomm : ∀ (v : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)),
        Commute (KsetMid P k κ B θ)
          (Matrix.diagonal fun u : MidCfg P k κ => if u.2.2 s = v then (1 : ℂ) else 0) := by
      intro v
      refine LAppDyadicAux.KsetMid_commute_of_commute' P B θ fun j hjB => ?_
      have hjs : j ≠ s := fun he => hsB (he ▸ hjB)
      have htag : Commute (tagPProjMid P k κ j)
          (Matrix.diagonal fun u : MidCfg P k κ => if u.2.2 s = v then (1 : ℂ) else 0) := by
        have hd : tagPProjMid P k κ j =
            Matrix.diagonal fun u : MidCfg P k κ => if isSlotTagP P j (u.2.2 j) then 1 else 0 := by
          ext u₁ u₂; by_cases h : u₁ = u₂
          · subst h; simp [tagPProjMid, tagPProjEnv]
          · by_cases h1 : u₁.1 = u₂.1
            · simp [tagPProjMid, tagPProjEnv, h, show u₁.2 ≠ u₂.2 from fun h2 => h (Prod.ext h1 h2)]
            · simp [tagPProjMid, tagPProjEnv, h, h1]
        rw [hd]; change _ * _ = _ * _
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext u; ring
      have hbell : Commute ((midRegs P k κ).bellAt .ref (Ireg j))
          (Matrix.diagonal fun u : MidCfg P k κ => if u.2.2 s = v then (1 : ℂ) else 0) := by
        change _ * _ = _ * _
        ext u₁ u₂
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h0 : (midRegs P k κ).bellAt .ref (Ireg j) u₁ u₂ = 0
        · simp [h0]
        · have heq : u₁.2.2 s = u₂.2.2 s := by
            rw [TC.Regs.bellAt, TC.Regs.op2_apply] at h0
            cases hlk : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).link u₁ u₂ with
            | none => simp [hlk] at h0
            | some p =>
              have hset := ((TC.Lens.link_eq_some_iff
                ((midRegs P k κ).pair_lawful (by intro h; cases h))).mp hlk).2
              rw [← hset]
              simp only [TC.Lens.pair]
              split_ifs
              · exact (Function.update_of_ne hjs.symm _ _).symm
              · rfl
          rw [heq, mul_comm]
      exact htag.mul_left hbell
    intro u₁ u₂ hne
    by_contra hdiff
    have hc := congrFun (congrFun (hcomm (u₁.2.2 s)).eq u₁) u₂
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
    simp [Ne.symm hdiff] at hc
    exact hne hc.symm
  by_contra hdiff
  apply hn
  rw [ΔMid, Matrix.sub_apply]
  have h1 : KsetMid P k κ A θ ω₁ ω₂ = 0 := by
    by_contra h; exact hdiff (hK A (fun hsA => hs (Finset.mem_union_left J hsA)) ω₁ ω₂ h)
  have h2 : KsetMid P k κ (A ∪ J) θ ω₁ ω₂ = 0 := by
    by_contra h; exact hdiff (hK (A ∪ J) hs ω₁ ω₂ h)
  simp [h1, h2]

private theorem ΔMid_preserves_out {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (A J : Finset (Fin P.L)) (θ : ℝ) (ω₁ ω₂ : MidCfg P k κ)
    (hn : ΔMid P k κ A J θ ω₁ ω₂ ≠ 0) : ω₁.1 = ω₂.1 ∧ ω₁.2.1.1 = ω₂.2.1.1 ∧ ω₁.2.1.2.2 = ω₂.2.1.2.2 := by
  have hK : ∀ (B : Finset (Fin P.L)) (u₁ u₂ : MidCfg P k κ),
      KsetMid P k κ B θ u₁ u₂ ≠ 0 →
        u₁.1 = u₂.1 ∧ u₁.2.1.1 = u₂.2.1.1 ∧ u₁.2.1.2.2 = u₂.2.1.2.2 := by
    intro B
    have hcomm : ∀ (f : MidCfg P k κ → (TC.Dat k × Fin 2 × P.Junk) × Fin 2 × Fin 2)
        (hf_pres : ∀ (j : Fin P.L) (u₁ u₂ : MidCfg P k κ),
          (midRegs P k κ).bellAt .ref (Ireg j) u₁ u₂ ≠ 0 → f u₁ = f u₂)
        (v : (TC.Dat k × Fin 2 × P.Junk) × Fin 2 × Fin 2),
        Commute (KsetMid P k κ B θ)
          (Matrix.diagonal fun u : MidCfg P k κ => if f u = v then (1 : ℂ) else 0) := by
      intro f hf_pres v
      refine LAppDyadicAux.KsetMid_commute_of_commute' P B θ fun j _ => ?_
      have htag : Commute (tagPProjMid P k κ j)
          (Matrix.diagonal fun u : MidCfg P k κ => if f u = v then (1 : ℂ) else 0) := by
        have hd : tagPProjMid P k κ j =
            Matrix.diagonal fun u : MidCfg P k κ => if isSlotTagP P j (u.2.2 j) then 1 else 0 := by
          ext u₁ u₂; by_cases h : u₁ = u₂
          · subst h; simp [tagPProjMid, tagPProjEnv]
          · by_cases h1 : u₁.1 = u₂.1
            · simp [tagPProjMid, tagPProjEnv, h, show u₁.2 ≠ u₂.2 from fun h2 => h (Prod.ext h1 h2)]
            · simp [tagPProjMid, tagPProjEnv, h, h1]
        rw [hd]; change _ * _ = _ * _
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext u; ring
      have hbell : Commute ((midRegs P k κ).bellAt .ref (Ireg j))
          (Matrix.diagonal fun u : MidCfg P k κ => if f u = v then (1 : ℂ) else 0) := by
        change _ * _ = _ * _
        ext u₁ u₂; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h0 : (midRegs P k κ).bellAt .ref (Ireg j) u₁ u₂ = 0
        · simp [h0]
        · rw [hf_pres j u₁ u₂ h0, mul_comm]
      exact htag.mul_left hbell
    let f : MidCfg P k κ → (TC.Dat k × Fin 2 × P.Junk) × Fin 2 × Fin 2 :=
      fun u => (u.1, (u.2.1.1, u.2.1.2.2))
    have hf_pres : ∀ (j : Fin P.L) (u₁ u₂ : MidCfg P k κ),
        (midRegs P k κ).bellAt .ref (Ireg j) u₁ u₂ ≠ 0 → f u₁ = f u₂ := by
      intro j u₁ u₂ h0
      rw [TC.Regs.bellAt, TC.Regs.op2_apply] at h0
      cases hlk : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).link u₁ u₂ with
      | none => simp [hlk] at h0
      | some p =>
        have hset := ((TC.Lens.link_eq_some_iff
          ((midRegs P k κ).pair_lawful (by intro h; cases h))).mp hlk).2
        rw [← hset]
        simp only [TC.Lens.pair]
        split_ifs
        · rfl
        · rfl
    intro u₁ u₂ hne
    have hf : f u₁ = f u₂ := by
      by_contra hdiff
      have hc := congrFun (congrFun (hcomm f hf_pres (f u₁)).eq u₁) u₂
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      simp [Ne.symm hdiff] at hc
      exact hne hc.symm
    exact ⟨show (f u₁).1 = (f u₂).1 from congrArg Prod.fst hf,
      show (f u₁).2.1 = (f u₂).2.1 from congrArg (fun p => p.2.1) hf,
      show (f u₁).2.2 = (f u₂).2.2 from congrArg (fun p => p.2.2) hf⟩
  by_contra hdiff
  apply hn
  rw [ΔMid, Matrix.sub_apply]
  have h1 : KsetMid P k κ A θ ω₁ ω₂ = 0 := by by_contra h; exact hdiff (hK A ω₁ ω₂ h)
  have h2 : KsetMid P k κ (A ∪ J) θ ω₁ ω₂ = 0 := by by_contra h; exact hdiff (hK (A ∪ J) ω₁ ω₂ h)
  simp [h1, h2]

private theorem ΔMid_update_env_eq {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] {A J : Finset (Fin P.L)} (θ : ℝ) {s : Fin P.L}
    (hs : s ∉ A ∪ J) (v₁ v₂ : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ))
    (ω₁ ω₂ : MidCfg P k κ) :
    ΔMid P k κ A J θ (ω₁.1, (ω₁.2.1, Function.update ω₁.2.2 s v₁))
        (ω₂.1, (ω₂.2.1, Function.update ω₂.2.2 s v₁)) =
      ΔMid P k κ A J θ (ω₁.1, (ω₁.2.1, Function.update ω₁.2.2 s v₂))
        (ω₂.1, (ω₂.2.1, Function.update ω₂.2.2 s v₂)) := by
  have hK : ∀ (B : Finset (Fin P.L)), s ∉ B →
      ∀ (u₁ u₂ : MidCfg P k κ),
        KsetMid P k κ B θ (u₁.1, (u₁.2.1, Function.update u₁.2.2 s v₁))
            (u₂.1, (u₂.2.1, Function.update u₂.2.2 s v₁)) =
          KsetMid P k κ B θ (u₁.1, (u₁.2.1, Function.update u₁.2.2 s v₂))
            (u₂.1, (u₂.2.1, Function.update u₂.2.2 s v₂)) := by
    intro B hsB
    let upd : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → MidCfg P k κ → MidCfg P k κ :=
      fun v u => (u.1, (u.2.1, Function.update u.2.2 s v))
    have hshift : ∀ (v : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (M : CMatrix (MidCfg P k κ)),
        (∀ u₁ u₂, M u₁ u₂ ≠ 0 → u₁.2.2 s = u₂.2.2 s) →
        (∀ u₁ u₂, M (upd v u₁) (upd v u₂) = M u₁ u₂) →
        True := fun _ _ _ _ => trivial
    -- Cleaner: build the matrix `S` that swaps `s` value from `v₁` to `v₂` (an involution!),
    -- and show `S` commutes with `1 + θ ∑_B L_j`, hence with `KsetMid B θ`!
    let swapVal : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) :=
      fun v => if v = v₁ then v₂ else if v = v₂ then v₁ else v
    have hswap_inv : Function.Involutive swapVal := by
      intro v; dsimp only [swapVal]
      by_cases h1 : v = v₁
      · rw [h1]; by_cases h12 : v₁ = v₂
        · subst h12; simp
        · simp [Ne.symm h12]
      · by_cases h2 : v = v₂
        · rw [h2]; simp
        · simp [h1, h2]
    let e : Equiv.Perm (MidCfg P k κ) :=
      { toFun := fun u => (u.1, (u.2.1, Function.update u.2.2 s (swapVal (u.2.2 s))))
        invFun := fun u => (u.1, (u.2.1, Function.update u.2.2 s (swapVal (u.2.2 s))))
        left_inv := fun u => by
          refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
          by_cases hi : i = s
          · subst hi; simp [hswap_inv (u.2.2 i)]
          · simp [Function.update_of_ne hi]
        right_inv := fun u => by
          refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
          by_cases hi : i = s
          · subst hi; simp [hswap_inv (u.2.2 i)]
          · simp [Function.update_of_ne hi] }
    let M₁ := 1 + (θ : ℂ) • ∑ j ∈ B, LtMid P k κ j
    have hsub_M : M₁.submatrix e e = M₁ := by
      ext u₁ u₂
      simp only [M₁, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, e.injective.eq_iff]
      congr 2
      refine Finset.sum_congr rfl fun j hjB => ?_
      have hjs : j ≠ s := fun he => hsB (he ▸ hjB)
      simp only [LtMid, weightL, tagPProjMid, Matrix.mul_apply]
      have hd : ∀ (a b : MidCfg P k κ),
          ((1 : CMatrix _) ⊗ₖ tagPProjEnv P k κ j) a b =
            if a = b then if isSlotTagP P j (a.2.2 j) then 1 else 0 else 0 := fun a b => by
        by_cases hab : a = b
        · subst hab; simp [tagPProjEnv]
        · by_cases h1 : a.1 = b.1
          · simp [tagPProjEnv, hab, show a.2 ≠ b.2 from fun h2 => hab (Prod.ext h1 h2)]
          · simp [tagPProjEnv, hab, h1]
      simp_rw [hd]
      rw [Finset.sum_eq_single (e u₁) (fun b _ hb => by simp [hb.symm]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single u₁ (fun b _ hb => by simp [hb.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [if_true]
      have htj : (e u₁).2.2 j = u₁.2.2 j := Function.update_of_ne hjs _ _
      rw [htj]
      congr 1
      have hget_e : ∀ (u : MidCfg P k κ),
          (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).get (e u) =
            (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).get u := fun u => by
        have h1 : ((midRegs P k κ).lens .ref).get (e u) = ((midRegs P k κ).lens .ref).get u := rfl
        have h2 : ((midRegs P k κ).lens (Ireg j)).get (e u) = ((midRegs P k κ).lens (Ireg j)).get u := by
          change (TC.HasData.inField (k := k)).option.get ((e u).2.2 j) =
            (TC.HasData.inField (k := k)).option.get (u.2.2 j)
          rw [show (e u).2.2 j = u.2.2 j from Function.update_of_ne hjs _ _]
        simp only [TC.Lens.pair, h1, h2]
      have hset_e : ∀ (u : MidCfg P k κ) (p : TC.Dat k × TC.Dat k),
          (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).set (e u) p =
            e ((((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).set u p) := by
        intro u p
        have h1 : ((midRegs P k κ).lens .ref).get (e u) = ((midRegs P k κ).lens .ref).get u := rfl
        have h2 : ((midRegs P k κ).lens (Ireg j)).get (e u) = ((midRegs P k κ).lens (Ireg j)).get u := by
          change (TC.HasData.inField (k := k)).option.get ((e u).2.2 j) =
            (TC.HasData.inField (k := k)).option.get (u.2.2 j)
          rw [show (e u).2.2 j = u.2.2 j from Function.update_of_ne hjs _ _]
        simp only [TC.Lens.pair, h1, h2]
        split_ifs
        · refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
          change Function.update (Function.update u.2.2 s (swapVal (u.2.2 s))) j
              ((TC.HasData.inField (k := k)).option.set (Function.update u.2.2 s (swapVal (u.2.2 s)) j) p.2) i =
            Function.update (Function.update u.2.2 j ((TC.HasData.inField (k := k)).option.set (u.2.2 j) p.2)) s
              (swapVal (Function.update u.2.2 j ((TC.HasData.inField (k := k)).option.set (u.2.2 j) p.2) s)) i
          rw [Function.update_of_ne hjs, Function.update_of_ne hjs.symm]
          by_cases hi : i = s
          · subst hi; rw [Function.update_of_ne hjs.symm, Function.update_self, Function.update_self]
          · by_cases hij : i = j
            · subst hij; rw [Function.update_self, Function.update_of_ne hjs, Function.update_self]
            · rw [Function.update_of_ne hij, Function.update_of_ne hi,
                Function.update_of_ne hi, Function.update_of_ne hij]
        · rfl
      have hlink : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).link (e u₁) (e u₂) =
          (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).link u₁ u₂ := by
        simp only [TC.Lens.link, hget_e]
        cases (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).get u₁ <;>
          cases (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).get u₂ <;>
          try rfl
        rename_i p₁ p₂
        simp only [hset_e, e.injective.eq_iff]
      simp only [TC.Regs.bellAt, TC.Regs.op2_apply, hlink]
    have hsub_K : (KsetMid P k κ B θ).submatrix e e = KsetMid P k κ B θ := by
      have hinv_sub : (M₁⁻¹).submatrix e e = (M₁.submatrix e e)⁻¹ := by
        let U : CMatrix (MidCfg P k κ) := Matrix.of fun i j => if e i = j then 1 else 0
        have hUU : U * Uᴴ = 1 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e i)]
          · by_cases hij : i = j
            · subst hij; simp [U, Matrix.conjTranspose_apply]
            · have he : e j ≠ e i := fun h => hij (e.injective h).symm
              simp [U, Matrix.conjTranspose_apply, hij, he]
          · intro x _ hx; simp [U, Matrix.conjTranspose_apply, hx.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hUU' : Uᴴ * U = 1 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm i)]
          · by_cases hij : i = j
            · subst hij; simp [U, Matrix.conjTranspose_apply]
            · simp [U, Matrix.conjTranspose_apply, hij]
          · intro x _ hx
            have he : e x ≠ i := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
            simp [U, Matrix.conjTranspose_apply, he]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hsub_eq : ∀ (X : CMatrix (MidCfg P k κ)), X.submatrix e e = U * X * Uᴴ := fun X => by
          ext i j
          rw [Matrix.submatrix_apply, Matrix.mul_apply]
          rw [Finset.sum_eq_single (e j) (fun b _ hb => by
            simp [U, Matrix.conjTranspose_apply, hb.symm])
            (fun h => absurd (Finset.mem_univ _) h)]
          rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun b _ hb => by
            simp [U, hb.symm])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [U, Matrix.conjTranspose_apply]
        rw [hsub_eq, hsub_eq]
        by_cases hdet : IsUnit M₁.det
        · refine (Matrix.inv_eq_right_inv ?_).symm
          have h1 : U * M₁ * Uᴴ * (U * M₁⁻¹ * Uᴴ) = U * (M₁ * (Uᴴ * U) * M₁⁻¹) * Uᴴ := by
            simp only [Matrix.mul_assoc]
          rw [h1, hUU', Matrix.mul_one, Matrix.mul_nonsing_inv M₁ hdet, Matrix.mul_one, hUU]
        · have hdet' : ¬ IsUnit (U * M₁ * Uᴴ).det := by
            intro hu
            rw [Matrix.det_mul, Matrix.det_mul] at hu
            exact hdet ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hu.ne_zero).1).2).isUnit
          rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
            Matrix.nonsing_inv_apply_not_isUnit _ hdet', Matrix.mul_zero, Matrix.zero_mul]
      rw [KsetMid, hinv_sub, hsub_M]
    intro u₁ u₂
    have h := congrFun (congrFun hsub_K (upd v₁ u₁)) (upd v₁ u₂)
    have hev : ∀ u, e (upd v₁ u) = upd v₂ u := fun u => by
      refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
      by_cases hi : i = s
      · subst hi; simp [e, upd, swapVal]
      · simp [e, upd, Function.update_of_ne hi]
    rw [Matrix.submatrix_apply, hev, hev] at h
    exact h.symm
  simp only [ΔMid, Matrix.sub_apply,
    hK A (fun h => hs (Finset.mem_union_left J h)) ω₁ ω₂, hK (A ∪ J) hs ω₁ ω₂]

set_option maxHeartbeats 800000 in
private theorem norm_braPairVec_ΔMid_diag_le {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] {A J R : Finset (Fin P.L)}
    (hAJ : Disjoint A J) (hAR : Disjoint A R) (hJR : Disjoint J R) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Matrix.blockDiagonal (fun t : R =>
        Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ =>
          (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t) (ω₂'', t))‖ ≤
      θ * (1 + θ) ^ 2 * (J.card : ℝ) / (4 : ℝ) ^ k := by
  set c : ℝ := θ * (1 + θ) ^ 2 * (J.card : ℝ) / (4 : ℝ) ^ k
  have hc0 : 0 ≤ c := by positivity
  have hblk : ∀ t : R,
      0 ≤ (Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ =>
          (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t) (ω₂'', t)) ∧
      (Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ =>
          (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t) (ω₂'', t)) ≤
        (c : ℂ) • (1 : CMatrix (RestCfg P k κ)) := by
    intro t
    have ht_not : t.1 ∉ A ∪ J := fun h => by
      rcases Finset.mem_union.mp h with hA | hJ
      · exact Finset.disjoint_left.mp hAR hA t.2
      · exact Finset.disjoint_left.mp hJR hJ t.2
    let r₀ : TC.Dat k := fun _ => 0
    let ins : TC.Dat k → TC.Dat k → RestCfg P k κ → MidCfg P k κ :=
      fun r i ω'' => ((i, ω''.1), ((ω''.2.1.1, (r, ω''.2.1.2)),
        Function.update ω''.2.2 t.1 (some (slotLab P t.1 (.tagP r i)))))
    set M_t : CMatrix (RestCfg P k κ) := Matrix.of fun ω₁'' ω₂'' =>
      (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t) (ω₂'', t)
    have hM_eq : ∀ ω₁'' ω₂'', M_t ω₁'' ω₂'' =
        if ω₁''.2.2 t.1 = none ∧ ω₂''.2.2 t.1 = none then
          (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k,
            (midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) (ins r₀ i ω₁'') (ins r₀ i ω₂'')
        else 0 := by
      intro ω₁'' ω₂''
      change ∑ ω₂' : MidCfg P k κ, (∑ ω₁' : MidCfg P k κ,
        braPair P k κ t.1 ω₁'' ω₁' * ΔMid P k κ A J θ ω₁' ω₂') * star (braPair P k κ t.1 ω₂'' ω₂') = _
      by_cases h12 : ω₁''.2.2 t.1 = none ∧ ω₂''.2.2 t.1 = none
      · rw [if_pos h12]
        have hsum_ins : ∀ (ω'' : RestCfg P k κ), ω''.2.2 t.1 = none →
            ∀ (f : MidCfg P k κ → ℂ),
              ∑ ω' : MidCfg P k κ, braPair P k κ t.1 ω'' ω' * f ω' =
                (2 ^ k : ℂ)⁻¹ * ∑ p : TC.Dat k × TC.Dat k, f (ins p.1 p.2 ω'') := by
          intro ω'' ht0 f
          let pred : MidCfg P k κ → Prop := fun ω' =>
            ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧
              Function.update ω'.2.2 t.1 none = ω''.2.2 ∧
              ω'.2.2 t.1 = some (slotLab P t.1 (.tagP ω'.2.1.2.1 ω'.1.1))
          have hsub : ∑ ω' : MidCfg P k κ, braPair P k κ t.1 ω'' ω' * f ω' =
              ∑ p : TC.Dat k × TC.Dat k,
                braPair P k κ t.1 ω'' (ins p.1 p.2 ω'') * f (ins p.1 p.2 ω'') := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pred]
            have hz : ∑ ω' ∈ Finset.univ.filter (fun ω' => ¬ pred ω'),
                braPair P k κ t.1 ω'' ω' * f ω' = 0 :=
              Finset.sum_eq_zero fun ω' hω' => by
                have hnp := (Finset.mem_filter.mp hω').2
                have hb : braPair P k κ t.1 ω'' ω' = 0 := by
                  simp only [braPair, Matrix.of_apply, ite_eq_right_iff]
                  intro ⟨h1, h2, _, h4, h5⟩; exact absurd ⟨h1, h2, h4, h5⟩ hnp
                simp [hb]
            rw [hz, add_zero]; symm
            refine Finset.sum_nbij' (fun p => ins p.1 p.2 ω'')
              (fun ω' => (ω'.2.1.2.1, ω'.1.1)) ?_ ?_ ?_ ?_ ?_
            · intro ⟨r, i⟩ _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp [pred, ins, Function.update_idem, update_none_eq_self' ht0]
            · intro _ _; exact Finset.mem_univ _
            · intro ⟨r, i⟩ _; simp [ins]
            · intro ω' hω'
              obtain ⟨h1, h2, h4, h5⟩ := (Finset.mem_filter.mp hω').2
              have h2a : ω''.2.1.1 = ω'.2.1.1 := congrArg Prod.fst h2
              have h2b : ω''.2.1.2 = ω'.2.1.2.2 := congrArg Prod.snd h2
              refine Prod.ext (Prod.ext rfl h1) (Prod.ext
                (Prod.ext h2a (Prod.ext rfl h2b))
                (funext fun s => ?_))
              by_cases hs : s = t.1
              · subst hs; simp [ins, h5]
              · simp [ins, Function.update_of_ne hs, ← h4]
            · intro _ _; rfl
          have hcoeff : ∀ p : TC.Dat k × TC.Dat k,
              braPair P k κ t.1 ω'' (ins p.1 p.2 ω'') = (2 ^ k : ℂ)⁻¹ := by
            intro ⟨r, i⟩
            have hupd : Function.update (Function.update ω''.2.2 t.1
                (some (slotLab P t.1 (.tagP r i)))) t.1 none = ω''.2.2 := by
              rw [Function.update_idem, update_none_eq_self' ht0]
            simp only [braPair, Matrix.of_apply, ins, hupd, ht0, Function.update_self, and_self,
              ↓reduceIte]
            rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
            push_cast; rfl
          rw [hsub]; simp_rw [hcoeff, ← Finset.mul_sum]
        have hstep : ∑ ω₂' : MidCfg P k κ, (∑ ω₁' : MidCfg P k κ,
              braPair P k κ t.1 ω₁'' ω₁' * ΔMid P k κ A J θ ω₁' ω₂') *
              star (braPair P k κ t.1 ω₂'' ω₂') =
            (2 ^ k : ℂ)⁻¹ * (2 ^ k : ℂ)⁻¹ *
              ∑ p₁ : TC.Dat k × TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
                ΔMid P k κ A J θ (ins p₁.1 p₁.2 ω₁'') (ins p₂.1 p₂.2 ω₂'') := by
          have hstar : ∀ ω₂', star (braPair P k κ t.1 ω₂'' ω₂') = braPair P k κ t.1 ω₂'' ω₂' := by
            intro ω₂'; simp only [braPair, Matrix.of_apply]
            split_ifs
            · rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
            · simp
          simp_rw [hstar, hsum_ins ω₁'' h12.1]
          rw [show ∑ ω₂' : MidCfg P k κ,
                ((2 ^ k : ℂ)⁻¹ * ∑ p₁ : TC.Dat k × TC.Dat k, ΔMid P k κ A J θ (ins p₁.1 p₁.2 ω₁'') ω₂') *
                  braPair P k κ t.1 ω₂'' ω₂' =
              (2 ^ k : ℂ)⁻¹ * ∑ ω₂' : MidCfg P k κ, braPair P k κ t.1 ω₂'' ω₂' *
                ∑ p₁ : TC.Dat k × TC.Dat k, ΔMid P k κ A J θ (ins p₁.1 p₁.2 ω₁'') ω₂' by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
          rw [hsum_ins ω₂'' h12.2, ← mul_assoc, Finset.sum_comm]
        rw [hstep, mul_assoc]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hdiag_eval : ∑ i₁ : TC.Dat k, ∑ r₁ : TC.Dat k, ∑ p₂ : TC.Dat k × TC.Dat k,
              ΔMid P k κ A J θ (ins r₁ i₁ ω₁'') (ins p₂.1 p₂.2 ω₂'') =
            ∑ i : TC.Dat k, ∑ r : TC.Dat k,
              ΔMid P k κ A J θ (ins r i ω₁'') (ins r i ω₂'') := by
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_eq_single (r₁, i₁)]
          · intro ⟨r₂, i₂⟩ _ hne
            by_contra hn
            have henv := ΔMid_preserves_env P θ ht_not _ _ hn
            simp only [ins, Function.update_self, Option.some.injEq] at henv
            have htag := slotLab_injective P t.1 henv
            cases htag; exact hne rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hdiag_eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hav : (midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) (ins r₀ i ω₁'') (ins r₀ i ω₂'') =
            (2 ^ k : ℂ)⁻¹ * ∑ r : TC.Dat k,
              ΔMid P k κ A J θ (ins r i ω₁'') (ins r i ω₂'') := by
          rw [TC.Regs.avAt_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            show ((midRegs P k κ).op1 .ref 1) = 1 from by
              ext u₁ u₂; rw [show (midRegs P k κ).op1 .ref 1 = ((midRegs P k κ).lens .ref).op 1 from rfl,
                TC.Lens.op_apply, Matrix.one_apply]
              have hg1 : ((midRegs P k κ).lens .ref).get u₁ = some u₁.2.1.2.1 := rfl
              have hg2 : ((midRegs P k κ).lens .ref).get u₂ = some u₂.2.1.2.1 := rfl
              have hs1 : ((midRegs P k κ).lens .ref).set u₁ u₂.2.1.2.1 =
                  (u₁.1, ((u₁.2.1.1, (u₂.2.1.2.1, u₁.2.1.2.2)), u₁.2.2)) := rfl
              simp only [TC.Lens.link, hg1, hg2, hs1, Matrix.one_apply]
              by_cases h : u₁ = u₂
              · subst h; simp
              · simp only [if_neg h]; split_ifs with hs
                · by_cases hr : u₂.2.1.2.1 = u₁.2.1.2.1
                  · exact absurd (by
                      rw [← hs]
                      exact Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext hr.symm rfl)) rfl)) h
                  · simp [Ne.symm hr]
                · rfl,
            sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply, add_zero]
          congr 1
          have hE : ∀ (u₁ u₂ : MidCfg P k κ) (a b : TC.Dat k),
              ((midRegs P k κ).op1 .ref (Matrix.single a b 1)) u₁ u₂ =
                if u₁.2.1.2.1 = a ∧ u₂.2.1.2.1 = b ∧ u₁.1 = u₂.1 ∧ u₁.2.1.1 = u₂.2.1.1 ∧
                  u₁.2.1.2.2 = u₂.2.1.2.2 ∧ u₁.2.2 = u₂.2.2 then 1 else 0 := by
            intro u₁ u₂ a b
            rw [show (midRegs P k κ).op1 .ref _ = ((midRegs P k κ).lens .ref).op _ from rfl,
              TC.Lens.op_apply]
            have hg1 : ((midRegs P k κ).lens .ref).get u₁ = some u₁.2.1.2.1 := rfl
            have hg2 : ((midRegs P k κ).lens .ref).get u₂ = some u₂.2.1.2.1 := rfl
            have hs1 : ((midRegs P k κ).lens .ref).set u₁ u₂.2.1.2.1 =
                (u₁.1, ((u₁.2.1.1, (u₂.2.1.2.1, u₁.2.1.2.2)), u₁.2.2)) := rfl
            simp only [TC.Lens.link, hg1, hg2, hs1, Matrix.single_apply]
            by_cases h1 : (u₁.1, ((u₁.2.1.1, (u₂.2.1.2.1, u₁.2.1.2.2)), u₁.2.2)) = u₂
            · rw [if_pos h1]; dsimp only [Option.elim]
              have h1' : u₁.1 = u₂.1 ∧ u₁.2.1.1 = u₂.2.1.1 ∧ u₁.2.1.2.2 = u₂.2.1.2.2 ∧
                  u₁.2.2 = u₂.2.2 := by
                rcases u₁ with ⟨a1, ⟨b1, c1, d1⟩, e1⟩
                rcases u₂ with ⟨a2, ⟨b2, c2, d2⟩, e2⟩
                simp only [Prod.mk.injEq] at h1
                exact ⟨h1.1, h1.2.1.1, h1.2.1.2.2, h1.2.2⟩
              by_cases hab : u₁.2.1.2.1 = a ∧ u₂.2.1.2.1 = b
              · rw [if_pos ⟨hab.1.symm, hab.2.symm⟩, if_pos ⟨hab.1, hab.2, h1'⟩]
              · rw [if_neg (fun ⟨ha, hb⟩ => hab ⟨ha.symm, hb.symm⟩),
                    if_neg (fun ⟨ha, hb, _⟩ => hab ⟨ha, hb⟩)]
            · rw [if_neg h1]; dsimp only [Option.elim]
              rw [if_neg]; rintro ⟨_, _, h1', h2', h3', h4'⟩
              exact h1 (Prod.ext h1' (Prod.ext (Prod.ext h2' (Prod.ext rfl h3')) h4'))
          rw [Matrix.sum_apply, Finset.sum_eq_single r₀]
          · rw [Matrix.sum_apply]
            refine Finset.sum_congr rfl fun r _ => ?_
            let u₁_r : MidCfg P k κ :=
              ((i, ω₁''.1), ((ω₁''.2.1.1, (r, ω₁''.2.1.2)),
                Function.update ω₁''.2.2 t.1 (some (slotLab P t.1 (.tagP r₀ i)))))
            let u₂_r : MidCfg P k κ :=
              ((i, ω₂''.1), ((ω₂''.2.1.1, (r, ω₂''.2.1.2)),
                Function.update ω₂''.2.2 t.1 (some (slotLab P t.1 (.tagP r₀ i)))))
            rw [Matrix.mul_apply, Finset.sum_eq_single u₂_r]
            · rw [Matrix.mul_apply, Finset.sum_eq_single u₁_r]
              · have hE1 : ((midRegs P k κ).op1 .ref (Matrix.single r₀ r 1)) (ins r₀ i ω₁'') u₁_r = 1 := by
                  rw [hE]; simp [ins, u₁_r]
                have hE2 : ((midRegs P k κ).op1 .ref (Matrix.single r r₀ 1)) u₂_r (ins r₀ i ω₂'') = 1 := by
                  rw [hE]; simp [ins, u₂_r]
                rw [hE1, hE2, one_mul, mul_one]
                simpa only [ins, u₁_r, u₂_r, Function.update_idem] using
                  ΔMid_update_env_eq P θ ht_not
                    (some (slotLab P t.1 (.tagP r₀ i))) (some (slotLab P t.1 (.tagP r i)))
                    ((i, ω₁''.1), ((ω₁''.2.1.1, (r, ω₁''.2.1.2)), ω₁''.2.2))
                    ((i, ω₂''.1), ((ω₂''.2.1.1, (r, ω₂''.2.1.2)), ω₂''.2.2))
              · intro u _ hu; rw [hE, if_neg, zero_mul]
                rintro ⟨_, hr', h1, h2, h3, h4⟩
                exact hu (Prod.ext h1.symm (Prod.ext (Prod.ext h2.symm (Prod.ext hr' h3.symm)) h4.symm))
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro u _ hu; rw [hE, if_neg, mul_zero]
              rintro ⟨hr', _, h1, h2, h3, h4⟩
              exact hu (Prod.ext h1 (Prod.ext (Prod.ext h2 (Prod.ext hr' h3)) h4))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro a _ ha
            rw [Matrix.sum_apply]
            exact Finset.sum_eq_zero fun r _ => by
              rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun u _ => by
                rw [Matrix.mul_apply, Finset.sum_eq_zero fun u' _ => by
                  rw [hE, if_neg, zero_mul]
                  rintro ⟨ha', _⟩; exact ha ha'.symm, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        exact hav.symm
      · rw [if_neg h12]
        rcases not_and_or.mp h12 with h1 | h2
        · refine Finset.sum_eq_zero fun ω₂' _ => ?_
          rw [Finset.sum_eq_zero fun ω₁' _ => by
            have : braPair P k κ t.1 ω₁'' ω₁' = 0 := by
              simp only [braPair, Matrix.of_apply, ite_eq_right_iff]; intro ⟨_, _, ht0, _⟩; exact absurd ht0 h1
            simp [this], zero_mul]
        · refine Finset.sum_eq_zero fun ω₂' _ => ?_
          have : braPair P k κ t.1 ω₂'' ω₂' = 0 := by
            simp only [braPair, Matrix.of_apply, ite_eq_right_iff]; intro ⟨_, _, ht0, _⟩; exact absurd ht0 h2
          simp [this]
    have hav_b := avAt_ref_ΔMid_le P (k := k) (κ := κ) hAJ hθ
    have hM_H : M_t.IsHermitian := by
      ext ω₁'' ω₂''
      rw [Matrix.conjTranspose_apply, hM_eq, hM_eq]
      by_cases h12 : ω₁''.2.2 t.1 = none ∧ ω₂''.2.2 t.1 = none
      · rw [if_pos h12, if_pos h12.symm, star_mul', star_sum]
        have hc : star ((2 ^ k : ℂ)⁻¹) = (2 ^ k : ℂ)⁻¹ := by simp
        rw [hc]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        exact congrFun (congrFun (Matrix.nonneg_iff_posSemidef.mp hav_b.1).isHermitian.eq
          (ins r₀ i ω₁'')) (ins r₀ i ω₂'')
      · have h21 : ¬ (ω₂''.2.2 t.1 = none ∧ ω₁''.2.2 t.1 = none) := fun h => h12 h.symm
        simp [h12, h21]
    have hquad : ∀ (v' : RestCfg P k κ → ℂ),
        star v' ⬝ᵥ (M_t *ᵥ v') = (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k,
          star (fun u : MidCfg P k κ =>
            if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
              v' (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
            else 0) ⬝ᵥ
          ((midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) *ᵥ fun u : MidCfg P k κ =>
            if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
              v' (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
            else 0) := by
      intro v'
      let K : CMatrix (MidCfg P k κ) := (midRegs P k κ).avAt .ref (ΔMid P k κ A J θ)
      have hM_eqK : ∀ ω₁'' ω₂'' : RestCfg P k κ,
          M_t ω₁'' ω₂'' =
            if ω₁''.2.2 t.1 = none ∧ ω₂''.2.2 t.1 = none then
              (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k, K (ins r₀ i ω₁'') (ins r₀ i ω₂'')
            else 0 := hM_eq
      change star v' ⬝ᵥ (M_t *ᵥ v') = (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k,
        star (fun u : MidCfg P k κ =>
          if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
            v' (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
          else 0) ⬝ᵥ
        (K *ᵥ fun u : MidCfg P k κ =>
          if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
            v' (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
          else 0)
      let w' : TC.Dat k → MidCfg P k κ → ℂ := fun i u =>
        if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
          v' (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
        else 0
      have hreidx : ∀ (i : TC.Dat k) (f : MidCfg P k κ → ℂ),
          ∑ u : MidCfg P k κ, w' i u * f u =
            ∑ ω'' : RestCfg P k κ,
              (if ω''.2.2 t.1 = none then v' ω'' else 0) * f (ins r₀ i ω'') := by
        intro i f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : MidCfg P k κ => u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)))]
        have hz : ∑ u ∈ Finset.univ.filter (fun u : MidCfg P k κ =>
            ¬ (u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)))),
            w' i u * f u = 0 :=
          Finset.sum_eq_zero fun u hu => by simp [w', (Finset.mem_filter.mp hu).2]
        rw [hz, add_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ω'' : RestCfg P k κ => ω''.2.2 t.1 = none)]
        have hz' : ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ => ¬ ω''.2.2 t.1 = none),
            (if ω''.2.2 t.1 = none then v' ω'' else 0) * f (ins r₀ i ω'') = 0 :=
          Finset.sum_eq_zero fun ω'' hω'' => by simp [(Finset.mem_filter.mp hω'').2]
        rw [hz', add_zero]
        refine Finset.sum_nbij' (fun u => (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none)))
          (fun ω'' => ins r₀ i ω'') ?_ ?_ ?_ ?_ ?_
        · intro u _; simp
        · intro ω'' _; simp [ins]
        · intro u hu
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hu).2
          refine Prod.ext (Prod.ext h2.symm rfl) (Prod.ext (Prod.ext rfl (Prod.ext h1.symm rfl))
            (funext fun s => ?_))
          by_cases hs : s = t.1
          · subst hs; simp [ins, h3]
          · simp [ins, Function.update_of_ne hs]
        · intro ω'' hω''
          have ht0 := (Finset.mem_filter.mp hω'').2
          simp [ins, Function.update_idem, update_none_eq_self' ht0]
        · intro u hu
          have hc := (Finset.mem_filter.mp hu).2
          have hins : ins r₀ i (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none)) = u := by
            refine Prod.ext (Prod.ext hc.2.1.symm rfl)
              (Prod.ext (Prod.ext rfl (Prod.ext hc.1.symm rfl)) (funext fun s => ?_))
            by_cases hs : s = t.1
            · subst hs; simp [ins, hc.2.2]
            · simp [ins, Function.update_of_ne hs]
          simp [w', hc, hins]
      have hreidx_star : ∀ (i : TC.Dat k) (f : MidCfg P k κ → ℂ),
          ∑ u : MidCfg P k κ, star (w' i u) * f u =
            ∑ ω'' : RestCfg P k κ,
              star (if ω''.2.2 t.1 = none then v' ω'' else 0) * f (ins r₀ i ω'') := by
        intro i f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : MidCfg P k κ => u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)))]
        have hz : ∑ u ∈ Finset.univ.filter (fun u : MidCfg P k κ =>
            ¬ (u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)))),
            star (w' i u) * f u = 0 :=
          Finset.sum_eq_zero fun u hu => by simp [w', (Finset.mem_filter.mp hu).2]
        rw [hz, add_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ω'' : RestCfg P k κ => ω''.2.2 t.1 = none)]
        have hz' : ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ => ¬ ω''.2.2 t.1 = none),
            star (if ω''.2.2 t.1 = none then v' ω'' else 0) * f (ins r₀ i ω'') = 0 :=
          Finset.sum_eq_zero fun ω'' hω'' => by simp [(Finset.mem_filter.mp hω'').2]
        rw [hz', add_zero]
        refine Finset.sum_nbij' (fun u => (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none)))
          (fun ω'' => ins r₀ i ω'') ?_ ?_ ?_ ?_ ?_
        · intro u _; simp
        · intro ω'' _; simp [ins]
        · intro u hu
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hu).2
          refine Prod.ext (Prod.ext h2.symm rfl) (Prod.ext (Prod.ext rfl (Prod.ext h1.symm rfl))
            (funext fun s => ?_))
          by_cases hs : s = t.1
          · subst hs; simp [ins, h3]
          · simp [ins, Function.update_of_ne hs]
        · intro ω'' hω''
          have ht0 := (Finset.mem_filter.mp hω'').2
          simp [ins, Function.update_idem, update_none_eq_self' ht0]
        · intro u hu
          have hc := (Finset.mem_filter.mp hu).2
          have hins : ins r₀ i (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none)) = u := by
            refine Prod.ext (Prod.ext hc.2.1.symm rfl)
              (Prod.ext (Prod.ext rfl (Prod.ext hc.1.symm rfl)) (funext fun s => ?_))
            by_cases hs : s = t.1
            · subst hs; simp [ins, hc.2.2]
            · simp [ins, Function.update_of_ne hs]
          simp [w', hc, hins]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hM_eqK]
      rw [show (∑ ω₁'' : RestCfg P k κ, star (v' ω₁'') * ∑ ω₂'' : RestCfg P k κ,
              (if ω₁''.2.2 t.1 = none ∧ ω₂''.2.2 t.1 = none then
                (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k, K (ins r₀ i ω₁'') (ins r₀ i ω₂'')
              else 0) * v' ω₂'') =
            (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k,
              ∑ ω₁'' : RestCfg P k κ, star (if ω₁''.2.2 t.1 = none then v' ω₁'' else 0) *
                ∑ ω₂'' : RestCfg P k κ,
                  K (ins r₀ i ω₁'') (ins r₀ i ω₂'') *
                  (if ω₂''.2.2 t.1 = none then v' ω₂'' else 0) by
        trans ∑ ω₁'' : RestCfg P k κ, ∑ i : TC.Dat k, (2 ^ k : ℂ)⁻¹ *
          (star (if ω₁''.2.2 t.1 = none then v' ω₁'' else 0) *
            ∑ ω₂'' : RestCfg P k κ,
              K (ins r₀ i ω₁'') (ins r₀ i ω₂'') *
              (if ω₂''.2.2 t.1 = none then v' ω₂'' else 0))
        · refine Finset.sum_congr rfl fun ω₁'' _ => ?_
          by_cases h1 : ω₁''.2.2 t.1 = none
          · simp only [h1, true_and, if_true, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω₂'' _ => ?_
            by_cases h2 : ω₂''.2.2 t.1 = none
            · simp only [h2, if_true, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
            · simp [h2]
          · simp [h1]
        · rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ ω₁'' : RestCfg P k κ, star (if ω₁''.2.2 t.1 = none then v' ω₁'' else 0) *
              ∑ ω₂'' : RestCfg P k κ,
                K (ins r₀ i ω₁'') (ins r₀ i ω₂'') *
                (if ω₂''.2.2 t.1 = none then v' ω₂'' else 0)
          = ∑ ω₁'' : RestCfg P k κ, star (if ω₁''.2.2 t.1 = none then v' ω₁'' else 0) *
              ∑ u₂ : MidCfg P k κ, K (ins r₀ i ω₁'') u₂ * w' i u₂ :=
            Finset.sum_congr rfl fun ω₁'' _ => congrArg _ (by
              have h := (hreidx i (fun u₂ => K (ins r₀ i ω₁'') u₂)).symm
              simpa only [mul_comm] using h)
        _ = ∑ u₁ : MidCfg P k κ, star (w' i u₁) *
              ∑ u₂ : MidCfg P k κ, K u₁ u₂ * w' i u₂ :=
            (hreidx_star i (fun u₁ => ∑ u₂ : MidCfg P k κ, K u₁ u₂ * w' i u₂)).symm
    constructor
    · refine (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_H fun v => ?_).nonneg
      rw [hquad v]
      have h2k : (0 : ℂ) ≤ (2 ^ k : ℂ)⁻¹ := by
        rw [show (2 ^ k : ℂ)⁻¹ = (((2 : ℝ) ^ k)⁻¹ : ℝ) by push_cast; rfl]
        exact Complex.zero_le_real.mpr (by positivity)
      exact mul_nonneg h2k (Finset.sum_nonneg fun i _ =>
        (Matrix.nonneg_iff_posSemidef.mp hav_b.1).dotProduct_mulVec_nonneg _)
    · rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((isHermitian_real_smul_one c).sub hM_H) fun v => ?_
      let w : TC.Dat k → MidCfg P k κ → ℂ := fun i u =>
        if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
          v (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
        else 0
      have hreidx_star : ∀ (i : TC.Dat k) (f : MidCfg P k κ → ℂ),
          ∑ u : MidCfg P k κ, star (w i u) * f u =
            ∑ ω'' : RestCfg P k κ,
              star (if ω''.2.2 t.1 = none then v ω'' else 0) * f (ins r₀ i ω'') := by
        intro i f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : MidCfg P k κ => u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)))]
        have hz : ∑ u ∈ Finset.univ.filter (fun u : MidCfg P k κ =>
            ¬ (u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)))),
            star (w i u) * f u = 0 :=
          Finset.sum_eq_zero fun u hu => by simp [w, (Finset.mem_filter.mp hu).2]
        rw [hz, add_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ω'' : RestCfg P k κ => ω''.2.2 t.1 = none)]
        have hz' : ∑ ω'' ∈ Finset.univ.filter (fun ω'' : RestCfg P k κ => ¬ ω''.2.2 t.1 = none),
            star (if ω''.2.2 t.1 = none then v ω'' else 0) * f (ins r₀ i ω'') = 0 :=
          Finset.sum_eq_zero fun ω'' hω'' => by simp [(Finset.mem_filter.mp hω'').2]
        rw [hz', add_zero]
        refine Finset.sum_nbij' (fun u => (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none)))
          (fun ω'' => ins r₀ i ω'') ?_ ?_ ?_ ?_ ?_
        · intro u _; simp
        · intro ω'' _; simp [ins]
        · intro u hu
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hu).2
          refine Prod.ext (Prod.ext h2.symm rfl) (Prod.ext (Prod.ext rfl (Prod.ext h1.symm rfl))
            (funext fun s => ?_))
          by_cases hs : s = t.1
          · subst hs; simp [ins, h3]
          · simp [ins, Function.update_of_ne hs]
        · intro ω'' hω''
          have ht0 := (Finset.mem_filter.mp hω'').2
          simp [ins, Function.update_idem, update_none_eq_self' ht0]
        · intro u hu
          have hc := (Finset.mem_filter.mp hu).2
          have hins : ins r₀ i (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none)) = u := by
            refine Prod.ext (Prod.ext hc.2.1.symm rfl)
              (Prod.ext (Prod.ext rfl (Prod.ext hc.1.symm rfl)) (funext fun s => ?_))
            by_cases hs : s = t.1
            · subst hs; simp [ins, hc.2.2]
            · simp [ins, Function.update_of_ne hs]
          simp [w, hc, hins]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.one_mulVec, hquad v]
      have hle_sum : ∑ i : TC.Dat k,
            star (fun u : MidCfg P k κ =>
              if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
                v (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
              else 0) ⬝ᵥ
            ((midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) *ᵥ fun u : MidCfg P k κ =>
              if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
                v (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
              else 0) ≤
          ∑ i : TC.Dat k, (c : ℂ) *
            (star (fun u : MidCfg P k κ =>
              if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
                v (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
              else 0) ⬝ᵥ fun u : MidCfg P k κ =>
              if u.2.1.2.1 = r₀ ∧ u.1.1 = i ∧ u.2.2 t.1 = some (slotLab P t.1 (.tagP r₀ i)) then
                v (u.1.2, ((u.2.1.1, u.2.1.2.2), Function.update u.2.2 t.1 none))
              else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := (Matrix.le_iff.mp hav_b.2).dotProduct_mulVec_nonneg (w i)
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Matrix.one_mulVec, sub_nonneg] at h
        exact h
      have hnorm_i : ∀ i : TC.Dat k,
          (star (w i) ⬝ᵥ w i) ≤ star v ⬝ᵥ v := by
        intro i
        change ∑ u : MidCfg P k κ, star (w i u) * w i u ≤ star v ⬝ᵥ v
        rw [hreidx_star i (w i)]
        have hval : ∀ ω'' : RestCfg P k κ,
            star (if ω''.2.2 t.1 = none then v ω'' else 0) * w i (ins r₀ i ω'') =
              if ω''.2.2 t.1 = none then star (v ω'') * v ω'' else 0 := fun ω'' => by
          by_cases ht0 : ω''.2.2 t.1 = none
          · simp [w, ins, ht0, Function.update_idem, update_none_eq_self' ht0]
          · simp [ht0]
        simp_rw [hval]
        rw [dotProduct, ← sub_nonneg, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun ω'' _ => ?_
        by_cases ht0 : ω''.2.2 t.1 = none
        · simp [ht0]
        · simp only [ht0, if_false, sub_zero, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
          exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
      have h2k : (0 : ℂ) ≤ (2 ^ k : ℂ)⁻¹ := by
        rw [show (2 ^ k : ℂ)⁻¹ = (((2 : ℝ) ^ k)⁻¹ : ℝ) by push_cast; rfl]
        exact Complex.zero_le_real.mpr (by positivity)
      have hbound : (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k,
            (star (w i) ⬝ᵥ ((midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) *ᵥ w i)) ≤
          (c : ℂ) * (star v ⬝ᵥ v) := by
        calc (2 ^ k : ℂ)⁻¹ * ∑ i : TC.Dat k,
              (star (w i) ⬝ᵥ ((midRegs P k κ).avAt .ref (ΔMid P k κ A J θ) *ᵥ w i))
            ≤ (2 ^ k : ℂ)⁻¹ * ∑ _i : TC.Dat k, (c : ℂ) * (star v ⬝ᵥ v) :=
              mul_le_mul_of_nonneg_left (hle_sum.trans (Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hnorm_i i) (Complex.zero_le_real.mpr hc0))) h2k
          _ = (c : ℂ) * (star v ⬝ᵥ v) := by
              rw [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k two_ne_zero), one_mul]
      exact sub_nonneg.mpr hbound
  set M_diag := Matrix.blockDiagonal fun t : R =>
    Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ =>
      (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t) (ω₂'', t)
  have hH : M_diag.IsHermitian := by
    ext ⟨ω₁, t₁⟩ ⟨ω₂, t₂⟩
    simp only [Matrix.conjTranspose_apply, M_diag, Matrix.blockDiagonal_apply]
    by_cases ht : t₂ = t₁
    · subst ht
      simp only [↓reduceIte]
      exact congrFun (congrFun (Matrix.nonneg_iff_posSemidef.mp (hblk t₂).1).isHermitian.eq ω₁) ω₂
    · have ht' : t₁ ≠ t₂ := Ne.symm ht
      simp [ht, ht']
  have h0 : 0 ≤ M_diag := by
    refine (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_).nonneg
    simp only [M_diag, dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_nonneg fun t _ => ?_
    have := (Matrix.nonneg_iff_posSemidef.mp (hblk t).1).dotProduct_mulVec_nonneg (fun ω => v (ω, t))
    refine this.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun ω₁ _ => congrArg (star (v (ω₁, t)) * ·) ?_
    conv_rhs => rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single t (fun t' _ ht' => Finset.sum_eq_zero fun ω₂ _ => by simp [ht'.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
    exact Finset.sum_congr rfl fun ω₂ _ => by simp
  have hle : M_diag ≤ (c : ℂ) • (1 : CMatrix (RestCfg P k κ × R)) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_real_smul_one c).sub hH) fun v => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.one_mulVec]
    have hsplit : star v ⬝ᵥ v = ∑ t : R, star (fun ω => v (ω, t)) ⬝ᵥ fun ω => v (ω, t) := by
      simp only [dotProduct, Pi.star_apply]; exact Fintype.sum_prod_type_right _
    have hsplitM : star v ⬝ᵥ (M_diag *ᵥ v) = ∑ t : R,
        star (fun ω => v (ω, t)) ⬝ᵥ
          ((Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ =>
            (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t) (ω₂'', t)) *ᵥ
            fun ω => v (ω, t)) := by
      simp only [M_diag, dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω₁ _ =>
        congrArg (star (v (ω₁, t)) * ·) ?_
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single t (fun t' _ ht' => Finset.sum_eq_zero fun ω₂ _ => by simp [ht'.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
      exact Finset.sum_congr rfl fun ω₂ _ => by simp
    rw [hsplit, hsplitM, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun t _ => ?_
    have := (Matrix.le_iff.mp (hblk t).2).dotProduct_mulVec_nonneg (fun ω => v (ω, t))
    simpa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.one_mulVec] using this
  exact TC.norm_le_of_le_le hH hc0
    (le_trans (neg_nonpos.mpr (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hc0)).nonneg) h0)
    hle

private theorem norm_braPairVec_ΔMid_off_block_le {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] {A J R : Finset (Fin P.L)}
    (hAR : Disjoint A R) (hJR : Disjoint J R) {θ : ℝ} (hθ : 0 ≤ θ)
    {t₁ t₂ : R} (hne : t₁ ≠ t₂) :
    ‖Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ =>
        (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t₁) (ω₂'', t₂)‖ ≤
      (1 + θ) / (4 : ℝ) ^ k := by
  have ht12 : t₁.1 ≠ t₂.1 := fun h => hne (Subtype.ext h)
  have ht1_not : t₁.1 ∉ A ∪ J := fun h => by
    rcases Finset.mem_union.mp h with hA | hJ
    · exact Finset.disjoint_left.mp hAR hA t₁.2
    · exact Finset.disjoint_left.mp hJR hJ t₁.2
  have ht2_not : t₂.1 ∉ A ∪ J := fun h => by
    rcases Finset.mem_union.mp h with hA | hJ
    · exact Finset.disjoint_left.mp hAR hA t₂.2
    · exact Finset.disjoint_left.mp hJR hJ t₂.2
  let getTagP : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Option (TC.Dat k × TC.Dat k) :=
    fun t o => match P.pattern t, o with
      | false, some (.inl (.tagP r i)) => some (r, i)
      | true, some (.inr (.tagP r i)) => some (r, i)
      | _, _ => none
  have hgetTagP_iff : ∀ t o r i,
      getTagP t o = some (r, i) ↔ o = some (slotLab P t (.tagP r i)) := by
    intro t o r i
    cases hp : P.pattern t <;> cases o with
    | none => simp [getTagP, hp, slotLab]
    | some l =>
      cases l with
      | inl l₁ => cases l₁ <;> simp [getTagP, hp, slotLab]
      | inr l₂ => cases l₂ <;> simp [getTagP, hp, slotLab]
  let ins : Fin P.L → TC.Dat k → TC.Dat k → RestCfg P k κ → MidCfg P k κ :=
    fun t r i ω'' => ((i, ω''.1), ((ω''.2.1.1, (r, ω''.2.1.2)),
      Function.update ω''.2.2 t (some (slotLab P t (.tagP r i)))))
  let φ₁ : {ω₁'' : RestCfg P k κ // ω₁''.2.2 t₁.1 = none ∧ (getTagP t₂.1 (ω₁''.2.2 t₂.1)).isSome} →
      MidCfg P k κ := fun ⟨ω₁'', _, hs⟩ =>
    let p := (getTagP t₂.1 (ω₁''.2.2 t₂.1)).get hs
    ((p.2, ω₁''.1), ((ω₁''.2.1.1, (p.1, ω₁''.2.1.2)),
      Function.update (Function.update ω₁''.2.2 t₁.1 none) t₂.1 none))
  let φ₂ : {ω₂'' : RestCfg P k κ // ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome} →
      MidCfg P k κ := fun ⟨ω₂'', _, hs⟩ =>
    let p := (getTagP t₁.1 (ω₂''.2.2 t₁.1)).get hs
    ((p.2, ω₂''.1), ((ω₂''.2.1.1, (p.1, ω₂''.2.1.2)),
      Function.update (Function.update ω₂''.2.2 t₁.1 none) t₂.1 none))
  have hφ₁_inj : Function.Injective φ₁ := by
    rintro ⟨ω₁, h1a, hs1⟩ ⟨ω₂, h2a, hs2⟩ heq
    have hp1 : (getTagP t₂.1 (ω₁.2.2 t₂.1)).get hs1 = (getTagP t₂.1 (ω₂.2.2 t₂.1)).get hs2 :=
      Prod.ext (congrArg (fun u => u.2.1.2.1) heq) (congrArg (fun u => u.1.1) heq)
    apply Subtype.ext
    refine Prod.ext (congrArg (fun u => u.1.2) heq)
      (Prod.ext (Prod.ext (congrArg (fun u => u.2.1.1) heq) (congrArg (fun u => u.2.1.2.2) heq))
        (funext fun s => ?_))
    by_cases hst1 : s = t₁.1
    · subst hst1; exact h1a.trans h2a.symm
    · by_cases hst2 : s = t₂.1
      · subst hst2
        have h1' := (hgetTagP_iff t₂.1 (ω₁.2.2 t₂.1) _ _).mp (Option.some_get hs1).symm
        have h2' := (hgetTagP_iff t₂.1 (ω₂.2.2 t₂.1) _ _).mp (Option.some_get hs2).symm
        rw [h1', h2']
        exact congrArg (fun p => some (slotLab P t₂.1 (.tagP p.1 p.2))) hp1
      · have := congrFun (congrArg (fun u => u.2.2) heq) s
        simpa [φ₁, Function.update_of_ne hst1, Function.update_of_ne hst2] using this
  have hφ₂_inj : Function.Injective φ₂ := by
    rintro ⟨ω₁, h1a, hs1⟩ ⟨ω₂, h2a, hs2⟩ heq
    have hp1 : (getTagP t₁.1 (ω₁.2.2 t₁.1)).get hs1 = (getTagP t₁.1 (ω₂.2.2 t₁.1)).get hs2 :=
      Prod.ext (congrArg (fun u => u.2.1.2.1) heq) (congrArg (fun u => u.1.1) heq)
    apply Subtype.ext
    refine Prod.ext (congrArg (fun u => u.1.2) heq)
      (Prod.ext (Prod.ext (congrArg (fun u => u.2.1.1) heq) (congrArg (fun u => u.2.1.2.2) heq))
        (funext fun s => ?_))
    by_cases hst2 : s = t₂.1
    · subst hst2; exact h1a.trans h2a.symm
    · by_cases hst1 : s = t₁.1
      · subst hst1
        have h1' := (hgetTagP_iff t₁.1 (ω₁.2.2 t₁.1) _ _).mp (Option.some_get hs1).symm
        have h2' := (hgetTagP_iff t₁.1 (ω₂.2.2 t₁.1) _ _).mp (Option.some_get hs2).symm
        rw [h1', h2']
        exact congrArg (fun p => some (slotLab P t₁.1 (.tagP p.1 p.2))) hp1
      · have := congrFun (congrArg (fun u => u.2.2) heq) s
        simpa [φ₂, Function.update_of_ne hst1, Function.update_of_ne hst2] using this
  set B := Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ =>
    (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) (ω₁'', t₁) (ω₂'', t₂)
  set PT := (midRegs P k κ).ptAt .ref (ΔMid P k κ A J θ)
  have hsum_ins : ∀ (t : Fin P.L) (ω'' : RestCfg P k κ), ω''.2.2 t = none →
      ∀ (f : MidCfg P k κ → ℂ),
        ∑ ω' : MidCfg P k κ, braPair P k κ t ω'' ω' * f ω' =
          (2 ^ k : ℂ)⁻¹ * ∑ p : TC.Dat k × TC.Dat k, f (ins t p.1 p.2 ω'') := by
    intro t ω'' ht0 f
    let pred : MidCfg P k κ → Prop := fun ω' =>
      ω''.1 = ω'.1.2 ∧ ω''.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧
        Function.update ω'.2.2 t none = ω''.2.2 ∧
        ω'.2.2 t = some (slotLab P t (.tagP ω'.2.1.2.1 ω'.1.1))
    have hsub : ∑ ω' : MidCfg P k κ, braPair P k κ t ω'' ω' * f ω' =
        ∑ p : TC.Dat k × TC.Dat k,
          braPair P k κ t ω'' (ins t p.1 p.2 ω'') * f (ins t p.1 p.2 ω'') := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pred]
      have hz : ∑ ω' ∈ Finset.univ.filter (fun ω' => ¬ pred ω'),
          braPair P k κ t ω'' ω' * f ω' = 0 :=
        Finset.sum_eq_zero fun ω' hω' => by
          have hb : braPair P k κ t ω'' ω' = 0 := by
            simp only [braPair, Matrix.of_apply, ite_eq_right_iff]
            intro ⟨h1, h2, _, h4, h5⟩; exact absurd ⟨h1, h2, h4, h5⟩ (Finset.mem_filter.mp hω').2
          simp [hb]
      rw [hz, add_zero]; symm
      refine Finset.sum_nbij' (fun p => ins t p.1 p.2 ω'')
        (fun ω' => (ω'.2.1.2.1, ω'.1.1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨r, i⟩ _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [pred, ins, Function.update_idem, update_none_eq_self' ht0]
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨r, i⟩ _; simp [ins]
      · intro ω' hω'
        obtain ⟨h1, h2, h4, h5⟩ := (Finset.mem_filter.mp hω').2
        have h2a : ω''.2.1.1 = ω'.2.1.1 := congrArg Prod.fst h2
        have h2b : ω''.2.1.2 = ω'.2.1.2.2 := congrArg Prod.snd h2
        refine Prod.ext (Prod.ext rfl h1) (Prod.ext
          (Prod.ext h2a (Prod.ext rfl h2b))
          (funext fun s => ?_))
        by_cases hs : s = t
        · subst hs; simp [ins, h5]
        · simp [ins, Function.update_of_ne hs, ← h4]
      · intro _ _; rfl
    have hcoeff : ∀ p : TC.Dat k × TC.Dat k, braPair P k κ t ω'' (ins t p.1 p.2 ω'') = (2 ^ k : ℂ)⁻¹ := by
      intro ⟨r, i⟩
      have hupd : Function.update (Function.update ω''.2.2 t
          (some (slotLab P t (.tagP r i)))) t none = ω''.2.2 := by
        rw [Function.update_idem, update_none_eq_self' ht0]
      simp only [braPair, Matrix.of_apply, ins, hupd, ht0, Function.update_self, and_self, ↓reduceIte]
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    rw [hsub]; simp_rw [hcoeff, ← Finset.mul_sum]
  have hB_eq : ∀ (ω₁'' ω₂'' : RestCfg P k κ),
      B ω₁'' ω₂'' =
        if h₁ : ω₁''.2.2 t₁.1 = none ∧ (getTagP t₂.1 (ω₁''.2.2 t₂.1)).isSome then
          if h₂ : ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome then
            (4 ^ k : ℂ)⁻¹ * PT (φ₁ ⟨ω₁'', h₁⟩) (φ₂ ⟨ω₂'', h₂⟩)
          else 0
        else 0 := by
    intro ω₁'' ω₂''
    change ∑ ω₂' : MidCfg P k κ, (∑ ω₁' : MidCfg P k κ,
      braPair P k κ t₁.1 ω₁'' ω₁' * ΔMid P k κ A J θ ω₁' ω₂') *
      star (braPair P k κ t₂.1 ω₂'' ω₂') = _
    have hstar : ∀ ω₂', star (braPair P k κ t₂.1 ω₂'' ω₂') = braPair P k κ t₂.1 ω₂'' ω₂' := by
      intro ω₂'; simp only [braPair, Matrix.of_apply]
      split_ifs
      · rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      · simp
    simp_rw [hstar]
    by_cases h1 : ω₁''.2.2 t₁.1 = none ∧ (getTagP t₂.1 (ω₁''.2.2 t₂.1)).isSome
    · rw [dif_pos h1]
      by_cases h2 : ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome
      · rw [dif_pos h2]
        simp_rw [hsum_ins t₁.1 ω₁'' h1.1]
        rw [show ∑ ω₂' : MidCfg P k κ,
              ((2 ^ k : ℂ)⁻¹ * ∑ p₁ : TC.Dat k × TC.Dat k,
                ΔMid P k κ A J θ (ins t₁.1 p₁.1 p₁.2 ω₁'') ω₂') *
                braPair P k κ t₂.1 ω₂'' ω₂' =
            (2 ^ k : ℂ)⁻¹ * ∑ ω₂' : MidCfg P k κ, braPair P k κ t₂.1 ω₂'' ω₂' *
              ∑ p₁ : TC.Dat k × TC.Dat k, ΔMid P k κ A J θ (ins t₁.1 p₁.1 p₁.2 ω₁'') ω₂' by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
        rw [hsum_ins t₂.1 ω₂'' h2.1, ← mul_assoc,
          show (2 ^ k : ℂ)⁻¹ * (2 ^ k : ℂ)⁻¹ = (4 ^ k : ℂ)⁻¹ by
            rw [← mul_inv, ← mul_pow]; norm_num,
          Finset.sum_comm]
        congr 1
        let p₁₀ := (getTagP t₁.1 (ω₂''.2.2 t₁.1)).get h2.2
        let p₂₀ := (getTagP t₂.1 (ω₁''.2.2 t₂.1)).get h1.2
        have hlab1 : ω₂''.2.2 t₁.1 = some (slotLab P t₁.1 (.tagP p₁₀.1 p₁₀.2)) :=
          (hgetTagP_iff t₁.1 _ _ _).mp (Option.some_get h2.2).symm
        have hlab2 : ω₁''.2.2 t₂.1 = some (slotLab P t₂.1 (.tagP p₂₀.1 p₂₀.2)) :=
          (hgetTagP_iff t₂.1 _ _ _).mp (Option.some_get h1.2).symm
        rw [Finset.sum_eq_single p₁₀]
        · rw [Finset.sum_eq_single p₂₀]
          · have hpt_eval : PT (φ₁ ⟨ω₁'', h1⟩) (φ₂ ⟨ω₂'', h2⟩) =
                ΔMid P k κ A J θ
                  ((p₂₀.2, ω₁''.1), ((ω₁''.2.1.1, (p₁₀.1, ω₁''.2.1.2)),
                    Function.update (Function.update ω₁''.2.2 t₁.1 none) t₂.1 none))
                  ((p₁₀.2, ω₂''.1), ((ω₂''.2.1.1, (p₂₀.1, ω₂''.2.1.2)),
                    Function.update (Function.update ω₂''.2.2 t₁.1 none) t₂.1 none)) := by
              rcases h1 with ⟨h1a, h1b⟩
              rcases h2 with ⟨h2a, h2b⟩
              rw [show PT = (midRegs P k κ).ptAt .ref (ΔMid P k κ A J θ) from rfl,
                TC.Regs.ptAt_apply_of_get (midRegs P k κ) (a := .ref)
                  (u := p₂₀.1) (u' := p₁₀.1)
                  (by simp only [φ₁, p₂₀]; rfl)
                  (by simp only [φ₂, p₁₀]; rfl)]
              simp only [φ₁, φ₂, p₁₀, p₂₀]; rfl
            rw [hpt_eval]
            by_cases hi : p₁₀.2 = p₂₀.2
            · have hstep1 := ΔMid_update_env_eq P θ ht1_not
                (some (slotLab P t₁.1 (.tagP p₁₀.1 p₁₀.2))) none
                (ins t₁.1 p₁₀.1 p₁₀.2 ω₁'') (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'')
              have hL1 : Function.update (ins t₁.1 p₁₀.1 p₁₀.2 ω₁'').2.2 t₁.1
                    (some (slotLab P t₁.1 (.tagP p₁₀.1 p₁₀.2))) =
                  (ins t₁.1 p₁₀.1 p₁₀.2 ω₁'').2.2 := by simp [ins]
              have hR1 : Function.update (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'').2.2 t₁.1
                    (some (slotLab P t₁.1 (.tagP p₁₀.1 p₁₀.2))) =
                  (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'').2.2 := by
                simp [ins, Function.update_of_ne ht12, hlab1]
              rw [hL1, hR1] at hstep1
              rw [hstep1]
              have hstep2 := ΔMid_update_env_eq P θ ht2_not
                none (some (slotLab P t₂.1 (.tagP p₂₀.1 p₂₀.2)))
                ((p₁₀.2, ω₁''.1), ((ω₁''.2.1.1, (p₁₀.1, ω₁''.2.1.2)),
                  Function.update (ins t₁.1 p₁₀.1 p₁₀.2 ω₁'').2.2 t₁.1 none))
                ((p₂₀.2, ω₂''.1), ((ω₂''.2.1.1, (p₂₀.1, ω₂''.2.1.2)),
                  Function.update (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'').2.2 t₁.1 none))
              have hL2 : Function.update (Function.update (ins t₁.1 p₁₀.1 p₁₀.2 ω₁'').2.2 t₁.1 none)
                    t₂.1 (some (slotLab P t₂.1 (.tagP p₂₀.1 p₂₀.2))) =
                  Function.update (ins t₁.1 p₁₀.1 p₁₀.2 ω₁'').2.2 t₁.1 none := by
                simp [ins, Function.update_of_ne ht12.symm, hlab2]
              have hR2 : Function.update (Function.update (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'').2.2 t₁.1 none)
                    t₂.1 (some (slotLab P t₂.1 (.tagP p₂₀.1 p₂₀.2))) =
                  Function.update (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'').2.2 t₁.1 none := by
                simp [ins, Function.update_of_ne ht12.symm]
              rw [hL2, hR2] at hstep2
              rw [← hstep2, hi]
              have he1 : Function.update (Function.update (ins t₁.1 p₁₀.1 p₂₀.2 ω₁'').2.2 t₁.1 none)
                    t₂.1 none = Function.update (Function.update ω₁''.2.2 t₁.1 none) t₂.1 none := by
                funext s; by_cases hs2 : s = t₂.1
                · subst hs2; simp
                · by_cases hs1 : s = t₁.1
                  · subst hs1; simp [Function.update_of_ne ht12]
                  · simp [ins, Function.update_of_ne hs1, Function.update_of_ne hs2]
              have he2 : Function.update (Function.update (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'').2.2 t₁.1 none)
                    t₂.1 none = Function.update (Function.update ω₂''.2.2 t₁.1 none) t₂.1 none := by
                funext s; by_cases hs2 : s = t₂.1
                · subst hs2; simp
                · by_cases hs1 : s = t₁.1
                  · subst hs1; simp [Function.update_of_ne ht12]
                  · simp [ins, Function.update_of_ne hs1, Function.update_of_ne hs2]
              rw [he1, he2]
            · have h0L : ΔMid P k κ A J θ (ins t₁.1 p₁₀.1 p₁₀.2 ω₁'') (ins t₂.1 p₂₀.1 p₂₀.2 ω₂'') = 0 := by
                by_contra hn; exact hi (congrArg Prod.fst (ΔMid_preserves_out P A J θ _ _ hn).1)
              have h0R : ΔMid P k κ A J θ
                  ((p₂₀.2, ω₁''.1), ((ω₁''.2.1.1, (p₁₀.1, ω₁''.2.1.2)),
                    Function.update (Function.update ω₁''.2.2 t₁.1 none) t₂.1 none))
                  ((p₁₀.2, ω₂''.1), ((ω₂''.2.1.1, (p₂₀.1, ω₂''.2.1.2)),
                    Function.update (Function.update ω₂''.2.2 t₁.1 none) t₂.1 none)) = 0 := by
                by_contra hn; exact hi (congrArg Prod.fst (ΔMid_preserves_out P A J θ _ _ hn).1).symm
              rw [h0L, h0R]
          · intro ⟨r₂, i₂⟩ _ hp₂
            by_contra hn
            have henv := ΔMid_preserves_env P θ ht2_not _ _ hn
            simp only [ins, Function.update_of_ne ht12.symm, Function.update_self, hlab2,
              Option.some.injEq] at henv
            have htag := slotLab_injective P t₂.1 henv
            cases htag; exact hp₂ rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ⟨r₁, i₁⟩ _ hp₁
          refine Finset.sum_eq_zero fun p₂ _ => ?_
          by_contra hn
          have henv := ΔMid_preserves_env P θ ht1_not _ _ hn
          simp only [ins, Function.update_self, Function.update_of_ne ht12, hlab1,
            Option.some.injEq] at henv
          have htag := slotLab_injective P t₁.1 henv
          cases htag; exact hp₁ rfl
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dif_neg h2]
        rcases not_and_or.mp h2 with ht20 | htag1
        · refine Finset.sum_eq_zero fun ω₂' _ => ?_
          have : braPair P k κ t₂.1 ω₂'' ω₂' = 0 := by
            simp only [braPair, Matrix.of_apply, ite_eq_right_iff]; intro ⟨_, _, h0, _⟩; exact absurd h0 ht20
          simp [this]
        · refine Finset.sum_eq_zero fun ω₂' _ => ?_
          by_cases hb2 : braPair P k κ t₂.1 ω₂'' ω₂' = 0
          · simp [hb2]
          · have hupd2 : Function.update ω₂'.2.2 t₂.1 none = ω₂''.2.2 := by
              by_contra hnc; apply hb2
              simp only [braPair, Matrix.of_apply]
              exact if_neg fun ⟨_, _, _, h, _⟩ => hnc h
            have heq_t1 : ω₂'.2.2 t₁.1 = ω₂''.2.2 t₁.1 := by
              rw [← hupd2, Function.update_of_ne ht12]
            rw [hsum_ins t₁.1 ω₁'' h1.1]
            have hz : ∑ p₁ : TC.Dat k × TC.Dat k,
                ΔMid P k κ A J θ (ins t₁.1 p₁.1 p₁.2 ω₁'') ω₂' = 0 :=
              Finset.sum_eq_zero fun p₁ _ => by
                by_contra hn
                have henv := ΔMid_preserves_env P θ ht1_not _ _ hn
                simp only [ins, Function.update_self, heq_t1] at henv
                have hs := (hgetTagP_iff t₁.1 (ω₂''.2.2 t₁.1) p₁.1 p₁.2).mpr henv.symm
                exact htag1 (by simp [hs])
            simp [hz]
    · rw [dif_neg h1]
      rcases not_and_or.mp h1 with ht10 | htag2
      · refine Finset.sum_eq_zero fun ω₂' _ => ?_
        rw [Finset.sum_eq_zero fun ω₁' _ => by
          have : braPair P k κ t₁.1 ω₁'' ω₁' = 0 := by
            simp only [braPair, Matrix.of_apply, ite_eq_right_iff]; intro ⟨_, _, h0, _⟩; exact absurd h0 ht10
          simp [this], zero_mul]
      · refine Finset.sum_eq_zero fun ω₂' _ => ?_
        by_cases hb2 : braPair P k κ t₂.1 ω₂'' ω₂' = 0
        · simp [hb2]
        · have hlab2 : ω₂'.2.2 t₂.1 = some (slotLab P t₂.1 (.tagP ω₂'.2.1.2.1 ω₂'.1.1)) := by
            by_contra hnc; apply hb2
            simp only [braPair, Matrix.of_apply]
            exact if_neg fun ⟨_, _, _, _, h⟩ => hnc h
          rw [Finset.sum_eq_zero fun ω₁' _ => ?_, zero_mul]
          by_cases hb1 : braPair P k κ t₁.1 ω₁'' ω₁' = 0
          · simp [hb1]
          · have hupd1 : Function.update ω₁'.2.2 t₁.1 none = ω₁''.2.2 := by
              by_contra hnc; apply hb1
              simp only [braPair, Matrix.of_apply]
              exact if_neg fun ⟨_, _, _, h, _⟩ => hnc h
            have heq_t2 : ω₁'.2.2 t₂.1 = ω₁''.2.2 t₂.1 := by
              rw [← hupd1, Function.update_of_ne ht12.symm]
            have hz : ΔMid P k κ A J θ ω₁' ω₂' = 0 := by
              by_contra hn
              have henv := ΔMid_preserves_env P θ ht2_not _ _ hn
              rw [heq_t2, hlab2] at henv
              have hs := (hgetTagP_iff t₂.1 (ω₁''.2.2 t₂.1) ω₂'.2.1.2.1 ω₂'.1.1).mpr henv
              exact htag2 (by simp [hs])
            simp [hz]
  refine TC.norm_le_of_sum_norm_sq_le (by positivity) fun v => ?_
  have hsub_norm := TC.norm_submatrix_le PT hφ₁_inj hφ₂_inj
  have hpt_norm : ‖PT‖ ≤ 1 + θ := norm_ptAt_ref_ΔMid_le P A J hθ
  let u : {ω₂'' : RestCfg P k κ // ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome} → ℂ :=
    fun q => v q.1
  have hmul : ∑ ω₁'' : RestCfg P k κ, ‖(B *ᵥ v) ω₁''‖ ^ 2 =
      ((4 : ℝ) ^ k)⁻¹ ^ 2 * ∑ q₁, ‖((PT.submatrix φ₁ φ₂) *ᵥ u) q₁‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω₁'' : RestCfg P k κ => ω₁''.2.2 t₁.1 = none ∧ (getTagP t₂.1 (ω₁''.2.2 t₂.1)).isSome)]
    have hz : ∑ ω₁'' ∈ Finset.univ.filter (fun ω₁'' : RestCfg P k κ =>
        ¬ (ω₁''.2.2 t₁.1 = none ∧ (getTagP t₂.1 (ω₁''.2.2 t₂.1)).isSome)),
        ‖(B *ᵥ v) ω₁''‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun ω₁'' hω₁'' => by
        have h0 : (B *ᵥ v) ω₁'' = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun ω₂'' _ => by
            rw [hB_eq, dif_neg (Finset.mem_filter.mp hω₁'').2, zero_mul]
        simp [h0]
    rw [hz, add_zero, Finset.mul_sum]
    have hst : ∑ ω₁'' ∈ Finset.univ.filter (fun ω₁'' : RestCfg P k κ =>
          ω₁''.2.2 t₁.1 = none ∧ (getTagP t₂.1 (ω₁''.2.2 t₂.1)).isSome), ‖(B *ᵥ v) ω₁''‖ ^ 2 =
        ∑ q₁ : {ω₁'' : RestCfg P k κ // ω₁''.2.2 t₁.1 = none ∧ (getTagP t₂.1 (ω₁''.2.2 t₂.1)).isSome},
          ‖(B *ᵥ v) q₁.1‖ ^ 2 := by
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) (fun _ => by simp)
        fun _ _ => rfl
    rw [hst]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    have heq : (B *ᵥ v) q₁.1 = (4 ^ k : ℂ)⁻¹ * ((PT.submatrix φ₁ φ₂) *ᵥ u) q₁ := by
      simp only [Matrix.mulVec, dotProduct, hB_eq, dif_pos q₁.2]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ω₂'' : RestCfg P k κ => ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome)]
      have hz2 : ∑ ω₂'' ∈ Finset.univ.filter (fun ω₂'' : RestCfg P k κ =>
          ¬ (ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome)),
          (if h₂ : ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome then
            (4 ^ k : ℂ)⁻¹ * PT (φ₁ q₁) (φ₂ ⟨ω₂'', h₂⟩) else 0) * v ω₂'' = 0 :=
        Finset.sum_eq_zero fun ω₂'' hω₂'' => by rw [dif_neg (Finset.mem_filter.mp hω₂'').2, zero_mul]
      rw [hz2, add_zero, Finset.mul_sum, ← Finset.sum_coe_sort]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) (fun _ => by simp) fun q₂ _ => ?_
      rw [dif_pos (Finset.mem_filter.mp q₂.2).2, mul_assoc]; rfl
    rw [heq, norm_mul, mul_pow]
    congr 1
    rw [show (4 ^ k : ℂ)⁻¹ = ((((4 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hmul]
  have hu_le : ∑ q₂, ‖u q₂‖ ^ 2 ≤ ∑ ω₂'' : RestCfg P k κ, ‖v ω₂''‖ ^ 2 := by
    have hst : (∑ q₂, ‖u q₂‖ ^ 2) = ∑ ω₂'' ∈ Finset.univ.filter (fun ω₂'' : RestCfg P k κ =>
        ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome), ‖v ω₂''‖ ^ 2 := by
      let s := Finset.univ.filter fun ω₂'' : RestCfg P k κ =>
        ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome
      let e : {ω₂'' : RestCfg P k κ // ω₂''.2.2 t₂.1 = none ∧ (getTagP t₁.1 (ω₂''.2.2 t₁.1)).isSome} ≃ ↥s :=
        { toFun := fun q => ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩
          invFun := fun q => ⟨q.1, (Finset.mem_filter.mp q.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Fintype.sum_equiv e (fun q => ‖u q‖ ^ 2) (fun q => ‖v q.1‖ ^ 2) fun _ => rfl).trans
        (Finset.sum_coe_sort s fun ω₂'' => ‖v ω₂''‖ ^ 2)
    rw [hst]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc ((4 : ℝ) ^ k)⁻¹ ^ 2 * ∑ q₁, ‖((PT.submatrix φ₁ φ₂) *ᵥ u) q₁‖ ^ 2
      ≤ ((4 : ℝ) ^ k)⁻¹ ^ 2 * (‖PT.submatrix φ₁ φ₂‖ ^ 2 * ∑ q₂, ‖u q₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (TC.sum_norm_sq_mulVec_le _ _) (sq_nonneg _)
    _ ≤ ((4 : ℝ) ^ k)⁻¹ ^ 2 * ((1 + θ) ^ 2 * ∑ ω₂'' : RestCfg P k κ, ‖v ω₂''‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hsub_norm.trans hpt_norm) 2) hu_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
          (sq_nonneg _)
    _ = ((1 + θ) / (4 : ℝ) ^ k) ^ 2 * ∑ ω₂'' : RestCfg P k κ, ‖v ω₂''‖ ^ 2 := by ring

end LAppDyadicAux

/-- **Short-interval bound (`[L19]`(2)–(3)):** diagonal blocks cost `θ (1 + θ)² |J| / N` and
off-diagonal blocks cost `(1 + θ) |R| / N` by partial transpose and Schur's test. -/
theorem norm_braPairVec_ΔMid_le {A J R : Finset (Fin P.L)}
    (hAJ : Disjoint A J) (hAR : Disjoint A R) (hJR : Disjoint J R) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ‖ ≤
      θ * (1 + θ) ^ 2 * (J.card : ℝ) / (4 : ℝ) ^ k + (1 + θ) * (R.card : ℝ) / (4 : ℝ) ^ k := by
  set M := braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ
  set M_diag : CMatrix (RestCfg P k κ × R) := Matrix.blockDiagonal fun t : R =>
    Matrix.of fun ω₁'' ω₂'' : RestCfg P k κ => M (ω₁'', t) (ω₂'', t)
  set M_off : CMatrix (RestCfg P k κ × R) := M - M_diag
  have hM_split : M = M_diag + M_off := (add_sub_cancel M_diag M).symm
  have hdiag_le := LAppDyadicAux.norm_braPairVec_ΔMid_diag_le P (k := k) (κ := κ) hAJ hAR hJR hθ
  have hoff_le : ‖M_off‖ ≤ (1 + θ) * (R.card : ℝ) / (4 : ℝ) ^ k := by
    refine TC.norm_le_of_sum_norm_sq_le
      (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)) fun x => ?_
    have hblock_eq : ∀ (ω₁'' : RestCfg P k κ) (t₁ : R),
        (M_off *ᵥ x) (ω₁'', t₁) =
          ∑ t₂ ∈ Finset.univ.erase t₁,
            ((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁'' := by
      intro ω₁'' t₁
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₁)]
      have hself : ∑ ω₂'' : RestCfg P k κ, M_off (ω₁'', t₁) (ω₂'', t₁) * x (ω₂'', t₁) = 0 :=
        Finset.sum_eq_zero fun ω₂'' _ => by simp [M_off, M_diag]
      rw [hself, zero_add]
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun ω₂'' _ => ?_
      have hne : t₁ ≠ t₂ := (Finset.mem_erase.mp ht₂).1.symm
      simp [M_off, M_diag, Matrix.blockDiagonal_apply, if_neg hne]
    rw [Fintype.sum_prod_type_right]
    have hrow : ∀ t₁ : R,
        ∑ ω₁'' : RestCfg P k κ, ‖(M_off *ᵥ x) (ω₁'', t₁)‖ ^ 2 ≤
          ((1 + θ) / (4 : ℝ) ^ k) ^ 2 * (R.card : ℝ) *
            ∑ t₂ : R, ∑ ω₂'' : RestCfg P k κ, ‖x (ω₂'', t₂)‖ ^ 2 := by
      intro t₁
      have htri : ∀ ω₁'' : RestCfg P k κ,
          ‖(M_off *ᵥ x) (ω₁'', t₁)‖ ^ 2 ≤
            (R.card : ℝ) * ∑ t₂ ∈ Finset.univ.erase t₁,
              ‖((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖ ^ 2 := by
        intro ω₁''
        rw [hblock_eq ω₁'' t₁]
        have h1 : ‖∑ t₂ ∈ Finset.univ.erase t₁,
              ((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖ ≤
            ∑ t₂ ∈ Finset.univ.erase t₁,
              ‖((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖ :=
          norm_sum_le _ _
        have h2 : (∑ t₂ ∈ Finset.univ.erase t₁,
              ‖((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖) ^ 2 ≤
            ((Finset.univ.erase t₁).card : ℝ) * ∑ t₂ ∈ Finset.univ.erase t₁,
              ‖((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖ ^ 2 := by
          let s := Finset.univ.erase t₁
          let f : R → ℝ := fun t₂ =>
            ‖((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖
          have hcs : (∑ t₂ ∈ s, f t₂ * 1) ^ 2 ≤ (∑ t₂ ∈ s, f t₂ ^ 2) * ∑ _t₂ ∈ s, (1 : ℝ) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => 1)
          simpa [mul_comm, s, f] using hcs
        have hcard : ((Finset.univ.erase t₁).card : ℝ) ≤ (R.card : ℝ) := by
          have : (Finset.univ.erase t₁).card ≤ (Finset.univ : Finset R).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
          exact (Nat.cast_le.mpr this).trans_eq (by simp)
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
          (h2.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      calc ∑ ω₁'' : RestCfg P k κ, ‖(M_off *ᵥ x) (ω₁'', t₁)‖ ^ 2
          ≤ ∑ ω₁'' : RestCfg P k κ, (R.card : ℝ) * ∑ t₂ ∈ Finset.univ.erase t₁,
              ‖((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖ ^ 2 :=
            Finset.sum_le_sum fun ω₁'' _ => htri ω₁''
        _ = (R.card : ℝ) * ∑ t₂ ∈ Finset.univ.erase t₁, ∑ ω₁'' : RestCfg P k κ,
              ‖((Matrix.of fun a b => M (a, t₁) (b, t₂)) *ᵥ fun b => x (b, t₂)) ω₁''‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (R.card : ℝ) * ∑ t₂ ∈ Finset.univ.erase t₁,
              ((1 + θ) / (4 : ℝ) ^ k) ^ 2 * ∑ ω₂'' : RestCfg P k κ, ‖x (ω₂'', t₂)‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₂ ht₂ => ?_) (Nat.cast_nonneg _)
            have hne : t₁ ≠ t₂ := (Finset.mem_erase.mp ht₂).1.symm
            have hb := LAppDyadicAux.norm_braPairVec_ΔMid_off_block_le P (k := k) (κ := κ)
              hAR hJR hθ hne
            exact (TC.sum_norm_sq_mulVec_le _ _).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ ≤ (R.card : ℝ) * ∑ t₂ : R,
              ((1 + θ) / (4 : ℝ) ^ k) ^ 2 * ∑ ω₂'' : RestCfg P k κ, ‖x (ω₂'', t₂)‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset _ _) fun _ _ _ => by positivity) (Nat.cast_nonneg _)
        _ = ((1 + θ) / (4 : ℝ) ^ k) ^ 2 * (R.card : ℝ) *
              ∑ t₂ : R, ∑ ω₂'' : RestCfg P k κ, ‖x (ω₂'', t₂)‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
    calc ∑ t₁ : R, ∑ ω₁'' : RestCfg P k κ, ‖(M_off *ᵥ x) (ω₁'', t₁)‖ ^ 2
        ≤ ∑ _t₁ : R, ((1 + θ) / (4 : ℝ) ^ k) ^ 2 * (R.card : ℝ) *
            ∑ t₂ : R, ∑ ω₂'' : RestCfg P k κ, ‖x (ω₂'', t₂)‖ ^ 2 :=
          Finset.sum_le_sum fun t₁ _ => hrow t₁
      _ = ((1 + θ) * (R.card : ℝ) / (4 : ℝ) ^ k) ^ 2 *
            ∑ p : RestCfg P k κ × R, ‖x p‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            Fintype.sum_prod_type_right]
          ring
  rw [hM_split]
  exact (norm_add_le M_diag M_off).trans (add_le_add hdiag_le hoff_le)

end ShortStep

/-! ### Tensor-power core of the long-interval bound (`[L19]`(4)) -/

section LongTensor

/-- The Bell sum on `c × TensorPower c r₁`, lifted to `c × (TensorPower c r₁ × TensorPower c r₂)`. -/
def bellSitesLeft (c : Type) [Fintype c] [DecidableEq c] (r₁ r₂ : ℕ) :
    Matrix (c × (TensorPower c r₁ × TensorPower c r₂))
      (c × (TensorPower c r₁ × TensorPower c r₂)) ℂ :=
  (bellSites (c := c) r₁ ⊗ₖ (1 : Matrix (TensorPower c r₂) (TensorPower c r₂) ℂ)).submatrix
    (Equiv.prodAssoc c (TensorPower c r₁) (TensorPower c r₂)).symm
    (Equiv.prodAssoc c (TensorPower c r₁) (TensorPower c r₂)).symm

/-- The Bell sum on `c × TensorPower c r₂`, lifted to `c × (TensorPower c r₁ × TensorPower c r₂)`. -/
def bellSitesRight (c : Type) [Fintype c] [DecidableEq c] (r₁ r₂ : ℕ) :
    Matrix (c × (TensorPower c r₁ × TensorPower c r₂))
      (c × (TensorPower c r₁ × TensorPower c r₂)) ℂ :=
  (bellSites (c := c) r₂ ⊗ₖ (1 : Matrix (TensorPower c r₁) (TensorPower c r₁) ℂ)).submatrix
    (fun p => ((p.1, p.2.2), p.2.1))
    (fun p => ((p.1, p.2.2), p.2.1))

/-- Resolvent difference `K₁ - K₂ = (1 + θ S₁)⁻¹ - (1 + θ (S₁ + S₂))⁻¹` on
`c × (TensorPower c r₁ × TensorPower c r₂)`. -/
def bellRes2Diff (c : Type) [Fintype c] [DecidableEq c] (r₁ r₂ : ℕ) (θ : ℝ) :
    Matrix (c × (TensorPower c r₁ × TensorPower c r₂))
      (c × (TensorPower c r₁ × TensorPower c r₂)) ℂ :=
  (1 + (θ : ℂ) • bellSitesLeft c r₁ r₂)⁻¹ -
    (1 + (θ : ℂ) • (bellSitesLeft c r₁ r₂ + bellSitesRight c r₁ r₂))⁻¹

/-- Lift an operator on `c × (TensorPower c r₁ × TensorPower c r₂)` to
`FullIdx ι (c × c) × (TensorPower c r₁ × TensorPower c r₂)` acting on the first center leg and the
spectator `(w₁, w₂)`, and as the identity on the second center leg and all partners. -/
def liftFirstCenter (ι c : Type) [Fintype ι] [Fintype c] [DecidableEq c] (r₁ r₂ : ℕ)
    (M : Matrix (c × (TensorPower c r₁ × TensorPower c r₂))
      (c × (TensorPower c r₁ × TensorPower c r₂)) ℂ) :
    Matrix (FullIdx ι (c × c) × (TensorPower c r₁ × TensorPower c r₂))
      (FullIdx ι (c × c) × (TensorPower c r₁ × TensorPower c r₂)) ℂ :=
  (M ⊗ₖ (1 : Matrix (c × (ι → c × c)) (c × (ι → c × c)) ℂ)).submatrix
    (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
    (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))

/-- Normalized partial trace over the first factor `c` of `c × E`. -/
def avgFirst (c E : Type) [Fintype c] [Fintype E] (M : Matrix (c × E) (c × E) ℂ) :
    Matrix E E ℂ :=
  (Fintype.card c : ℂ)⁻¹ • ∑ z : c, Matrix.of fun e e' => M (z, e) (z, e')

namespace LAppDyadicAux

private theorem bellSites_posSemidef (c : Type) [Fintype c] [DecidableEq c] [Nonempty c] (m : ℕ) :
    (bellSites (c := c) m).PosSemidef := by
  rw [bellSites]
  have hsum : (∑ i : c, ∑ j : c,
      Matrix.single i j (1 : ℂ) ⊗ₖ siteSum m (Matrix.single i j (1 : ℂ))).PosSemidef := by
    have hrew : ∑ i : c, ∑ j : c,
          Matrix.single i j (1 : ℂ) ⊗ₖ siteSum m (Matrix.single i j (1 : ℂ)) =
        ∑ t : Fin m, ∑ i : c, ∑ j : c,
          Matrix.single i j (1 : ℂ) ⊗ₖ siteOp m t (Matrix.single i j (1 : ℂ)) := by
      simp_rw [siteSum, kronecker_sum_right']
      calc ∑ i : c, ∑ j : c, ∑ t : Fin m,
            Matrix.single i j (1 : ℂ) ⊗ₖ siteOp m t (Matrix.single i j (1 : ℂ))
          = ∑ i : c, ∑ t : Fin m, ∑ j : c,
              Matrix.single i j (1 : ℂ) ⊗ₖ siteOp m t (Matrix.single i j (1 : ℂ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t : Fin m, ∑ i : c, ∑ j : c,
              Matrix.single i j (1 : ℂ) ⊗ₖ siteOp m t (Matrix.single i j (1 : ℂ)) :=
            Finset.sum_comm
    rw [hrew]
    refine Matrix.posSemidef_sum _ fun t _ => ?_
    let z₀ : c := Classical.arbitrary c
    let setAt : QIT.TensorPower c m → QIT.TensorPower c m := fun w =>
      (QIT.tensorPowerEquiv m).symm (Function.update (QIT.tensorPowerEquiv m w) t z₀)
    let B : Matrix (QIT.TensorPower c m) (c × QIT.TensorPower c m) ℂ :=
      Matrix.of fun u q =>
        if q.1 = QIT.tensorPowerEquiv m q.2 t ∧ u = setAt q.2 then 1 else 0
    have heq : (∑ i : c, ∑ j : c,
          Matrix.single i j (1 : ℂ) ⊗ₖ siteOp m t (Matrix.single i j (1 : ℂ))) = Bᴴ * B := by
      ext ⟨z₁, w₁⟩ ⟨z₂, w₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, siteOp_apply]
      rw [Finset.sum_eq_single z₁ (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single z₂ (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Matrix.mul_apply, Finset.sum_eq_single (setAt w₁)]
      · simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, and_self, ↓reduceIte,
          one_mul, and_true]
        have hiff : setAt w₁ = setAt w₂ ↔
            ∀ s, s ≠ t → QIT.tensorPowerEquiv m w₁ s = QIT.tensorPowerEquiv m w₂ s := by
          simp only [setAt, Equiv.apply_eq_iff_eq, funext_iff]
          constructor
          · intro h s hs; simpa [Function.update_of_ne hs] using h s
          · intro h s; by_cases hs : s = t
            · subst hs; simp
            · simp [Function.update_of_ne hs, h s hs]
        by_cases h1 : z₁ = QIT.tensorPowerEquiv m w₁ t
        · by_cases h2 : z₂ = QIT.tensorPowerEquiv m w₂ t
          · by_cases h3 : ∀ s, s ≠ t → QIT.tensorPowerEquiv m w₁ s = QIT.tensorPowerEquiv m w₂ s
            · rw [if_pos h3, if_pos ⟨h1, h2⟩, if_pos h1, if_pos ⟨h2, hiff.mpr h3⟩]; simp
            · rw [if_neg h3, if_pos h1, if_neg (fun h => h3 (hiff.mp h.2))]; simp
          · simp [h1, h2]
        · simp [h1]
      · intro u _ hu; simp [B, hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have hc : (0 : ℂ) ≤ (Fintype.card c : ℂ)⁻¹ := by
    rw [show (Fintype.card c : ℂ)⁻¹ = (((Fintype.card c : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by positivity)
  exact hsum.smul hc

private theorem symBellSum_posSemidef (c : Type) [Fintype c] [DecidableEq c] [Nonempty c] (m : ℕ) :
    (symBellSum (c := c) m).PosSemidef := by
  rw [← symExtComp_bellSites]
  exact symExtComp_posSemidef (bellSites_posSemidef c m)

private theorem inv_scalar_le_of_le_smul {α : Type*} [Fintype α] [DecidableEq α]
    {A B : CMatrix α} {c : ℝ} (hc : 0 < c) (hA : (c : ℂ) • (1 : CMatrix α) ≤ A) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ :=
  TC.inv_le_inv_of_posDef (posDef_of_scalar_le hc hA) hAB

private theorem pointwise_X_bounds {c : Type} [Fintype c] [DecidableEq c]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 4) (g₁ g₂ : c × c → ℂ) :
    let H₁ : CMatrix c := ((1 - θ : ℝ) : ℂ) • 1 + (θ : ℂ) • (gaussY g₁)ᵀ
    let H₂ : CMatrix c := ((1 - 2 * θ : ℝ) : ℂ) • 1 + (θ : ℂ) • (gaussY g₁)ᵀ + (θ : ℂ) • (gaussY g₂)ᵀ
    let X : CMatrix c := H₁⁻¹ - H₂⁻¹ + ((8 * θ : ℝ) : ℂ) • 1
    ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ H₁ ∧
    ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ H₂ ∧
    0 ≤ X ∧ X ≤ (4 : ℂ) • (1 : CMatrix c) := by
  intro H₁ H₂ X
  have hY1 : (gaussY g₁)ᵀ.PosSemidef := (gaussY_posSemidef g₁).transpose
  have hY2 : (gaussY g₂)ᵀ.PosSemidef := (gaussY_posSemidef g₂).transpose
  have hH1_lo : ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ H₁ := by
    have h1 : ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ ((1 - θ : ℝ) : ℂ) • 1 := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (by
        rw [show ((1 - θ : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 - θ : ℝ) : ℂ) by push_cast; ring]
        exact Complex.zero_le_real.mpr (by linarith))
    exact h1.trans (le_add_of_nonneg_right (hY1.smul (Complex.zero_le_real.mpr hθ0.le)).nonneg)
  have hH2_lo : ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ H₂ := by
    have h1 : ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ ((1 - 2 * θ : ℝ) : ℂ) • 1 := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (by
        rw [show ((1 - 2 * θ : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 - 2 * θ : ℝ) : ℂ) by push_cast; ring]
        exact Complex.zero_le_real.mpr (by linarith))
    have hY12 : 0 ≤ (θ : ℂ) • (gaussY g₁)ᵀ + (θ : ℂ) • (gaussY g₂)ᵀ :=
      add_nonneg (hY1.smul (Complex.zero_le_real.mpr hθ0.le)).nonneg
        (hY2.smul (Complex.zero_le_real.mpr hθ0.le)).nonneg
    simpa only [H₂, add_assoc] using h1.trans (le_add_of_nonneg_right hY12)
  have hH1_pd : H₁.PosDef := posDef_of_scalar_le (by norm_num) hH1_lo
  have hH2_pd : H₂.PosDef := posDef_of_scalar_le (by norm_num) hH2_lo
  have hH1_inv_le : H₁⁻¹ ≤ (2 : ℂ) • (1 : CMatrix c) := by
    have h := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2) hH1_lo
    rwa [show (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) = 2 by norm_num] at h
  have hH2_ge : ((1 - 2 * θ : ℝ) : ℂ) • H₁ ≤ H₂ := by
    rw [Matrix.le_iff]
    have heq : H₂ - ((1 - 2 * θ : ℝ) : ℂ) • H₁ =
        ((2 * θ : ℝ) : ℂ) • (H₁ - ((1 / 2 : ℝ) : ℂ) • 1) + (θ : ℂ) • (gaussY g₂)ᵀ := by
      simp only [H₁, H₂, smul_sub, smul_add, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      push_cast; ring
    rw [heq]
    exact (Matrix.le_iff.mp hH1_lo).smul (Complex.zero_le_real.mpr (by linarith)) |>.add
      (hY2.smul (Complex.zero_le_real.mpr hθ0.le))
  have h12θ_pos : (0 : ℝ) < 1 - 2 * θ := by linarith
  have hH2_inv_le : H₂⁻¹ ≤ (((1 - 2 * θ)⁻¹ : ℝ) : ℂ) • H₁⁻¹ := by
    have hpd' : (((1 - 2 * θ : ℝ) : ℂ) • H₁).PosDef := by
      have hlo' : (((1 - 2 * θ) / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ ((1 - 2 * θ : ℝ) : ℂ) • H₁ := by
        have := (Matrix.le_iff.mp hH1_lo).smul (Complex.zero_le_real.mpr h12θ_pos.le)
        rw [smul_sub, smul_smul] at this
        rw [Matrix.le_iff]
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using this
      exact posDef_of_scalar_le (by positivity) hlo'
    have h := TC.inv_le_inv_of_posDef hpd' hH2_ge
    have hinv_smul : (((1 - 2 * θ : ℝ) : ℂ) • H₁)⁻¹ = (((1 - 2 * θ)⁻¹ : ℝ) : ℂ) • H₁⁻¹ := by
      have hdet : IsUnit H₁.det := (Matrix.isUnit_iff_isUnit_det H₁).mp hH1_pd.isUnit
      have hne : ((1 - 2 * θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h12θ_pos.ne'
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show ((1 - 2 * θ : ℝ) : ℂ) * (((1 - 2 * θ)⁻¹ : ℝ) : ℂ) = 1 by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ h12θ_pos.ne', Complex.ofReal_one],
        one_smul, Matrix.mul_nonsing_inv H₁ hdet]
    rwa [hinv_smul] at h
  have hX_lo : 0 ≤ X := by
    have hdiff : H₂⁻¹ - H₁⁻¹ ≤ ((8 * θ : ℝ) : ℂ) • (1 : CMatrix c) := by
      have h1 : H₂⁻¹ - H₁⁻¹ ≤ (((1 - 2 * θ)⁻¹ - 1 : ℝ) : ℂ) • H₁⁻¹ := by
        rw [Matrix.le_iff]
        have heq : (((1 - 2 * θ)⁻¹ - 1 : ℝ) : ℂ) • H₁⁻¹ - (H₂⁻¹ - H₁⁻¹) =
            (((1 - 2 * θ)⁻¹ : ℝ) : ℂ) • H₁⁻¹ - H₂⁻¹ := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
        rw [heq]; exact Matrix.le_iff.mp hH2_inv_le
      have hc : (1 - 2 * θ)⁻¹ - 1 ≤ 4 * θ := by
        have h : (1 - 2 * θ)⁻¹ - 1 = 2 * θ / (1 - 2 * θ) := by field_simp [h12θ_pos.ne']; ring
        rw [h, div_le_iff₀ h12θ_pos]; nlinarith
      have h2 : (((1 - 2 * θ)⁻¹ - 1 : ℝ) : ℂ) • H₁⁻¹ ≤ ((4 * θ : ℝ) : ℂ) • H₁⁻¹ := by
        rw [Matrix.le_iff, ← sub_smul]
        exact hH1_pd.inv.posSemidef.smul (by
          rw [show ((4 * θ : ℝ) : ℂ) - (((1 - 2 * θ)⁻¹ - 1 : ℝ) : ℂ) =
              ((4 * θ - ((1 - 2 * θ)⁻¹ - 1) : ℝ) : ℂ) by push_cast; ring]
          exact Complex.zero_le_real.mpr (by linarith))
      have h3 : ((4 * θ : ℝ) : ℂ) • H₁⁻¹ ≤ ((8 * θ : ℝ) : ℂ) • (1 : CMatrix c) := by
        have := (Matrix.le_iff.mp hH1_inv_le).smul (Complex.zero_le_real.mpr (by linarith : 0 ≤ 4 * θ))
        rw [smul_sub, smul_smul,
          show ((4 * θ : ℝ) : ℂ) * 2 = ((8 * θ : ℝ) : ℂ) by push_cast; ring] at this
        rw [Matrix.le_iff]; exact this
      exact h1.trans (h2.trans h3)
    rw [show X = ((8 * θ : ℝ) : ℂ) • 1 - (H₂⁻¹ - H₁⁻¹) by simp only [X]; abel]
    exact sub_nonneg.mpr hdiff
  have hX_hi : X ≤ (4 : ℂ) • (1 : CMatrix c) := by
    rw [Matrix.le_iff]
    have heq : (4 : ℂ) • (1 : CMatrix c) - X =
        ((2 : ℂ) • 1 - H₁⁻¹) + H₂⁻¹ + (((2 - 8 * θ : ℝ) : ℂ) • 1) := by
      simp only [X]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      push_cast; ring
    rw [heq]
    exact ((Matrix.le_iff.mp hH1_inv_le).add hH2_pd.inv.posSemidef).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith)))
  exact ⟨hH1_lo, hH2_lo, hX_lo, hX_hi⟩

end LAppDyadicAux

private def symExtComp_step1 {c : Type} [Fintype c] [DecidableEq c] {r₁ r₂ : ℕ}
    (M : Matrix (c × (TensorPower c r₁ × TensorPower c r₂))
      (c × (TensorPower c r₁ × TensorPower c r₂)) ℂ) :
    Matrix (c × (TensorPowerProfile (c × c) r₁ × TensorPower c r₂))
      (c × (TensorPowerProfile (c × c) r₁ × TensorPower c r₂)) ℂ :=
  let e₁ : (c × (TensorPower c r₁ × TensorPower c r₂)) ≃ ((c × TensorPower c r₂) × TensorPower c r₁) :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun q => (q.1.1, (q.2, q.1.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e₁s : (c × (TensorPowerProfile (c × c) r₁ × TensorPower c r₂)) ≃
      ((c × TensorPower c r₂) × TensorPowerProfile (c × c) r₁) :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun q => (q.1.1, (q.2, q.1.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  (symExtComp (M.submatrix e₁.symm e₁.symm)).submatrix e₁s e₁s

private def symExtComp_step2 {c : Type} [Fintype c] [DecidableEq c] {r₁ r₂ : ℕ}
    (N : Matrix (c × (TensorPowerProfile (c × c) r₁ × TensorPower c r₂))
      (c × (TensorPowerProfile (c × c) r₁ × TensorPower c r₂)) ℂ) :
    Matrix (c × (TensorPowerProfile (c × c) r₁ × TensorPowerProfile (c × c) r₂))
      (c × (TensorPowerProfile (c × c) r₁ × TensorPowerProfile (c × c) r₂)) ℂ :=
  let e₂ := Equiv.prodAssoc c (TensorPowerProfile (c × c) r₁) (TensorPower c r₂)
  let e₂s := Equiv.prodAssoc c (TensorPowerProfile (c × c) r₁) (TensorPowerProfile (c × c) r₂)
  (symExtComp (N.submatrix e₂ e₂)).submatrix e₂s.symm e₂s.symm

private theorem avgFirst_mono {c E : Type} [Fintype c] [Fintype E]
    {M N : Matrix (c × E) (c × E) ℂ} (hMN : M ≤ N) :
    avgFirst c E M ≤ avgFirst c E N := by
  rw [Matrix.le_iff] at hMN ⊢
  have hsub : avgFirst c E N - avgFirst c E M = avgFirst c E (N - M) := by
    ext e e'
    simp only [avgFirst, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hsub, avgFirst]
  have hc : (0 : ℂ) ≤ (Fintype.card c : ℂ)⁻¹ := by
    rw [show (Fintype.card c : ℂ)⁻¹ = (((Fintype.card c : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by positivity)
  refine (Matrix.posSemidef_sum _ fun z _ => ?_).smul hc
  let f : E → c × E := fun e => (z, e)
  exact hMN.submatrix f

private theorem avgFirst_one {c E : Type} [Fintype c] [DecidableEq c] [Nonempty c]
    [Fintype E] [DecidableEq E] :
    avgFirst c E (1 : Matrix (c × E) (c × E) ℂ) = 1 := by
  ext e e'
  simp only [avgFirst, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem avgFirst_add {c E : Type} [Fintype c] [Fintype E]
    (M N : Matrix (c × E) (c × E) ℂ) :
    avgFirst c E (M + N) = avgFirst c E M + avgFirst c E N := by
  ext e e'
  simp only [avgFirst, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
    smul_eq_mul, Finset.sum_add_distrib, mul_add]

private theorem avgFirst_sub {c E : Type} [Fintype c] [Fintype E]
    (M N : Matrix (c × E) (c × E) ℂ) :
    avgFirst c E (M - N) = avgFirst c E M - avgFirst c E N := by
  ext e e'
  simp only [avgFirst, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
    smul_eq_mul, Finset.sum_sub_distrib, mul_sub]

private theorem avgFirst_smul {c E : Type} [Fintype c] [Fintype E]
    (t : ℂ) (M : Matrix (c × E) (c × E) ℂ) :
    avgFirst c E (t • M) = t • avgFirst c E M := by
  ext e e'
  simp only [avgFirst, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring

namespace LAppDyadicAux

private theorem submatrix_le_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {A B : CMatrix β} :
    A.submatrix e e ≤ B.submatrix e e ↔ A ≤ B := by
  constructor
  · intro h
    have := (Matrix.le_iff.mp h).submatrix e.symm
    rw [Matrix.le_iff]
    have heq : (B.submatrix e e - A.submatrix e e).submatrix e.symm e.symm = B - A := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.sub_apply]
    rwa [heq] at this
  · intro h
    rw [Matrix.le_iff]
    have : B.submatrix e e - A.submatrix e e = (B - A).submatrix e e := rfl
    rw [this]
    exact (Matrix.le_iff.mp h).submatrix e

private theorem gaussTIntegrable_kronecker_one {ι Z D : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D] (r : ℕ)
    {f : (ι → ℂ) → CMatrix Z} (hf : GaussTIntegrable r f) :
    GaussTIntegrable r (fun g => f g ⊗ₖ (1 : CMatrix D)) := by
  intro ⟨z₁, d₁⟩ ⟨z₂, d₂⟩ s₁ s₂
  by_cases hd : d₁ = d₂
  · subst hd
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using hf z₁ z₂ s₁ s₂
  · dsimp only
    convert MeasureTheory.integrable_zero (ι → ℂ) ℂ (cgaussPi ι) using 1
    funext g; simp [Matrix.kroneckerMap_apply, hd]

private theorem gaussT_kronecker_one {ι Z D : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D] (r : ℕ)
    (f : (ι → ℂ) → CMatrix Z) :
    let e : (Z × D) × TensorPowerProfile ι r ≃ (Z × TensorPowerProfile ι r) × D :=
      { toFun := fun q => ((q.1.1, q.2), q.1.2)
        invFun := fun p => ((p.1.1, p.2), p.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    gaussT r (fun g => f g ⊗ₖ (1 : CMatrix D)) =
      (gaussT r f ⊗ₖ (1 : CMatrix D)).submatrix e e := by
  intro e
  ext ⟨⟨z₁, d₁⟩, s₁⟩ ⟨⟨z₂, d₂⟩, s₂⟩
  simp only [e, gaussT_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hd : d₁ = d₂
  · simp [hd]
  · simp [hd]

private theorem gaussTIntegrable_gaussY_transpose_kronecker_one {c D : Type}
    [Fintype c] [DecidableEq c] [Fintype D] [DecidableEq D] (r : ℕ) :
    GaussTIntegrable r (fun g : c × c → ℂ => (gaussY g)ᵀ ⊗ₖ (1 : CMatrix D)) :=
  gaussTIntegrable_kronecker_one r (gaussTIntegrable_gaussY_transpose r)

private theorem gaussTIntegrable_gaussY_transpose_kronecker_one_sq {c D : Type}
    [Fintype c] [DecidableEq c] [Fintype D] [DecidableEq D] (r : ℕ) :
    GaussTIntegrable r (fun g : c × c → ℂ => ((gaussY g)ᵀ ⊗ₖ (1 : CMatrix D)) ^ 2) := by
  have heq : (fun g : c × c → ℂ => ((gaussY g)ᵀ ⊗ₖ (1 : CMatrix D)) ^ 2) =
      fun g => ((gaussY g)ᵀ ^ 2) ⊗ₖ (1 : CMatrix D) := funext fun g => by
    rw [sq, sq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [heq]
  exact gaussTIntegrable_kronecker_one r (gaussTIntegrable_gaussY_transpose_sq r)

set_option maxHeartbeats 1600000 in
private theorem long_interval_sym_avg_le {c : Type} [Fintype c] [DecidableEq c] [Nonempty c]
    (r₁ r₂ : ℕ) {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hr : (r₁ + r₂ : ℝ) ≤ 2 * y * (Fintype.card c : ℝ) ^ 2) :
    let θ := lam / y
    let S₁ := TensorPowerProfile (c × c) r₁
    let S₂ := TensorPowerProfile (c × c) r₂
    let L₁ : CMatrix (c × (S₁ × S₂)) :=
      (symBellSum (c := c) r₁ ⊗ₖ (1 : CMatrix S₂)).submatrix
        (Equiv.prodAssoc c S₁ S₂).symm (Equiv.prodAssoc c S₁ S₂).symm
    let L₂ : CMatrix (c × (S₁ × S₂)) :=
      (symBellSum (c := c) r₂ ⊗ₖ (1 : CMatrix S₁)).submatrix
        (fun p => ((p.1, p.2.2), p.2.1)) (fun p => ((p.1, p.2.2), p.2.1))
    let K₁ := (1 + (θ : ℂ) • L₁)⁻¹
    let K₂ := (1 + (θ : ℂ) • (L₁ + L₂))⁻¹
    let μ := MeasureTheory.Measure.prod (cgaussPi (c × c)) (cgaussPi (c × c))
    let H₁ : (c × c → ℂ) → CMatrix c := fun g₁ =>
      ((1 - θ : ℝ) : ℂ) • 1 + (θ : ℂ) • (gaussY g₁)ᵀ
    let H₂ : (c × c → ℂ) → (c × c → ℂ) → CMatrix c := fun g₁ g₂ =>
      ((1 - 2 * θ : ℝ) : ℂ) • 1 + (θ : ℂ) • (gaussY g₁)ᵀ + (θ : ℂ) • (gaussY g₂)ᵀ
    let X : (c × c → ℂ) × (c × c → ℂ) → CMatrix c := fun g =>
      (H₁ g.1)⁻¹ - (H₂ g.1 g.2)⁻¹ + ((8 * θ : ℝ) : ℂ) • 1
    let T₁₂ : ((c × c → ℂ) × (c × c → ℂ) → CMatrix c) → CMatrix (c × (S₁ × S₂)) := fun f =>
      Matrix.of fun p q => ∫ g, f g p.1 q.1 *
        (gaussQ r₁ g.1 p.2.1 * star (gaussQ r₁ g.1 q.2.1)) *
        (gaussQ r₂ g.2 p.2.2 * star (gaussQ r₂ g.2 q.2.2)) ∂μ
    K₁ - K₂ ≤ T₁₂ X ∧ T₁₂ X ≤ K₁ - K₂ + ((16 * θ : ℝ) : ℂ) • 1 := by
  intro θ S₁ S₂ L₁ L₂ K₁ K₂ μ H₁ H₂ X T₁₂
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy
  have hθ0 : 0 < θ := div_pos hlam0 hy_pos
  have hθ1 : θ ≤ 1 / 4 := (div_le_iff₀ hy_pos).mpr (by nlinarith)
  have hc_pos : (0 : ℝ) < (Fintype.card c : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc2_pos : (0 : ℝ) < (Fintype.card c : ℝ) ^ 2 := by positivity
  let e₁ : c × (S₁ × S₂) ≃ (c × S₁) × S₂ := (Equiv.prodAssoc c S₁ S₂).symm
  let e₂ : c × (S₁ × S₂) ≃ (c × S₂) × S₁ :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun q => (q.1.1, (q.2, q.1.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e₁₂ : (c × S₂) × S₁ ≃ (c × S₁) × S₂ :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun r => ((r.1.1, r.2), r.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hH1_cont : Continuous H₁ := continuous_pi fun i => continuous_pi fun j => by
    simp only [H₁, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, gaussY_apply,
      gaussD_apply, smul_eq_mul]
    fun_prop
  have hH2_cont : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) => H₂ g.1 g.2 :=
    continuous_pi fun i => continuous_pi fun j => by
      simp only [H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, gaussY_apply,
        gaussD_apply, smul_eq_mul]
      fun_prop
  have hmeas_H1_inv : ∀ z z',
      MeasureTheory.AEStronglyMeasurable (fun g₁ => (H₁ g₁)⁻¹ z z') (cgaussPi (c × c)) :=
    fun z z' => (measurable_inv_entry_of_continuous hH1_cont z z').aestronglyMeasurable
  have hmeas_H2_inv : ∀ z z',
      Measurable (fun g : (c × c → ℂ) × (c × c → ℂ) => (H₂ g.1 g.2)⁻¹ z z') :=
    fun z z' => measurable_inv_entry_of_continuous hH2_cont z z'
  have hH1_lo : ∀ g₁, ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ H₁ g₁ := fun g₁ =>
    (pointwise_X_bounds hθ0 hθ1 g₁ 0).1
  have hH2_lo : ∀ g₁ g₂, ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix c) ≤ H₂ g₁ g₂ := fun g₁ g₂ =>
    (pointwise_X_bounds hθ0 hθ1 g₁ g₂).2.1
  have hH1_inv_int : GaussTIntegrable r₁ (fun g₁ => (H₁ g₁)⁻¹) :=
    gaussTIntegrable_inv (fun z z' => ((continuous_apply z').comp ((continuous_apply z).comp hH1_cont)).aestronglyMeasurable)
      (by norm_num : (0 : ℝ) < 1 / 2) hH1_lo
  have hH2_inv_int : ∀ g₁, GaussTIntegrable r₂ (fun g₂ => (H₂ g₁ g₂)⁻¹) := fun g₁ =>
    gaussTIntegrable_inv
      (fun z z' => (((continuous_apply z').comp ((continuous_apply z).comp hH2_cont)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g₁)
  -- Step 1: bounds on T₁₂(H₁⁻¹)
  set v₁ : ℝ := 8 * θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2)
  set v₂ : ℝ := 8 * θ ^ 2 * (1 + (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2)
  have hv1_le : v₁ ≤ 8 * θ := by
    have hr1 : (r₁ : ℝ) ≤ 2 * y * (Fintype.card c : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg r₂; linarith
    have h1 : (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2 ≤ 2 * y := (div_le_iff₀ hc2_pos).mpr hr1
    have h2 : 1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2 ≤ 3 * y := by linarith
    have h3 : θ * (3 * y) = 3 * lam := by simp only [θ]; field_simp [hy_pos.ne']
    calc v₁ = 8 * θ * (θ * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2)) := by simp only [v₁]; ring
      _ ≤ 8 * θ * (θ * (3 * y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hθ0.le) (by linarith)
      _ = 24 * lam * θ := by rw [h3]; ring
      _ ≤ 8 * θ := by nlinarith
  have hv12_le : v₁ + v₂ ≤ 8 * θ := by
    have h1 : (r₁ + r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 ≤ 2 * y := (div_le_iff₀ hc2_pos).mpr hr
    have h2 : 2 + (r₁ + r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 ≤ 4 * y := by linarith
    have h3 : θ * (4 * y) = 4 * lam := by simp only [θ]; field_simp [hy_pos.ne']
    calc v₁ + v₂ = 8 * θ * (θ * (2 + (r₁ + r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2)) := by
          simp only [v₁, v₂]; ring
      _ ≤ 8 * θ * (θ * (4 * y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hθ0.le) (by linarith)
      _ = 32 * lam * θ := by rw [h3]; ring
      _ ≤ 8 * θ := by nlinarith
  have hT1_H1_eq : gaussT r₁ H₁ = 1 + (θ : ℂ) • symBellSum r₁ := by
    change gaussT r₁ (fun g₁ => ((1 - θ : ℝ) : ℂ) • (1 : CMatrix c) + (θ : ℂ) • (gaussY g₁)ᵀ) = _
    rw [gaussT_const_add_smul (gaussTIntegrable_gaussY_transpose r₁), gaussT_Yt,
      show (((1 - θ : ℝ) : ℂ) • (1 : CMatrix c)) ⊗ₖ (1 : CMatrix S₁) =
        ((1 - θ : ℝ) : ℂ) • (1 : CMatrix (c × S₁)) by
        rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    push_cast; ring
  have hH1_bound :
      (1 + (θ : ℂ) • symBellSum r₁)⁻¹ ≤ gaussT r₁ (fun g₁ => (H₁ g₁)⁻¹) ∧
      gaussT r₁ (fun g₁ => (H₁ g₁)⁻¹) ≤ (1 + (θ : ℂ) • symBellSum r₁)⁻¹ + (v₁ : ℂ) • 1 := by
    have hInt := gaussTIntegrable_const_add_smul (gaussTIntegrable_gaussY_transpose r₁)
      (((1 - θ : ℝ) : ℂ) • (1 : CMatrix c)) (θ : ℂ)
    have hSq := gaussTIntegrable_const_add_smul_sq (gaussTIntegrable_gaussY_transpose r₁)
      (gaussTIntegrable_gaussY_transpose_sq r₁) (((1 - θ : ℝ) : ℂ) • (1 : CMatrix c)) (θ : ℂ)
    have hvar : gaussT r₁ (fun g₁ => H₁ g₁ ^ 2) - gaussT r₁ H₁ ^ 2 ≤
        ((θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2) : ℝ) : ℂ) • 1 := by
      have hv := gaussT_sq_sub_sq_const_add_smul (gaussTIntegrable_gaussY_transpose r₁)
        (gaussTIntegrable_gaussY_transpose_sq r₁) (((1 - θ : ℝ) : ℂ) • (1 : CMatrix c)) (θ : ℂ)
      rw [gaussT_Yt_sq, smul_smul] at hv
      have hcast : (θ : ℂ) ^ 2 * (1 + (r₁ : ℂ) / (Fintype.card c : ℂ) ^ 2) =
          ((θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      exact (hv.trans (by rw [hcast])).le
    have hlo := inv_gaussT_le_gaussT_inv hInt hH1_inv_int (by norm_num : (0 : ℝ) < 1 / 2) hH1_lo
    have hhi := gaussT_inv_sub_inv_le_of_var_le hInt hH1_inv_int hSq
      (by norm_num : (0 : ℝ) < 1 / 2) hH1_lo (by positivity) hvar
    rw [hT1_H1_eq] at hlo hhi
    have hv_eq : θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2) / (1 / 2 : ℝ) ^ 3 = v₁ := by
      simp only [v₁]; ring
    rw [hv_eq] at hhi
    exact ⟨hlo, by
      rw [Matrix.le_iff] at hhi ⊢
      have : (1 + (θ : ℂ) • symBellSum r₁)⁻¹ + (v₁ : ℂ) • 1 - gaussT r₁ (fun g₁ => (H₁ g₁)⁻¹) =
          (v₁ : ℂ) • 1 - (gaussT r₁ (fun g₁ => (H₁ g₁)⁻¹) - (1 + (θ : ℂ) • symBellSum r₁)⁻¹) := by abel
      rwa [this]⟩
  have hT12_H1_eq : T₁₂ (fun g => (H₁ g.1)⁻¹) =
      (gaussT r₁ (fun g₁ => (H₁ g₁)⁻¹) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁ e₁ := by
    ext ⟨z, s₁, s₂⟩ ⟨z', s₁', s₂'⟩
    simp only [T₁₂, Matrix.of_apply, Matrix.submatrix_apply, e₁, Equiv.prodAssoc_symm_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, gaussT_apply]
    have hrew : (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        (H₁ g.1)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) =
        fun g => ((H₁ g.1)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁'))) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) := rfl
    rw [hrew, MeasureTheory.integral_prod_mul
      (f := fun g₁ => (H₁ g₁)⁻¹ z z' * (gaussQ r₁ g₁ s₁ * star (gaussQ r₁ g₁ s₁')))
      (g := fun g₂ => gaussQ r₂ g₂ s₂ * star (gaussQ r₂ g₂ s₂'))]
    have h2 : ∫ g₂, gaussQ r₂ g₂ s₂ * star (gaussQ r₂ g₂ s₂') ∂cgaussPi (c × c) =
        if s₂ = s₂' then 1 else 0 := by
      have := congrFun (congrFun (gaussT_one (ι := c × c) (Z := c) r₂) (Classical.arbitrary c, s₂))
        (Classical.arbitrary c, s₂')
      simpa [gaussT_apply, Matrix.one_apply] using this
    rw [h2]; by_cases h : s₂ = s₂' <;> simp [h]
  have hK1_eq : ((1 + (θ : ℂ) • symBellSum (c := c) r₁)⁻¹ ⊗ₖ (1 : CMatrix S₂)).submatrix e₁ e₁ = K₁ := by
    have h1 : (1 + (θ : ℂ) • symBellSum (c := c) r₁)⁻¹ ⊗ₖ (1 : CMatrix S₂) =
        ((1 + (θ : ℂ) • symBellSum (c := c) r₁) ⊗ₖ (1 : CMatrix S₂))⁻¹ := by
      have hdet : IsUnit ((1 : CMatrix (c × S₁)) + (θ : ℂ) • symBellSum (c := c) r₁).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          (LC.posDef_one_add_smul (symBellSum_posSemidef c r₁) hθ0.le).isUnit
      refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
        Matrix.one_kronecker_one]
    rw [h1, ← Matrix.inv_submatrix_equiv]
    congr 1
    simp only [L₁, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one,
      submatrix_add', submatrix_smul', Matrix.submatrix_one_equiv, e₁]
  have hT12_H1_bounds :
      K₁ ≤ T₁₂ (fun g => (H₁ g.1)⁻¹) ∧
      T₁₂ (fun g => (H₁ g.1)⁻¹) ≤ K₁ + ((8 * θ : ℝ) : ℂ) • 1 := by
    rw [hT12_H1_eq, ← hK1_eq]
    constructor
    · rw [submatrix_le_submatrix_equiv, Matrix.le_iff, ← kronecker_sub_left']
      exact (Matrix.le_iff.mp hH1_bound.1).kronecker Matrix.PosSemidef.one
    · have h1 : (gaussT r₁ (fun g₁ => (H₁ g₁)⁻¹) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁ e₁ ≤
          (((1 + (θ : ℂ) • symBellSum r₁)⁻¹ + (v₁ : ℂ) • 1) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁ e₁ := by
        rw [submatrix_le_submatrix_equiv, Matrix.le_iff, ← kronecker_sub_left']
        exact (Matrix.le_iff.mp hH1_bound.2).kronecker Matrix.PosSemidef.one
      refine h1.trans ?_
      rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one,
        submatrix_add', submatrix_smul', Matrix.submatrix_one_equiv,
        Matrix.le_iff, add_sub_add_left_eq_sub, ← sub_smul]
      refine Matrix.PosSemidef.one.smul ?_
      rw [show ((8 * θ : ℝ) : ℂ) - (v₁ : ℂ) = ((8 * θ - v₁ : ℝ) : ℂ) by push_cast; ring]
      exact Complex.zero_le_real.mpr (by linarith)
  -- Step 2: two-stage compression of H₂⁻¹
  let A : (c × c → ℂ) → CMatrix (c × S₂) := fun g₁ =>
    H₁ g₁ ⊗ₖ (1 : CMatrix S₂) + (θ : ℂ) • symBellSum r₂
  have hA_lo : ∀ g₁, ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix (c × S₂)) ≤ A g₁ := fun g₁ => by
    have h1 : ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix (c × S₂)) ≤ H₁ g₁ ⊗ₖ (1 : CMatrix S₂) := by
      rw [Matrix.le_iff, ← Matrix.one_kronecker_one, ← Matrix.smul_kronecker, ← kronecker_sub_left']
      exact (Matrix.le_iff.mp (hH1_lo g₁)).kronecker Matrix.PosSemidef.one
    exact h1.trans (le_add_of_nonneg_right
      ((symBellSum_posSemidef c r₂).smul (Complex.zero_le_real.mpr hθ0.le)).nonneg)
  have hH2_step2 : ∀ g₁,
      (A g₁)⁻¹ ≤ gaussT r₂ (fun g₂ => (H₂ g₁ g₂)⁻¹) ∧
      gaussT r₂ (fun g₂ => (H₂ g₁ g₂)⁻¹) ≤ (A g₁)⁻¹ + (v₂ : ℂ) • 1 := fun g₁ => by
    let M₁ : CMatrix c := ((1 - 2 * θ : ℝ) : ℂ) • 1 + (θ : ℂ) • (gaussY g₁)ᵀ
    have hEq : H₂ g₁ = fun g₂ => M₁ + (θ : ℂ) • (gaussY g₂)ᵀ := rfl
    have hT2 : gaussT r₂ (H₂ g₁) = A g₁ := by
      rw [hEq, gaussT_const_add_smul (gaussTIntegrable_gaussY_transpose r₂), gaussT_Yt]
      ext p q
      simp only [A, M₁, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, smul_eq_mul, H₁]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
      · have hp : p = q := Prod.ext h1 h2
        simp [hp]; push_cast; ring
      · have hp : p ≠ q := fun h => h2 (congrArg Prod.snd h)
        simp [h1, h2, hp]
      · have hp : p ≠ q := fun h => h1 (congrArg Prod.fst h)
        simp [h1, h2, hp]
      · have hp : p ≠ q := fun h => h1 (congrArg Prod.fst h)
        simp [h1, h2, hp]
    have hInt := gaussTIntegrable_const_add_smul (gaussTIntegrable_gaussY_transpose r₂) M₁ (θ : ℂ)
    have hSq := gaussTIntegrable_const_add_smul_sq (gaussTIntegrable_gaussY_transpose r₂)
      (gaussTIntegrable_gaussY_transpose_sq r₂) M₁ (θ : ℂ)
    have hvar : gaussT r₂ (fun g₂ => H₂ g₁ g₂ ^ 2) - gaussT r₂ (H₂ g₁) ^ 2 ≤
        ((θ ^ 2 * (1 + (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2) : ℝ) : ℂ) • 1 := by
      have hv := gaussT_sq_sub_sq_const_add_smul (gaussTIntegrable_gaussY_transpose r₂)
        (gaussTIntegrable_gaussY_transpose_sq r₂) M₁ (θ : ℂ)
      rw [gaussT_Yt_sq, smul_smul] at hv
      have hcast : (θ : ℂ) ^ 2 * (1 + (r₂ : ℂ) / (Fintype.card c : ℂ) ^ 2) =
          ((θ ^ 2 * (1 + (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      exact (hv.trans (by rw [hcast])).le
    have hlo := inv_gaussT_le_gaussT_inv hInt (hH2_inv_int g₁) (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g₁)
    have hhi := gaussT_inv_sub_inv_le_of_var_le hInt (hH2_inv_int g₁) hSq
      (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g₁) (by positivity) hvar
    rw [hT2] at hlo hhi
    have hv_eq : θ ^ 2 * (1 + (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2) / (1 / 2 : ℝ) ^ 3 = v₂ := by
      simp only [v₂]; ring
    rw [hv_eq] at hhi
    exact ⟨hlo, by
      rw [Matrix.le_iff] at hhi ⊢
      have : (A g₁)⁻¹ + (v₂ : ℂ) • 1 - gaussT r₂ (fun g₂ => (H₂ g₁ g₂)⁻¹) =
          (v₂ : ℂ) • 1 - (gaussT r₂ (fun g₂ => (H₂ g₁ g₂)⁻¹) - (A g₁)⁻¹) := by abel
      rwa [this]⟩
  have hA_cont : Continuous A := continuous_pi fun p => continuous_pi fun q => by
    simp only [A, H₁, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, gaussY_apply, gaussD_apply, smul_eq_mul]
    fun_prop
  have hA_inv_int : GaussTIntegrable r₁ (fun g₁ => (A g₁)⁻¹) :=
    gaussTIntegrable_inv (fun p q => ((continuous_apply q).comp ((continuous_apply p).comp hA_cont)).aestronglyMeasurable)
      (by norm_num : (0 : ℝ) < 1 / 2) hA_lo
  let M₀ : CMatrix (c × S₂) := ((1 - θ : ℝ) : ℂ) • 1 + (θ : ℂ) • symBellSum r₂
  let Y₁ : (c × c → ℂ) → CMatrix (c × S₂) := fun g₁ => (gaussY g₁)ᵀ ⊗ₖ (1 : CMatrix S₂)
  have hA_eq : A = fun g₁ => M₀ + (θ : ℂ) • Y₁ g₁ := funext fun g₁ => by
    simp only [A, M₀, Y₁, H₁, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    abel
  have hY1_int := gaussTIntegrable_gaussY_transpose_kronecker_one (c := c) (D := S₂) r₁
  have hY1_sq_int := gaussTIntegrable_gaussY_transpose_kronecker_one_sq (c := c) (D := S₂) r₁
  have hT1_A_eq : (gaussT r₁ A).submatrix e₂ e₂ = 1 + (θ : ℂ) • (L₁ + L₂) := by
    rw [hA_eq, gaussT_const_add_smul hY1_int]
    have hTY1 : gaussT r₁ Y₁ = (1 + symBellSum r₁ ⊗ₖ (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ := by
      simp only [Y₁, gaussT_kronecker_one, gaussT_Yt, Matrix.add_kronecker,
        Matrix.one_kronecker_one]
      ext p q; rfl
    rw [hTY1]
    ext ⟨z, s₁, s₂⟩ ⟨z', s₁', s₂'⟩
    simp only [M₀, L₁, L₂, e₂, e₁₂, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      Equiv.prodAssoc_symm_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases h1 : z = z' <;> by_cases h2 : s₁ = s₁' <;> by_cases h3 : s₂ = s₂' <;>
      simp [h1, h2, h3] <;> push_cast <;> ring
  have hA_step1 :
      (gaussT r₁ A)⁻¹ ≤ gaussT r₁ (fun g₁ => (A g₁)⁻¹) ∧
      gaussT r₁ (fun g₁ => (A g₁)⁻¹) ≤ (gaussT r₁ A)⁻¹ + (v₁ : ℂ) • 1 := by
    have hInt := gaussTIntegrable_const_add_smul hY1_int M₀ (θ : ℂ)
    have hSq := gaussTIntegrable_const_add_smul_sq hY1_int hY1_sq_int M₀ (θ : ℂ)
    have hvar : gaussT r₁ (fun g₁ => A g₁ ^ 2) - gaussT r₁ A ^ 2 ≤
        ((θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2) : ℝ) : ℂ) • 1 := by
      have hv := gaussT_sq_sub_sq_const_add_smul hY1_int hY1_sq_int M₀ (θ : ℂ)
      rw [show (fun g => M₀ + (θ : ℂ) • ((gaussY g)ᵀ ⊗ₖ (1 : CMatrix S₂))) = A from hA_eq.symm] at hv
      have hY1v : gaussT r₁ (fun g₁ => Y₁ g₁ ^ 2) - gaussT r₁ Y₁ ^ 2 =
          (1 + (r₁ : ℂ) / (Fintype.card c : ℂ) ^ 2) • 1 := by
        have hsq_eq : (fun g₁ => Y₁ g₁ ^ 2) = fun g₁ => ((gaussY g₁)ᵀ ^ 2) ⊗ₖ (1 : CMatrix S₂) :=
          funext fun g₁ => by simp only [Y₁, sq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [hsq_eq, gaussT_kronecker_one, gaussT_kronecker_one]
        have heq1 : ((gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ)) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ ^ 2 =
            ((gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ) ^ 2) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ := by
          rw [sq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← sq]
        change ((gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ ^ 2)) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ -
            ((gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ)) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ ^ 2 =
          (1 + (r₁ : ℂ) / (Fintype.card c : ℂ) ^ 2) • 1
        rw [heq1,
          show ((gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ ^ 2)) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ -
            ((gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ) ^ 2) ⊗ₖ (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ =
            ((gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ ^ 2) - gaussT r₁ (fun g₁ => (gaussY g₁)ᵀ) ^ 2) ⊗ₖ
              (1 : CMatrix S₂)).submatrix e₁₂ e₁₂ by
            ext p q; simp [Matrix.sub_apply, Matrix.kroneckerMap_apply, sub_mul],
          gaussT_Yt_sq, Matrix.smul_kronecker, Matrix.one_kronecker_one, submatrix_smul',
          Matrix.submatrix_one_equiv]
      rw [hY1v, smul_smul] at hv
      have hcast : (θ : ℂ) ^ 2 * (1 + (r₁ : ℂ) / (Fintype.card c : ℂ) ^ 2) =
          ((θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast] at hv
      have hv' : gaussT r₁ (fun g₁ => A g₁ ^ 2) - gaussT r₁ A ^ 2 =
          ((θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2) : ℝ) : ℂ) • 1 := by
        simpa only [hA_eq] using hv
      exact le_of_eq hv'
    have hlo := inv_gaussT_le_gaussT_inv (by rwa [hA_eq]) hA_inv_int (by norm_num : (0 : ℝ) < 1 / 2) hA_lo
    have hhi := gaussT_inv_sub_inv_le_of_var_le (by rwa [hA_eq]) hA_inv_int (by rwa [hA_eq])
      (by norm_num : (0 : ℝ) < 1 / 2) hA_lo (by positivity) hvar
    have hv_eq : θ ^ 2 * (1 + (r₁ : ℝ) / (Fintype.card c : ℝ) ^ 2) / (1 / 2 : ℝ) ^ 3 = v₁ := by
      simp only [v₁]; ring
    rw [hv_eq] at hhi
    exact ⟨hlo, by
      rw [Matrix.le_iff] at hhi ⊢
      have : (gaussT r₁ A)⁻¹ + (v₁ : ℂ) • 1 - gaussT r₁ (fun g₁ => (A g₁)⁻¹) =
          (v₁ : ℂ) • 1 - (gaussT r₁ (fun g₁ => (A g₁)⁻¹) - (gaussT r₁ A)⁻¹) := by abel
      rwa [this]⟩
  let G₂ : (c × c → ℂ) → CMatrix (c × S₂) := fun g₁ => gaussT r₂ (fun g₂ => (H₂ g₁ g₂)⁻¹)
  have hG2_int : GaussTIntegrable r₁ G₂ := by
    have hmeas : ∀ p q : c × S₂, MeasureTheory.AEStronglyMeasurable (fun g₁ => G₂ g₁ p q) (cgaussPi (c × c)) := by
      rintro ⟨z, s₂⟩ ⟨z', s₂'⟩
      have hm_joint : Measurable (Function.uncurry fun (g₁ g₂ : c × c → ℂ) =>
          (H₂ g₁ g₂)⁻¹ z z' * (gaussQ r₂ g₂ s₂ * star (gaussQ r₂ g₂ s₂'))) :=
        (hmeas_H2_inv z z').mul
          (((continuous_gaussQ r₂ s₂).comp continuous_snd).measurable.mul
            (continuous_star.comp ((continuous_gaussQ r₂ s₂').comp continuous_snd)).measurable)
      exact hm_joint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    refine gaussTIntegrable_of_norm_le_poly hmeas (C := 2) (m := 0) fun g₁ p q => ?_
    have hlo : 0 ≤ G₂ g₁ :=
      (gaussT_posSemidef (hH2_inv_int g₁) fun g₂ =>
        (posDef_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g₁ g₂)).inv.posSemidef).nonneg
    have hhi : G₂ g₁ ≤ (2 : ℂ) • 1 := by
      have h1 := gaussT_mono (hH2_inv_int g₁) (gaussTIntegrable_const r₂ ((2 : ℂ) • (1 : CMatrix c)))
        fun g₂ => by
          have := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g₁ g₂)
          rwa [show (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) = 2 by norm_num] at this
      rwa [gaussT_const, Matrix.smul_kronecker, Matrix.one_kronecker_one] at h1
    have hnorm : ‖G₂ g₁‖ ≤ 2 := TC.norm_le_of_le_le
      (Matrix.nonneg_iff_posSemidef.mp hlo).isHermitian (by norm_num)
      (le_trans (neg_nonpos.mpr (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℂ) ≤ 2)).nonneg) hlo)
      hhi
    simpa using (norm_entry_le_norm' (G₂ g₁) p q).trans hnorm
  have hT12_H2_eq : T₁₂ (fun g => (H₂ g.1 g.2)⁻¹) = (gaussT r₁ G₂).submatrix e₂ e₂ := by
    ext ⟨z, s₁, s₂⟩ ⟨z', s₁', s₂'⟩
    simp only [T₁₂, G₂, Matrix.of_apply, Matrix.submatrix_apply, e₂, Equiv.coe_fn_mk, gaussT_apply]
    have hjoint_int : MeasureTheory.Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) μ := by
      have hm : Measurable fun g : (c × c → ℂ) × (c × c → ℂ) =>
          (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
            (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) :=
        ((hmeas_H2_inv z z').mul
          (((continuous_gaussQ r₁ s₁).comp continuous_fst).measurable.mul
            (continuous_star.comp ((continuous_gaussQ r₁ s₁').comp continuous_fst)).measurable)).mul
          (((continuous_gaussQ r₂ s₂).comp continuous_snd).measurable.mul
            (continuous_star.comp ((continuous_gaussQ r₂ s₂').comp continuous_snd)).measurable)
      have h1 : MeasureTheory.Integrable (fun g₁ : c × c → ℂ =>
          ‖gaussQ r₁ g₁ s₁ * star (gaussQ r₁ g₁ s₁')‖) (cgaussPi (c × c)) := by
        simpa [Matrix.one_apply] using ((gaussTIntegrable_const (ι := c × c) r₁ (1 : CMatrix c))
          (Classical.arbitrary c) (Classical.arbitrary c) s₁ s₁').norm
      have h2 : MeasureTheory.Integrable (fun g₂ : c × c → ℂ =>
          ‖gaussQ r₂ g₂ s₂ * star (gaussQ r₂ g₂ s₂')‖) (cgaussPi (c × c)) := by
        simpa [Matrix.one_apply] using ((gaussTIntegrable_const (ι := c × c) r₂ (1 : CMatrix c))
          (Classical.arbitrary c) (Classical.arbitrary c) s₂ s₂').norm
      refine ((h1.mul_prod h2).const_mul 2).mono' hm.aestronglyMeasurable
        (MeasureTheory.ae_of_all _ fun g => ?_)
      have hinv_le : (H₂ g.1 g.2)⁻¹ ≤ (2 : ℂ) • 1 := by
        have := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g.1 g.2)
        rwa [show (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) = 2 by norm_num] at this
      have hinv_0 : 0 ≤ (H₂ g.1 g.2)⁻¹ :=
        (posDef_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g.1 g.2)).inv.posSemidef.nonneg
      have hent : ‖(H₂ g.1 g.2)⁻¹ z z'‖ ≤ 2 := (norm_entry_le_norm' _ z z').trans
        (TC.norm_le_of_le_le (Matrix.nonneg_iff_posSemidef.mp hinv_0).isHermitian (by norm_num)
          (le_trans (neg_nonpos.mpr (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℂ) ≤ 2)).nonneg) hinv_0)
          hinv_le)
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hent (by positivity)
    rw [MeasureTheory.integral_prod _ hjoint_int]
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun g₁ => ?_)
    dsimp only
    simp only [Complex.star_def]
    rw [show (fun y => (H₂ g₁ y)⁻¹ z z' * (gaussQ r₁ g₁ s₁ * (starRingEnd ℂ) (gaussQ r₁ g₁ s₁')) *
          (gaussQ r₂ y s₂ * (starRingEnd ℂ) (gaussQ r₂ y s₂'))) =
        fun y => ((H₂ g₁ y)⁻¹ z z' * (gaussQ r₂ y s₂ * (starRingEnd ℂ) (gaussQ r₂ y s₂'))) *
          (gaussQ r₁ g₁ s₁ * (starRingEnd ℂ) (gaussQ r₁ g₁ s₁')) from funext fun _ => by ring]
    exact MeasureTheory.integral_mul_const _ _
  have hT12_H2_bounds :
      K₂ ≤ T₁₂ (fun g => (H₂ g.1 g.2)⁻¹) ∧
      T₁₂ (fun g => (H₂ g.1 g.2)⁻¹) ≤ K₂ + ((8 * θ : ℝ) : ℂ) • 1 := by
    rw [hT12_H2_eq, show K₂ = (gaussT r₁ A)⁻¹.submatrix e₂ e₂ by
      rw [← Matrix.inv_submatrix_equiv, hT1_A_eq]]
    constructor
    · rw [submatrix_le_submatrix_equiv]
      exact hA_step1.1.trans (gaussT_mono hA_inv_int hG2_int fun g₁ => (hH2_step2 g₁).1)
    · have h1 : gaussT r₁ G₂ ≤ (gaussT r₁ A)⁻¹ + ((v₁ + v₂ : ℝ) : ℂ) • 1 := by
        have hm := gaussT_mono hG2_int (hA_inv_int.add (gaussTIntegrable_const r₁ ((v₂ : ℂ) • 1)))
          fun g₁ => (hH2_step2 g₁).2
        rw [gaussT_add hA_inv_int (gaussTIntegrable_const r₁ _), gaussT_const,
          Matrix.smul_kronecker, Matrix.one_kronecker_one] at hm
        refine hm.trans ((add_le_add hA_step1.2 le_rfl).trans_eq ?_)
        rw [add_assoc, ← add_smul, Complex.ofReal_add]
      have h2 := (submatrix_le_submatrix_equiv e₂).mpr h1
      rw [submatrix_add', submatrix_smul', Matrix.submatrix_one_equiv] at h2
      refine h2.trans ?_
      rw [Matrix.le_iff, add_sub_add_left_eq_sub, ← sub_smul]
      refine Matrix.PosSemidef.one.smul ?_
      rw [show ((8 * θ : ℝ) : ℂ) - ((v₁ + v₂ : ℝ) : ℂ) = ((8 * θ - (v₁ + v₂) : ℝ) : ℂ) by
        push_cast; ring]
      exact Complex.zero_le_real.mpr (by linarith)
  -- Step 3: linearity of T₁₂ on X = H₁⁻¹ - H₂⁻¹ + 8θ • 1
  have hT12_X : T₁₂ X = T₁₂ (fun g => (H₁ g.1)⁻¹) - T₁₂ (fun g => (H₂ g.1 g.2)⁻¹) +
      ((8 * θ : ℝ) : ℂ) • 1 := by
    ext ⟨z, s₁, s₂⟩ ⟨z', s₁', s₂'⟩
    have hq_int : MeasureTheory.Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) μ := by
      have h1 := (gaussTIntegrable_const (ι := c × c) r₁ (1 : CMatrix c))
        (Classical.arbitrary c) (Classical.arbitrary c) s₁ s₁'
      have h2 := (gaussTIntegrable_const (ι := c × c) r₂ (1 : CMatrix c))
        (Classical.arbitrary c) (Classical.arbitrary c) s₂ s₂'
      simpa [Matrix.one_apply] using h1.mul_prod h2
    have hi1 : MeasureTheory.Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        (H₁ g.1)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) μ := by
      have h1 := (hH1_inv_int z z' s₁ s₁')
      have h2 := (gaussTIntegrable_const (ι := c × c) r₂ (1 : CMatrix c))
        (Classical.arbitrary c) (Classical.arbitrary c) s₂ s₂'
      simpa [Matrix.one_apply, mul_assoc] using h1.mul_prod h2
    have hi2 : MeasureTheory.Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) μ := by
      have hm : Measurable fun g : (c × c → ℂ) × (c × c → ℂ) =>
          (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
            (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) :=
        ((hmeas_H2_inv z z').mul
          (((continuous_gaussQ r₁ s₁).comp continuous_fst).measurable.mul
            (continuous_star.comp ((continuous_gaussQ r₁ s₁').comp continuous_fst)).measurable)).mul
          (((continuous_gaussQ r₂ s₂).comp continuous_snd).measurable.mul
            (continuous_star.comp ((continuous_gaussQ r₂ s₂').comp continuous_snd)).measurable)
      refine (hq_int.norm.const_mul 2).mono' hm.aestronglyMeasurable
        (MeasureTheory.ae_of_all _ fun g => ?_)
      have hinv_le : (H₂ g.1 g.2)⁻¹ ≤ (2 : ℂ) • 1 := by
        have := LC.inv_le_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g.1 g.2)
        rwa [show (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) = 2 by norm_num] at this
      have hinv_0 : 0 ≤ (H₂ g.1 g.2)⁻¹ :=
        (posDef_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2) (hH2_lo g.1 g.2)).inv.posSemidef.nonneg
      have hent : ‖(H₂ g.1 g.2)⁻¹ z z'‖ ≤ 2 := (norm_entry_le_norm' _ z z').trans
        (TC.norm_le_of_le_le (Matrix.nonneg_iff_posSemidef.mp hinv_0).isHermitian (by norm_num)
          (le_trans (neg_nonpos.mpr (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℂ) ≤ 2)).nonneg) hinv_0)
          hinv_le)
      rw [norm_mul, norm_mul, mul_assoc, ← norm_mul (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁'))]
      exact mul_le_mul_of_nonneg_right hent (norm_nonneg _)
    have hconst_eval : ∫ g : (c × c → ℂ) × (c × c → ℂ),
        (((8 * θ : ℝ) : ℂ) • (1 : CMatrix c)) z z' *
          (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) ∂μ =
        (((8 * θ : ℝ) : ℂ) • (1 : CMatrix (c × (S₁ × S₂)))) (z, s₁, s₂) (z', s₁', s₂') := by
      have heq : (fun g : (c × c → ℂ) × (c × c → ℂ) =>
          (((8 * θ : ℝ) : ℂ) • (1 : CMatrix c)) z z' *
            (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
            (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) =
          fun g => (((8 * θ : ℝ) : ℂ) • (1 : CMatrix c)) z z' *
            ((gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
              (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) := funext fun _ => by ring
      rw [heq, MeasureTheory.integral_const_mul]
      rw [show ∫ a, (gaussQ r₁ a.1 s₁ * star (gaussQ r₁ a.1 s₁')) *
            (gaussQ r₂ a.2 s₂ * star (gaussQ r₂ a.2 s₂')) ∂μ =
          (∫ g₁, gaussQ r₁ g₁ s₁ * star (gaussQ r₁ g₁ s₁') ∂cgaussPi (c × c)) *
          (∫ g₂, gaussQ r₂ g₂ s₂ * star (gaussQ r₂ g₂ s₂') ∂cgaussPi (c × c)) from
        MeasureTheory.integral_prod_mul (μ := cgaussPi (c × c)) (ν := cgaussPi (c × c))
          (fun g₁ => gaussQ r₁ g₁ s₁ * star (gaussQ r₁ g₁ s₁'))
          (fun g₂ => gaussQ r₂ g₂ s₂ * star (gaussQ r₂ g₂ s₂'))]
      have h1 : ∫ g₁, gaussQ r₁ g₁ s₁ * star (gaussQ r₁ g₁ s₁') ∂cgaussPi (c × c) =
          if s₁ = s₁' then 1 else 0 := by
        simpa [gaussT_apply, Matrix.one_apply] using
          congrFun (congrFun (gaussT_one (ι := c × c) (Z := c) r₁) (Classical.arbitrary c, s₁))
            (Classical.arbitrary c, s₁')
      have h2 : ∫ g₂, gaussQ r₂ g₂ s₂ * star (gaussQ r₂ g₂ s₂') ∂cgaussPi (c × c) =
          if s₂ = s₂' then 1 else 0 := by
        simpa [gaussT_apply, Matrix.one_apply] using
          congrFun (congrFun (gaussT_one (ι := c × c) (Z := c) r₂) (Classical.arbitrary c, s₂))
            (Classical.arbitrary c, s₂')
      rw [h1, h2]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
      by_cases hz : z = z' <;> by_cases hs1 : s₁ = s₁' <;> by_cases hs2 : s₂ = s₂' <;>
        simp [hz, hs1, hs2]
    have hsplit : (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        X g z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) =
        fun g => ((H₁ g.1)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
            (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) -
          (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
            (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) +
          (((8 * θ : ℝ) : ℂ) • (1 : CMatrix c)) z z' *
            (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
            (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) := funext fun g => by
      simp only [X, Matrix.add_apply, Matrix.sub_apply]; ring
    have hi3 : MeasureTheory.Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        (((8 * θ : ℝ) : ℂ) • (1 : CMatrix c)) z z' *
          (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) μ := by
      simpa only [mul_assoc] using hq_int.const_mul _
    simp only [T₁₂, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
    rw [hsplit]
    have hi12 : MeasureTheory.Integrable (fun g =>
        (H₁ g.1)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) -
        (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) μ := hi1.sub hi2
    have hsplit_int : ∫ g, ((H₁ g.1)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) -
        (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂'))) +
        (((8 * θ : ℝ) : ℂ) • (1 : CMatrix c)) z z' *
          (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) ∂μ =
      (∫ g, (H₁ g.1)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) ∂μ -
        ∫ g, (H₂ g.1 g.2)⁻¹ z z' * (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) ∂μ) +
        ∫ g, (((8 * θ : ℝ) : ℂ) • (1 : CMatrix c)) z z' *
          (gaussQ r₁ g.1 s₁ * star (gaussQ r₁ g.1 s₁')) *
          (gaussQ r₂ g.2 s₂ * star (gaussQ r₂ g.2 s₂')) ∂μ := by
      rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_sub hi1 hi2]
    rw [hsplit_int, hconst_eval]
  rw [hT12_X]
  constructor
  · rw [Matrix.le_iff]
    have heq : (T₁₂ (fun g => (H₁ g.1)⁻¹) - T₁₂ (fun g => (H₂ g.1 g.2)⁻¹) +
          ((8 * θ : ℝ) : ℂ) • 1) - (K₁ - K₂) =
        (T₁₂ (fun g => (H₁ g.1)⁻¹) - K₁) +
          ((K₂ + ((8 * θ : ℝ) : ℂ) • 1) - T₁₂ (fun g => (H₂ g.1 g.2)⁻¹)) := by abel
    rw [heq]
    exact (Matrix.le_iff.mp hT12_H1_bounds.1).add (Matrix.le_iff.mp hT12_H2_bounds.2)
  · rw [Matrix.le_iff]
    have heq : (K₁ - K₂ + ((16 * θ : ℝ) : ℂ) • 1) -
          (T₁₂ (fun g => (H₁ g.1)⁻¹) - T₁₂ (fun g => (H₂ g.1 g.2)⁻¹) +
            ((8 * θ : ℝ) : ℂ) • 1) =
        ((K₁ + ((8 * θ : ℝ) : ℂ) • 1) - T₁₂ (fun g => (H₁ g.1)⁻¹)) +
          (T₁₂ (fun g => (H₂ g.1 g.2)⁻¹) - K₂) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [heq]
    exact (Matrix.le_iff.mp hT12_H1_bounds.2).add (Matrix.le_iff.mp hT12_H2_bounds.1)

private theorem symExtComp_lift {Z D ι : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {m : ℕ}
    (M : CMatrix (Z × TensorPower ι m)) :
    symExtComp ((M ⊗ₖ (1 : CMatrix D)).submatrix
      (fun p : (Z × D) × TensorPower ι m => ((p.1.1, p.2), p.1.2))
      (fun p => ((p.1.1, p.2), p.1.2))) =
    ((symExtComp M ⊗ₖ (1 : CMatrix D)).submatrix
      (fun p : (Z × D) × TensorPowerProfile (ι × ι) m => ((p.1.1, p.2), p.1.2))
      (fun p => ((p.1.1, p.2), p.1.2))) := by
  ext ⟨⟨z, d⟩, p⟩ ⟨⟨z', d'⟩, p'⟩
  simp only [symExtComp_apply]
  by_cases hd : d = d'
  · subst hd
    have hcb : centerBlock ((M ⊗ₖ (1 : CMatrix D)).submatrix
        (fun p : (Z × D) × TensorPower ι m => ((p.1.1, p.2), p.1.2))
        (fun p => ((p.1.1, p.2), p.1.2))) (z, d) (z', d) = centerBlock M z z' := by
      ext x x'; simp [centerBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [hcb]; simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, symExtComp_apply]
  · have hcb : centerBlock ((M ⊗ₖ (1 : CMatrix D)).submatrix
        (fun p : (Z × D) × TensorPower ι m => ((p.1.1, p.2), p.1.2))
        (fun p => ((p.1.1, p.2), p.1.2))) (z, d) (z', d') = 0 := by
      ext x x'; simp [centerBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hd]
    rw [hcb]
    have hl0 : symLegComp (0 : CMatrix (TensorPower ι m)) p p' = 0 := by
      simp [symLegComp, legLift]
    rw [hl0]; simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hd]

private theorem sitePermInvariant_lift {Z D ι : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {m : ℕ}
    {M : CMatrix (Z × TensorPower ι m)} (hM : SitePermInvariant M) :
    SitePermInvariant ((M ⊗ₖ (1 : CMatrix D)).submatrix
      (fun p : (Z × D) × TensorPower ι m => ((p.1.1, p.2), p.1.2))
      (fun p => ((p.1.1, p.2), p.1.2))) := by
  intro σ
  ext ⟨⟨z, d⟩, w⟩ ⟨⟨z', d'⟩, w'⟩
  simp only [Matrix.submatrix_apply, sitePermEquiv_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have h := congrFun (congrFun (hM σ) (z, w)) (z', w')
  simp only [Matrix.submatrix_apply, sitePermEquiv_apply] at h
  by_cases hd : d = d' <;> simp [hd, h]

private theorem symExtComp_avgFirst_comm {c D ι : Type} [Fintype c] [DecidableEq c]
    [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {m : ℕ}
    (M : CMatrix ((c × D) × TensorPower ι m)) :
    let e : (c × (D × TensorPower ι m)) ≃ ((c × D) × TensorPower ι m) :=
      (Equiv.prodAssoc c D (TensorPower ι m)).symm
    let es : (c × (D × TensorPowerProfile (ι × ι) m)) ≃
        ((c × D) × TensorPowerProfile (ι × ι) m) :=
      (Equiv.prodAssoc c D (TensorPowerProfile (ι × ι) m)).symm
    symExtComp (avgFirst c (D × TensorPower ι m) (M.submatrix e e)) =
      avgFirst c (D × TensorPowerProfile (ι × ι) m) ((symExtComp M).submatrix es es) := by
  intro e es
  let V : c → Matrix D (c × D) ℂ := fun z =>
    Matrix.of fun d p => if p.1 = z ∧ p.2 = d then 1 else 0
  have havg_eq : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (N : CMatrix ((c × D) × W)),
      avgFirst c (D × W) (N.submatrix (Equiv.prodAssoc c D W).symm (Equiv.prodAssoc c D W).symm) =
        (Fintype.card c : ℂ)⁻¹ • ∑ z : c, (V z ⊗ₖ (1 : CMatrix W)) * N * ((V z)ᴴ ⊗ₖ (1 : CMatrix W)) := by
    intro W _ _ N
    ext ⟨d₁, w₁⟩ ⟨d₂, w₂⟩
    dsimp only [avgFirst]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Equiv.prodAssoc_symm_apply]
    congr 1; refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (z, d₂)]
    · rw [Fintype.sum_eq_single w₂]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (z, d₁)]
        · rw [Fintype.sum_eq_single w₁]
          · simp [V, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
          · intro w hw; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hw.symm]
        · intro p _ hp; exact Finset.sum_eq_zero fun w _ => by
            have : ¬ (p.1 = z ∧ p.2 = d₁) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
            simp [V, Matrix.kroneckerMap_apply, this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro w hw; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hw]
    · intro p _ hp; exact Finset.sum_eq_zero fun w _ => by
        have : ¬ (p.1 = z ∧ p.2 = d₂) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [V, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [havg_eq M, havg_eq (symExtComp M), symExtComp_smul, symExtComp_sum]
  congr 1; refine Finset.sum_congr rfl fun z _ => ?_
  exact symExtComp_center_mul (V z) (V z)ᴴ M

private theorem holeSitesE_sectorProj {ι V E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (t : Bool) (a : ℕ) (R : Finset ι) :
    (holeSitesE ι V E).sectorProj t a R =
      (holeSites ι V).sectorProj t a R ⊗ₖ (1 : CMatrix E) := by
  have hN : (holeSitesE ι V E).Nsym t (a + 1) R =
      (holeSites ι V).Nsym t (a + 1) R ⊗ₖ (1 : CMatrix E) := by
    rw [SiteFamily.Nsym_def, SiteFamily.Nsym_def]
    simp_rw [holeSitesE_symProjAt]
    ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def, hN]
  set A := (holeSites ι V).Nsym t (a + 1) R
  have hA : A.IsHermitian := (holeSites ι V).Nsym_isHermitian t (a + 1) R
  have h1H : (A ⊗ₖ (1 : CMatrix E)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, Matrix.conjTranspose_one]
  have hQH : (nullProj A ⊗ₖ (1 : CMatrix E)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (nullProj_isHermitian A).eq,
      Matrix.conjTranspose_one]
  have hQI : (nullProj A ⊗ₖ (1 : CMatrix E)) * (nullProj A ⊗ₖ (1 : CMatrix E)) =
      nullProj A ⊗ₖ (1 : CMatrix E) := by
    rw [← Matrix.mul_kronecker_mul, nullProj_mul_self, Matrix.mul_one]
  have hslice : ∀ (M : CMatrix (HoleIdx ι V)) (v : HoleIdx ι V × E → ℂ) (x : HoleIdx ι V) (y : E),
      ((M ⊗ₖ (1 : CMatrix E)) *ᵥ v) (x, y) = (M *ᵥ fun x' => v (x', y)) x := fun M v x y => by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [Matrix.kroneckerMap_apply, hy'.symm])
      (fun hm => absurd (Finset.mem_univ y) hm)]
    simp [Matrix.kroneckerMap_apply]
  have hiff : ∀ v : HoleIdx ι V × E → ℂ,
      (nullProj A ⊗ₖ (1 : CMatrix E)) *ᵥ v = v ↔ (A ⊗ₖ (1 : CMatrix E)) *ᵥ v = 0 := fun v => by
    constructor
    · intro hv; funext ⟨x, y⟩
      have hy : nullProj A *ᵥ (fun x' => v (x', y)) = fun x' => v (x', y) := funext fun x' => by
        have := congrFun hv (x', y); rwa [hslice] at this
      rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mp hy]; rfl
    · intro hv; funext ⟨x, y⟩
      have hy : A *ᵥ (fun x' => v (x', y)) = 0 := funext fun x' => by
        have := congrFun hv (x', y); rwa [hslice] at this
      rw [hslice, (nullProj_mulVec_eq_self_iff hA _).mpr hy]
  have hPQ : (nullProj A ⊗ₖ (1 : CMatrix E)) * nullProj (A ⊗ₖ (1 : CMatrix E)) =
      nullProj (A ⊗ₖ (1 : CMatrix E)) :=
    Matrix.ext_of_mulVec_single fun i => by
      change ((nullProj A ⊗ₖ (1 : CMatrix E)) * nullProj (A ⊗ₖ (1 : CMatrix E))) *ᵥ Pi.single i 1 =
        nullProj (A ⊗ₖ (1 : CMatrix E)) *ᵥ Pi.single i 1
      rw [← Matrix.mulVec_mulVec]
      exact (hiff _).mpr (by rw [Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec])
  have hQP : nullProj (A ⊗ₖ (1 : CMatrix E)) * (nullProj A ⊗ₖ (1 : CMatrix E)) =
      nullProj A ⊗ₖ (1 : CMatrix E) :=
    Matrix.ext_of_mulVec_single fun i => by
      change (nullProj (A ⊗ₖ (1 : CMatrix E)) * (nullProj A ⊗ₖ (1 : CMatrix E))) *ᵥ Pi.single i 1 =
        (nullProj A ⊗ₖ (1 : CMatrix E)) *ᵥ Pi.single i 1
      rw [← Matrix.mulVec_mulVec]
      exact (nullProj_mulVec_eq_self_iff h1H _).mpr
        ((hiff _).mp (by rw [Matrix.mulVec_mulVec, hQI]))
  have hPQ' := congrArg Matrix.conjTranspose hPQ
  rw [Matrix.conjTranspose_mul, (nullProj_isHermitian _).eq, hQH.eq] at hPQ'
  exact hPQ'.symm.trans hQP

end LAppDyadicAux

set_option maxHeartbeats 4000000 in
/-- **Long-interval bound on tensor powers (`[L19]`(4)):** independent symmetric extensions and
Gaussian compressions of `r₁` prefix sites and `r₂` interval sites, followed by `eq:leg`
(`PortBoundAt.leg_fst_le`) pointwise in `(g₁, g₂)` and integration. -/
theorem long_interval_tensor_le {a : ℕ} (hPB : PortBoundAt a) (ι c : Type)
    [Fintype ι] [DecidableEq ι] [Fintype c] [DecidableEq c] [Nonempty c]
    (r₁ r₂ : ℕ) {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hr : (r₁ + r₂ : ℝ) ≤ 2 * y * (Fintype.card c : ℝ) ^ 2)
    (hdiag : avgFirst c (TensorPower c r₁ × TensorPower c r₂) (bellRes2Diff c r₁ r₂ (lam / y)) ≤
      ((2 * (lam / y) * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (TensorPower c r₁ × TensorPower c r₂)
          (TensorPower c r₁ × TensorPower c r₂) ℂ)) :
    (holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj false a Finset.univ *
        ((insertVE ι (c × c) (TensorPower c r₁ × TensorPower c r₂))ᴴ *
          liftFirstCenter ι c r₁ r₂ (bellRes2Diff c r₁ r₂ (lam / y)) *
          insertVE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)) *
        (holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj false a
          Finset.univ ≤
      ((2 * (lam / y) * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 + 24 * (lam / y) +
          6 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) •
        (holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj false a
          Finset.univ := by
  set θ := lam / y
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy
  have hθ0 : 0 < θ := div_pos hlam0 hy_pos
  have hθ1 : θ ≤ 1 / 4 := (div_le_iff₀ hy_pos).mpr (by nlinarith)
  set E₁ := TensorPower c r₁
  set E₂ := TensorPower c r₂
  set S₁ := TensorPowerProfile (c × c) r₁
  set S₂ := TensorPowerProfile (c × c) r₂
  set L₁ : CMatrix (c × (S₁ × S₂)) :=
    (symBellSum (c := c) r₁ ⊗ₖ (1 : CMatrix S₂)).submatrix
      (Equiv.prodAssoc c S₁ S₂).symm (Equiv.prodAssoc c S₁ S₂).symm
  set L₂ : CMatrix (c × (S₁ × S₂)) :=
    (symBellSum (c := c) r₂ ⊗ₖ (1 : CMatrix S₁)).submatrix
      (fun p => ((p.1, p.2.2), p.2.1)) (fun p => ((p.1, p.2.2), p.2.1))
  set K₁ := (1 + (θ : ℂ) • L₁)⁻¹
  set K₂ := (1 + (θ : ℂ) • (L₁ + L₂))⁻¹
  set P := (holeSitesE ι (c × c) (E₁ × E₂)).sectorProj false a Finset.univ
  set V := insertVE ι (c × c) (E₁ × E₂)
  set P' := (holeSitesE ι (c × c) (S₁ × S₂)).sectorProj false a Finset.univ
  set V' := insertVE ι (c × c) (S₁ × S₂)
  let liftSym : CMatrix (c × (S₁ × S₂)) →
      CMatrix (FullIdx ι (c × c) × (S₁ × S₂)) := fun M =>
    (M ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
      (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
      (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
  set c_rhs : ℝ := 2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 + 24 * θ +
    6 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2
  -- Transfer the target inequality and hdiag to the double symmetric extension
  let e₁ : (c × (E₁ × E₂)) ≃ ((c × E₂) × E₁) :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun q => (q.1.1, (q.2, q.1.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e₁s : (c × (S₁ × E₂)) ≃ ((c × E₂) × S₁) :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1)
      invFun := fun q => (q.1.1, (q.2, q.1.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e₂ : (c × (S₁ × E₂)) ≃ ((c × S₁) × E₂) := Equiv.prodAssoc c S₁ E₂ |>.symm
  let e₂s : (c × (S₁ × S₂)) ≃ ((c × S₁) × S₂) := Equiv.prodAssoc c S₁ S₂ |>.symm
  let L₁_mid : CMatrix (c × (S₁ × E₂)) :=
    (symBellSum (c := c) r₁ ⊗ₖ (1 : CMatrix E₂)).submatrix
      (Equiv.prodAssoc c S₁ E₂).symm (Equiv.prodAssoc c S₁ E₂).symm
  let L₂_mid : CMatrix (c × (S₁ × E₂)) :=
    (bellSites (c := c) r₂ ⊗ₖ (1 : CMatrix S₁)).submatrix
      (fun p => ((p.1, p.2.2), p.2.1)) (fun p => ((p.1, p.2.2), p.2.1))
  let K₁_mid : CMatrix (c × (S₁ × E₂)) := (1 + (θ : ℂ) • L₁_mid)⁻¹
  let K₂_mid : CMatrix (c × (S₁ × E₂)) := (1 + (θ : ℂ) • (L₁_mid + L₂_mid))⁻¹
  have hB1_inv : SitePermInvariant ((bellSitesLeft c r₁ r₂).submatrix e₁.symm e₁.symm) := by
    have heq : (bellSitesLeft c r₁ r₂).submatrix e₁.symm e₁.symm =
        (bellSites (c := c) r₁ ⊗ₖ (1 : CMatrix E₂)).submatrix
          (fun p : (c × E₂) × E₁ => ((p.1.1, p.2), p.1.2))
          (fun p => ((p.1.1, p.2), p.1.2)) := rfl
    rw [heq]
    exact LAppDyadicAux.sitePermInvariant_lift (sitePermInvariant_bellSites r₁)
  have hB2_inv : SitePermInvariant ((bellSitesRight c r₁ r₂).submatrix e₁.symm e₁.symm) :=
    sitePermInvariant_kronecker_one (bellSites (c := c) r₂)
  have hM1_inv : SitePermInvariant ((1 + (θ : ℂ) • bellSitesLeft c r₁ r₂).submatrix e₁.symm e₁.symm) := by
    rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', Matrix.submatrix_one_equiv]
    exact SitePermInvariant.one.add (hB1_inv.smul _)
  have hM2_inv : SitePermInvariant ((1 + (θ : ℂ) • (bellSitesLeft c r₁ r₂ + bellSitesRight c r₁ r₂)).submatrix e₁.symm e₁.symm) := by
    rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', LAppDyadicAux.submatrix_add',
      Matrix.submatrix_one_equiv]
    exact SitePermInvariant.one.add ((hB1_inv.add hB2_inv).smul _)
  have hdiff_inv1 : SitePermInvariant ((bellRes2Diff c r₁ r₂ θ).submatrix e₁.symm e₁.symm) := by
    dsimp only [bellRes2Diff]
    rw [LAppDyadicAux.submatrix_sub', ← Matrix.inv_submatrix_equiv, ← Matrix.inv_submatrix_equiv]
    exact hM1_inv.inv.sub hM2_inv.inv
  have hL1_step1 : symExtComp_step1 (bellSitesLeft c r₁ r₂) = L₁_mid := by
    dsimp only [symExtComp_step1, L₁_mid]
    have heq : (bellSitesLeft c r₁ r₂).submatrix e₁.symm e₁.symm =
        (bellSites (c := c) r₁ ⊗ₖ (1 : CMatrix E₂)).submatrix
          (fun p : (c × E₂) × E₁ => ((p.1.1, p.2), p.1.2))
          (fun p => ((p.1.1, p.2), p.1.2)) := rfl
    rw [heq, LAppDyadicAux.symExtComp_lift, symExtComp_bellSites]
    rfl
  have hL2_step1 : symExtComp_step1 (bellSitesRight c r₁ r₂) = L₂_mid := by
    dsimp only [symExtComp_step1, L₂_mid]
    have heq : (bellSitesRight c r₁ r₂).submatrix e₁.symm e₁.symm =
        bellSites (c := c) r₂ ⊗ₖ (1 : CMatrix E₁) := rfl
    rw [heq, symExtComp_kronecker_one]
    rfl
  have hdiff_step1 : symExtComp_step1 (bellRes2Diff c r₁ r₂ θ) = K₁_mid - K₂_mid := by
    have hdet1 : IsUnit ((1 + (θ : ℂ) • bellSitesLeft c r₁ r₂).submatrix e₁.symm e₁.symm).det := by
      have hpsd : (bellSitesLeft c r₁ r₂).PosSemidef :=
        ((LAppDyadicAux.bellSites_posSemidef c r₁).kronecker Matrix.PosSemidef.one).submatrix _
      rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', Matrix.submatrix_one_equiv]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (LC.posDef_one_add_smul (hpsd.submatrix _) hθ0.le).isUnit
    have hdet2 : IsUnit ((1 + (θ : ℂ) • (bellSitesLeft c r₁ r₂ + bellSitesRight c r₁ r₂)).submatrix e₁.symm e₁.symm).det := by
      have hpsd1 : (bellSitesLeft c r₁ r₂).PosSemidef :=
        ((LAppDyadicAux.bellSites_posSemidef c r₁).kronecker Matrix.PosSemidef.one).submatrix _
      have hpsd2 : (bellSitesRight c r₁ r₂).PosSemidef :=
        ((LAppDyadicAux.bellSites_posSemidef c r₂).kronecker Matrix.PosSemidef.one).submatrix _
      rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', Matrix.submatrix_one_equiv]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (LC.posDef_one_add_smul ((hpsd1.add hpsd2).submatrix _) hθ0.le).isUnit
    have h1 : symExtComp_step1 (1 + (θ : ℂ) • bellSitesLeft c r₁ r₂) = 1 + (θ : ℂ) • L₁_mid := by
      dsimp only [symExtComp_step1]
      rw [LAppDyadicAux.submatrix_add', Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul',
        symExtComp_add, symExtComp_one, symExtComp_smul, LAppDyadicAux.submatrix_add',
        Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul']
      exact congrArg (fun M => 1 + (θ : ℂ) • M) hL1_step1
    have h2 : symExtComp_step1 (1 + (θ : ℂ) • (bellSitesLeft c r₁ r₂ + bellSitesRight c r₁ r₂)) =
        1 + (θ : ℂ) • (L₁_mid + L₂_mid) := by
      dsimp only [symExtComp_step1]
      rw [LAppDyadicAux.submatrix_add', Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul',
        LAppDyadicAux.submatrix_add', symExtComp_add, symExtComp_one, symExtComp_smul, symExtComp_add,
        LAppDyadicAux.submatrix_add', Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul',
        LAppDyadicAux.submatrix_add']
      exact congrArg₂ (fun A B : CMatrix _ => 1 + (θ : ℂ) • (A + B)) hL1_step1 hL2_step1
    dsimp only [symExtComp_step1, bellRes2Diff, K₁_mid, K₂_mid]
    rw [LAppDyadicAux.submatrix_sub', symExtComp_sub, LAppDyadicAux.submatrix_sub',
      ← Matrix.inv_submatrix_equiv, ← Matrix.inv_submatrix_equiv,
      symExtComp_inv hM1_inv hdet1, symExtComp_inv hM2_inv hdet2,
      ← Matrix.inv_submatrix_equiv, ← Matrix.inv_submatrix_equiv]
    have h1' : (symExtComp ((1 + (θ : ℂ) • bellSitesLeft c r₁ r₂).submatrix e₁.symm e₁.symm)).submatrix e₁s e₁s =
        1 + (θ : ℂ) • L₁_mid := h1
    have h2' : (symExtComp ((1 + (θ : ℂ) • (bellSitesLeft c r₁ r₂ + bellSitesRight c r₁ r₂)).submatrix e₁.symm e₁.symm)).submatrix e₁s e₁s =
        1 + (θ : ℂ) • (L₁_mid + L₂_mid) := h2
    rw [h1', h2']
  have hL1m_inv : SitePermInvariant (L₁_mid.submatrix e₂.symm e₂.symm) :=
    sitePermInvariant_kronecker_one (symBellSum (c := c) r₁)
  have hL2m_inv : SitePermInvariant (L₂_mid.submatrix e₂.symm e₂.symm) := by
    have heq : L₂_mid.submatrix e₂.symm e₂.symm =
        (bellSites (c := c) r₂ ⊗ₖ (1 : CMatrix S₁)).submatrix
          (fun p : (c × S₁) × E₂ => ((p.1.1, p.2), p.1.2))
          (fun p => ((p.1.1, p.2), p.1.2)) := rfl
    rw [heq]
    exact LAppDyadicAux.sitePermInvariant_lift (sitePermInvariant_bellSites r₂)
  have hM1m_inv : SitePermInvariant ((1 + (θ : ℂ) • L₁_mid).submatrix e₂.symm e₂.symm) := by
    rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', Matrix.submatrix_one_equiv]
    exact SitePermInvariant.one.add (hL1m_inv.smul _)
  have hM2m_inv : SitePermInvariant ((1 + (θ : ℂ) • (L₁_mid + L₂_mid)).submatrix e₂.symm e₂.symm) := by
    rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', LAppDyadicAux.submatrix_add',
      Matrix.submatrix_one_equiv]
    exact SitePermInvariant.one.add ((hL1m_inv.add hL2m_inv).smul _)
  have hdiff_inv2 : SitePermInvariant ((K₁_mid - K₂_mid).submatrix e₂.symm e₂.symm) := by
    dsimp only [K₁_mid, K₂_mid]
    rw [LAppDyadicAux.submatrix_sub', ← Matrix.inv_submatrix_equiv _ _ e₂.symm,
      ← Matrix.inv_submatrix_equiv _ _ e₂.symm]
    exact hM1m_inv.inv.sub hM2m_inv.inv
  have hL1_step2 : symExtComp_step2 L₁_mid = L₁ := by
    change (symExtComp (L₁_mid.submatrix (Equiv.prodAssoc c S₁ E₂) (Equiv.prodAssoc c S₁ E₂))).submatrix
      (Equiv.prodAssoc c S₁ S₂).symm (Equiv.prodAssoc c S₁ S₂).symm = L₁
    have heq : L₁_mid.submatrix (Equiv.prodAssoc c S₁ E₂) (Equiv.prodAssoc c S₁ E₂) =
        symBellSum (c := c) r₁ ⊗ₖ (1 : CMatrix E₂) := rfl
    rw [heq, symExtComp_kronecker_one]
  have hL2_step2 : symExtComp_step2 L₂_mid = L₂ := by
    change (symExtComp (L₂_mid.submatrix (Equiv.prodAssoc c S₁ E₂) (Equiv.prodAssoc c S₁ E₂))).submatrix
      (Equiv.prodAssoc c S₁ S₂).symm (Equiv.prodAssoc c S₁ S₂).symm = L₂
    have heq : L₂_mid.submatrix (Equiv.prodAssoc c S₁ E₂) (Equiv.prodAssoc c S₁ E₂) =
        (bellSites (c := c) r₂ ⊗ₖ (1 : CMatrix S₁)).submatrix
          (fun p : (c × S₁) × E₂ => ((p.1.1, p.2), p.1.2))
          (fun p => ((p.1.1, p.2), p.1.2)) := rfl
    rw [heq, LAppDyadicAux.symExtComp_lift, symExtComp_bellSites]
    ext p q; rfl
  have hdiff_step2 : symExtComp_step2 (K₁_mid - K₂_mid) = K₁ - K₂ := by
    have hdet1 : IsUnit ((1 + (θ : ℂ) • L₁_mid).submatrix e₂.symm e₂.symm).det := by
      have hpsd : L₁_mid.PosSemidef :=
        ((LAppDyadicAux.symBellSum_posSemidef c r₁).kronecker Matrix.PosSemidef.one).submatrix _
      rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', Matrix.submatrix_one_equiv]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (LC.posDef_one_add_smul (hpsd.submatrix _) hθ0.le).isUnit
    have hdet2 : IsUnit ((1 + (θ : ℂ) • (L₁_mid + L₂_mid)).submatrix e₂.symm e₂.symm).det := by
      have hpsd1 : L₁_mid.PosSemidef :=
        ((LAppDyadicAux.symBellSum_posSemidef c r₁).kronecker Matrix.PosSemidef.one).submatrix _
      have hpsd2 : L₂_mid.PosSemidef :=
        ((LAppDyadicAux.bellSites_posSemidef c r₂).kronecker Matrix.PosSemidef.one).submatrix _
      rw [LAppDyadicAux.submatrix_add', LAppDyadicAux.submatrix_smul', LAppDyadicAux.submatrix_add',
        Matrix.submatrix_one_equiv]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (LC.posDef_one_add_smul ((hpsd1.add hpsd2).submatrix _) hθ0.le).isUnit
    change (symExtComp ((K₁_mid - K₂_mid).submatrix e₂.symm e₂.symm)).submatrix e₂s e₂s =
      K₁ - K₂
    dsimp only [K₁_mid, K₂_mid, K₁, K₂]
    rw [LAppDyadicAux.submatrix_sub', symExtComp_sub, LAppDyadicAux.submatrix_sub',
      ← Matrix.inv_submatrix_equiv, ← Matrix.inv_submatrix_equiv,
      symExtComp_inv hM1m_inv hdet1, symExtComp_inv hM2m_inv hdet2,
      ← Matrix.inv_submatrix_equiv, ← Matrix.inv_submatrix_equiv]
    have h1' : (symExtComp ((1 + (θ : ℂ) • L₁_mid).submatrix e₂.symm e₂.symm)).submatrix e₂s e₂s =
        1 + (θ : ℂ) • L₁ := by
      rw [LAppDyadicAux.submatrix_add', Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul',
        symExtComp_add, symExtComp_one, symExtComp_smul, LAppDyadicAux.submatrix_add',
        Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul']
      exact congrArg (fun M => 1 + (θ : ℂ) • M) hL1_step2
    have h2' : (symExtComp ((1 + (θ : ℂ) • (L₁_mid + L₂_mid)).submatrix e₂.symm e₂.symm)).submatrix e₂s e₂s =
        1 + (θ : ℂ) • (L₁ + L₂) := by
      rw [LAppDyadicAux.submatrix_add', Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul',
        LAppDyadicAux.submatrix_add', symExtComp_add, symExtComp_one, symExtComp_smul, symExtComp_add,
        LAppDyadicAux.submatrix_add', Matrix.submatrix_one_equiv, LAppDyadicAux.submatrix_smul',
        LAppDyadicAux.submatrix_add']
      exact congrArg₂ (fun A B : CMatrix _ => 1 + (θ : ℂ) • (A + B)) hL1_step2 hL2_step2
    rw [h1', h2']
  have htransfer_main :
      P' * (V'ᴴ * liftSym (K₁ - K₂) * V') * P' ≤ (c_rhs : ℂ) • P' →
      P * (Vᴴ * liftFirstCenter ι c r₁ r₂ (bellRes2Diff c r₁ r₂ θ) * V) * P ≤ (c_rhs : ℂ) • P := by
    intro hsym
    let P_h := (holeSites ι (c × c)).sectorProj false a Finset.univ
    let V_h := insertV ι (c × c)
    let W_h : Matrix (FullIdx ι (c × c)) (HoleIdx ι (c × c)) ℂ := V_h * P_h
    have hP_hH : P_hᴴ = P_h := ((holeSites ι (c × c)).sectorProj_isHermitian false a Finset.univ).eq
    -- Step 2 (reverse): from (S₁, S₂) back to (S₁, E₂)
    have hstep2_mid :
        (holeSitesE ι (c × c) (S₁ × E₂)).sectorProj false a Finset.univ *
          ((insertVE ι (c × c) (S₁ × E₂))ᴴ *
            ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
              (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
              (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
            insertVE ι (c × c) (S₁ × E₂)) *
          (holeSitesE ι (c × c) (S₁ × E₂)).sectorProj false a Finset.univ ≤
        (c_rhs : ℂ) • (holeSitesE ι (c × c) (S₁ × E₂)).sectorProj false a Finset.univ := by
      let swapH2 : HoleIdx ι (c × c) × (S₁ × E₂) ≃ (HoleIdx ι (c × c) × S₁) × E₂ :=
        (Equiv.prodAssoc _ _ _).symm
      let swapH2s : HoleIdx ι (c × c) × (S₁ × S₂) ≃ (HoleIdx ι (c × c) × S₁) × S₂ :=
        (Equiv.prodAssoc _ _ _).symm
      let swapF2 : FullIdx ι (c × c) × (S₁ × E₂) ≃ (FullIdx ι (c × c) × S₁) × E₂ :=
        (Equiv.prodAssoc _ _ _).symm
      let swapF2s : FullIdx ι (c × c) × (S₁ × S₂) ≃ (FullIdx ι (c × c) × S₁) × S₂ :=
        (Equiv.prodAssoc _ _ _).symm
      let N : CMatrix ((c × S₁) × E₂) := (K₁_mid - K₂_mid).submatrix e₂.symm e₂.symm
      let NL : CMatrix ((FullIdx ι (c × c) × S₁) × E₂) :=
        (N ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
          (fun p => (((p.1.1.1.1, p.1.2), p.2), (p.1.1.1.2, p.1.1.2)))
          (fun p => (((p.1.1.1.1, p.1.2), p.2), (p.1.1.1.2, p.1.1.2)))
      let W2 : Matrix (FullIdx ι (c × c) × S₁) (HoleIdx ι (c × c) × S₁) ℂ := W_h ⊗ₖ (1 : CMatrix S₁)
      have hNL_inv : SitePermInvariant NL := by
        intro σ; ext ⟨⟨⟨⟨z, z'⟩, f⟩, s₁⟩, w⟩ ⟨⟨⟨⟨z₂, z₂'⟩, f₂⟩, s₁₂⟩, w₂⟩
        simp only [NL, Matrix.submatrix_apply, sitePermEquiv_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        have h := congrFun (congrFun (hdiff_inv2 σ) ((z, s₁), w)) ((z₂, s₁₂), w₂)
        simp only [Matrix.submatrix_apply, sitePermEquiv_apply] at h
        by_cases hd : (z', f) = (z₂', f₂)
        · simp only [hd, ↓reduceIte, mul_one]; exact h
        · simp only [hd, ↓reduceIte, mul_zero]
      have hL_eq : ((holeSitesE ι (c × c) (S₁ × E₂)).sectorProj false a Finset.univ *
            ((insertVE ι (c × c) (S₁ × E₂))ᴴ *
              ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
                (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
                (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
              insertVE ι (c × c) (S₁ × E₂)) *
            (holeSitesE ι (c × c) (S₁ × E₂)).sectorProj false a Finset.univ).submatrix swapH2.symm swapH2.symm =
          (W2ᴴ ⊗ₖ (1 : CMatrix E₂)) * NL * (W2 ⊗ₖ (1 : CMatrix E₂)) := by
        simp only [LAppDyadicAux.holeSitesE_sectorProj, insertVE, W2, W_h]
        have h1 : (P_h ⊗ₖ (1 : CMatrix (S₁ × E₂))) *
              ((V_h ⊗ₖ (1 : CMatrix (S₁ × E₂)))ᴴ *
                ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
                  (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
                  (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
                (V_h ⊗ₖ (1 : CMatrix (S₁ × E₂)))) *
              (P_h ⊗ₖ (1 : CMatrix (S₁ × E₂))) =
            ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × E₂)))ᴴ *
              ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
                (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
                (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
              ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × E₂))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, hP_hH, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P_h ⊗ₖ (1 : CMatrix (S₁ × E₂))),
            ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [h1]
        have hW_sub : ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × E₂))) =
            ((W_h ⊗ₖ (1 : CMatrix S₁)) ⊗ₖ (1 : CMatrix E₂)).submatrix swapF2 swapH2 := by
          ext ⟨f, s₁, w⟩ ⟨h, s₁', w'⟩
          by_cases h1 : s₁ = s₁' <;> by_cases h2 : w = w' <;>
            simp [W_h, swapF2, swapH2, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, h1, h2]
        rw [hW_sub]
        have hNL_orig : ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
              (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
              (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) =
            NL.submatrix swapF2 swapF2 := by
          ext p q; rfl
        rw [hNL_orig, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_submatrix]
        simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, W_h]
      have hR_eq : ((c_rhs : ℂ) • (holeSitesE ι (c × c) (S₁ × E₂)).sectorProj false a Finset.univ).submatrix
            swapH2.symm swapH2.symm =
          ((c_rhs : ℂ) • (P_h ⊗ₖ (1 : CMatrix S₁))) ⊗ₖ (1 : CMatrix E₂) := by
        ext ⟨⟨h₁, s₁⟩, w₁⟩ ⟨⟨h₂, s₂⟩, w₂⟩
        by_cases h1 : s₁ = s₂ <;> by_cases h2 : w₁ = w₂ <;>
          simp [LAppDyadicAux.holeSitesE_sectorProj, P_h, swapH2, Matrix.submatrix_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
      have hL_inv : SitePermInvariant ((W2ᴴ ⊗ₖ (1 : CMatrix E₂)) * NL * (W2 ⊗ₖ (1 : CMatrix E₂))) := by
        have hW2a : ∀ (σ : Equiv.Perm (Fin r₂)),
            (W2ᴴ ⊗ₖ (1 : CMatrix E₂)).submatrix (sitePermEquiv σ) (sitePermEquiv σ) =
              W2ᴴ ⊗ₖ (1 : CMatrix E₂) := fun σ => by
          ext ⟨a, w⟩ ⟨b, w'⟩; simp [Matrix.submatrix_apply, sitePermEquiv_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
        have hW2b : ∀ (σ : Equiv.Perm (Fin r₂)),
            (W2 ⊗ₖ (1 : CMatrix E₂)).submatrix (sitePermEquiv σ) (sitePermEquiv σ) =
              W2 ⊗ₖ (1 : CMatrix E₂) := fun σ => by
          ext ⟨a, w⟩ ⟨b, w'⟩; simp [Matrix.submatrix_apply, sitePermEquiv_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
        intro σ
        rw [← Matrix.submatrix_mul_equiv (W2ᴴ ⊗ₖ (1 : CMatrix E₂) * NL) _ _ (sitePermEquiv σ) _,
          ← Matrix.submatrix_mul_equiv (W2ᴴ ⊗ₖ (1 : CMatrix E₂)) _ _ (sitePermEquiv σ) _,
          hW2a σ, hNL_inv σ, hW2b σ]
      have hR_inv : SitePermInvariant (((c_rhs : ℂ) • (P_h ⊗ₖ (1 : CMatrix S₁))) ⊗ₖ (1 : CMatrix E₂)) :=
        sitePermInvariant_kronecker_one _
      classical
      rw [← LAppDyadicAux.submatrix_le_submatrix_equiv swapH2.symm, hL_eq, hR_eq,
        ← symExtComp_le_symExtComp_iff hL_inv hR_inv, symExtComp_center_mul, symExtComp_kronecker_one]
      have hcomp_NL : symExtComp NL =
          (((K₁ - K₂) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
            (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
            (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))).submatrix swapF2s.symm swapF2s.symm := by
        have hsym_N : symExtComp N = (K₁ - K₂).submatrix e₂s.symm e₂s.symm := by
          ext p q
          have h := congrFun (congrFun hdiff_step2 (e₂s.symm p)) (e₂s.symm q)
          change (symExtComp N) (e₂s (e₂s.symm p)) (e₂s (e₂s.symm q)) = (K₁ - K₂) (e₂s.symm p) (e₂s.symm q) at h
          simpa only [Equiv.apply_symm_apply, Matrix.submatrix_apply] using h
        ext ⟨⟨⟨⟨z, z'⟩, f⟩, s₁⟩, p₂⟩ ⟨⟨⟨⟨z₂, z₂'⟩, f₂⟩, s₁₂⟩, p₂'⟩
        rw [symExtComp_apply]
        by_cases hd : (z', f) = (z₂', f₂)
        · have hcb : centerBlock NL (((z, z'), f), s₁) (((z₂, z₂'), f₂), s₁₂) =
              centerBlock N (z, s₁) (z₂, s₁₂) := by
            ext w w'
            simp [centerBlock, NL, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, hd]
          rw [hcb]
          have h := congrFun (congrFun hsym_N ((z, s₁), p₂)) ((z₂, s₁₂), p₂')
          rw [symExtComp_apply] at h
          simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            swapF2s, e₂s, hd] using h
        · have hcb : centerBlock NL (((z, z'), f), s₁) (((z₂, z₂'), f₂), s₁₂) = 0 := by
            ext w w'
            simp [centerBlock, NL, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, hd]
          rw [hcb]
          simp [symLegComp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, swapF2s, hd]
          have h0 : legLift (0 : CMatrix (TensorPower c r₂)) = 0 := by
            ext p q; simp [legLift, Matrix.kroneckerMap_apply]
          simp [h0]
      rw [hcomp_NL]
      have hsym_sub := (LAppDyadicAux.submatrix_le_submatrix_equiv swapH2s.symm).mpr hsym
      refine le_trans (le_of_eq ?_) (hsym_sub.trans_eq ?_)
      · simp only [LAppDyadicAux.holeSitesE_sectorProj, insertVE, W2, W_h, liftSym]
        have h1 : (P_h ⊗ₖ (1 : CMatrix (S₁ × S₂))) *
              ((V_h ⊗ₖ (1 : CMatrix (S₁ × S₂)))ᴴ *
                ((K₁ - K₂) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
                  (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
                  (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
                (V_h ⊗ₖ (1 : CMatrix (S₁ × S₂)))) *
              (P_h ⊗ₖ (1 : CMatrix (S₁ × S₂))) =
            ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × S₂)))ᴴ *
              ((K₁ - K₂) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
                (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
                (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
              ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × S₂))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, hP_hH, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P_h ⊗ₖ (1 : CMatrix (S₁ × S₂))),
            ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        conv_rhs =>
          simp only [P', V', LAppDyadicAux.holeSitesE_sectorProj, insertVE]
          rw [h1]
        have hW_sub : ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × S₂))) =
            ((W_h ⊗ₖ (1 : CMatrix S₁)) ⊗ₖ (1 : CMatrix S₂)).submatrix swapF2s swapH2s := by
          ext ⟨f, s₁, w⟩ ⟨h, s₁', w'⟩
          by_cases h1 : s₁ = s₁' <;> by_cases h2 : w = w' <;>
            simp [W_h, swapF2s, swapH2s, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, h1, h2]
        rw [hW_sub]
        let K' := ((K₁ - K₂) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
          (fun p : FullIdx ι (c × c) × (S₁ × S₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
          (fun p : FullIdx ι (c × c) × (S₁ × S₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
        have hK'_eq : K' = (K'.submatrix swapF2s.symm swapF2s.symm).submatrix swapF2s swapF2s := by
          ext p q; simp
        change _ = ((((W_h ⊗ₖ (1 : CMatrix S₁)) ⊗ₖ (1 : CMatrix S₂)).submatrix swapF2s swapH2s)ᴴ *
            K' * ((W_h ⊗ₖ (1 : CMatrix S₁)) ⊗ₖ (1 : CMatrix S₂)).submatrix swapF2s swapH2s).submatrix
          swapH2s.symm swapH2s.symm
        conv_rhs => rw [hK'_eq]
        rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_submatrix]
        simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, W_h]
        rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
      · ext ⟨⟨h₁, s₁⟩, w₁⟩ ⟨⟨h₂, s₂⟩, w₂⟩
        simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          smul_eq_mul, LAppDyadicAux.holeSitesE_sectorProj, P', P_h, swapH2s,
          Equiv.coe_fn_symm_mk, Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : s₁ = s₂ <;> by_cases h2 : w₁ = w₂ <;> simp [h1, h2]
    -- Step 1 (reverse): from (S₁, E₂) back to (E₁, E₂)
    let swapH1 : HoleIdx ι (c × c) × (E₁ × E₂) ≃ (HoleIdx ι (c × c) × E₂) × E₁ :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, (q.2, q.1.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let swapH1s : HoleIdx ι (c × c) × (S₁ × E₂) ≃ (HoleIdx ι (c × c) × E₂) × S₁ :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, (q.2, q.1.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let swapF1 : FullIdx ι (c × c) × (E₁ × E₂) ≃ (FullIdx ι (c × c) × E₂) × E₁ :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, (q.2, q.1.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let swapF1s : FullIdx ι (c × c) × (S₁ × E₂) ≃ (FullIdx ι (c × c) × E₂) × S₁ :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, (q.2, q.1.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let N1 : CMatrix ((c × E₂) × E₁) := (bellRes2Diff c r₁ r₂ θ).submatrix e₁.symm e₁.symm
    let NL1 : CMatrix ((FullIdx ι (c × c) × E₂) × E₁) :=
      (N1 ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
        (fun p => (((p.1.1.1.1, p.1.2), p.2), (p.1.1.1.2, p.1.1.2)))
        (fun p => (((p.1.1.1.1, p.1.2), p.2), (p.1.1.1.2, p.1.1.2)))
    let W1 : Matrix (FullIdx ι (c × c) × E₂) (HoleIdx ι (c × c) × E₂) ℂ := W_h ⊗ₖ (1 : CMatrix E₂)
    have hNL1_inv : SitePermInvariant NL1 := by
      intro σ; ext ⟨⟨⟨⟨z, z'⟩, f⟩, w₂⟩, w₁⟩ ⟨⟨⟨⟨z₂, z₂'⟩, f₂⟩, w₂'⟩, w₁'⟩
      simp only [NL1, Matrix.submatrix_apply, sitePermEquiv_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      have h := congrFun (congrFun (hdiff_inv1 σ) ((z, w₂), w₁)) ((z₂, w₂'), w₁')
      simp only [Matrix.submatrix_apply, sitePermEquiv_apply] at h
      by_cases hd : (z', f) = (z₂', f₂)
      · simp only [hd, ↓reduceIte, mul_one]; exact h
      · simp only [hd, ↓reduceIte, mul_zero]
    have hL1_eq : (P * (Vᴴ * liftFirstCenter ι c r₁ r₂ (bellRes2Diff c r₁ r₂ θ) * V) * P).submatrix
          swapH1.symm swapH1.symm =
        (W1ᴴ ⊗ₖ (1 : CMatrix E₁)) * NL1 * (W1 ⊗ₖ (1 : CMatrix E₁)) := by
      simp only [P, V, LAppDyadicAux.holeSitesE_sectorProj, insertVE, W1, W_h, liftFirstCenter]
      have h1 : (P_h ⊗ₖ (1 : CMatrix (E₁ × E₂))) *
            ((V_h ⊗ₖ (1 : CMatrix (E₁ × E₂)))ᴴ *
              ((bellRes2Diff c r₁ r₂ θ) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
                (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
                (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
              (V_h ⊗ₖ (1 : CMatrix (E₁ × E₂)))) *
            (P_h ⊗ₖ (1 : CMatrix (E₁ × E₂))) =
          ((V_h * P_h) ⊗ₖ (1 : CMatrix (E₁ × E₂)))ᴴ *
            ((bellRes2Diff c r₁ r₂ θ) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
              (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
              (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
            ((V_h * P_h) ⊗ₖ (1 : CMatrix (E₁ × E₂))) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, hP_hH, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P_h ⊗ₖ (1 : CMatrix (E₁ × E₂))),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [h1]
      have hW_sub : ((V_h * P_h) ⊗ₖ (1 : CMatrix (E₁ × E₂))) =
          ((W_h ⊗ₖ (1 : CMatrix E₂)) ⊗ₖ (1 : CMatrix E₁)).submatrix swapF1 swapH1 := by
        ext ⟨f, w₁, w₂⟩ ⟨h, w₁', w₂'⟩
        by_cases h1 : w₁ = w₁' <;> by_cases h2 : w₂ = w₂' <;>
          simp [W_h, swapF1, swapH1, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, h1, h2]
      rw [hW_sub]
      have hNL1_orig : ((bellRes2Diff c r₁ r₂ θ) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
            (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
            (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) =
          NL1.submatrix swapF1 swapF1 := by
        ext p q; rfl
      rw [hNL1_orig, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_submatrix]
      simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, W_h]
    have hR1_eq : ((c_rhs : ℂ) • P).submatrix swapH1.symm swapH1.symm =
        ((c_rhs : ℂ) • (P_h ⊗ₖ (1 : CMatrix E₂))) ⊗ₖ (1 : CMatrix E₁) := by
      ext ⟨⟨h₁, w₂⟩, w₁⟩ ⟨⟨h₂, w₂'⟩, w₁'⟩
      by_cases h1 : w₁ = w₁' <;> by_cases h2 : w₂ = w₂' <;>
        simp [P, LAppDyadicAux.holeSitesE_sectorProj, P_h, swapH1, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
    have hL1_inv : SitePermInvariant ((W1ᴴ ⊗ₖ (1 : CMatrix E₁)) * NL1 * (W1 ⊗ₖ (1 : CMatrix E₁))) := by
      have hW1a : ∀ (σ : Equiv.Perm (Fin r₁)),
          (W1ᴴ ⊗ₖ (1 : CMatrix E₁)).submatrix (sitePermEquiv σ) (sitePermEquiv σ) =
            W1ᴴ ⊗ₖ (1 : CMatrix E₁) := fun σ => by
        ext ⟨a, w⟩ ⟨b, w'⟩; simp [Matrix.submatrix_apply, sitePermEquiv_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
      have hW1b : ∀ (σ : Equiv.Perm (Fin r₁)),
          (W1 ⊗ₖ (1 : CMatrix E₁)).submatrix (sitePermEquiv σ) (sitePermEquiv σ) =
            W1 ⊗ₖ (1 : CMatrix E₁) := fun σ => by
        ext ⟨a, w⟩ ⟨b, w'⟩; simp [Matrix.submatrix_apply, sitePermEquiv_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
      intro σ
      rw [← Matrix.submatrix_mul_equiv (W1ᴴ ⊗ₖ (1 : CMatrix E₁) * NL1) _ _ (sitePermEquiv σ) _,
        ← Matrix.submatrix_mul_equiv (W1ᴴ ⊗ₖ (1 : CMatrix E₁)) _ _ (sitePermEquiv σ) _,
        hW1a σ, hNL1_inv σ, hW1b σ]
    have hR1_inv : SitePermInvariant (((c_rhs : ℂ) • (P_h ⊗ₖ (1 : CMatrix E₂))) ⊗ₖ (1 : CMatrix E₁)) :=
      sitePermInvariant_kronecker_one _
    classical
    rw [← LAppDyadicAux.submatrix_le_submatrix_equiv swapH1.symm, hL1_eq, hR1_eq,
      ← symExtComp_le_symExtComp_iff hL1_inv hR1_inv, symExtComp_center_mul, symExtComp_kronecker_one]
    have hcomp_NL1 : symExtComp NL1 =
        (((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
          (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
          (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))).submatrix swapF1s.symm swapF1s.symm := by
      have hsym_N1 : symExtComp N1 = (K₁_mid - K₂_mid).submatrix e₁s.symm e₁s.symm := by
        ext p q
        have h := congrFun (congrFun hdiff_step1 (e₁s.symm p)) (e₁s.symm q)
        change (symExtComp N1) (e₁s (e₁s.symm p)) (e₁s (e₁s.symm q)) = (K₁_mid - K₂_mid) (e₁s.symm p) (e₁s.symm q) at h
        simpa only [Equiv.apply_symm_apply, Matrix.submatrix_apply] using h
      ext ⟨⟨⟨⟨z, z'⟩, f⟩, w₂⟩, p₁⟩ ⟨⟨⟨⟨z₂, z₂'⟩, f₂⟩, w₂'⟩, p₁'⟩
      rw [symExtComp_apply]
      by_cases hd : (z', f) = (z₂', f₂)
      · have hcb : centerBlock NL1 (((z, z'), f), w₂) (((z₂, z₂'), f₂), w₂') =
            centerBlock N1 (z, w₂) (z₂, w₂') := by
          ext w w'
          simp [centerBlock, NL1, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, hd]
        rw [hcb]
        have h := congrFun (congrFun hsym_N1 ((z, w₂), p₁)) ((z₂, w₂'), p₁')
        rw [symExtComp_apply] at h
        simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          swapF1s, e₁s, hd] using h
      · have hcb : centerBlock NL1 (((z, z'), f), w₂) (((z₂, z₂'), f₂), w₂') = 0 := by
          ext w w'
          simp [centerBlock, NL1, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, hd]
        rw [hcb]
        simp [symLegComp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, swapF1s, hd]
        have h0 : legLift (0 : CMatrix (TensorPower c r₁)) = 0 := by
          ext p q; simp [legLift, Matrix.kroneckerMap_apply]
        simp [h0]
    rw [hcomp_NL1]
    have hsym_sub := (LAppDyadicAux.submatrix_le_submatrix_equiv swapH1s.symm).mpr hstep2_mid
    refine le_trans (le_of_eq ?_) (hsym_sub.trans_eq ?_)
    · simp only [LAppDyadicAux.holeSitesE_sectorProj, insertVE, W1, W_h]
      have h1 : (P_h ⊗ₖ (1 : CMatrix (S₁ × E₂))) *
            ((V_h ⊗ₖ (1 : CMatrix (S₁ × E₂)))ᴴ *
              ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
                (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
                (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
              (V_h ⊗ₖ (1 : CMatrix (S₁ × E₂)))) *
            (P_h ⊗ₖ (1 : CMatrix (S₁ × E₂))) =
          ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × E₂)))ᴴ *
            ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
              (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
              (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) *
            ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × E₂))) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, hP_hH, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P_h ⊗ₖ (1 : CMatrix (S₁ × E₂))),
          ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      conv_rhs => rw [h1]
      have hW_sub : ((V_h * P_h) ⊗ₖ (1 : CMatrix (S₁ × E₂))) =
          ((W_h ⊗ₖ (1 : CMatrix E₂)) ⊗ₖ (1 : CMatrix S₁)).submatrix swapF1s swapH1s := by
        ext ⟨f, p₁, w₂⟩ ⟨h, p₁', w₂'⟩
        by_cases h1 : p₁ = p₁' <;> by_cases h2 : w₂ = w₂' <;>
          simp [W_h, swapF1s, swapH1s, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, h1, h2]
      rw [hW_sub]
      let K1' := ((K₁_mid - K₂_mid) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
        (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
        (fun p : FullIdx ι (c × c) × (S₁ × E₂) => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
      have hK1'_eq : K1' = (K1'.submatrix swapF1s.symm swapF1s.symm).submatrix swapF1s swapF1s := by
        ext p q; simp
      change _ = ((((W_h ⊗ₖ (1 : CMatrix E₂)) ⊗ₖ (1 : CMatrix S₁)).submatrix swapF1s swapH1s)ᴴ *
          K1' * ((W_h ⊗ₖ (1 : CMatrix E₂)) ⊗ₖ (1 : CMatrix S₁)).submatrix swapF1s swapH1s).submatrix
        swapH1s.symm swapH1s.symm
      conv_rhs => rw [hK1'_eq]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_submatrix]
      simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, W_h, K1',
        Matrix.submatrix_submatrix]
    · ext ⟨⟨h₁, w₂⟩, p₁⟩ ⟨⟨h₂, w₂'⟩, p₁'⟩
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, LAppDyadicAux.holeSitesE_sectorProj, P_h, swapH1s,
        Equiv.coe_fn_symm_mk, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : w₂ = w₂' <;> by_cases h2 : p₁ = p₁' <;> simp [h1, h2]
  have htransfer_diag :
      avgFirst c (S₁ × S₂) (K₁ - K₂) ≤
        ((2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (S₁ × S₂)) := by
    set cd : ℝ := 2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2
    -- Step 1: transfer hdiag from (E₁, E₂) to (S₁, E₂)
    have hdiag1 : avgFirst c (S₁ × E₂) (K₁_mid - K₂_mid) ≤ (cd : ℂ) • (1 : CMatrix (S₁ × E₂)) := by
      let swapE1 : E₁ × E₂ ≃ E₂ × E₁ := Equiv.prodComm E₁ E₂
      let swapE1s : S₁ × E₂ ≃ E₂ × S₁ := Equiv.prodComm S₁ E₂
      let M1 : CMatrix ((c × E₂) × E₁) := (bellRes2Diff c r₁ r₂ θ).submatrix e₁.symm e₁.symm
      have havg_eq1 : avgFirst c (E₂ × E₁) (M1.submatrix (Equiv.prodAssoc c E₂ E₁).symm
            (Equiv.prodAssoc c E₂ E₁).symm) =
          (avgFirst c (E₁ × E₂) (bellRes2Diff c r₁ r₂ θ)).submatrix swapE1.symm swapE1.symm := by
        ext ⟨w₂, w₁⟩ ⟨w₂', w₁'⟩
        simp [avgFirst, M1, e₁, swapE1, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.of_apply]
      have havg_eq1s : avgFirst c (E₂ × S₁) ((symExtComp M1).submatrix
            (Equiv.prodAssoc c E₂ S₁).symm (Equiv.prodAssoc c E₂ S₁).symm) =
          (avgFirst c (S₁ × E₂) (K₁_mid - K₂_mid)).submatrix swapE1s.symm swapE1s.symm := by
        have hsym_M1 : symExtComp M1 = (K₁_mid - K₂_mid).submatrix e₁s.symm e₁s.symm := by
          ext p q
          have h := congrFun (congrFun hdiff_step1 (e₁s.symm p)) (e₁s.symm q)
          change (symExtComp M1) (e₁s (e₁s.symm p)) (e₁s (e₁s.symm q)) = (K₁_mid - K₂_mid) (e₁s.symm p) (e₁s.symm q) at h
          simpa only [Equiv.apply_symm_apply, Matrix.submatrix_apply] using h
        ext ⟨w₂, p₁⟩ ⟨w₂', p₁'⟩
        simp [avgFirst, hsym_M1, e₁s, swapE1s, Matrix.submatrix_apply, Matrix.sum_apply,
          Matrix.of_apply]
      have hinvL1 : SitePermInvariant (avgFirst c (E₂ × E₁)
          (M1.submatrix (Equiv.prodAssoc c E₂ E₁).symm (Equiv.prodAssoc c E₂ E₁).symm)) := by
        intro σ; ext ⟨w₂, w₁⟩ ⟨w₂', w₁'⟩
        simp only [avgFirst, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.of_apply, sitePermEquiv_apply, Equiv.prodAssoc_symm_apply]
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        have h := congrFun (congrFun (hdiff_inv1 σ) ((z, w₂), w₁)) ((z, w₂'), w₁')
        simpa [Matrix.submatrix_apply, sitePermEquiv_apply, M1] using h
      have h1 : avgFirst c (E₂ × E₁)
            (M1.submatrix (Equiv.prodAssoc c E₂ E₁).symm (Equiv.prodAssoc c E₂ E₁).symm) ≤
          (cd : ℂ) • (1 : CMatrix (E₂ × E₁)) := by
        rw [havg_eq1]
        have := (LAppDyadicAux.submatrix_le_submatrix_equiv swapE1.symm).mpr hdiag
        simpa only [LAppDyadicAux.submatrix_smul', Matrix.submatrix_one_equiv] using this
      rw [← LAppDyadicAux.submatrix_le_submatrix_equiv swapE1s.symm, ← havg_eq1s,
        LAppDyadicAux.submatrix_smul', Matrix.submatrix_one_equiv,
        ← LAppDyadicAux.symExtComp_avgFirst_comm M1,
        show (cd : ℂ) • (1 : CMatrix (E₂ × S₁)) = symExtComp ((cd : ℂ) • (1 : CMatrix (E₂ × E₁))) by
          rw [symExtComp_smul, symExtComp_one],
        symExtComp_le_symExtComp_iff hinvL1 (SitePermInvariant.one.smul _)]
      exact h1
    -- Step 2: transfer hdiag1 from (S₁, E₂) to (S₁, S₂)
    let M2 : CMatrix ((c × S₁) × E₂) := (K₁_mid - K₂_mid).submatrix e₂.symm e₂.symm
    have havg_eq2 : avgFirst c (S₁ × E₂)
          (M2.submatrix (Equiv.prodAssoc c S₁ E₂).symm (Equiv.prodAssoc c S₁ E₂).symm) =
        avgFirst c (S₁ × E₂) (K₁_mid - K₂_mid) := by
      ext ⟨p₁, w₂⟩ ⟨p₁', w₂'⟩; simp [avgFirst, M2, e₂, Matrix.submatrix_apply]
    have havg_eq2s : avgFirst c (S₁ × S₂) ((symExtComp M2).submatrix
          (Equiv.prodAssoc c S₁ S₂).symm (Equiv.prodAssoc c S₁ S₂).symm) =
        avgFirst c (S₁ × S₂) (K₁ - K₂) := by
      have hsym_M2 : symExtComp M2 = (K₁ - K₂).submatrix e₂s.symm e₂s.symm := by
        ext p q
        have h := congrFun (congrFun hdiff_step2 (e₂s.symm p)) (e₂s.symm q)
        change (symExtComp M2) (e₂s (e₂s.symm p)) (e₂s (e₂s.symm q)) = (K₁ - K₂) (e₂s.symm p) (e₂s.symm q) at h
        simpa only [Equiv.apply_symm_apply, Matrix.submatrix_apply] using h
      ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩; simp [avgFirst, hsym_M2, e₂s, Matrix.submatrix_apply]
    have hinvL2 : SitePermInvariant (avgFirst c (S₁ × E₂)
        (M2.submatrix (Equiv.prodAssoc c S₁ E₂).symm (Equiv.prodAssoc c S₁ E₂).symm)) := by
      intro σ; ext ⟨p₁, w₂⟩ ⟨p₁', w₂'⟩
      simp only [avgFirst, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, sitePermEquiv_apply, Equiv.prodAssoc_symm_apply]
      congr 1; refine Finset.sum_congr rfl fun z _ => ?_
      have h := congrFun (congrFun (hdiff_inv2 σ) ((z, p₁), w₂)) ((z, p₁'), w₂')
      simpa [Matrix.submatrix_apply, sitePermEquiv_apply, M2] using h
    rw [← havg_eq2s, ← LAppDyadicAux.symExtComp_avgFirst_comm M2,
      show (cd : ℂ) • (1 : CMatrix (S₁ × S₂)) = symExtComp ((cd : ℂ) • (1 : CMatrix (S₁ × E₂))) by
        rw [symExtComp_smul, symExtComp_one],
      symExtComp_le_symExtComp_iff hinvL2 (SitePermInvariant.one.smul _), havg_eq2]
    exact hdiag1
  refine htransfer_main ?_
  set μ := MeasureTheory.Measure.prod (cgaussPi (c × c)) (cgaussPi (c × c))
  let H₁ : (c × c → ℂ) → CMatrix c := fun g₁ =>
    ((1 - θ : ℝ) : ℂ) • 1 + (θ : ℂ) • (gaussY g₁)ᵀ
  let H₂ : (c × c → ℂ) → (c × c → ℂ) → CMatrix c := fun g₁ g₂ =>
    ((1 - 2 * θ : ℝ) : ℂ) • 1 + (θ : ℂ) • (gaussY g₁)ᵀ + (θ : ℂ) • (gaussY g₂)ᵀ
  let X : (c × c → ℂ) × (c × c → ℂ) → CMatrix c := fun g =>
    (H₁ g.1)⁻¹ - (H₂ g.1 g.2)⁻¹ + ((8 * θ : ℝ) : ℂ) • 1
  let F₁ : (c × c → ℂ) → CMatrix S₁ := fun g₁ =>
    Matrix.vecMulVec (gaussQ r₁ g₁) (star (gaussQ r₁ g₁))
  let F₂ : (c × c → ℂ) → CMatrix S₂ := fun g₂ =>
    Matrix.vecMulVec (gaussQ r₂ g₂) (star (gaussQ r₂ g₂))
  let F : (c × c → ℂ) × (c × c → ℂ) → CMatrix (S₁ × S₂) := fun g => F₁ g.1 ⊗ₖ F₂ g.2
  let T₁₂ : ((c × c → ℂ) × (c × c → ℂ) → CMatrix c) → CMatrix (c × (S₁ × S₂)) := fun f =>
    Matrix.of fun p q =>
      ∫ g, f g p.1 q.1 * (gaussQ r₁ g.1 p.2.1 * star (gaussQ r₁ g.1 q.2.1)) *
        (gaussQ r₂ g.2 p.2.2 * star (gaussQ r₂ g.2 q.2.2)) ∂μ
  have hT12_eq : ∀ f p q, T₁₂ f p q = ∫ g, f g p.1 q.1 * F g p.2 q.2 ∂μ := fun f p q => by
    simp only [T₁₂, F, F₁, F₂, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, mul_assoc]
  have hTX := LAppDyadicAux.long_interval_sym_avg_le r₁ r₂ hlam0 hlam1 hy hr
  have hK_le_TX : K₁ - K₂ ≤ T₁₂ X := hTX.1
  have havg_le : avgFirst c (S₁ × S₂) (T₁₂ X) ≤
      ((2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 + 16 * θ : ℝ) : ℂ) • (1 : CMatrix (S₁ × S₂)) := by
    calc avgFirst c (S₁ × S₂) (T₁₂ X)
        ≤ avgFirst c (S₁ × S₂) (K₁ - K₂ + ((16 * θ : ℝ) : ℂ) • 1) :=
          avgFirst_mono hTX.2
      _ = avgFirst c (S₁ × S₂) (K₁ - K₂) + ((16 * θ : ℝ) : ℂ) • 1 := by
          rw [avgFirst_add, avgFirst_smul, avgFirst_one]
      _ ≤ ((2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • 1 + ((16 * θ : ℝ) : ℂ) • 1 :=
          add_le_add htransfer_diag le_rfl
      _ = _ := by rw [← add_smul]; congr 1; push_cast; ring
  have hlift_mono : liftSym (K₁ - K₂) ≤ liftSym (T₁₂ X) := by
    rw [Matrix.le_iff] at hK_le_TX ⊢
    have hsub : liftSym (T₁₂ X) - liftSym (K₁ - K₂) = liftSym (T₁₂ X - (K₁ - K₂)) := by
      ext p q; simp only [liftSym, Matrix.sub_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      split_ifs <;> ring
    rw [hsub]
    have heq : liftSym (T₁₂ X - (K₁ - K₂)) =
        ((T₁₂ X - (K₁ - K₂)) ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix
          (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2)))
          (fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))) := rfl
    rw [heq]
    exact (hK_le_TX.kronecker Matrix.PosSemidef.one).submatrix _
  have hP'H : P'ᴴ = P' := ((holeSitesE ι (c × c) (S₁ × S₂)).sectorProj_isHermitian false a Finset.univ).eq
  have hP'I : P' * P' = P' := (holeSitesE ι (c × c) (S₁ × S₂)).sectorProj_mul_self false a Finset.univ
  have hstep1 : P' * (V'ᴴ * liftSym (K₁ - K₂) * V') * P' ≤
      P' * (V'ᴴ * liftSym (T₁₂ X) * V') * P' := by
    have h := TC.conjTranspose_mul_mul_le hlift_mono (V' * P')
    rw [Matrix.conjTranspose_mul, hP'H] at h
    simpa only [Matrix.mul_assoc] using h
  refine hstep1.trans ?_
  -- Integrate `hPB.leg_fst_le` pointwise against `μ = cgaussPi × cgaussPi`
  have hX_int : ∀ (p q : c × (S₁ × S₂)),
      MeasureTheory.Integrable (fun g => X g p.1 q.1 * F g p.2 q.2) μ := by
    intro p q
    have hmeas_X : MeasureTheory.AEStronglyMeasurable (fun g => X g p.1 q.1 * F g p.2 q.2) μ := by
      have hm1 : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) => H₁ g.1 := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        simp only [H₁, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, gaussY_apply,
          gaussD_apply, smul_eq_mul]
        fun_prop
      have hm2 : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) => H₂ g.1 g.2 := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        simp only [H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, gaussY_apply,
          gaussD_apply, smul_eq_mul]
        fun_prop
      have hm_inv1 : Measurable fun g : (c × c → ℂ) × (c × c → ℂ) => (H₁ g.1)⁻¹ p.1 q.1 :=
        LAppDyadicAux.measurable_inv_entry_of_continuous hm1 p.1 q.1
      have hm_inv2 : Measurable fun g : (c × c → ℂ) × (c × c → ℂ) => (H₂ g.1 g.2)⁻¹ p.1 q.1 :=
        LAppDyadicAux.measurable_inv_entry_of_continuous hm2 p.1 q.1
      have hmF : Continuous fun g : (c × c → ℂ) × (c × c → ℂ) => F g p.2 q.2 := by
        simp only [F, F₁, F₂, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        have hc1 := (continuous_gaussQ (ι := c × c) r₁ p.2.1).comp
          (continuous_fst (X := c × c → ℂ) (Y := c × c → ℂ))
        have hc2 := (continuous_gaussQ (ι := c × c) r₁ q.2.1).comp
          (continuous_fst (X := c × c → ℂ) (Y := c × c → ℂ))
        have hc3 := (continuous_gaussQ (ι := c × c) r₂ p.2.2).comp
          (continuous_snd (X := c × c → ℂ) (Y := c × c → ℂ))
        have hc4 := (continuous_gaussQ (ι := c × c) r₂ q.2.2).comp
          (continuous_snd (X := c × c → ℂ) (Y := c × c → ℂ))
        exact (hc1.mul (continuous_star.comp hc2)).mul (hc3.mul (continuous_star.comp hc4))
      exact ((hm_inv1.sub hm_inv2).add measurable_const).mul hmF.measurable |>.aestronglyMeasurable
    have hdom_int : MeasureTheory.Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
        4 * (‖gaussQ r₁ g.1 p.2.1‖ * ‖gaussQ r₁ g.1 q.2.1‖) *
          (‖gaussQ r₂ g.2 p.2.2‖ * ‖gaussQ r₂ g.2 q.2.2‖)) μ := by
      have h1 : MeasureTheory.Integrable (fun g₁ : c × c → ℂ =>
          ‖gaussQ r₁ g₁ p.2.1‖ * ‖gaussQ r₁ g₁ q.2.1‖) (cgaussPi (c × c)) := by
        have := (gaussTIntegrable_const (ι := c × c) r₁ (1 : CMatrix c))
          (Classical.arbitrary c) (Classical.arbitrary c) p.2.1 q.2.1
        simpa [Matrix.one_apply, norm_mul] using this.norm
      have h2 : MeasureTheory.Integrable (fun g₂ : c × c → ℂ =>
          ‖gaussQ r₂ g₂ p.2.2‖ * ‖gaussQ r₂ g₂ q.2.2‖) (cgaussPi (c × c)) := by
        have := (gaussTIntegrable_const (ι := c × c) r₂ (1 : CMatrix c))
          (Classical.arbitrary c) (Classical.arbitrary c) p.2.2 q.2.2
        simpa [Matrix.one_apply, norm_mul] using this.norm
      have hp := h1.mul_prod h2
      simpa only [mul_assoc] using hp.const_mul 4
    refine hdom_int.mono' hmeas_X (MeasureTheory.ae_of_all _ fun g => ?_)
    have hb := LAppDyadicAux.pointwise_X_bounds hθ0 hθ1 g.1 g.2
    have hX_norm : ‖X g‖ ≤ 4 := TC.norm_le_of_le_le
      (Matrix.nonneg_iff_posSemidef.mp hb.2.2.1).isHermitian (by norm_num)
      (le_trans (neg_nonpos.mpr (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℂ) ≤ 4)).nonneg) hb.2.2.1)
      hb.2.2.2
    have hentry : ‖X g p.1 q.1‖ ≤ 4 := (LAppDyadicAux.norm_entry_le_norm' (X g) p.1 q.1).trans hX_norm
    rw [norm_mul]
    have hFn : ‖F g p.2 q.2‖ =
        (‖gaussQ r₁ g.1 p.2.1‖ * ‖gaussQ r₁ g.1 q.2.1‖) *
        (‖gaussQ r₂ g.2 p.2.2‖ * ‖gaussQ r₂ g.2 q.2.2‖) := by
      simp [F, F₁, F₂, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, norm_mul]
    rw [hFn]
    calc ‖X g p.1 q.1‖ *
            ((‖gaussQ r₁ g.1 p.2.1‖ * ‖gaussQ r₁ g.1 q.2.1‖) *
              (‖gaussQ r₂ g.2 p.2.2‖ * ‖gaussQ r₂ g.2 q.2.2‖))
        ≤ 4 * ((‖gaussQ r₁ g.1 p.2.1‖ * ‖gaussQ r₁ g.1 q.2.1‖) *
            (‖gaussQ r₂ g.2 p.2.2‖ * ‖gaussQ r₂ g.2 q.2.2‖)) :=
          mul_le_mul_of_nonneg_right hentry (by positivity)
      _ = 4 * (‖gaussQ r₁ g.1 p.2.1‖ * ‖gaussQ r₁ g.1 q.2.1‖) *
            (‖gaussQ r₂ g.2 p.2.2‖ * ‖gaussQ r₂ g.2 q.2.2‖) := by ring
  have hF_int : ∀ (e₁ e₂ : S₁ × S₂), MeasureTheory.Integrable (fun g => F g e₁ e₂) μ := fun e₁ e₂ => by
    have h1 := (gaussTIntegrable_const (ι := c × c) r₁ (1 : CMatrix c))
      (Classical.arbitrary c) (Classical.arbitrary c) e₁.1 e₂.1
    have h2 := (gaussTIntegrable_const (ι := c × c) r₂ (1 : CMatrix c))
      (Classical.arbitrary c) (Classical.arbitrary c) e₁.2 e₂.2
    simpa [F, F₁, F₂, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
      Pi.star_apply] using h1.mul_prod h2
  have hF_eval : ∀ (e₁ e₂ : S₁ × S₂), ∫ g, F g e₁ e₂ ∂μ = if e₁ = e₂ then 1 else 0 := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => by
    have heq : (fun g : (c × c → ℂ) × (c × c → ℂ) => F g (p₁, p₂) (q₁, q₂)) =
        fun g => F₁ g.1 p₁ q₁ * F₂ g.2 p₂ q₂ := rfl
    rw [heq, MeasureTheory.integral_prod_mul (f := fun g₁ => F₁ g₁ p₁ q₁) (g := fun g₂ => F₂ g₂ p₂ q₂)]
    have h1 : ∫ g₁, F₁ g₁ p₁ q₁ ∂cgaussPi (c × c) = if p₁ = q₁ then 1 else 0 := by
      have := congrFun (congrFun (gaussT_one (ι := c × c) (Z := c) r₁) (Classical.arbitrary c, p₁))
        (Classical.arbitrary c, q₁)
      simpa [gaussT_apply, F₁, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply] using this
    have h2 : ∫ g₂, F₂ g₂ p₂ q₂ ∂cgaussPi (c × c) = if p₂ = q₂ then 1 else 0 := by
      have := congrFun (congrFun (gaussT_one (ι := c × c) (Z := c) r₂) (Classical.arbitrary c, p₂))
        (Classical.arbitrary c, q₂)
      simpa [gaussT_apply, F₂, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply] using this
    rw [h1, h2]
    by_cases hp1 : p₁ = q₁ <;> by_cases hp2 : p₂ = q₂ <;> simp [hp1, hp2]
  have hL_herm : (P' * (V'ᴴ * liftSym (T₁₂ X) * V') * P').IsHermitian := by
    have hTXh : (T₁₂ X).IsHermitian := by
      ext p q
      rw [Matrix.conjTranspose_apply, hT12_eq X q p, hT12_eq X p q, Complex.star_def, ← integral_conj]
      congr 1; funext g
      have hb := LAppDyadicAux.pointwise_X_bounds hθ0 hθ1 g.1 g.2
      have hXh := congrFun (congrFun (Matrix.nonneg_iff_posSemidef.mp hb.2.2.1).isHermitian.eq p.1) q.1
      rw [map_mul, show (starRingEnd ℂ) (X g q.1 p.1) = X g p.1 q.1 from hXh]
      congr 1
      simp only [F, F₁, F₂, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.star_def, map_mul, Complex.conj_conj]
      ring
    have hlifth : (liftSym (T₁₂ X)).IsHermitian := by
      ext p q
      simp only [liftSym, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
      rw [show star (T₁₂ X (q.1.1.1, q.2) (p.1.1.1, p.2)) = T₁₂ X (p.1.1.1, p.2) (q.1.1.1, q.2) from
        congrFun (congrFun hTXh.eq _) _]
      by_cases h : (p.1.1.2, p.1.2) = (q.1.1.2, q.1.2) <;> simp [h, eq_comm, mul_comm]
    change _ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP'H, hlifth.eq,
      Matrix.mul_assoc]
  have hR_herm : ((c_rhs : ℂ) • P').IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hP'H]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hR_herm.sub hL_herm) fun v => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · set w := P' *ᵥ v
    set u := V' *ᵥ w
    have hL_eq : (star v ⬝ᵥ ((P' * (V'ᴴ * liftSym (T₁₂ X) * V') * P') *ᵥ v)).re =
        ∫ g, (star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂)
          (X g ⊗ₖ (1 : CMatrix c)) (F g) * V') *ᵥ w)).re ∂μ := by
      have hquad : star v ⬝ᵥ ((P' * (V'ᴴ * liftSym (T₁₂ X) * V') * P') *ᵥ v) =
          star u ⬝ᵥ (liftSym (T₁₂ X) *ᵥ u) := by
        calc star v ⬝ᵥ ((P' * (V'ᴴ * liftSym (T₁₂ X) * V') * P') *ᵥ v)
            = star v ⬝ᵥ (P' *ᵥ ((V'ᴴ * liftSym (T₁₂ X) * V') *ᵥ (P' *ᵥ v))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = star w ⬝ᵥ ((V'ᴴ * liftSym (T₁₂ X) * V') *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec]
              congr 1
              rw [Matrix.star_mulVec, hP'H]
          _ = star w ⬝ᵥ (V'ᴴ *ᵥ (liftSym (T₁₂ X) *ᵥ (V' *ᵥ w))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = star u ⬝ᵥ (liftSym (T₁₂ X) *ᵥ u) := by
              rw [Matrix.dotProduct_mulVec]
              exact congrArg (· ⬝ᵥ _) (by simp only [u, w, Matrix.star_mulVec])
      rw [hquad]
      have hpull : star u ⬝ᵥ (liftSym (T₁₂ X) *ᵥ u) =
          ∫ g, star u ⬝ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) *ᵥ u) ∂μ := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        have hint_ij : ∀ (i j : FullIdx ι (c × c) × (S₁ × S₂)),
            MeasureTheory.Integrable (fun g =>
              star (u i) * (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) i j * u j)) μ := by
          intro i j
          have heq : ∀ g, centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) i j =
              if (i.1.1.2, i.1.2) = (j.1.1.2, j.1.2) then
                X g i.1.1.1 j.1.1.1 * F g i.2 j.2 else 0 := fun g => by
            simp only [centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases h1 : i.1.1.2 = j.1.1.2 <;> by_cases h2 : i.1.2 = j.1.2 <;> simp [h1, h2]
          simp_rw [heq]
          by_cases h : (i.1.1.2, i.1.2) = (j.1.1.2, j.1.2)
          · simp only [h, if_true]
            exact ((hX_int (i.1.1.1, i.2) (j.1.1.1, j.2)).mul_const _).const_mul _
          · simp only [h, if_false, zero_mul, mul_zero]; exact MeasureTheory.integrable_zero _ _ _
        change ∑ i, ∑ j, star (u i) * (liftSym (T₁₂ X) i j * u j) =
          ∫ g, ∑ i, ∑ j, star (u i) * (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) i j * u j) ∂μ
        rw [MeasureTheory.integral_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
        congr 2
        simp only [liftSym, centerOp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : i.1.1.2 = j.1.1.2 <;> by_cases h2 : i.1.2 = j.1.2
        · simp [h1, h2, hT12_eq]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hpull]
      have hCi : MeasureTheory.Integrable (fun g =>
          star u ⬝ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) *ᵥ u)) μ := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ?_
        have heq : ∀ g, centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) i j =
            if (i.1.1.2, i.1.2) = (j.1.1.2, j.1.2) then
              X g i.1.1.1 j.1.1.1 * F g i.2 j.2 else 0 := fun g => by
          simp only [centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases h1 : i.1.1.2 = j.1.1.2 <;> by_cases h2 : i.1.2 = j.1.2 <;> simp [h1, h2]
        simp_rw [heq]
        by_cases h : (i.1.1.2, i.1.2) = (j.1.1.2, j.1.2)
        · simp only [h, if_true]
          exact ((hX_int (i.1.1.1, i.2) (j.1.1.1, j.2)).mul_const (u j)).const_mul (star (u i))
        · simp only [h, if_false, zero_mul, mul_zero]; exact MeasureTheory.integrable_zero _ _ _
      change Complex.reCLM (∫ g, _ ∂μ) = _
      rw [← Complex.reCLM.integral_comp_comm hCi]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun g => ?_)
      have hq : star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) * V') *ᵥ w) =
          star u ⬝ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) *ᵥ u) := by
        calc star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) * V') *ᵥ w)
            = star w ⬝ᵥ (V'ᴴ *ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) *ᵥ (V' *ᵥ w))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = star u ⬝ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) *ᵥ u) := by
              rw [Matrix.dotProduct_mulVec]
              exact congrArg (· ⬝ᵥ _) (by simp only [u, w, Matrix.star_mulVec])
      exact congrArg Complex.re hq.symm
    let sC : (c × c → ℂ) × (c × c → ℂ) → ℂ := fun g =>
      (X g).trace / (Fintype.card c : ℂ) + ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ)
    let sR : (c × c → ℂ) × (c × c → ℂ) → ℝ := fun g =>
      (X g).trace.re / (Fintype.card c : ℝ) + 4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2
    have hF_psd : ∀ g, (F g).PosSemidef := fun g =>
      (Matrix.posSemidef_vecMulVec_self_star _).kronecker (Matrix.posSemidef_vecMulVec_self_star _)
    have hs_re : ∀ g, (sC g).re = sR g := fun g => by
      simp only [sC, sR, Complex.add_re, Complex.ofReal_re]
      congr 1
      rw [show (X g).trace / (Fintype.card c : ℂ) = (((Fintype.card c : ℝ)⁻¹ : ℝ) : ℂ) * (X g).trace by
        rw [div_eq_inv_mul]; push_cast; rfl, Complex.re_ofReal_mul, div_eq_inv_mul]
    have hpt : ∀ g,
        (star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) * V') *ᵥ w)).re ≤
          sR g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)).re := by
      intro g
      have hb := LAppDyadicAux.pointwise_X_bounds hθ0 hθ1 g.1 g.2
      have hleg := hPB.leg_fst_le ι c c (S₁ × S₂) hb.2.2.1 hb.2.2.2 (hF_psd g).nonneg
      have hq : (star v ⬝ᵥ ((P' * (V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') * P') *ᵥ v)).re ≤
          ((X g).trace.re / Fintype.card c + (a : ℝ) * 4 / (Fintype.card c * Fintype.card c)) *
            (star v ⬝ᵥ ((P' * ((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) * P') *ᵥ v)).re := by
        have h0 := (Matrix.le_iff.mp hleg).re_dotProduct_nonneg v
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          RCLike.re_to_complex, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
          sub_nonneg] at h0
        exact h0
      have hLw : (star v ⬝ᵥ ((P' * (V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') * P') *ᵥ v)).re =
          (star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') *ᵥ w)).re :=
        congrArg Complex.re (by
          calc star v ⬝ᵥ ((P' * (V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') * P') *ᵥ v)
              = star v ⬝ᵥ (P' *ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') *ᵥ w)) := by
                simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') *ᵥ w) := by
                rw [Matrix.dotProduct_mulVec]; congr 1; rw [Matrix.star_mulVec, hP'H])
      have hRw : (star v ⬝ᵥ ((P' * ((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) * P') *ᵥ v)).re =
          (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)).re :=
        congrArg Complex.re (by
          calc star v ⬝ᵥ ((P' * ((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) * P') *ᵥ v)
              = star v ⬝ᵥ (P' *ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)) := by
                simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w) := by
                rw [Matrix.dotProduct_mulVec]; congr 1; rw [Matrix.star_mulVec, hP'H])
      rw [hLw, hRw] at hq
      have hconst : (X g).trace.re / Fintype.card c + (a : ℝ) * 4 / (Fintype.card c * Fintype.card c) =
          sR g := by simp only [sR]; ring
      rwa [hconst] at hq
    have hR_eval : ∫ g, sR g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)).re ∂μ =
        (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ
          (avgFirst c (S₁ × S₂) (T₁₂ X) +
            ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (S₁ × S₂)))) *ᵥ w)).re := by
      have hsF_int : ∀ (e₁ e₂ : S₁ × S₂),
          MeasureTheory.Integrable (fun g => sC g * F g e₁ e₂) μ := fun e₁ e₂ => by
        simp only [sC, add_mul]
        refine MeasureTheory.Integrable.add ?_ ((hF_int e₁ e₂).const_mul _)
        simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_div, Finset.sum_mul]
        exact MeasureTheory.integrable_finsetSum _ fun z _ => by
          simpa [div_eq_inv_mul, mul_assoc] using (hX_int (z, e₁) (z, e₂)).const_mul _
      have hCi : MeasureTheory.Integrable (fun g =>
          sC g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w))) μ := by
        have heq : (fun g => sC g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w))) =
            fun g => ∑ i, ∑ j, star (w i) * (if i.1 = j.1 then sC g * F g i.2 j.2 else 0) * w j := by
          funext g; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            split_ifs <;> ring
        rw [heq]
        refine MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ?_
        by_cases h : i.1 = j.1
        · simp only [h, if_true]; exact ((hsF_int i.2 j.2).const_mul _).mul_const _
        · simp only [h, if_false, mul_zero, zero_mul]; exact MeasureTheory.integrable_zero _ _ _
      have hmat : ∀ (e₁ e₂ : S₁ × S₂),
          ∫ g, sC g * F g e₁ e₂ ∂μ =
            (avgFirst c (S₁ × S₂) (T₁₂ X) +
              ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (S₁ × S₂))) e₁ e₂ := by
        intro e₁ e₂
        simp only [sC, add_mul]
        rw [MeasureTheory.integral_add (by
            simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_div, Finset.sum_mul]
            exact MeasureTheory.integrable_finsetSum _ fun z _ => by
              simpa [div_eq_inv_mul, mul_assoc] using (hX_int (z, e₁) (z, e₂)).const_mul _)
            ((hF_int e₁ e₂).const_mul _),
          MeasureTheory.integral_const_mul, hF_eval, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.one_apply]
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_div, Finset.sum_mul]
        rw [MeasureTheory.integral_finsetSum _ fun z _ => by
          simpa [div_eq_inv_mul, mul_assoc] using (hX_int (z, e₁) (z, e₂)).const_mul _]
        simp only [avgFirst, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [show (fun g => X g z z / (Fintype.card c : ℂ) * F g e₁ e₂) =
          fun g => (Fintype.card c : ℂ)⁻¹ * (X g z z * F g e₁ e₂) from funext fun _ => by ring,
          MeasureTheory.integral_const_mul, hT12_eq X (z, e₁) (z, e₂)]
      have hpull : star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ
            (avgFirst c (S₁ × S₂) (T₁₂ X) +
              ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • 1)) *ᵥ w) =
          ∫ g, sC g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)) ∂μ := by
        have heq : (fun g => sC g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w))) =
            fun g => ∑ i, ∑ j, star (w i) * (if i.1 = j.1 then sC g * F g i.2 j.2 else 0) * w j := by
          funext g; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            split_ifs <;> ring
        rw [heq, MeasureTheory.integral_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => by
            by_cases h : i.1 = j.1
            · simp only [h, if_true]; exact ((hsF_int i.2 j.2).const_mul _).mul_const _
            · simp only [h, if_false, mul_zero, zero_mul]; exact MeasureTheory.integrable_zero _ _ _]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun j _ => by
          by_cases h : i.1 = j.1
          · simp only [h, if_true]; exact ((hsF_int i.2 j.2).const_mul _).mul_const _
          · simp only [h, if_false, mul_zero, zero_mul]; exact MeasureTheory.integrable_zero _ _ _]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i.1 = j.1
        · simp only [h, if_true, one_mul, MeasureTheory.integral_mul_const,
            MeasureTheory.integral_const_mul, hmat]
          ring
        · simp [h]
      rw [hpull]
      change _ = Complex.reCLM (∫ g, _ ∂μ)
      rw [← Complex.reCLM.integral_comp_comm hCi]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun g => ?_)
      have hFim : (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)).im = 0 :=
        (Complex.nonneg_iff.mp
          (((Matrix.PosSemidef.one.kronecker (hF_psd g)).dotProduct_mulVec_nonneg w))).2.symm
      change sR g * _ = (sC g * _).re
      rw [Complex.mul_re, hFim, mul_zero, sub_zero, hs_re g]
    have hL_int : MeasureTheory.Integrable (fun g =>
        (star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) * V') *ᵥ w)).re) μ := by
      have hCi : MeasureTheory.Integrable (fun g =>
          star u ⬝ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) *ᵥ u)) μ := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ?_
        have heq : ∀ g, centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ (1 : CMatrix c)) (F g) i j =
            if (i.1.1.2, i.1.2) = (j.1.1.2, j.1.2) then
              X g i.1.1.1 j.1.1.1 * F g i.2 j.2 else 0 := fun g => by
          simp only [centerOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases h1 : i.1.1.2 = j.1.1.2 <;> by_cases h2 : i.1.2 = j.1.2 <;> simp [h1, h2]
        simp_rw [heq]
        by_cases h : (i.1.1.2, i.1.2) = (j.1.1.2, j.1.2)
        · simp only [h, if_true]
          exact ((hX_int (i.1.1.1, i.2) (j.1.1.1, j.2)).mul_const (u j)).const_mul (star (u i))
        · simp only [h, if_false, zero_mul, mul_zero]; exact MeasureTheory.integrable_zero _ _ _
      have heq : (fun g => (star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') *ᵥ w)).re) =
          fun g => (star u ⬝ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) *ᵥ u)).re :=
        funext fun g => congrArg Complex.re (by
          calc star w ⬝ᵥ ((V'ᴴ * centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) * V') *ᵥ w)
              = star w ⬝ᵥ (V'ᴴ *ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) *ᵥ u)) := by
                simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = star u ⬝ᵥ (centerOp ι (c × c) (S₁ × S₂) (X g ⊗ₖ 1) (F g) *ᵥ u) := by
                rw [Matrix.dotProduct_mulVec]
                exact congrArg (· ⬝ᵥ _) (by simp only [u, w, Matrix.star_mulVec]))
      rw [heq]; exact Complex.reCLM.integrable_comp hCi
    have hR_int : MeasureTheory.Integrable (fun g =>
        sR g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)).re) μ := by
      have hsF_int : ∀ (e₁ e₂ : S₁ × S₂),
          MeasureTheory.Integrable (fun g => sC g * F g e₁ e₂) μ := fun e₁ e₂ => by
        simp only [sC, add_mul]
        refine MeasureTheory.Integrable.add ?_ ((hF_int e₁ e₂).const_mul _)
        simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_div, Finset.sum_mul]
        exact MeasureTheory.integrable_finsetSum _ fun z _ => by
          simpa [div_eq_inv_mul, mul_assoc] using (hX_int (z, e₁) (z, e₂)).const_mul _
      have hCi : MeasureTheory.Integrable (fun g =>
          sC g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w))) μ := by
        have heq : (fun g => sC g * (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w))) =
            fun g => ∑ i, ∑ j, star (w i) * (if i.1 = j.1 then sC g * F g i.2 j.2 else 0) * w j := by
          funext g; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            split_ifs <;> ring
        rw [heq]
        refine MeasureTheory.integrable_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => ?_
        by_cases h : i.1 = j.1
        · simp only [h, if_true]; exact ((hsF_int i.2 j.2).const_mul _).mul_const _
        · simp only [h, if_false, mul_zero, zero_mul]; exact MeasureTheory.integrable_zero _ _ _
      exact (Complex.reCLM.integrable_comp hCi).congr (MeasureTheory.ae_of_all _ fun g => by
        have hFim : (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ F g) *ᵥ w)).im = 0 :=
          (Complex.nonneg_iff.mp
            (((Matrix.PosSemidef.one.kronecker (hF_psd g)).dotProduct_mulVec_nonneg w))).2.symm
        change (sC g * _).re = sR g * _
        rw [Complex.mul_re, hFim, mul_zero, sub_zero, hs_re g])
    have hRHS_bound :
        (star w ⬝ᵥ (((1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ
          (avgFirst c (S₁ × S₂) (T₁₂ X) +
            ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (S₁ × S₂)))) *ᵥ w)).re ≤
        (star v ⬝ᵥ (((c_rhs : ℂ) • P') *ᵥ v)).re := by
      have hMle : avgFirst c (S₁ × S₂) (T₁₂ X) +
            ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (S₁ × S₂)) ≤
          (c_rhs : ℂ) • (1 : CMatrix (S₁ × S₂)) := by
        refine (add_le_add havg_le le_rfl).trans ?_
        rw [← add_smul, Matrix.le_iff, ← sub_smul]
        rw [show (c_rhs : ℂ) - (((2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 + 16 * θ : ℝ) : ℂ) +
            ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ)) =
            ((8 * θ + 2 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) by
          simp only [c_rhs]; push_cast; ring]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))
      have h1k : (1 : CMatrix (HoleIdx ι (c × c))) ⊗ₖ
            (avgFirst c (S₁ × S₂) (T₁₂ X) +
              ((4 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • 1) ≤
          (c_rhs : ℂ) • (1 : CMatrix (HoleIdx ι (c × c) × (S₁ × S₂))) := by
        rw [Matrix.le_iff, ← Matrix.one_kronecker_one, ← LAppDyadicAux.kronecker_smul_right',
          ← LAppDyadicAux.kronecker_sub_right']
        exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp hMle)
      have hq := TC.re_dotProduct_mulVec_le_of_le h1k w
      have hww : c_rhs * ∑ i, ‖w i‖ ^ 2 = (star v ⬝ᵥ (((c_rhs : ℂ) • P') *ᵥ v)).re := by
        rw [← LAppDyadicAux.re_star_dotProduct_self' w, ← Complex.re_ofReal_mul]
        congr 1
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        calc star w ⬝ᵥ w = star v ⬝ᵥ ((P'ᴴ * P') *ᵥ v) := by
              rw [show w = P' *ᵥ v from rfl, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_mulVec]
          _ = star v ⬝ᵥ (P' *ᵥ v) := by rw [hP'H, hP'I]
      exact hq.trans_eq hww
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, hL_eq]
    exact (MeasureTheory.integral_mono hL_int hR_int hpt).trans (hR_eval.trans_le hRHS_bound)
  · have h' := (hR_herm.sub hL_herm).im_star_dotProduct_mulVec_self v
    rw [RCLike.im_to_complex] at h'
    exact h'.symm

end LongTensor

/-! ### Long-interval bound, `dyadic_step` and scale combination (`[L19]`, FL24) -/

namespace LAppDyadicAux

private def getTagP' {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    (t : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) : Option (TC.Dat k × TC.Dat k) :=
  match P.pattern t, o with
  | false, some (.inl (.tagP r i)) => some (r, i)
  | true, some (.inr (.tagP r i)) => some (r, i)
  | _, _ => none

private theorem getTagP'_eq_some_iff {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} (t : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) (r i : TC.Dat k) :
    getTagP' P t o = some (r, i) ↔ o = some (slotLab P t (.tagP r i)) := by
  cases hp : P.pattern t <;> cases o with
  | none => simp [getTagP', hp, slotLab]
  | some l =>
    cases l with
    | inl l₁ => cases l₁ <;> simp [getTagP', hp, slotLab]
    | inr l₂ => cases l₂ <;> simp [getTagP', hp, slotLab]

private theorem isSome_getTagP'_iff {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} (t : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    (getTagP' P t o).isSome = true ↔ isSlotTagP P t o = true := by
  cases hp : P.pattern t <;> cases o with
  | none => simp [getTagP', hp, isSlotTagP]
  | some l =>
    cases l with
    | inl l₁ => cases l₁ <;> simp [getTagP', hp, isSlotTagP, isTagPLab]
    | inr l₂ => cases l₂ <;> simp [getTagP', hp, isSlotTagP, isTagPLab]

private theorem getTagP'_eq_none_iff {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} (t : Fin P.L) (o : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) :
    getTagP' P t o = none ↔ isSlotTagP P t o = false := by
  cases h : getTagP' P t o with
  | none =>
    have hns : (getTagP' P t o).isSome ≠ true := by simp [h]
    have := mt (isSome_getTagP'_iff P t o).mpr hns
    simpa using this
  | some p =>
    have hs : isSlotTagP P t o = true := (isSome_getTagP'_iff P t o).mp (by simp [h])
    simp [hs]

set_option maxHeartbeats 800000 in
private theorem envJointSites_get_eq {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (s : Fin P.L) (e : LowEnv P k κ) :
    ((envJointSites P k κ).lens s).get e = getTagP' P s (e s) := by
  change (slotTagLens P tagPJointLens s).option.get (e s) = getTagP' P s (e s)
  cases hp : P.pattern s <;> cases he : e s with
  | none => simp [slotTagLens, hp, getTagP', TC.Lens.option]
  | some l =>
    cases l with
    | inl l₁ => cases l₁ <;> simp [slotTagLens, hp, tagPJointLens, tagPInLens, tagPOutLens,
        TC.Lens.pair, TC.Lens.sum, TC.Lens.empty, TC.Lens.option, getTagP']
    | inr l₂ => cases l₂ <;> simp [slotTagLens, hp, tagPJointLens, tagPInLens, tagPOutLens,
        TC.Lens.pair, TC.Lens.sum, TC.Lens.empty, TC.Lens.option, getTagP']

private theorem envJointSites_set_of_some {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (s : Fin P.L) (e : LowEnv P k κ)
    {p : TC.Dat k × TC.Dat k} (hp : getTagP' P s (e s) = some p) (q : TC.Dat k × TC.Dat k) :
    ((envJointSites P k κ).lens s).set e q =
      Function.update e s (some (slotLab P s (.tagP q.1 q.2))) := by
  have he := (getTagP'_eq_some_iff P s (e s) p.1 p.2).mp hp
  change Function.update e s ((slotTagLens P tagPJointLens s).option.set (e s) q) = _
  congr 1; rw [he]
  cases hpat : P.pattern s <;> simp [slotTagLens, hpat, slotLab, tagPJointLens, tagPInLens,
    tagPOutLens, TC.Lens.pair, TC.Lens.sum, TC.Lens.empty, TC.Lens.option]

private theorem nullProj_mul_eq_of_mul_eq' {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : CMatrix α} {B : CMatrix β}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {R : Matrix α β ℂ} (hR : A * R = R * B) :
    nullProj A * R = R * nullProj B := by
  have hvec : ∀ i : β, (nullProj A * R) *ᵥ (hB.eigenvectorBasis i).ofLp =
      (R * nullProj B) *ᵥ (hB.eigenvectorBasis i).ofLp := by
    intro i
    set v : β → ℂ := (hB.eigenvectorBasis i).ofLp
    set μ : ℝ := hB.eigenvalues i
    have hBv : B *ᵥ v = (μ : ℂ) • v := hB.mulVec_eigenvectorBasis i
    have hARv : A *ᵥ (R *ᵥ v) = (μ : ℂ) • (R *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul]
    by_cases hμ : μ = 0
    · have hB0 : B *ᵥ v = 0 := by simpa [hμ] using hBv
      have hA0 : A *ᵥ (R *ᵥ v) = 0 := by simpa [hμ] using hARv
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        (nullProj_mulVec_eq_self_iff hA _).mpr hA0,
        (nullProj_mulVec_eq_self_iff hB _).mpr hB0]
    · have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
      have hQBv : nullProj B *ᵥ v = 0 := by
        have : (μ : ℂ) • (nullProj B *ᵥ v) = 0 := by
          rw [← Matrix.mulVec_smul, ← hBv, Matrix.mulVec_mulVec, nullProj_mul, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp this).resolve_left hμc
      have hQARv : nullProj A *ᵥ (R *ᵥ v) = 0 := by
        have : (μ : ℂ) • (nullProj A *ᵥ (R *ᵥ v)) = 0 := by
          rw [← Matrix.mulVec_smul, ← hARv, Matrix.mulVec_mulVec, nullProj_mul, Matrix.zero_mulVec]
        exact (smul_eq_zero.mp this).resolve_left hμc
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQARv, hQBv, Matrix.mulVec_zero]
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : EuclideanSpace ℂ β := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hx : Pi.single j (1 : ℂ) = ∑ i : β, (hB.eigenvectorBasis.repr x i) •
      (hB.eigenvectorBasis i).ofLp := by
    have := hB.eigenvectorBasis.sum_repr x
    simpa [x] using congrArg WithLp.ofLp this.symm
  change (nullProj A * R) *ᵥ Pi.single j 1 = (R * nullProj B) *ᵥ Pi.single j 1
  rw [hx, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hvec i]

private theorem nullProj_eq_zero_of_block {α γ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq γ] (key : α → γ) {A : CMatrix α} (hA : A.IsHermitian)
    (hblk : ∀ i j, key i ≠ key j → A i j = 0) {i j : α} (hne : key i ≠ key j) :
    nullProj A i j = 0 := by
  let Dp : CMatrix α := Matrix.diagonal fun x => if key x = key i then 1 else 0
  have hD : A * Dp = Dp * A := by
    ext x y; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : A x y = 0
    · simp [h0]
    · have hk : key x = key y := by by_contra h; exact h0 (hblk x y h)
      rw [hk, mul_comm]
  have hc := congrFun (congrFun (nullProj_mul_eq_of_mul_eq' hA hA hD) i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
  simpa [hne.symm] using hc.symm

private theorem nullProj_submatrix_of_block {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [DecidableEq γ]
    (key : α → γ) (b : γ) (emb : β ≃ {i : α // key i = b})
    {A : CMatrix α} (hA : A.IsHermitian) (hblk : ∀ i j, key i ≠ key j → A i j = 0) :
    (nullProj A).submatrix (fun x => (emb x).1) (fun x => (emb x).1) =
      nullProj (A.submatrix (fun x => (emb x).1) (fun x => (emb x).1)) := by
  let f : β → α := fun x => (emb x).1
  let B : CMatrix β := A.submatrix f f
  have hB : B.IsHermitian := by
    ext x y; exact congrFun (congrFun hA.eq (f x)) (f y)
  have hQ_blk : ∀ i j, key i ≠ key j → nullProj A i j = 0 :=
    fun _ _ hne => nullProj_eq_zero_of_block key hA hblk hne
  let Q : CMatrix β := (nullProj A).submatrix f f
  have hQH : Q.IsHermitian := by
    ext x y; exact congrFun (congrFun (nullProj_isHermitian A).eq (f x)) (f y)
  have hQ_mul : ∀ (M N : CMatrix α), (∀ i j, key i ≠ key j → M i j = 0) →
      (M * N).submatrix f f = M.submatrix f f * N.submatrix f f := fun M N hM => by
    ext x y; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => key i = b)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ key i = b), M (f x) i * N i (f y) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hM _ _ (by rw [(emb x).2]; exact Ne.symm (Finset.mem_filter.mp hi).2), zero_mul]
    rw [hz, add_zero, Finset.sum_subtype (Finset.univ.filter fun i => key i = b) (p := fun i => key i = b)
      (fun _ => by simp), ← Equiv.sum_comp emb]
  have hQI : Q * Q = Q := by
    change (nullProj A).submatrix f f * (nullProj A).submatrix f f = (nullProj A).submatrix f f
    rw [← hQ_mul _ _ hQ_blk, nullProj_mul_self]
  have hBQ : B * Q = 0 := by
    change A.submatrix f f * (nullProj A).submatrix f f = 0
    rw [← hQ_mul _ _ hblk, mul_nullProj]; rfl
  have hiff : ∀ w : β → ℂ, Q *ᵥ w = w ↔ B *ᵥ w = 0 := fun w => by
    constructor
    · intro hw; rw [← hw, Matrix.mulVec_mulVec, hBQ, Matrix.zero_mulVec]
    · intro hw
      let lw : α → ℂ := fun i => if h : key i = b then w (emb.symm ⟨i, h⟩) else 0
      have hAlw : A *ᵥ lw = 0 := by
        funext i; rw [Matrix.mulVec, dotProduct]
        by_cases hi : key i = b
        · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => key j = b)]
          have hz : ∑ j ∈ Finset.univ.filter (fun j => ¬ key j = b), A i j * lw j = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [lw, (Finset.mem_filter.mp hj).2]
          rw [hz, add_zero, Finset.sum_subtype (Finset.univ.filter fun j => key j = b)
            (p := fun j => key j = b) (fun _ => by simp), ← Equiv.sum_comp emb]
          have := congrFun hw (emb.symm ⟨i, hi⟩)
          rw [Matrix.mulVec, dotProduct] at this
          refine (Eq.trans ?_ this)
          refine Finset.sum_congr rfl fun y _ => by simp [B, lw, f, (emb y).2]
        · exact Finset.sum_eq_zero fun j _ => by
            by_cases hj : key j = b
            · rw [hblk i j (by rw [hj]; exact hi), zero_mul]
            · simp [lw, hj]
      have hQlw := (nullProj_mulVec_eq_self_iff hA lw).mpr hAlw
      funext x; have hx := congrFun hQlw (f x)
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => key j = b)] at hx
      have hz : ∑ j ∈ Finset.univ.filter (fun j => ¬ key j = b), nullProj A (f x) j * lw j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [lw, (Finset.mem_filter.mp hj).2]
      rw [hz, add_zero, Finset.sum_subtype (Finset.univ.filter fun j => key j = b)
        (p := fun j => key j = b) (fun _ => by simp), ← Equiv.sum_comp emb] at hx
      have hx' : ∑ y : β, nullProj A (f x) (f y) * w y = w x := by
        simpa [lw, f, (emb _).2] using hx
      simpa [Q] using hx'
  have hPQ : Q * nullProj B = nullProj B := Matrix.ext_of_mulVec_single fun j => by
    change (Q * nullProj B) *ᵥ Pi.single j 1 = nullProj B *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec]
    exact (hiff _).mpr (by rw [Matrix.mulVec_mulVec, mul_nullProj, Matrix.zero_mulVec])
  have hQP : nullProj B * Q = Q := Matrix.ext_of_mulVec_single fun j => by
    change (nullProj B * Q) *ᵥ Pi.single j 1 = Q *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec]
    exact (nullProj_mulVec_eq_self_iff hB _).mpr ((hiff _).mp (by rw [Matrix.mulVec_mulVec, hQI]))
  have hPQ' := congrArg Matrix.conjTranspose hPQ
  rw [Matrix.conjTranspose_mul, (nullProj_isHermitian B).eq, hQH.eq] at hPQ'
  exact (hPQ'.symm.trans hQP).symm

private theorem symMat_false_comp_equiv {κ₁ κ₂ V : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] [Fintype V] [DecidableEq V] (e : κ₁ ≃ κ₂) (x y : κ₂ → V) :
    SiteFamily.symMat false (x ∘ e) (y ∘ e) = SiteFamily.symMat false x y := by
  simp only [SiteFamily.symMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    SiteFamily.twist, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [Fintype.card_congr e]
  congr 1
  rw [← Equiv.sum_comp (Equiv.permCongr e.symm)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : (x ∘ e) ∘ Equiv.permCongr e.symm σ = y ∘ e ↔ x ∘ σ = y := by
    constructor
    · intro h; funext a
      have := congrFun h (e.symm a)
      simpa [Equiv.permCongr_apply] using this
    · intro h; funext a
      have := congrFun h (e a)
      simpa [Equiv.permCongr_apply] using this
  rw [SiteFamily.wordMat_apply, SiteFamily.wordMat_apply, if_congr hiff rfl rfl]

private theorem inv_submatrix_of_block {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [DecidableEq γ]
    (key : α → γ) (b : γ) (emb : β ≃ {i : α // key i = b})
    {A : CMatrix α} (hdet : IsUnit A.det) (hblk : ∀ i j, key i ≠ key j → A i j = 0) :
    (A⁻¹).submatrix (fun x => (emb x).1) (fun x => (emb x).1) =
      (A.submatrix (fun x => (emb x).1) (fun x => (emb x).1))⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  ext x y
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) (emb x).1) (emb y).1
  simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.coe_inj, emb.injective.eq_iff] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Eq.trans ?_ h1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α => key i = b)]
  have hz : ∑ i ∈ Finset.univ.filter (fun i : α => ¬ key i = b),
      A (emb x).1 i * A⁻¹ i (emb y).1 = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hne : key (emb x).1 ≠ key i := by rw [(emb x).2]; exact Ne.symm (Finset.mem_filter.mp hi).2
      rw [hblk _ _ hne, zero_mul]
  rw [hz, add_zero]
  refine Finset.sum_nbij' (fun z => (emb z).1)
    (fun i => if h : key i = b then emb.symm ⟨i, h⟩ else x) ?_ ?_ ?_ ?_ ?_
  · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (emb z).2⟩
  · intro _ _; exact Finset.mem_univ _
  · intro z _; simp [(emb z).2]
  · intro i hi; have h := (Finset.mem_filter.mp hi).2; simp [h]
  · intro z _; rfl

private theorem inv_liftFirstCenter {ι c : Type} [Fintype ι] [DecidableEq ι]
    [Fintype c] [DecidableEq c] {r₁ r₂ : ℕ}
    {M : CMatrix (c × (TensorPower c r₁ × TensorPower c r₂))} (hdet : IsUnit M.det) :
    (liftFirstCenter ι c r₁ r₂ M)⁻¹ = liftFirstCenter ι c r₁ r₂ M⁻¹ := by
  let e : (FullIdx ι (c × c) × (TensorPower c r₁ × TensorPower c r₂)) ≃
      ((c × (TensorPower c r₁ × TensorPower c r₂)) × (c × (ι → c × c))) :=
    { toFun := fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))
      invFun := fun q => (((q.1.1, q.2.1), q.2.2), q.1.2)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hk : (M ⊗ₖ (1 : CMatrix (c × (ι → c × c))))⁻¹ = M⁻¹ ⊗ₖ (1 : CMatrix (c × (ι → c × c))) :=
    Matrix.inv_eq_right_inv (by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv M hdet, Matrix.mul_one,
        Matrix.one_kronecker_one])
  change ((M ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix e e)⁻¹ =
    (M⁻¹ ⊗ₖ (1 : CMatrix (c × (ι → c × c)))).submatrix e e
  rw [Matrix.inv_submatrix_equiv, hk]

private structure BlockKey {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (k : ℕ) (κ : Type) where
  out : Fin 2 × P.Junk
  ref2 : Fin 2 × Fin 2
  envFixed : Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)
  outLegs : Fin P.L → TC.Dat k
  U₁ : Finset (Fin P.L)
  U₂ : Finset (Fin P.L)
  U_R : Finset (Fin P.L)
deriving DecidableEq

private def keyM {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [DecidableEq κ] (A J R : Finset (Fin P.L)) (ω' : MidCfg P k κ) : BlockKey P k κ where
  out := ω'.1.2
  ref2 := (ω'.2.1.1, ω'.2.1.2.2)
  envFixed s := if s ∈ A ∪ J ∪ R then if (getTagP' P s (ω'.2.2 s)).isSome then none else ω'.2.2 s else ω'.2.2 s
  outLegs s := if s ∈ A ∪ J then match getTagP' P s (ω'.2.2 s) with | some (_, i) => i | none => fun _ => 0 else fun _ => 0
  U₁ := A.filter fun s => (getTagP' P s (ω'.2.2 s)).isSome
  U₂ := J.filter fun s => (getTagP' P s (ω'.2.2 s)).isSome
  U_R := R.filter fun s => (getTagP' P s (ω'.2.2 s)).isSome

private def keyR {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [DecidableEq κ] (A J R : Finset (Fin P.L)) (p : RestCfg P k κ × R) : BlockKey P k κ where
  out := p.1.1
  ref2 := p.1.2.1
  envFixed s := if s ∈ A ∪ J ∪ R then if s = p.2.1 ∨ (getTagP' P s (p.1.2.2 s)).isSome then none else p.1.2.2 s else p.1.2.2 s
  outLegs s := if s ∈ A ∪ J then match getTagP' P s (p.1.2.2 s) with | some (_, i) => i | none => fun _ => 0 else fun _ => 0
  U₁ := A.filter fun s => (getTagP' P s (p.1.2.2 s)).isSome
  U₂ := J.filter fun s => (getTagP' P s (p.1.2.2 s)).isSome
  U_R := R.filter fun s => s = p.2.1 ∨ (getTagP' P s (p.1.2.2 s)).isSome

private theorem LtMid_apply_of_ne {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (j : Fin P.L) (u₁ u₂ : MidCfg P k κ) :
    LtMid P k κ j u₁ u₂ =
      if isSlotTagP P j (u₁.2.2 j) then (midRegs P k κ).bellAt .ref (Ireg j) u₁ u₂ else 0 := by
  have hd : ∀ (a b : MidCfg P k κ),
      tagPProjMid P k κ j a b = if a = b then if isSlotTagP P j (a.2.2 j) then 1 else 0 else 0 :=
    fun a b => by
      by_cases h : a = b
      · subst h; simp [tagPProjMid, tagPProjEnv]
      · by_cases h1 : a.1 = b.1
        · simp [tagPProjMid, tagPProjEnv, h, show a.2 ≠ b.2 from fun h2 => h (Prod.ext h1 h2)]
        · simp [tagPProjMid, tagPProjEnv, h, h1]
  change (tagPProjMid P k κ j * (midRegs P k κ).bellAt .ref (Ireg j)) u₁ u₂ = _
  rw [Matrix.mul_apply]
  simp_rw [hd]
  rw [Finset.sum_eq_single u₁ (fun b _ hb => by simp [hb.symm]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hp : isSlotTagP P j (u₁.2.2 j) <;> simp [hp]

private theorem LtMid_preserves_keyM {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {A J R : Finset (Fin P.L)}
    (hAR : Disjoint A R) (hJR : Disjoint J R) {j : Fin P.L} (hjAJ : j ∈ A ∪ J)
    {u₁ u₂ : MidCfg P k κ} (h0 : LtMid P k κ j u₁ u₂ ≠ 0) :
    keyM P A J R u₁ = keyM P A J R u₂ := by
  rw [LtMid_apply_of_ne] at h0
  by_cases htagP : isSlotTagP P j (u₁.2.2 j) = true
  · rw [if_pos htagP] at h0
    have hsome : (getTagP' P j (u₁.2.2 j)).isSome = true := (isSome_getTagP'_iff P j _).mpr htagP
    obtain ⟨⟨r₀, i₀⟩, hget0⟩ := Option.isSome_iff_exists.mp hsome
    have hlab0 : u₁.2.2 j = some (slotLab P j (.tagP r₀ i₀)) :=
      (getTagP'_eq_some_iff P j _ r₀ i₀).mp hget0
    rw [TC.Regs.bellAt, TC.Regs.op2_apply] at h0
    cases hlk : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).link u₁ u₂ with
    | none => simp [hlk] at h0
    | some p =>
      have hset := ((TC.Lens.link_eq_some_iff
        ((midRegs P k κ).pair_lawful (by intro h; cases h))).mp hlk).2
      have hgetj : ((midRegs P k κ).lens (Ireg j)).get u₁ = some r₀ := by
        change (TC.HasData.inField (k := k)).option.get (u₁.2.2 j) = some r₀
        rw [hlab0]; cases hpat : P.pattern j <;>
          simp [slotLab, hpat, TC.HasData.inField, TC.Lens.option, TC.Lens.sum,
            LC.Lab1.inLens]
      have hsetj : (TC.HasData.inField (k := k)).option.set (u₁.2.2 j) p.2.2 =
          some (slotLab P j (.tagP p.2.2 i₀)) := by
        rw [hlab0]; cases hpat : P.pattern j <;>
          simp [slotLab, hpat, TC.HasData.inField, TC.Lens.option, TC.Lens.sum,
            LC.Lab1.inLens]
      have hupdate : u₂ =
          (u₁.1, ((u₁.2.1.1, (p.2.1, u₁.2.1.2.2)),
            Function.update u₁.2.2 j (some (slotLab P j (.tagP p.2.2 i₀))))) := by
        rw [← hset]
        have hcond : (((midRegs P k κ).lens .ref).get u₁).isSome = true ∧
            (((midRegs P k κ).lens (Ireg j)).get u₁).isSome = true := by
          rw [hgetj]; exact ⟨rfl, rfl⟩
        simp only [TC.Lens.pair]
        rw [if_pos hcond]
        show (u₁.1, ((u₁.2.1.1, (p.2.1, u₁.2.1.2.2)),
          Function.update u₁.2.2 j ((TC.HasData.inField (k := k)).option.set (u₁.2.2 j) p.2.2))) = _
        rw [hsetj]
      rw [hupdate]
      have hslot : ∀ s : Fin P.L,
          getTagP' P s (Function.update u₁.2.2 j (some (slotLab P j (.tagP p.2.2 i₀))) s) =
            if s = j then some (p.2.2, i₀) else getTagP' P s (u₁.2.2 s) := fun s => by
        by_cases hs : s = j
        · subst hs; rw [Function.update_self, if_pos rfl]
          exact (getTagP'_eq_some_iff P s _ p.2.2 i₀).mpr rfl
        · rw [Function.update_of_ne hs, if_neg hs]
      have hisSome : ∀ s : Fin P.L,
          (getTagP' P s (Function.update u₁.2.2 j (some (slotLab P j (.tagP p.2.2 i₀))) s)).isSome =
          (getTagP' P s (u₁.2.2 s)).isSome := fun s => by
        rw [hslot s]; by_cases hs : s = j
        · subst hs; simp [hget0]
        · simp [hs]
      have henv_eq : ∀ s : Fin P.L,
          (if s ∈ A ∪ J ∪ R then
            if (getTagP' P s (Function.update u₁.2.2 j (some (slotLab P j (.tagP p.2.2 i₀))) s)).isSome then none
            else Function.update u₁.2.2 j (some (slotLab P j (.tagP p.2.2 i₀))) s
          else Function.update u₁.2.2 j (some (slotLab P j (.tagP p.2.2 i₀))) s) =
          (if s ∈ A ∪ J ∪ R then
            if (getTagP' P s (u₁.2.2 s)).isSome then none else u₁.2.2 s
          else u₁.2.2 s) := fun s => by
        rw [hisSome s]
        by_cases hs : s = j
        · subst hs; rw [if_pos (Finset.mem_union_left R hjAJ), if_pos (Finset.mem_union_left R hjAJ)]
          simp [hget0]
        · rw [Function.update_of_ne hs]
      have hout_eq : ∀ s : Fin P.L,
          (if s ∈ A ∪ J then
            match getTagP' P s (Function.update u₁.2.2 j (some (slotLab P j (.tagP p.2.2 i₀))) s) with
            | some (_, i) => i | none => fun _ => 0
          else fun _ => 0) =
          (if s ∈ A ∪ J then
            match getTagP' P s (u₁.2.2 s) with | some (_, i) => i | none => fun _ => 0
          else fun _ => 0) := fun s => by
        rw [hslot s]; by_cases hs : s = j
        · subst hs; simp [hget0]
        · simp [hs]
      dsimp only [keyM]
      congr 1
      · funext s; exact (henv_eq s).symm
      · funext s; exact (hout_eq s).symm
      · ext s; simp [hisSome s]
      · ext s; simp [hisSome s]
      · ext s; simp [hisSome s]
  · simp [htagP] at h0

private theorem ΔMid_preserves_keyM {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {A J R : Finset (Fin P.L)}
    (hAR : Disjoint A R) (hJR : Disjoint J R) (θ : ℝ) (ω₁ ω₂ : MidCfg P k κ)
    (hn : ΔMid P k κ A J θ ω₁ ω₂ ≠ 0) :
    keyM P A J R ω₁ = keyM P A J R ω₂ := by
  have hK : ∀ (B : Finset (Fin P.L)), B ⊆ A ∪ J →
      ∀ u₁ u₂ : MidCfg P k κ, KsetMid P k κ B θ u₁ u₂ ≠ 0 →
        keyM P A J R u₁ = keyM P A J R u₂ := by
    intro B hB
    have hcomm : ∀ b : BlockKey P k κ,
        Commute (KsetMid P k κ B θ)
          (Matrix.diagonal fun u : MidCfg P k κ => if keyM P A J R u = b then (1 : ℂ) else 0) := by
      intro b
      refine KsetMid_commute_of_commute' P B θ fun j hjB => ?_
      change _ * _ = _ * _
      ext u₁ u₂; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h0 : LtMid P k κ j u₁ u₂ = 0
      · simp [h0]
      · rw [LtMid_preserves_keyM P hAR hJR (hB hjB) h0, mul_comm]
    intro u₁ u₂ hne
    by_contra hdiff
    have hc := congrFun (congrFun (hcomm (keyM P A J R u₁)).eq u₁) u₂
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
    simp [Ne.symm hdiff] at hc
    exact hne hc.symm
  by_contra hdiff
  apply hn
  rw [ΔMid, Matrix.sub_apply]
  have h1 : KsetMid P k κ A θ ω₁ ω₂ = 0 := by
    by_contra h; exact hdiff (hK A Finset.subset_union_left ω₁ ω₂ h)
  have h2 : KsetMid P k κ (A ∪ J) θ ω₁ ω₂ = 0 := by
    by_contra h; exact hdiff (hK (A ∪ J) subset_rfl ω₁ ω₂ h)
  simp [h1, h2]

private theorem braPairVec_preserves_key {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {k : ℕ} {κ : Type} [DecidableEq κ] {A J R : Finset (Fin P.L)}
    (hAR : Disjoint A R) (hJR : Disjoint J R) {p : RestCfg P k κ × R} {ω' : MidCfg P k κ}
    (hn : braPairVec P k κ R p ω' ≠ 0) :
    keyR P A J R p = keyM P A J R ω' ∧ p.1.2.2 p.2.1 = none := by
  simp only [braPairVec, braPair, Matrix.of_apply, ite_eq_right_iff] at hn
  have hc : p.1.1 = ω'.1.2 ∧ p.1.2.1 = (ω'.2.1.1, ω'.2.1.2.2) ∧ p.1.2.2 p.2.1 = none ∧
      Function.update ω'.2.2 p.2.1 none = p.1.2.2 ∧
      ω'.2.2 p.2.1 = some (slotLab P p.2.1 (.tagP ω'.2.1.2.1 ω'.1.1)) := by
    by_contra h; exact hn (by simp [h])
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  refine ⟨?_, h3⟩
  have htag_t : (getTagP' P p.2.1 (ω'.2.2 p.2.1)).isSome = true := by
    rw [h5, (getTagP'_eq_some_iff P p.2.1 _ _ _).mpr rfl]; rfl
  have ht_notAJ : p.2.1 ∉ A ∪ J := fun h => by
    rcases Finset.mem_union.mp h with hA | hJ
    · exact Finset.disjoint_left.mp hAR hA p.2.2
    · exact Finset.disjoint_left.mp hJR hJ p.2.2
  have hne_s : ∀ s, s ≠ p.2.1 → p.1.2.2 s = ω'.2.2 s := fun s hs => by
    rw [← h4, Function.update_of_ne hs]
  dsimp only [keyR, keyM]
  congr 1
  · funext s
    by_cases hs : s = p.2.1
    · subst hs; simp [p.2.2, htag_t]
    · simp [hs, hne_s s hs]
  · funext s
    by_cases hs : s = p.2.1
    · subst hs; simp [ht_notAJ]
    · simp [hne_s s hs]
  · ext s; simp only [Finset.mem_filter]
    refine and_congr_right fun hsA => ?_
    have hs : s ≠ p.2.1 := fun he => ht_notAJ (by rw [← he]; exact Finset.mem_union_left J hsA)
    rw [hne_s s hs]
  · ext s; simp only [Finset.mem_filter]
    refine and_congr_right fun hsJ => ?_
    have hs : s ≠ p.2.1 := fun he => ht_notAJ (by rw [← he]; exact Finset.mem_union_right A hsJ)
    rw [hne_s s hs]
  · ext s; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases hs : s = p.2.1
    · subst hs; simp [htag_t]
    · simp [hs, hne_s s hs]

private theorem envJointSites_symProjAt_pres {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (T : Finset (Fin P.L)) (s : Fin P.L) {e₁ e₂ : LowEnv P k κ}
    (hT0 : (envJointSites P k κ).symProjAt false T e₁ e₂ ≠ 0) :
    (s ∉ T → e₁ s = e₂ s) ∧
    (getTagP' P s (e₁ s)).isSome = (getTagP' P s (e₂ s)).isSome ∧
    (isSlotTagP P s (e₁ s) = false → e₁ s = e₂ s) := by
  change ((envJointSites P k κ).lensOn T).op _ e₁ e₂ ≠ 0 at hT0
  rw [TC.Lens.op_apply] at hT0
  cases hlk : ((envJointSites P k κ).lensOn T).link e₁ e₂ with
  | none => simp [hlk] at hT0
  | some q =>
    have hset := ((TC.Lens.link_eq_some_iff
      ((envJointSites P k κ).lensOn_lawful T)).mp hlk).2
    have hget := ((TC.Lens.link_eq_some_iff
      ((envJointSites P k κ).lensOn_lawful T)).mp hlk).1
    by_cases hsT : s ∈ T
    · have hc : ∀ i : T, (((envJointSites P k κ).lens i.1).get e₁).isSome = true := by
        simp only [SiteFamily.lensOn] at hget
        by_contra hnc; rw [dif_neg hnc] at hget; cases hget
      have hq1 : (getTagP' P s (e₁ s)).isSome = true := by
        have := hc ⟨s, hsT⟩; rwa [envJointSites_get_eq] at this
      have he2_s : e₂ s = some (slotLab P s (.tagP (q.2 ⟨s, hsT⟩).1 (q.2 ⟨s, hsT⟩).2)) := by
        rw [← hset]
        simp only [SiteFamily.lensOn, if_pos hc, SiteFamily.writeOn]
        have hf : ∀ (l : List T) (e : LowEnv P k κ), l.Nodup →
            (getTagP' P s (e s)).isSome = true →
            (l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (q.2 i)) e) s =
              if ⟨s, hsT⟩ ∈ l then
                some (slotLab P s (.tagP (q.2 ⟨s, hsT⟩).1 (q.2 ⟨s, hsT⟩).2))
              else e s := fun l e hnd hok => by
          induction l with
          | nil => simp
          | cons i tl ih =>
            have hnd_tl := (List.nodup_cons.mp hnd).2
            have hi_not := (List.nodup_cons.mp hnd).1
            simp only [List.foldr_cons]
            by_cases his : i.1 = s
            · have hsub : i = ⟨s, hsT⟩ := Subtype.ext his
              subst hsub
              have hpre : getTagP' P s ((tl.foldr (fun (i : T) e' =>
                  ((envJointSites P k κ).lens i.1).set e' (q.2 i)) e) s) =
                  getTagP' P s (e s) := by
                have hih := ih hnd_tl; rw [if_neg hi_not] at hih; rw [hih]
              obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (hpre ▸ hok)
              rw [envJointSites_set_of_some P s _ hp', Function.update_self]; simp
            · have hne : i ≠ ⟨s, hsT⟩ := fun h => his (congrArg Subtype.val h)
              have hset_i : ∀ e₀, ((envJointSites P k κ).lens i.1).set e₀ (q.2 i) =
                  Function.update e₀ i.1 _ := fun _ => rfl
              rw [hset_i, Function.update_of_ne (Ne.symm his), ih hnd_tl]; simp [hne.symm]
        have := hf T.attach.toList e₁ (Finset.nodup_toList _) hq1
        simpa [Finset.mem_toList] using this
      have hq2 : (getTagP' P s (e₂ s)).isSome = true := by
        rw [he2_s, (getTagP'_eq_some_iff P s _ _ _).mpr rfl]; rfl
      exact ⟨fun h => absurd hsT h, by rw [hq1, hq2], fun h => by
        rw [(isSome_getTagP'_iff P s _).mp hq1] at h; cases h⟩
    · have heq : e₁ s = e₂ s := by
        rw [← hset]
        simp only [SiteFamily.lensOn, SiteFamily.writeOn]
        split_ifs
        · have hf : ∀ (l : List T) (e : LowEnv P k κ),
              (l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' (q.2 i)) e) s = e s :=
            fun l e => by
              induction l with
              | nil => rfl
              | cons i tl ih =>
                have his : s ≠ i.1 := fun h => hsT (h ▸ i.2)
                have hset_i : ∀ e₀, ((envJointSites P k κ).lens i.1).set e₀ (q.2 i) =
                    Function.update e₀ i.1 _ := fun _ => rfl
                simp only [List.foldr_cons, hset_i, Function.update_of_ne his, ih]
          exact (hf T.attach.toList e₁).symm
        · rfl
      exact ⟨fun _ => heq, by rw [heq], fun _ => heq⟩

private theorem restJointHoleProj_preserves_key {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] {A J R : Finset (Fin P.L)} (hAR : Disjoint A R) (hJR : Disjoint J R)
    (a : ℕ) {p₁ p₂ : RestCfg P k κ × R} (hn : restJointHoleProj P k κ R a p₁ p₂ ≠ 0) :
    keyR P A J R p₁ = keyR P A J R p₂ ∧
      (p₁.1.2.2 p₁.2.1 = none ↔ p₂.1.2.2 p₂.2.1 = none) := by
  simp only [restJointHoleProj, Matrix.blockDiagonal_apply] at hn
  by_cases ht : p₁.2 = p₂.2
  · rw [if_pos ht] at hn
    have h12 : p₁.1.1 = p₂.1.1 ∧ p₁.1.2.1 = p₂.1.2.1 := by
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at hn
      by_contra h; rcases not_and_or.mp h with h1 | h2
      · simp [h1] at hn
      · simp [h2] at hn
    have hsec : (envJointSites P k κ).sectorProj false a (R.erase p₁.2.1) p₁.1.2.2 p₂.1.2.2 ≠ 0 := by
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h12.1, h12.2, ↓reduceIte, one_mul] at hn
      exact hn
    have hcomm : ∀ (s : Fin P.L) (pred : Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ) → Prop)
        [DecidablePred pred],
        (∀ T ∈ (R.erase p₁.2.1).powersetCard (a + 1), ∀ (e₁ e₂ : LowEnv P k κ),
          (envJointSites P k κ).symProjAt false T e₁ e₂ ≠ 0 → (pred (e₁ s) ↔ pred (e₂ s))) →
        (pred (p₁.1.2.2 s) ↔ pred (p₂.1.2.2 s)) := by
      intro s pred _ hTpres
      let Dp : CMatrix (LowEnv P k κ) := Matrix.diagonal fun e => if pred (e s) then 1 else 0
      have hN : Commute ((envJointSites P k κ).Nsym false (a + 1) (R.erase p₁.2.1)) Dp := by
        change _ * _ = _ * _; ext e₁ e₂
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases h0 : (envJointSites P k κ).Nsym false (a + 1) (R.erase p₁.2.1) e₁ e₂ = 0
        · simp [h0]
        · rw [SiteFamily.Nsym_def, Matrix.sum_apply] at h0
          obtain ⟨T, hT, hT0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
          have hiff := hTpres T hT e₁ e₂ hT0
          simp [hiff, mul_comm]
      have hnull := (envJointSites P k κ).Nsym_isHermitian false (a + 1) (R.erase p₁.2.1)
      have hsc : Dp * (envJointSites P k κ).sectorProj false a (R.erase p₁.2.1) =
          (envJointSites P k κ).sectorProj false a (R.erase p₁.2.1) * Dp := by
        rw [SiteFamily.sectorProj_def]
        exact (nullProj_mul_eq_of_mul_eq' hnull hnull hN.eq).symm
      by_contra hdiff
      have hc := congrFun (congrFun hsc p₁.1.2.2) p₂.1.2.2
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
      by_cases hp1 : pred (p₁.1.2.2 s)
      · have hp2 : ¬ pred (p₂.1.2.2 s) := fun hp2 => hdiff ⟨fun _ => hp2, fun _ => hp1⟩
        simp [hp1, hp2] at hc; exact hsec hc
      · have hp2 : pred (p₂.1.2.2 s) := by
          by_contra hp2; exact hdiff ⟨fun h => absurd h hp1, fun h => absurd h hp2⟩
        simp [hp1, hp2] at hc; exact hsec hc.symm
    have hpres : ∀ s : Fin P.L,
        (s ∉ R.erase p₁.2.1 → p₁.1.2.2 s = p₂.1.2.2 s) ∧
        (getTagP' P s (p₁.1.2.2 s)).isSome = (getTagP' P s (p₂.1.2.2 s)).isSome ∧
        (isSlotTagP P s (p₁.1.2.2 s) = false → p₁.1.2.2 s = p₂.1.2.2 s) := fun s => by
      refine ⟨fun hsR => ?_, ?_, fun hf => ?_⟩
      · have h := hcomm s (fun o => o = p₁.1.2.2 s) fun T hT e₁ e₂ hT0 => by
          have hsT : s ∉ T := fun h => hsR ((Finset.mem_powersetCard.mp hT).1 h)
          rw [(envJointSites_symProjAt_pres P T s hT0).1 hsT]
        exact (h.mp rfl).symm
      · have h := hcomm s (fun o => (getTagP' P s o).isSome = true) fun T _ e₁ e₂ hT0 => by
          dsimp only
          rw [(envJointSites_symProjAt_pres P T s hT0).2.1]
        exact Bool.eq_iff_iff.mpr h
      · have h := hcomm s (fun o => isSlotTagP P s o = false ∧ o = p₁.1.2.2 s) fun T _ e₁ e₂ hT0 => by
          have hp := envJointSites_symProjAt_pres P T s hT0
          constructor
          · rintro ⟨h1, h2⟩
            have heq := hp.2.2 h1
            exact ⟨by rwa [← heq], heq.symm.trans h2⟩
          · rintro ⟨h1, h2⟩
            have h1' : isSlotTagP P s (e₁ s) = false := by
              have hne := mt (isSome_getTagP'_iff P s (e₁ s)).mpr
              rw [hp.2.1] at hne
              simpa using hne (fun hs => by rw [(isSome_getTagP'_iff P s _).mp hs] at h1; cases h1)
            have heq := hp.2.2 h1'
            exact ⟨h1', heq.trans h2⟩
        exact (h.mp ⟨hf, rfl⟩).2.symm
    have ht_eq : p₁.1.2.2 p₁.2.1 = p₂.1.2.2 p₁.2.1 :=
      (hpres p₁.2.1).1 (Finset.notMem_erase _ _)
    refine ⟨?_, by rw [← ht, ht_eq]⟩
    dsimp only [keyR]
    congr 1
    · exact h12.1
    · exact h12.2
    · funext s
      rw [ht, (hpres s).2.1]
      by_cases hA : s ∈ A ∪ J ∪ R
      · simp only [hA, ↓reduceIte]
        by_cases hcond : s = p₂.2.1 ∨ (getTagP' P s (p₂.1.2.2 s)).isSome = true
        · simp [hcond]
        · rw [if_neg hcond, if_neg hcond]
          have hf : isSlotTagP P s (p₁.1.2.2 s) = false := by
            have := mt (isSome_getTagP'_iff P s (p₁.1.2.2 s)).mpr
            rw [(hpres s).2.1] at this
            simpa using this (fun hs => hcond (Or.inr hs))
          exact (hpres s).2.2 hf
      · simp only [hA, ↓reduceIte]
        have hsR : s ∉ R.erase p₁.2.1 := fun h => hA (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))
        exact (hpres s).1 hsR
    · funext s
      by_cases hAJ : s ∈ A ∪ J
      · have hsR : s ∉ R.erase p₁.2.1 := fun h => by
          have hr := Finset.mem_of_mem_erase h
          rcases Finset.mem_union.mp hAJ with h1 | h2
          · exact Finset.disjoint_left.mp hAR h1 hr
          · exact Finset.disjoint_left.mp hJR h2 hr
        simp [hAJ, (hpres s).1 hsR]
      · simp [hAJ]
    · ext s; simp only [Finset.mem_filter]; refine and_congr_right fun hsA => by
        have hsR : s ∉ R.erase p₁.2.1 := fun h => Finset.disjoint_left.mp hAR hsA (Finset.mem_of_mem_erase h)
        rw [(hpres s).1 hsR]
    · ext s; simp only [Finset.mem_filter]; refine and_congr_right fun hsJ => by
        have hsR : s ∉ R.erase p₁.2.1 := fun h => Finset.disjoint_left.mp hJR hsJ (Finset.mem_of_mem_erase h)
        rw [(hpres s).1 hsR]
    · ext s; simp only [Finset.mem_filter, ht, (hpres s).2.1]
  · simp [ht] at hn

private theorem dyadic_core_mono {a : ℕ} (hPB : PortBoundAt a) (ι c : Type)
    [Fintype ι] [DecidableEq ι] [Fintype c] [DecidableEq c] [Nonempty c]
    (r₁ r₂ : ℕ) {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hr : (r₁ + r₂ : ℝ) ≤ 2 * y * (Fintype.card c : ℝ) ^ 2)
    (hdiag : avgFirst c (TensorPower c r₁ × TensorPower c r₂) (bellRes2Diff c r₁ r₂ (lam / y)) ≤
      ((2 * (lam / y) * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) •
        (1 : CMatrix (TensorPower c r₁ × TensorPower c r₂)))
    {c_ell : ℝ}
    (hc_le : 2 * (lam / y) * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 + 24 * (lam / y) +
        6 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 ≤ c_ell) :
    (holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj false a Finset.univ *
        ((insertVE ι (c × c) (TensorPower c r₁ × TensorPower c r₂))ᴴ *
          liftFirstCenter ι c r₁ r₂ (bellRes2Diff c r₁ r₂ (lam / y)) *
          insertVE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)) *
        (holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj false a
          Finset.univ ≤
      (c_ell : ℂ) • (1 : CMatrix (HoleIdx ι (c × c) × (TensorPower c r₁ × TensorPower c r₂))) := by
  have hcore := long_interval_tensor_le hPB ι c r₁ r₂ hlam0 hlam1 hy hr hdiag
  set c_r2 : ℝ := 2 * (lam / y) * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 + 24 * (lam / y) +
    6 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2
  have hc_r2_nn : 0 ≤ c_r2 := by
    have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy
    have hθ0 : 0 < lam / y := div_pos hlam0 hy_pos
    positivity
  have hP_le : (holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj false a Finset.univ ≤ 1 :=
    TC.isProj_le_one
      ((holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj_isHermitian false a Finset.univ)
      ((holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj_mul_self false a Finset.univ)
  refine le_trans hcore ?_
  calc (c_r2 : ℂ) • (holeSitesE ι (c × c) (TensorPower c r₁ × TensorPower c r₂)).sectorProj false a Finset.univ
      ≤ (c_r2 : ℂ) • 1 := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp hP_le).smul (Complex.zero_le_real.mpr hc_r2_nn)
    _ ≤ (c_ell : ℂ) • 1 := by
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (by
          rw [show (c_ell : ℂ) - (c_r2 : ℂ) = ((c_ell - c_r2 : ℝ) : ℂ) by push_cast; ring]
          exact Complex.zero_le_real.mpr (sub_nonneg.mpr hc_le))

set_option maxHeartbeats 4000000 in
private theorem dyadic_long_step_block {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] (hPB : PortBound) {A J R : Finset (Fin P.L)}
    (hAJ : Disjoint A J) (hAR : Disjoint A R) (hJR : Disjoint J R) {ℓ a : ℕ} (hJ : J.card ≤ ℓ)
    {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hcard : (A.card + J.card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k)
    (b : BlockKey P k κ) (p₀ : RestCfg P k κ × R) (hp₀ : keyR P A J R p₀ = b)
    (hp₀_none : p₀.1.2.2 p₀.2.1 = none)
    (v : RestCfg P k κ × R → ℂ) :
    let θ := lam / y
    let M := restJointHoleProj P k κ R a *
        (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) *
        restJointHoleProj P k κ R a
    let vb : RestCfg P k κ × R → ℂ := fun p => if keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none then v p else 0
    (star vb ⬝ᵥ (M *ᵥ vb)).re ≤
      (2 * θ * (ℓ : ℝ) / (4 : ℝ) ^ k + 24 * θ + 6 * (a : ℝ) / (4 : ℝ) ^ k) *
        ∑ p : RestCfg P k κ × R, ‖vb p‖ ^ 2 := by
  classical
  intro θ M vb
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy
  have hθ0 : 0 < θ := div_pos hlam0 hy_pos
  have hθ1 : θ ≤ 1 / 4 := (div_le_iff₀ hy_pos).mpr (by nlinarith)
  set U₁ := b.U₁
  set U₂ := b.U₂
  set U_R := b.U_R
  have hU1A : U₁ ⊆ A := by dsimp only [U₁]; rw [← hp₀]; exact Finset.filter_subset _ _
  have hU2J : U₂ ⊆ J := by dsimp only [U₂]; rw [← hp₀]; exact Finset.filter_subset _ _
  have hURR : U_R ⊆ R := by dsimp only [U_R]; rw [← hp₀]; exact Finset.filter_subset _ _
  have hU12 : Disjoint U₁ U₂ := Disjoint.mono hU1A hU2J hAJ
  have hU1R : Disjoint U₁ U_R := Disjoint.mono hU1A hURR hAR
  have hU2R : Disjoint U₂ U_R := Disjoint.mono hU2J hURR hJR
  have hp₀_UR : p₀.2.1 ∈ U_R := by
    dsimp only [U_R]; rw [← hp₀]; exact Finset.mem_filter.mpr ⟨p₀.2.2, Or.inl rfl⟩
  haveI : Nonempty (U_R : Type) := ⟨⟨p₀.2.1, hp₀_UR⟩⟩
  set c := TC.Dat k
  have hc_card : Fintype.card c = 2 ^ k := TC.card_dat k
  have hc_sq : (Fintype.card c : ℝ) ^ 2 = (4 : ℝ) ^ k := by
    rw [hc_card, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]; norm_num
  set r₁ := U₁.card
  set r₂ := U₂.card
  set E₁ := TensorPower c r₁
  set E₂ := TensorPower c r₂
  let u1Equiv : Fin r₁ ≃ U₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe U₁)).symm
  let u2Equiv : Fin r₂ ≃ U₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe U₂)).symm
  let buildEnv : (Fin P.L → Option (TC.Dat k × TC.Dat k)) → (E₁ × E₂) → LowEnv P k κ :=
    fun fR w s =>
      if hs1 : s ∈ U₁ then
        some (slotLab P s (.tagP (tensorPowerEquiv r₁ w.1 (u1Equiv.symm ⟨s, hs1⟩)) (b.outLegs s)))
      else if hs2 : s ∈ U₂ then
        some (slotLab P s (.tagP (tensorPowerEquiv r₂ w.2 (u2Equiv.symm ⟨s, hs2⟩)) (b.outLegs s)))
      else if s ∈ U_R then
        match fR s with | some p => some (slotLab P s (.tagP p.1 p.2)) | none => none
      else b.envFixed s
  let embH_raw : HoleIdx U_R (c × c) × (E₁ × E₂) → RestCfg P k κ × R := fun ⟨h, w⟩ =>
    ((b.out, (b.ref2, buildEnv (fun s =>
      if hs : s ∈ U_R then
        if hne : (⟨s, hs⟩ : U_R) = h.1 then none else some (h.2 ⟨⟨s, hs⟩, hne⟩)
      else none) w)), ⟨h.1.1, hURR h.1.2⟩)
  let embM_raw : FullIdx U_R (c × c) × (E₁ × E₂) → MidCfg P k κ := fun ⟨f, w⟩ =>
    ((f.1.2, b.out), ((b.ref2.1, (f.1.1, b.ref2.2)),
      buildEnv (fun s => if hs : s ∈ U_R then some (f.2 ⟨s, hs⟩) else none) w))
  have hbuild_tag : ∀ (fR : Fin P.L → Option (TC.Dat k × TC.Dat k)) (w : E₁ × E₂) (s : Fin P.L),
      (s ∈ U₁ → (getTagP' P s (buildEnv fR w s)).isSome = true) ∧
      (s ∈ U₂ → (getTagP' P s (buildEnv fR w s)).isSome = true) ∧
      (s ∈ A \ U₁ → buildEnv fR w s = b.envFixed s ∧ isSlotTagP P s (b.envFixed s) = false) ∧
      (s ∈ J \ U₂ → buildEnv fR w s = b.envFixed s ∧ isSlotTagP P s (b.envFixed s) = false) ∧
      (s ∈ R \ U_R → buildEnv fR w s = b.envFixed s ∧ isSlotTagP P s (b.envFixed s) = false) := by
    intro fR w s
    have hnot_tag : ∀ {S : Finset (Fin P.L)} (hS : S ⊆ A ∪ J ∪ R),
        s ∈ S → (getTagP' P s (p₀.1.2.2 s)).isSome = false →
        s ≠ p₀.2.1 → b.envFixed s = p₀.1.2.2 s ∧ isSlotTagP P s (b.envFixed s) = false := by
      intro S hS hsS hnf hne
      have he : b.envFixed s = p₀.1.2.2 s := by
        rw [← hp₀]; dsimp only [keyR]; simp [hS hsS, hne, hnf]
      refine ⟨he, by
        rw [he]
        exact Bool.eq_false_iff.mpr fun h => by
          rw [(isSome_getTagP'_iff P s _).mpr h] at hnf; cases hnf⟩
    refine ⟨fun hs1 => ?_, fun hs2 => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · simp only [buildEnv, dif_pos hs1, (getTagP'_eq_some_iff P s _ _ _).mpr rfl]; rfl
    · have hn1 : s ∉ U₁ := Finset.disjoint_right.mp hU12 hs2
      simp only [buildEnv, dif_neg hn1, dif_pos hs2, (getTagP'_eq_some_iff P s _ _ _).mpr rfl]; rfl
    · obtain ⟨hsA, hns1⟩ := Finset.mem_sdiff.mp hs
      have hn2 : s ∉ U₂ := Finset.disjoint_left.mp hAJ hsA |> fun h => fun h2 => h (hU2J h2)
      have hnR : s ∉ U_R := Finset.disjoint_left.mp hAR hsA |> fun h => fun h2 => h (hURR h2)
      have hne : s ≠ p₀.2.1 := fun he => Finset.disjoint_left.mp hAR hsA (he ▸ p₀.2.2)
      have hnf : (getTagP' P s (p₀.1.2.2 s)).isSome = false := by
        by_contra hc; apply hns1; dsimp only [U₁]; rw [← hp₀]
        exact Finset.mem_filter.mpr ⟨hsA, Option.isSome_iff_ne_none.mpr (by simpa using hc)⟩
      refine ⟨by simp [buildEnv, hns1, hn2, hnR],
        (hnot_tag (Finset.subset_union_left.trans Finset.subset_union_left) hsA hnf hne).2⟩
    · obtain ⟨hsJ, hns2⟩ := Finset.mem_sdiff.mp hs
      have hn1 : s ∉ U₁ := Finset.disjoint_right.mp hAJ hsJ |> fun h => fun h1 => h (hU1A h1)
      have hnR : s ∉ U_R := Finset.disjoint_left.mp hJR hsJ |> fun h => fun h2 => h (hURR h2)
      have hne : s ≠ p₀.2.1 := fun he => Finset.disjoint_left.mp hJR hsJ (he ▸ p₀.2.2)
      have hnf : (getTagP' P s (p₀.1.2.2 s)).isSome = false := by
        by_contra hc; apply hns2; dsimp only [U₂]; rw [← hp₀]
        exact Finset.mem_filter.mpr ⟨hsJ, Option.isSome_iff_ne_none.mpr (by simpa using hc)⟩
      refine ⟨by simp [buildEnv, hn1, hns2, hnR],
        (hnot_tag (Finset.subset_union_right.trans Finset.subset_union_left) hsJ hnf hne).2⟩
    · obtain ⟨hsR, hnsR⟩ := Finset.mem_sdiff.mp hs
      have hn1 : s ∉ U₁ := Finset.disjoint_right.mp hAR hsR |> fun h => fun h1 => h (hU1A h1)
      have hn2 : s ∉ U₂ := Finset.disjoint_right.mp hJR hsR |> fun h => fun h2 => h (hU2J h2)
      have hne : s ≠ p₀.2.1 := fun he => hnsR (he ▸ hp₀_UR)
      have hnf : (getTagP' P s (p₀.1.2.2 s)).isSome = false := by
        by_contra hc; apply hnsR; dsimp only [U_R]; rw [← hp₀]
        exact Finset.mem_filter.mpr ⟨hsR, Or.inr (Option.isSome_iff_ne_none.mpr (by simpa using hc))⟩
      refine ⟨by simp [buildEnv, hn1, hn2, hnsR],
        (hnot_tag Finset.subset_union_right hsR hnf hne).2⟩
  have hbuild_out_env : ∀ (s : Fin P.L), s ∉ U₁ ∪ U₂ ∪ U_R →
      (s ∈ A ∪ J ∪ R → isSlotTagP P s (b.envFixed s) = false) ∧
      (s ∉ A ∪ J ∪ R → b.envFixed s = p₀.1.2.2 s) := fun s hs => by
    let w₀ : E₁ × E₂ :=
      ((tensorPowerEquiv r₁).symm (fun _ _ => 0), (tensorPowerEquiv r₂).symm (fun _ _ => 0))
    constructor
    · intro hmem
      rcases Finset.mem_union.mp hmem with hAJ' | hR'
      · rcases Finset.mem_union.mp hAJ' with hA' | hJ'
        · exact (hbuild_tag (fun _ => none) w₀ s).2.2.1
            (Finset.mem_sdiff.mpr ⟨hA', fun h => hs (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩) |>.2
        · exact (hbuild_tag (fun _ => none) w₀ s).2.2.2.1
            (Finset.mem_sdiff.mpr ⟨hJ', fun h => hs (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩) |>.2
      · exact (hbuild_tag (fun _ => none) w₀ s).2.2.2.2
          (Finset.mem_sdiff.mpr ⟨hR', fun h => hs (Finset.mem_union_right _ h)⟩) |>.2
    · intro hnm; rw [← hp₀]; dsimp only [keyR]
      rw [if_neg hnm]
  have hembH_mem : ∀ x, keyR P A J R (embH_raw x) = b ∧ (embH_raw x).1.2.2 (embH_raw x).2.1 = none := by
    rintro ⟨⟨⟨t, ht⟩, fR⟩, w⟩
    constructor
    · rw [← hp₀]; dsimp only [embH_raw, keyR]
      have hout : b.out = p₀.1.1 := by rw [← hp₀]; rfl
      have href : b.ref2 = p₀.1.2.1 := by rw [← hp₀]; rfl
      let fR_t : Fin P.L → Option (TC.Dat k × TC.Dat k) := fun s =>
        if hs : s ∈ U_R then
          if hne : (⟨s, hs⟩ : U_R) = ⟨t, ht⟩ then none else some (fR ⟨⟨s, hs⟩, hne⟩)
        else none
      have hU1_eq : (A.filter fun s => (getTagP' P s (buildEnv fR_t w s)).isSome) = U₁ := by
        ext s; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hsA, htg⟩; by_contra hns1
          have hb := (hbuild_tag fR_t w s).2.2.1 (Finset.mem_sdiff.mpr ⟨hsA, hns1⟩)
          rw [hb.1] at htg
          rw [(isSome_getTagP'_iff P s _).mp htg] at hb; cases hb.2
        · intro hs1; exact ⟨hU1A hs1, (hbuild_tag fR_t w s).1 hs1⟩
      have hU2_eq : (J.filter fun s => (getTagP' P s (buildEnv fR_t w s)).isSome) = U₂ := by
        ext s; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hsJ, htg⟩; by_contra hns2
          have hb := (hbuild_tag fR_t w s).2.2.2.1 (Finset.mem_sdiff.mpr ⟨hsJ, hns2⟩)
          rw [hb.1] at htg
          rw [(isSome_getTagP'_iff P s _).mp htg] at hb; cases hb.2
        · intro hs2; exact ⟨hU2J hs2, (hbuild_tag fR_t w s).2.1 hs2⟩
      have hUR_eq : (R.filter fun s => s = t ∨ (getTagP' P s (buildEnv fR_t w s)).isSome) = U_R := by
        ext s; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hsR, hst | htg⟩
          · exact hst ▸ ht
          · by_contra hnsR
            have hb := (hbuild_tag fR_t w s).2.2.2.2 (Finset.mem_sdiff.mpr ⟨hsR, hnsR⟩)
            rw [hb.1] at htg
            rw [(isSome_getTagP'_iff P s _).mp htg] at hb; cases hb.2
        · intro hsR
          refine ⟨hURR hsR, ?_⟩
          by_cases hst : (⟨s, hsR⟩ : U_R) = ⟨t, ht⟩
          · exact Or.inl (congrArg Subtype.val hst)
          · right
            have hn1 : s ∉ U₁ := Finset.disjoint_right.mp hU1R hsR
            have hn2 : s ∉ U₂ := Finset.disjoint_right.mp hU2R hsR
            simp only [buildEnv, fR_t, dif_neg hn1, dif_neg hn2, if_pos hsR, dif_pos hsR, dif_neg hst,
              (getTagP'_eq_some_iff P s _ _ _).mpr rfl]; rfl
      have hUR_eq' : (R.filter fun s => s = t ∨ (getTagP' P s (buildEnv fR_t w s)).isSome) =
          (R.filter fun s => s = p₀.2.1 ∨ (getTagP' P s (p₀.1.2.2 s)).isSome) := by
        rw [hUR_eq]; exact congrArg BlockKey.U_R hp₀.symm
      have hU1_eq' : (A.filter fun s => (getTagP' P s (buildEnv fR_t w s)).isSome) =
          (A.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome) := by
        rw [hU1_eq]; exact congrArg BlockKey.U₁ hp₀.symm
      have hU2_eq' : (J.filter fun s => (getTagP' P s (buildEnv fR_t w s)).isSome) =
          (J.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome) := by
        rw [hU2_eq]; exact congrArg BlockKey.U₂ hp₀.symm
      have henv_eq : ∀ s, (if s ∈ A ∪ J ∪ R then
            if s = t ∨ (getTagP' P s (buildEnv fR_t w s)).isSome then none else buildEnv fR_t w s
          else buildEnv fR_t w s) =
          (if s ∈ A ∪ J ∪ R then
            if s = p₀.2.1 ∨ (getTagP' P s (p₀.1.2.2 s)).isSome then none else p₀.1.2.2 s
          else p₀.1.2.2 s) := fun s => by
        have hbf := congrFun (congrArg BlockKey.envFixed hp₀) s
        dsimp only [keyR] at hbf
        rw [hbf]
        by_cases hmem : s ∈ U₁ ∪ U₂ ∪ U_R
        · have hAJR : s ∈ A ∪ J ∪ R := by
            rcases Finset.mem_union.mp hmem with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hU1A h1))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hU2J h2))
            · exact Finset.mem_union_right _ (hURR h3)
          rw [if_pos hAJR]
          have hcond : s = t ∨ (getTagP' P s (buildEnv fR_t w s)).isSome = true := by
            rcases Finset.mem_union.mp hmem with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact Or.inr ((hbuild_tag _ w s).1 h1)
              · exact Or.inr ((hbuild_tag _ w s).2.1 h2)
            · by_cases hst : (⟨s, h3⟩ : U_R) = ⟨t, ht⟩
              · exact Or.inl (congrArg Subtype.val hst)
              · right; have hn1 := Finset.disjoint_right.mp hU1R h3
                have hn2 := Finset.disjoint_right.mp hU2R h3
                simp only [buildEnv, fR_t, dif_neg hn1, dif_neg hn2, if_pos h3, dif_pos h3,
                  dif_neg hst]
                rw [(getTagP'_eq_some_iff P s _ (fR ⟨⟨s, h3⟩, hst⟩).1 (fR ⟨⟨s, h3⟩, hst⟩).2).mpr rfl]
                rfl
          rw [if_pos hcond, ← hbf]
          rw [if_pos hAJR, if_pos]
          rcases Finset.mem_union.mp hmem with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · right; have : s ∈ A.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome := by
                change s ∈ (keyR P A J R p₀).U₁; rw [hp₀]; exact h1
              exact (Finset.mem_filter.mp this).2
            · right; have : s ∈ J.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome := by
                change s ∈ (keyR P A J R p₀).U₂; rw [hp₀]; exact h2
              exact (Finset.mem_filter.mp this).2
          · have : s ∈ R.filter fun s => s = p₀.2.1 ∨ (getTagP' P s (p₀.1.2.2 s)).isSome := by
              change s ∈ (keyR P A J R p₀).U_R; rw [hp₀]; exact h3
            exact (Finset.mem_filter.mp this).2
        · have hn1 : s ∉ U₁ := fun h => hmem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hn2 : s ∉ U₂ := fun h => hmem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hn3 : s ∉ U_R := fun h => hmem (Finset.mem_union_right _ h)
          have hst : s ≠ t := fun h => hn3 (h ▸ ht)
          have hb_eq : buildEnv (fun s' => if hs : s' ∈ U_R then
              if hne : (⟨s', hs⟩ : U_R) = ⟨t, ht⟩ then none else some (fR ⟨⟨s', hs⟩, hne⟩)
            else none) w s = b.envFixed s := by simp [buildEnv, hn1, hn2, hn3]
          rw [hb_eq]
          by_cases hAJR : s ∈ A ∪ J ∪ R
          · have hf := (hbuild_out_env s hmem).1 hAJR
            have hns : (getTagP' P s (b.envFixed s)).isSome = false := by
              cases hg : getTagP' P s (b.envFixed s) with
              | none => rfl
              | some p =>
                have := (isSome_getTagP'_iff P s _).mp (by rw [hg]; rfl)
                rw [this] at hf; cases hf
            rw [if_pos hAJR, if_neg (by simp [hst, hns]), ← hbf]
          · rw [if_neg hAJR, ← hbf]
      have houtL_eq : ∀ s, (if s ∈ A ∪ J then match getTagP' P s (buildEnv fR_t w s) with
            | some (_, i) => i | none => fun _ => 0 else fun _ => 0) =
          (if s ∈ A ∪ J then match getTagP' P s (p₀.1.2.2 s) with
            | some (_, i) => i | none => fun _ => 0 else fun _ => 0) := fun s => by
        have hbf := congrFun (congrArg BlockKey.outLegs hp₀) s
        dsimp only [keyR] at hbf
        by_cases hAJ' : s ∈ A ∪ J
        · rw [if_pos hAJ', if_pos hAJ']
          by_cases hs1 : s ∈ U₁
          · simp only [buildEnv, dif_pos hs1, (getTagP'_eq_some_iff P s _ _ _).mpr rfl]
            simpa [hAJ'] using hbf.symm
          · by_cases hs2 : s ∈ U₂
            · have hn1 : s ∉ U₁ := hs1
              simp only [buildEnv, dif_neg hn1, dif_pos hs2, (getTagP'_eq_some_iff P s _ _ _).mpr rfl]
              simpa [hAJ'] using hbf.symm
            · have hnR : s ∉ U_R := fun h => by
                rcases Finset.mem_union.mp hAJ' with hA' | hJ'
                · exact Finset.disjoint_left.mp hAR hA' (hURR h)
                · exact Finset.disjoint_left.mp hJR hJ' (hURR h)
              have hbv : buildEnv fR_t w s = b.envFixed s := by simp [buildEnv, hs1, hs2, hnR]
              rw [hbv]
              have hmem : s ∉ U₁ ∪ U₂ ∪ U_R := by simp [hs1, hs2, hnR]
              have hf := (hbuild_out_env s hmem).1 (Finset.mem_union_left R hAJ')
              have hne : s ≠ p₀.2.1 := fun h => by
                rcases Finset.mem_union.mp hAJ' with hA' | hJ'
                · exact Finset.disjoint_left.mp hAR hA' (h ▸ p₀.2.2)
                · exact Finset.disjoint_left.mp hJR hJ' (h ▸ p₀.2.2)
              have hbfe := congrFun (congrArg BlockKey.envFixed hp₀) s
              dsimp only [keyR] at hbfe
              have hns : (getTagP' P s (b.envFixed s)).isSome = false := by
                cases hg : getTagP' P s (b.envFixed s) with
                | none => rfl
                | some p =>
                  have := (isSome_getTagP'_iff P s _).mp (by rw [hg]; rfl)
                  rw [this] at hf; cases hf
              have hbfeq : b.envFixed s = p₀.1.2.2 s := by
                rw [← hbfe, if_pos (Finset.mem_union_left R hAJ'), if_neg]
                rintro (he | hc)
                · exact hne he
                · have : s ∈ U₁ ∪ U₂ := by
                    rcases Finset.mem_union.mp hAJ' with hA' | hJ'
                    · exact Finset.mem_union_left _ (by dsimp only [U₁]; rw [← hp₀]; exact Finset.mem_filter.mpr ⟨hA', hc⟩)
                    · exact Finset.mem_union_right _ (by dsimp only [U₂]; rw [← hp₀]; exact Finset.mem_filter.mpr ⟨hJ', hc⟩)
                  rcases Finset.mem_union.mp this with h1 | h2
                  · exact hs1 h1
                  · exact hs2 h2
              rw [hbfeq]
        · simp [hAJ']
      congr 1
      · funext s; exact henv_eq s
      · funext s; exact houtL_eq s
    · have hn1 : t ∉ U₁ := Finset.disjoint_right.mp hU1R ht
      have hn2 : t ∉ U₂ := Finset.disjoint_right.mp hU2R ht
      simp [embH_raw, buildEnv, hn1, hn2, ht]
  have hembM_mem : ∀ y, keyM P A J R (embM_raw y) = b := by
    rintro ⟨⟨⟨r_ref, i_ref⟩, fR⟩, w⟩
    rw [← hp₀]; dsimp only [embM_raw, keyM, keyR]
    let fR_m : Fin P.L → Option (TC.Dat k × TC.Dat k) := fun s =>
      if hs : s ∈ U_R then some (fR ⟨s, hs⟩) else none
    have hU1_eq : (A.filter fun s => (getTagP' P s (buildEnv fR_m w s)).isSome) = U₁ := by
      ext s; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hsA, htg⟩; by_contra hns1
        have hb := (hbuild_tag fR_m w s).2.2.1 (Finset.mem_sdiff.mpr ⟨hsA, hns1⟩)
        rw [hb.1] at htg
        rw [(isSome_getTagP'_iff P s _).mp htg] at hb; cases hb.2
      · intro hs1; exact ⟨hU1A hs1, (hbuild_tag fR_m w s).1 hs1⟩
    have hU2_eq : (J.filter fun s => (getTagP' P s (buildEnv fR_m w s)).isSome) = U₂ := by
      ext s; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hsJ, htg⟩; by_contra hns2
        have hb := (hbuild_tag fR_m w s).2.2.2.1 (Finset.mem_sdiff.mpr ⟨hsJ, hns2⟩)
        rw [hb.1] at htg
        rw [(isSome_getTagP'_iff P s _).mp htg] at hb; cases hb.2
      · intro hs2; exact ⟨hU2J hs2, (hbuild_tag fR_m w s).2.1 hs2⟩
    have hUR_eq : (R.filter fun s => (getTagP' P s (buildEnv fR_m w s)).isSome) = U_R := by
      ext s; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hsR, htg⟩; by_contra hnsR
        have hb := (hbuild_tag fR_m w s).2.2.2.2 (Finset.mem_sdiff.mpr ⟨hsR, hnsR⟩)
        rw [hb.1] at htg
        rw [(isSome_getTagP'_iff P s _).mp htg] at hb; cases hb.2
      · intro hsR; refine ⟨hURR hsR, ?_⟩
        have hn1 := Finset.disjoint_right.mp hU1R hsR
        have hn2 := Finset.disjoint_right.mp hU2R hsR
        simp only [buildEnv, fR_m, dif_neg hn1, dif_neg hn2, if_pos hsR, dif_pos hsR,
          (getTagP'_eq_some_iff P s _ _ _).mpr rfl]; rfl
    have hU1_eq' : (A.filter fun s => (getTagP' P s (buildEnv fR_m w s)).isSome) =
        (A.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome) := by
      rw [hU1_eq]; exact congrArg BlockKey.U₁ hp₀.symm
    have hU2_eq' : (J.filter fun s => (getTagP' P s (buildEnv fR_m w s)).isSome) =
        (J.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome) := by
      rw [hU2_eq]; exact congrArg BlockKey.U₂ hp₀.symm
    have hUR_eq' : (R.filter fun s => (getTagP' P s (buildEnv fR_m w s)).isSome) =
        (R.filter fun s => s = p₀.2.1 ∨ (getTagP' P s (p₀.1.2.2 s)).isSome) := by
      rw [hUR_eq]; exact congrArg BlockKey.U_R hp₀.symm
    have hout : b.out = p₀.1.1 := by rw [← hp₀]; rfl
    have href : b.ref2 = p₀.1.2.1 := by rw [← hp₀]; rfl
    have henv_eq : ∀ s, (if s ∈ A ∪ J ∪ R then
          if (getTagP' P s (buildEnv fR_m w s)).isSome then none else buildEnv fR_m w s
        else buildEnv fR_m w s) =
        (if s ∈ A ∪ J ∪ R then
          if s = p₀.2.1 ∨ (getTagP' P s (p₀.1.2.2 s)).isSome then none else p₀.1.2.2 s
        else p₀.1.2.2 s) := fun s => by
      have hbf := congrFun (congrArg BlockKey.envFixed hp₀) s
      dsimp only [keyR] at hbf
      by_cases hmem : s ∈ U₁ ∪ U₂ ∪ U_R
      · have hAJR : s ∈ A ∪ J ∪ R := by
          rcases Finset.mem_union.mp hmem with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hU1A h1))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hU2J h2))
          · exact Finset.mem_union_right _ (hURR h3)
        have hcond : (getTagP' P s (buildEnv fR_m w s)).isSome = true := by
          rcases Finset.mem_union.mp hmem with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact (hbuild_tag fR_m w s).1 h1
            · exact (hbuild_tag fR_m w s).2.1 h2
          · have hn1 := Finset.disjoint_right.mp hU1R h3
            have hn2 := Finset.disjoint_right.mp hU2R h3
            simp only [buildEnv, fR_m, dif_neg hn1, dif_neg hn2, if_pos h3, dif_pos h3,
              (getTagP'_eq_some_iff P s _ _ _).mpr rfl]; rfl
        rw [if_pos hAJR, if_pos hcond, if_pos hAJR, if_pos]
        rcases Finset.mem_union.mp hmem with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · right; have : s ∈ A.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome := by
              change s ∈ (keyR P A J R p₀).U₁; rw [hp₀]; exact h1
            exact (Finset.mem_filter.mp this).2
          · right; have : s ∈ J.filter fun s => (getTagP' P s (p₀.1.2.2 s)).isSome := by
              change s ∈ (keyR P A J R p₀).U₂; rw [hp₀]; exact h2
            exact (Finset.mem_filter.mp this).2
        · have : s ∈ R.filter fun s => s = p₀.2.1 ∨ (getTagP' P s (p₀.1.2.2 s)).isSome := by
            change s ∈ (keyR P A J R p₀).U_R; rw [hp₀]; exact h3
          exact (Finset.mem_filter.mp this).2
      · have hn1 : s ∉ U₁ := fun h => hmem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hn2 : s ∉ U₂ := fun h => hmem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hn3 : s ∉ U_R := fun h => hmem (Finset.mem_union_right _ h)
        have hbv : buildEnv fR_m w s = b.envFixed s := by simp [buildEnv, hn1, hn2, hn3]
        rw [hbv]
        by_cases hAJR : s ∈ A ∪ J ∪ R
        · have hf := (hbuild_out_env s hmem).1 hAJR
          have hns : (getTagP' P s (b.envFixed s)).isSome = false := by
            cases hg : getTagP' P s (b.envFixed s) with
            | none => rfl
            | some p =>
              have := (isSome_getTagP'_iff P s _).mp (by rw [hg]; rfl)
              rw [this] at hf; cases hf
          rw [if_pos hAJR, if_neg (by simp [hns]), ← hbf]
        · rw [if_neg hAJR, ← hbf]
    have houtL_eq : ∀ s, (if s ∈ A ∪ J then match getTagP' P s (buildEnv fR_m w s) with
          | some (_, i) => i | none => fun _ => 0 else fun _ => 0) =
        (if s ∈ A ∪ J then match getTagP' P s (p₀.1.2.2 s) with
          | some (_, i) => i | none => fun _ => 0 else fun _ => 0) := fun s => by
      have hbf := congrFun (congrArg BlockKey.outLegs hp₀) s
      dsimp only [keyR] at hbf
      by_cases hAJ' : s ∈ A ∪ J
      · rw [if_pos hAJ', if_pos hAJ']
        by_cases hs1 : s ∈ U₁
        · simp only [buildEnv, dif_pos hs1, (getTagP'_eq_some_iff P s _ _ _).mpr rfl]
          simpa [hAJ'] using hbf.symm
        · by_cases hs2 : s ∈ U₂
          · simp only [buildEnv, dif_neg hs1, dif_pos hs2, (getTagP'_eq_some_iff P s _ _ _).mpr rfl]
            simpa [hAJ'] using hbf.symm
          · have hnR : s ∉ U_R := fun h => by
              rcases Finset.mem_union.mp hAJ' with hA' | hJ'
              · exact Finset.disjoint_left.mp hAR hA' (hURR h)
              · exact Finset.disjoint_left.mp hJR hJ' (hURR h)
            have hbv : buildEnv fR_m w s = b.envFixed s := by simp [buildEnv, hs1, hs2, hnR]
            rw [hbv]
            have hne : s ≠ p₀.2.1 := fun h => by
              rcases Finset.mem_union.mp hAJ' with hA' | hJ'
              · exact Finset.disjoint_left.mp hAR hA' (h ▸ p₀.2.2)
              · exact Finset.disjoint_left.mp hJR hJ' (h ▸ p₀.2.2)
            have hbfe := congrFun (congrArg BlockKey.envFixed hp₀) s
            dsimp only [keyR] at hbfe
            have hbfeq : b.envFixed s = p₀.1.2.2 s := by
              rw [← hbfe, if_pos (Finset.mem_union_left R hAJ'), if_neg]
              rintro (he | hc)
              · exact hne he
              · rcases Finset.mem_union.mp hAJ' with hA' | hJ'
                · exact hs1 (by dsimp only [U₁]; rw [← hp₀]; exact Finset.mem_filter.mpr ⟨hA', hc⟩)
                · exact hs2 (by dsimp only [U₂]; rw [← hp₀]; exact Finset.mem_filter.mpr ⟨hJ', hc⟩)
            rw [hbfeq]
      · simp [hAJ']
    congr 1
    · funext s; exact henv_eq s
    · funext s; exact houtL_eq s
  have hembH_inj : Function.Injective embH_raw := by
    rintro ⟨⟨⟨t₁, ht₁⟩, fR₁⟩, ⟨w1₁, w2₁⟩⟩ ⟨⟨⟨t₂, ht₂⟩, fR₂⟩, ⟨w1₂, w2₂⟩⟩ heq
    have ht_eq : t₁ = t₂ := congrArg (fun p => p.2.1) heq
    subst ht_eq
    have henv := congrArg (fun p => p.1.2.2) heq
    have hfR : fR₁ = fR₂ := funext fun ⟨⟨s, hs⟩, hne⟩ => by
      have h := congrFun henv s
      have hn1 := Finset.disjoint_right.mp hU1R hs
      have hn2 := Finset.disjoint_right.mp hU2R hs
      have hne' : (⟨s, hs⟩ : U_R) ≠ ⟨t₁, ht₁⟩ := hne
      simp only [embH_raw, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hs, dif_pos hs, dif_neg hne',
        Option.some.injEq] at h
      have htag := slotLab_injective P s h
      exact Prod.ext (LC.Lab1.tagP.inj htag).1 (LC.Lab1.tagP.inj htag).2
    have hw1 : w1₁ = w1₂ := (tensorPowerEquiv r₁).injective (funext fun i => by
      have hs := (u1Equiv i).2
      have h := congrFun henv (u1Equiv i).1
      simp only [embH_raw, buildEnv, dif_pos hs, Option.some.injEq] at h
      have htag := slotLab_injective P _ h
      have : tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) =
          tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) := (LC.Lab1.tagP.inj htag).1
      simpa using this)
    have hw2 : w2₁ = w2₂ := (tensorPowerEquiv r₂).injective (funext fun i => by
      have hs := (u2Equiv i).2
      have hn1 := Finset.disjoint_right.mp hU12 hs
      have h := congrFun henv (u2Equiv i).1
      simp only [embH_raw, buildEnv, dif_neg hn1, dif_pos hs, Option.some.injEq] at h
      have htag := slotLab_injective P _ h
      have : tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) =
          tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) := (LC.Lab1.tagP.inj htag).1
      simpa using this)
    subst hfR; subst hw1; subst hw2; rfl
  have hembM_inj : Function.Injective embM_raw := by
    rintro ⟨⟨⟨r1, i1⟩, fR₁⟩, ⟨w1₁, w2₁⟩⟩ ⟨⟨⟨r2, i2⟩, fR₂⟩, ⟨w1₂, w2₂⟩⟩ heq
    have hi : i1 = i2 := congrArg (fun ω => ω.1.1) heq
    have hr : r1 = r2 := congrArg (fun ω => ω.2.1.2.1) heq
    have henv := congrArg (fun ω => ω.2.2) heq
    have hfR : fR₁ = fR₂ := funext fun ⟨s, hs⟩ => by
      have h := congrFun henv s
      have hn1 := Finset.disjoint_right.mp hU1R hs
      have hn2 := Finset.disjoint_right.mp hU2R hs
      simp only [embM_raw, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hs, dif_pos hs,
        Option.some.injEq] at h
      have htag := slotLab_injective P s h
      exact Prod.ext (LC.Lab1.tagP.inj htag).1 (LC.Lab1.tagP.inj htag).2
    have hw1 : w1₁ = w1₂ := (tensorPowerEquiv r₁).injective (funext fun i => by
      have hs := (u1Equiv i).2
      have h := congrFun henv (u1Equiv i).1
      simp only [embM_raw, buildEnv, dif_pos hs, Option.some.injEq] at h
      have htag := slotLab_injective P _ h
      have : tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) =
          tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) := (LC.Lab1.tagP.inj htag).1
      simpa using this)
    have hw2 : w2₁ = w2₂ := (tensorPowerEquiv r₂).injective (funext fun i => by
      have hs := (u2Equiv i).2
      have hn1 := Finset.disjoint_right.mp hU12 hs
      have h := congrFun henv (u2Equiv i).1
      simp only [embM_raw, buildEnv, dif_neg hn1, dif_pos hs, Option.some.injEq] at h
      have htag := slotLab_injective P _ h
      have : tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) =
          tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) := (LC.Lab1.tagP.inj htag).1
      simpa using this)
    subst hi; subst hr; subst hfR; subst hw1; subst hw2; rfl
  have hembH_surj : ∀ p : RestCfg P k κ × R, keyR P A J R p = b → p.1.2.2 p.2.1 = none →
      ∃ x, embH_raw x = p := by
    intro p hp hnone
    have ht_UR : p.2.1 ∈ U_R := by dsimp only [U_R]; rw [← hp]; exact Finset.mem_filter.mpr ⟨p.2.2, Or.inl rfl⟩
    let hpair : ∀ s : Fin P.L, s ∈ U₁ ∪ U₂ ∪ U_R → s ≠ p.2.1 →
        ∃ q : c × c, p.1.2.2 s = some (slotLab P s (.tagP q.1 q.2)) := fun s hs hne => by
      have htg : (getTagP' P s (p.1.2.2 s)).isSome = true := by
        rcases Finset.mem_union.mp hs with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have : s ∈ (keyR P A J R p).U₁ := by rw [hp]; exact h1
            exact (Finset.mem_filter.mp this).2
          · have : s ∈ (keyR P A J R p).U₂ := by rw [hp]; exact h2
            exact (Finset.mem_filter.mp this).2
        · have : s ∈ (keyR P A J R p).U_R := by rw [hp]; exact h3
          exact ((Finset.mem_filter.mp this).2).resolve_left hne
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp htg
      exact ⟨q, (getTagP'_eq_some_iff P s _ q.1 q.2).mp hq⟩
    let fR : {x : U_R // x ≠ ⟨p.2.1, ht_UR⟩} → c × c := fun ⟨⟨s, hs⟩, hne⟩ =>
      Classical.choose (hpair s (Finset.mem_union_right _ hs) (fun h => hne (Subtype.ext h)))
    let w1 : E₁ := (tensorPowerEquiv r₁).symm fun i =>
      (Classical.choose (hpair (u1Equiv i).1 (Finset.mem_union_left _ (Finset.mem_union_left _ (u1Equiv i).2))
        (fun h => Finset.disjoint_left.mp hU1R (u1Equiv i).2 (h ▸ ht_UR)))).1
    let w2 : E₂ := (tensorPowerEquiv r₂).symm fun i =>
      (Classical.choose (hpair (u2Equiv i).1 (Finset.mem_union_left _ (Finset.mem_union_right _ (u2Equiv i).2))
        (fun h => Finset.disjoint_left.mp hU2R (u2Equiv i).2 (h ▸ ht_UR)))).1
    refine ⟨⟨⟨⟨p.2.1, ht_UR⟩, fR⟩, (w1, w2)⟩, ?_⟩
    have hout : b.out = p.1.1 := by rw [← hp]; rfl
    have href : b.ref2 = p.1.2.1 := by rw [← hp]; rfl
    refine Prod.ext (Prod.ext hout (Prod.ext href (funext fun s => ?_))) rfl
    dsimp only [embH_raw, buildEnv]
    by_cases hs1 : s ∈ U₁
    · rw [dif_pos hs1]
      have hne : s ≠ p.2.1 := fun h => Finset.disjoint_left.mp hU1R hs1 (h ▸ ht_UR)
      have hspec := Classical.choose_spec (hpair s (Finset.mem_union_left _ (Finset.mem_union_left _ hs1)) hne)
      have hsA : s ∈ A := hU1A hs1
      have hleg : b.outLegs s = (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_left _ hs1)) hne)).2 := by
        rw [← hp]; dsimp only [keyR]
        rw [if_pos (Finset.mem_union_left J hsA),
          (getTagP'_eq_some_iff P s _ _ _).mpr hspec]
      have hw1s : tensorPowerEquiv r₁ w1 (u1Equiv.symm ⟨s, hs1⟩) =
          (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_left _ hs1)) hne)).1 := by
        simp [w1]
      rw [hw1s, hleg]
      exact hspec.symm
    · rw [dif_neg hs1]
      by_cases hs2 : s ∈ U₂
      · rw [dif_pos hs2]
        have hne : s ≠ p.2.1 := fun h => Finset.disjoint_left.mp hU2R hs2 (h ▸ ht_UR)
        have hspec := Classical.choose_spec (hpair s (Finset.mem_union_left _ (Finset.mem_union_right _ hs2)) hne)
        have hsJ : s ∈ J := hU2J hs2
        have hleg : b.outLegs s = (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_right _ hs2)) hne)).2 := by
          rw [← hp]; dsimp only [keyR]
          rw [if_pos (Finset.mem_union_right A hsJ),
            (getTagP'_eq_some_iff P s _ _ _).mpr hspec]
        have hw2s : tensorPowerEquiv r₂ w2 (u2Equiv.symm ⟨s, hs2⟩) =
            (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_right _ hs2)) hne)).1 := by
          simp [w2]
        rw [hw2s, hleg]
        exact hspec.symm
      · rw [dif_neg hs2]
        by_cases hsR : s ∈ U_R
        · rw [if_pos hsR, dif_pos hsR]
          by_cases hst : (⟨s, hsR⟩ : U_R) = ⟨p.2.1, ht_UR⟩
          · rw [dif_pos hst]; have : s = p.2.1 := congrArg Subtype.val hst; rw [this, hnone]
          · rw [dif_neg hst]
            exact (Classical.choose_spec (hpair s (Finset.mem_union_right _ hsR)
              (fun h => hst (Subtype.ext h)))).symm
        · rw [if_neg hsR, ← hp]; dsimp only [keyR]
          by_cases hAJR : s ∈ A ∪ J ∪ R
          · rw [if_pos hAJR, if_neg]
            rintro (he | hc)
            · exact hsR (he ▸ ht_UR)
            · rcases Finset.mem_union.mp hAJR with h12 | h3
              · rcases Finset.mem_union.mp h12 with hA' | hJ'
                · exact hs1 (by dsimp only [U₁]; rw [← hp]; exact Finset.mem_filter.mpr ⟨hA', hc⟩)
                · exact hs2 (by dsimp only [U₂]; rw [← hp]; exact Finset.mem_filter.mpr ⟨hJ', hc⟩)
              · exact hsR (by dsimp only [U_R]; rw [← hp]; exact Finset.mem_filter.mpr ⟨h3, Or.inr hc⟩)
          · rw [if_neg hAJR]
  have hembM_surj : ∀ ω' : MidCfg P k κ, keyM P A J R ω' = b → ∃ y, embM_raw y = ω' := by
    intro ω' hω'
    let hpair : ∀ s : Fin P.L, s ∈ U₁ ∪ U₂ ∪ U_R →
        ∃ q : c × c, ω'.2.2 s = some (slotLab P s (.tagP q.1 q.2)) := fun s hs => by
      have htg : (getTagP' P s (ω'.2.2 s)).isSome = true := by
        rcases Finset.mem_union.mp hs with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have : s ∈ (keyM P A J R ω').U₁ := by rw [hω']; exact h1
            exact (Finset.mem_filter.mp this).2
          · have : s ∈ (keyM P A J R ω').U₂ := by rw [hω']; exact h2
            exact (Finset.mem_filter.mp this).2
        · have : s ∈ (keyM P A J R ω').U_R := by rw [hω']; exact h3
          exact (Finset.mem_filter.mp this).2
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp htg
      exact ⟨q, (getTagP'_eq_some_iff P s _ q.1 q.2).mp hq⟩
    let fR : U_R → c × c := fun ⟨s, hs⟩ => Classical.choose (hpair s (Finset.mem_union_right _ hs))
    let w1 : E₁ := (tensorPowerEquiv r₁).symm fun i =>
      (Classical.choose (hpair (u1Equiv i).1 (Finset.mem_union_left _ (Finset.mem_union_left _ (u1Equiv i).2)))).1
    let w2 : E₂ := (tensorPowerEquiv r₂).symm fun i =>
      (Classical.choose (hpair (u2Equiv i).1 (Finset.mem_union_left _ (Finset.mem_union_right _ (u2Equiv i).2)))).1
    refine ⟨⟨((ω'.2.1.2.1, ω'.1.1), fR), (w1, w2)⟩, ?_⟩
    have hout : b.out = ω'.1.2 := by rw [← hω']; rfl
    have href : b.ref2 = (ω'.2.1.1, ω'.2.1.2.2) := by rw [← hω']; rfl
    refine Prod.ext (Prod.ext rfl hout) (Prod.ext
      (Prod.ext (show b.ref2.1 = ω'.2.1.1 from congrArg Prod.fst href)
        (Prod.ext rfl (show b.ref2.2 = ω'.2.1.2.2 from congrArg Prod.snd href))) (funext fun s => ?_))
    dsimp only [embM_raw, buildEnv]
    by_cases hs1 : s ∈ U₁
    · rw [dif_pos hs1]
      have hspec := Classical.choose_spec (hpair s (Finset.mem_union_left _ (Finset.mem_union_left _ hs1)))
      have hleg : b.outLegs s = (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_left _ hs1)))).2 := by
        rw [← hω']; dsimp only [keyM]
        rw [if_pos (Finset.mem_union_left J (hU1A hs1)), (getTagP'_eq_some_iff P s _ _ _).mpr hspec]
      have hw1s : tensorPowerEquiv r₁ w1 (u1Equiv.symm ⟨s, hs1⟩) =
          (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_left _ hs1)))).1 := by simp [w1]
      rw [hw1s, hleg]; exact hspec.symm
    · rw [dif_neg hs1]
      by_cases hs2 : s ∈ U₂
      · rw [dif_pos hs2]
        have hspec := Classical.choose_spec (hpair s (Finset.mem_union_left _ (Finset.mem_union_right _ hs2)))
        have hleg : b.outLegs s = (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_right _ hs2)))).2 := by
          rw [← hω']; dsimp only [keyM]
          rw [if_pos (Finset.mem_union_right A (hU2J hs2)), (getTagP'_eq_some_iff P s _ _ _).mpr hspec]
        have hw2s : tensorPowerEquiv r₂ w2 (u2Equiv.symm ⟨s, hs2⟩) =
            (Classical.choose (hpair s (Finset.mem_union_left _ (Finset.mem_union_right _ hs2)))).1 := by simp [w2]
        rw [hw2s, hleg]; exact hspec.symm
      · rw [dif_neg hs2]
        by_cases hsR : s ∈ U_R
        · rw [if_pos hsR, dif_pos hsR]
          exact (Classical.choose_spec (hpair s (Finset.mem_union_right _ hsR))).symm
        · rw [if_neg hsR, ← hω']; dsimp only [keyM]
          by_cases hAJR : s ∈ A ∪ J ∪ R
          · rw [if_pos hAJR, if_neg]
            intro hc
            rcases Finset.mem_union.mp hAJR with h12 | h3
            · rcases Finset.mem_union.mp h12 with hA' | hJ'
              · exact hs1 (by dsimp only [U₁]; rw [← hω']; exact Finset.mem_filter.mpr ⟨hA', hc⟩)
              · exact hs2 (by dsimp only [U₂]; rw [← hω']; exact Finset.mem_filter.mpr ⟨hJ', hc⟩)
            · exact hsR (by dsimp only [U_R]; rw [← hω']; exact Finset.mem_filter.mpr ⟨h3, hc⟩)
          · rw [if_neg hAJR]
  -- Equivalence forms
  let embH : HoleIdx U_R (c × c) × (E₁ × E₂) ≃
      {p : RestCfg P k κ × R // keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none} :=
    Equiv.ofBijective (fun x => ⟨embH_raw x, hembH_mem x⟩)
      ⟨fun x y h => hembH_inj (congrArg Subtype.val h),
       fun ⟨p, hp, hn⟩ => let ⟨x, hx⟩ := hembH_surj p hp hn; ⟨x, Subtype.ext hx⟩⟩
  let embM : FullIdx U_R (c × c) × (E₁ × E₂) ≃ {ω' : MidCfg P k κ // keyM P A J R ω' = b} :=
    Equiv.ofBijective (fun y => ⟨embM_raw y, hembM_mem y⟩)
      ⟨fun x y h => hembM_inj (congrArg Subtype.val h),
       fun ⟨ω', hω'⟩ => let ⟨y, hy⟩ := hembM_surj ω' hω'; ⟨y, Subtype.ext hy⟩⟩
  -- Matrix identities on embH, embM
  have hV_eq : (braPairVec P k κ R).submatrix embH_raw embM_raw =
      (insertVE U_R (c × c) (E₁ × E₂))ᴴ := by
    ext ⟨⟨⟨t, ht⟩, fR⟩, w₁⟩ ⟨⟨⟨r_ref, i_ref⟩, fF⟩, w₂⟩
    simp only [braPairVec, braPair, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, insertVE, Matrix.kroneckerMap_apply, insertV_apply,
      Matrix.one_apply, embH_raw, embM_raw]
    have hcoeff : ((Real.sqrt (2 ^ k : ℝ) : ℂ)⁻¹) ^ 2 =
        star (((Real.sqrt (Fintype.card (c × c)) : ℝ) : ℂ)⁻¹) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, inv_pow, ← Complex.ofReal_pow,
        Real.sq_sqrt (by positivity), Fintype.card_prod, hc_card]
      exact congrArg (fun x : ℝ => (x : ℂ)⁻¹) (by
        push_cast; rw [← sq, Real.sqrt_sq (by positivity)])
    have hiff : ((True ∧ True ∧
        buildEnv (fun s => if hs : s ∈ U_R then
          if hne : (⟨s, hs⟩ : U_R) = ⟨t, ht⟩ then none else some (fR ⟨⟨s, hs⟩, hne⟩)
        else none) w₁ t = none ∧
        Function.update (buildEnv (fun s => if hs : s ∈ U_R then some (fF ⟨s, hs⟩) else none) w₂) t none =
          buildEnv (fun s => if hs : s ∈ U_R then
            if hne : (⟨s, hs⟩ : U_R) = ⟨t, ht⟩ then none else some (fR ⟨⟨s, hs⟩, hne⟩)
          else none) w₁ ∧
        buildEnv (fun s => if hs : s ∈ U_R then some (fF ⟨s, hs⟩) else none) w₂ t =
          some (slotLab P t (.tagP r_ref i_ref))) ↔
        ((r_ref, i_ref) = fF ⟨t, ht⟩ ∧
          ∀ j : {j : U_R // j ≠ ⟨t, ht⟩}, fF j.1 = fR j) ∧ w₂ = w₁) := by
      have hn1 : t ∉ U₁ := Finset.disjoint_right.mp hU1R ht
      have hn2 : t ∉ U₂ := Finset.disjoint_right.mp hU2R ht
      have ht_none : buildEnv (fun s => if hs : s ∈ U_R then
          if hne : (⟨s, hs⟩ : U_R) = ⟨t, ht⟩ then none else some (fR ⟨⟨s, hs⟩, hne⟩)
        else none) w₁ t = none := by simp [buildEnv, hn1, hn2, ht]
      have ht_lab : buildEnv (fun s => if hs : s ∈ U_R then some (fF ⟨s, hs⟩) else none) w₂ t =
          some (slotLab P t (.tagP (fF ⟨t, ht⟩).1 (fF ⟨t, ht⟩).2)) := by
        simp [buildEnv, hn1, hn2, ht]
      constructor
      · rintro ⟨_, _, _, hupd, hlab⟩
        rw [ht_lab, Option.some.injEq] at hlab
        have h1 : (r_ref, i_ref) = fF ⟨t, ht⟩ := by
          have := slotLab_injective P t hlab; cases this; rfl
        have h2 : ∀ j : {j : U_R // j ≠ ⟨t, ht⟩}, fF j.1 = fR j := fun ⟨⟨s, hs⟩, hne⟩ => by
          have h := congrFun hupd s
          have hst : s ≠ t := fun he => hne (Subtype.ext he)
          have hsn1 := Finset.disjoint_right.mp hU1R hs
          have hsn2 := Finset.disjoint_right.mp hU2R hs
          simp only [Function.update_of_ne hst, buildEnv, dif_neg hsn1, dif_neg hsn2,
            if_pos hs, dif_pos hs, dif_neg hne, Option.some.injEq] at h
          have := slotLab_injective P s h; injection this with hfst hsnd; exact Prod.ext hfst hsnd
        have hw1 : w₂.1 = w₁.1 := (tensorPowerEquiv r₁).injective (funext fun i => by
          have hs := (u1Equiv i).2
          have hst : (u1Equiv i).1 ≠ t := fun he => Finset.disjoint_left.mp hU1R hs (he ▸ ht)
          have h := congrFun hupd (u1Equiv i).1
          simp only [Function.update_of_ne hst, buildEnv, dif_pos hs, Option.some.injEq] at h
          have := slotLab_injective P _ h
          have : tensorPowerEquiv r₁ w₂.1 (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) =
              tensorPowerEquiv r₁ w₁.1 (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) := by
            injection this with hfst _
          simpa using this)
        have hw2 : w₂.2 = w₁.2 := (tensorPowerEquiv r₂).injective (funext fun i => by
          have hs := (u2Equiv i).2
          have hsn1 := Finset.disjoint_right.mp hU12 hs
          have hst : (u2Equiv i).1 ≠ t := fun he => Finset.disjoint_left.mp hU2R hs (he ▸ ht)
          have h := congrFun hupd (u2Equiv i).1
          simp only [Function.update_of_ne hst, buildEnv, dif_neg hsn1, dif_pos hs, Option.some.injEq] at h
          have := slotLab_injective P _ h
          have : tensorPowerEquiv r₂ w₂.2 (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) =
              tensorPowerEquiv r₂ w₁.2 (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) := by
            injection this with hfst _
          simpa using this)
        exact ⟨⟨h1, h2⟩, Prod.ext hw1 hw2⟩
      · rintro ⟨⟨h1, h2⟩, hw⟩
        subst hw
        refine ⟨trivial, trivial, ht_none, funext fun s => ?_, by rw [ht_lab, ← h1]⟩
        by_cases hst : s = t
        · subst hst; rw [Function.update_self, ht_none]
        · rw [Function.update_of_ne hst]; dsimp only [buildEnv]
          by_cases hs1 : s ∈ U₁
          · simp [hs1]
          · by_cases hs2 : s ∈ U₂
            · simp [hs1, hs2]
            · by_cases hsR : s ∈ U_R
              · have hne : (⟨s, hsR⟩ : U_R) ≠ ⟨t, ht⟩ := fun he => hst (congrArg Subtype.val he)
                simp [hs1, hs2, hsR, hne, h2 ⟨⟨s, hsR⟩, hne⟩]
              · simp [hs1, hs2, hsR]
    by_cases hc : ((r_ref, i_ref) = fF ⟨t, ht⟩ ∧
        ∀ j : {j : U_R // j ≠ ⟨t, ht⟩}, fF j.1 = fR j) ∧ w₂ = w₁
    · rw [if_pos (hiff.mpr hc), if_pos hc.1, if_pos hc.2, mul_one, hcoeff]
    · rw [if_neg (mt hiff.mp hc)]
      rcases not_and_or.mp hc with h1 | h2
      · rw [if_neg h1]; simp
      · rw [if_neg h2]; simp
  have hhole_blk : ∀ (h₁ h₂ : HoleIdx U_R (c × c)), h₁.1 ≠ h₂.1 →
      (holeSites U_R (c × c)).Nsym false (a + 1) Finset.univ h₁ h₂ = 0 := fun h₁ h₂ hne => by
    rw [SiteFamily.Nsym_def, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    change ((holeSites U_R (c × c)).lensOn T).op _ h₁ h₂ = 0
    rw [TC.Lens.op_apply]
    cases hlk : ((holeSites U_R (c × c)).lensOn T).link h₁ h₂ with
    | none => rfl
    | some q =>
      have hset := ((TC.Lens.link_eq_some_iff ((holeSites U_R (c × c)).lensOn_lawful T)).mp hlk).2
      have hpos : ∀ (l : List T) (h : HoleIdx U_R (c × c)),
          (l.foldr (fun (i : T) h' => ((holeSites U_R (c × c)).lens i.1).set h' (q.2 i)) h).1 = h.1 :=
        fun l h => by
          induction l with
          | nil => rfl
          | cons i tl ih =>
            simp only [List.foldr_cons, holeSites_lens, holeLens_set]
            split_ifs <;> exact ih
      have : h₂.1 = h₁.1 := by
        rw [← hset]; simp only [SiteFamily.lensOn, SiteFamily.writeOn]
        split_ifs
        · exact hpos T.attach.toList h₁
        · rfl
      exact absurd this.symm hne
  have hG_eq : (restJointHoleProj P k κ R a).submatrix embH_raw embH_raw =
      (holeSitesE U_R (c × c) (E₁ × E₂)).sectorProj false a Finset.univ := by
    ext ⟨⟨⟨t₁, ht₁⟩, fR₁⟩, w₁⟩ ⟨⟨⟨t₂, ht₂⟩, fR₂⟩, w₂⟩
    simp only [restJointHoleProj, Matrix.submatrix_apply, Matrix.blockDiagonal_apply, embH_raw]
    rw [show (holeSitesE U_R (c × c) (E₁ × E₂)).sectorProj false a Finset.univ =
        (holeSites U_R (c × c)).sectorProj false a Finset.univ ⊗ₖ (1 : CMatrix (E₁ × E₂)) by
      convert holeSitesE_sectorProj (ι := U_R) (V := c × c) (E := E₁ × E₂) false a Finset.univ]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases ht : t₁ = t₂
    · subst ht
      simp only [↓reduceIte, true_and, one_mul]
      let key_w : LowEnv P k κ → (Fin P.L → Option (LC.Lab1 k κ ⊕ LC.Lab1 k κ)) := fun e s =>
        if s ∈ U₁ ∪ U₂ then e s else none
      have hN_blk_w : ∀ e₁ e₂, key_w e₁ ≠ key_w e₂ →
          (envJointSites P k κ).Nsym false (a + 1) (R.erase t₁) e₁ e₂ = 0 := fun e₁ e₂ hne => by
        rw [SiteFamily.Nsym_def, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun T hT => ?_
        by_contra hT0
        apply hne; funext s; dsimp only [key_w]
        by_cases hs : s ∈ U₁ ∪ U₂
        · rw [if_pos hs, if_pos hs]
          have hsT : s ∉ T := fun hm => by
            have hsR := Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp hT).1 hm)
            rcases Finset.mem_union.mp hs with h1 | h2
            · exact Finset.disjoint_left.mp hAR (hU1A h1) hsR
            · exact Finset.disjoint_left.mp hJR (hU2J h2) hsR
          exact (envJointSites_symProjAt_pres P T s hT0).1 hsT
        · simp [hs]
      by_cases hw : w₁ = w₂
      · subst hw
        simp only [↓reduceIte]
        let emb_t : {h : HoleIdx U_R (c × c) // h.1 = ⟨t₁, ht₁⟩} → LowEnv P k κ := fun ⟨h, _⟩ =>
          buildEnv (fun s => if hs : s ∈ U_R then
            if hne : (⟨s, hs⟩ : U_R) = h.1 then none else some (h.2 ⟨⟨s, hs⟩, hne⟩)
          else none) w₁
        let key_t : LowEnv P k κ → Bool := fun e =>
          decide ((∀ s, s ∈ U₁ → e s = buildEnv (fun _ => none) w₁ s) ∧
            (∀ s, s ∈ U₂ → e s = buildEnv (fun _ => none) w₁ s) ∧
            (∀ s, s ∈ R → s ∉ U_R → e s = b.envFixed s) ∧
            (∀ s, s ∉ U₁ ∪ U₂ ∪ U_R → s ∉ R → e s = b.envFixed s) ∧
            e t₁ = none ∧
            (∀ s, s ∈ U_R → s ≠ t₁ → (getTagP' P s (e s)).isSome = true))
        have hkt_iff : ∀ e, key_t e = true ↔
            (∀ s, s ∈ U₁ → e s = buildEnv (fun _ => none) w₁ s) ∧
            (∀ s, s ∈ U₂ → e s = buildEnv (fun _ => none) w₁ s) ∧
            (∀ s, s ∈ R → s ∉ U_R → e s = b.envFixed s) ∧
            (∀ s, s ∉ U₁ ∪ U₂ ∪ U_R → s ∉ R → e s = b.envFixed s) ∧
            e t₁ = none ∧
            (∀ s, s ∈ U_R → s ≠ t₁ → (getTagP' P s (e s)).isSome = true) := fun e => by
          simp [key_t]
        have hN_blk_t : ∀ e₁ e₂, key_t e₁ ≠ key_t e₂ →
            (envJointSites P k κ).Nsym false (a + 1) (R.erase t₁) e₁ e₂ = 0 := fun e₁ e₂ hne => by
          rw [SiteFamily.Nsym_def, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun T hT => ?_
          by_contra hT0
          have hpres_one : ∀ e₁' e₂',
              (envJointSites P k κ).symProjAt false T e₁' e₂' ≠ 0 →
              key_t e₁' = true → key_t e₂' = true := fun e₁' e₂' h0 hk1 => by
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (hkt_iff e₁').mp hk1
            have hp : ∀ s, (s ∉ T → e₁' s = e₂' s) ∧
                (getTagP' P s (e₁' s)).isSome = (getTagP' P s (e₂' s)).isSome ∧
                (isSlotTagP P s (e₁' s) = false → e₁' s = e₂' s) :=
              fun s => envJointSites_symProjAt_pres P T s h0
            have hTsub : T ⊆ R.erase t₁ := (Finset.mem_powersetCard.mp hT).1
            exact (hkt_iff e₂').mpr ⟨
              fun s hs => by
                have hns : s ∉ T := fun hm =>
                  Finset.disjoint_left.mp hAR (hU1A hs) (Finset.mem_of_mem_erase (hTsub hm))
                rw [← (hp s).1 hns]; exact h1 s hs,
              fun s hs => by
                have hns : s ∉ T := fun hm =>
                  Finset.disjoint_left.mp hJR (hU2J hs) (Finset.mem_of_mem_erase (hTsub hm))
                rw [← (hp s).1 hns]; exact h2 s hs,
              fun s hsR hsUR => by
                have heq1 := h3 s hsR hsUR
                have hnf := (hbuild_tag (fun _ => none) w₁ s).2.2.2.2 (Finset.mem_sdiff.mpr ⟨hsR, hsUR⟩)
                rw [← (hp s).2.2 (heq1 ▸ hnf.2)]; exact heq1,
              fun s hnm hsR => by
                have hns : s ∉ T := fun hm => hsR (Finset.mem_of_mem_erase (hTsub hm))
                rw [← (hp s).1 hns]; exact h4 s hnm hsR,
              by
                have hns : t₁ ∉ T := fun hm => (Finset.mem_erase.mp (hTsub hm)).1 rfl
                rw [← (hp t₁).1 hns]; exact h5,
              fun s hsUR hst => by
                rw [← (hp s).2.1]; exact h6 s hsUR hst⟩
          have hT0' : (envJointSites P k κ).symProjAt false T e₂ e₁ ≠ 0 := by
            have hh := ((envJointSites P k κ).symProjAt_isHermitian false T).eq
            have heq := congrFun (congrFun hh e₁) e₂
            simp only [Matrix.conjTranspose_apply] at heq
            intro hz; apply hT0; rw [← heq, hz, star_zero]
          apply hne; apply Bool.eq_iff_iff.mpr
          exact ⟨hpres_one e₁ e₂ hT0, hpres_one e₂ e₁ hT0'⟩
        have hemb_t_mem : ∀ h, key_t (emb_t h) = true := fun ⟨⟨h0, f⟩, hh⟩ => by
          rw [hkt_iff]
          refine ⟨fun s hs => by simp [emb_t, buildEnv, hs],
            fun s hs => by simp [emb_t, buildEnv, Finset.disjoint_right.mp hU12 hs, hs],
            fun s hsR hsUR => by
              have hn1 : s ∉ U₁ := fun h1 => Finset.disjoint_right.mp hAR hsR (hU1A h1)
              have hn2 : s ∉ U₂ := fun h2 => Finset.disjoint_right.mp hJR hsR (hU2J h2)
              simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_neg hsUR],
            fun s hnm _ => by
              have hn1 : s ∉ U₁ := fun h => hnm (Finset.mem_union_left _ (Finset.mem_union_left _ h))
              have hn2 : s ∉ U₂ := fun h => hnm (Finset.mem_union_left _ (Finset.mem_union_right _ h))
              have hn3 : s ∉ U_R := fun h => hnm (Finset.mem_union_right _ h)
              simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_neg hn3],
            by
              dsimp only at hh
              have hn1 : t₁ ∉ U₁ := Finset.disjoint_right.mp hU1R ht₁
              have hn2 : t₁ ∉ U₂ := Finset.disjoint_right.mp hU2R ht₁
              simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_pos ht₁, dif_pos ht₁,
                dif_pos hh.symm],
            fun s hsUR hst => by
              dsimp only at hh
              have hn1 : s ∉ U₁ := Finset.disjoint_right.mp hU1R hsUR
              have hn2 : s ∉ U₂ := Finset.disjoint_right.mp hU2R hsUR
              have hne : (⟨s, hsUR⟩ : U_R) ≠ h0 := by
                rw [hh]; exact fun he => hst (congrArg Subtype.val he)
              simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hsUR, dif_pos hsUR,
                dif_neg hne]
              rw [(getTagP'_eq_some_iff P s _ (f ⟨⟨s, hsUR⟩, hne⟩).1 (f ⟨⟨s, hsUR⟩, hne⟩).2).mpr rfl]
              rfl⟩
        have hemb_t_inj : Function.Injective emb_t := by
          rintro ⟨⟨h1, f1⟩, hh1⟩ ⟨⟨h2, f2⟩, hh2⟩ heq
          dsimp only at hh1 hh2
          have hh12 : h1 = h2 := hh1.trans hh2.symm
          subst hh12
          have hf : f1 = f2 := funext fun ⟨⟨s, hs⟩, hne⟩ => by
            have h := congrFun heq s
            have hn1 : s ∉ U₁ := Finset.disjoint_right.mp hU1R hs
            have hn2 : s ∉ U₂ := Finset.disjoint_right.mp hU2R hs
            simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hs, dif_pos hs, dif_neg hne,
              Option.some.injEq] at h
            have htag := slotLab_injective P s h
            injection htag with hfst hsnd
            exact Prod.ext hfst hsnd
          subst hf; rfl
        have hemb_t_surj : ∀ e : LowEnv P k κ, key_t e = true → ∃ h, emb_t h = e := fun e hk => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (hkt_iff e).mp hk
          have hpair : ∀ (x : {x : U_R // x ≠ ⟨t₁, ht₁⟩}),
              ∃ q : c × c, e x.1.1 = some (slotLab P x.1.1 (.tagP q.1 q.2)) := fun ⟨⟨s, hs⟩, hne⟩ => by
            have ht' := h6 s hs (fun he => hne (Subtype.ext he))
            obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ht'
            exact ⟨q, (getTagP'_eq_some_iff P s _ q.1 q.2).mp hq⟩
          let f : {x : U_R // x ≠ ⟨t₁, ht₁⟩} → c × c := fun x => Classical.choose (hpair x)
          refine ⟨⟨⟨⟨t₁, ht₁⟩, f⟩, rfl⟩, funext fun s => ?_⟩
          by_cases hs1 : s ∈ U₁
          · rw [h1 s hs1]; simp [emb_t, buildEnv, hs1]
          · by_cases hs2 : s ∈ U₂
            · rw [h2 s hs2]; simp [emb_t, buildEnv, hs1, hs2]
            · by_cases hsUR : s ∈ U_R
              · simp only [emb_t, buildEnv, dif_neg hs1, dif_neg hs2, if_pos hsUR, dif_pos hsUR]
                by_cases hst : (⟨s, hsUR⟩ : U_R) = ⟨t₁, ht₁⟩
                · rw [dif_pos hst]; have : s = t₁ := congrArg Subtype.val hst; rw [this, h5]
                · rw [dif_neg hst]; exact (Classical.choose_spec (hpair ⟨⟨s, hsUR⟩, hst⟩)).symm
              · by_cases hsR : s ∈ R
                · rw [h3 s hsR hsUR]; simp [emb_t, buildEnv, hs1, hs2, hsUR]
                · rw [h4 s (by simp [hs1, hs2, hsUR]) hsR]; simp [emb_t, buildEnv, hs1, hs2, hsUR]
        let emb_tE : {h : HoleIdx U_R (c × c) // h.1 = ⟨t₁, ht₁⟩} ≃ {e : LowEnv P k κ // key_t e = true} :=
          Equiv.ofBijective (fun h => ⟨emb_t h, hemb_t_mem h⟩)
            ⟨fun x y h => hemb_t_inj (congrArg Subtype.val h),
             fun ⟨e, he⟩ => let ⟨h, hh⟩ := hemb_t_surj e he; ⟨h, Subtype.ext hh⟩⟩
        have hN_sub : ((envJointSites P k κ).Nsym false (a + 1) (R.erase t₁)).submatrix emb_t emb_t =
            ((holeSites U_R (c × c)).Nsym false (a + 1) Finset.univ).submatrix Subtype.val Subtype.val := by
          ext h₁ h₂
          simp only [Matrix.submatrix_apply, SiteFamily.Nsym_def, Matrix.sum_apply]
          have hsub_eq : ∑ T ∈ (R.erase t₁).powersetCard (a + 1),
                (envJointSites P k κ).symProjAt false T (emb_t h₁) (emb_t h₂) =
              ∑ T ∈ (U_R.erase t₁).powersetCard (a + 1),
                (envJointSites P k κ).symProjAt false T (emb_t h₁) (emb_t h₂) := by
            rw [← Finset.sum_subset (Finset.powersetCard_mono (Finset.erase_subset_erase t₁ hURR))]
            intro T hT hnot
            have hex : ∃ s ∈ T, s ∉ U_R.erase t₁ := by
              by_contra hall; push_neg at hall
              exact hnot (Finset.mem_powersetCard.mpr ⟨hall, (Finset.mem_powersetCard.mp hT).2⟩)
            obtain ⟨s, hsT, hnsU⟩ := hex
            have hsR : s ∈ R.erase t₁ := (Finset.mem_powersetCard.mp hT).1 hsT
            have hsUR : s ∉ U_R := fun h => hnsU (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hsR, h⟩)
            have hnf := (hbuild_tag (fun s' => if hs' : s' ∈ U_R then
                if hne : (⟨s', hs'⟩ : U_R) = h₁.1.1 then none else some (h₁.1.2 ⟨⟨s', hs'⟩, hne⟩)
              else none) w₁ s).2.2.2.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hsR, hsUR⟩)
            have hget_none : ((envJointSites P k κ).lensOn T).get (emb_t h₁) = none := by
              simp only [SiteFamily.lensOn]
              refine dif_neg fun hc => ?_
              have := hc ⟨s, hsT⟩
              rw [envJointSites_get_eq, show emb_t h₁ s = b.envFixed s from hnf.1] at this
              have := (isSome_getTagP'_iff P s _).mp this
              rw [hnf.2] at this; cases this
            change ((envJointSites P k κ).lensOn T).op _ (emb_t h₁) (emb_t h₂) = 0
            rw [TC.Lens.op_apply]; simp [TC.Lens.link, hget_none]
          rw [hsub_eq]
          let toT' : Finset (Fin P.L) → Finset U_R := fun T => Finset.univ.filter fun x : U_R => x.1 ∈ T
          let liftT : Finset U_R → Finset (Fin P.L) := fun T' => T'.image Subtype.val
          have hlift_toT' : ∀ T ⊆ U_R.erase t₁, liftT (toT' T) = T := fun T hT => by
            ext s; simp only [liftT, toT', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hs => ⟨⟨s, Finset.mem_of_mem_erase (hT hs)⟩, hs, rfl⟩⟩
          have htoT'_lift : ∀ T' : Finset U_R, toT' (liftT T') = T' := fun T' => by
            ext x; simp [toT', liftT]
          have hbij : ∑ T ∈ (U_R.erase t₁).powersetCard (a + 1),
                (envJointSites P k κ).symProjAt false T (emb_t h₁) (emb_t h₂) =
              ∑ T' ∈ (Finset.univ.erase (⟨t₁, ht₁⟩ : U_R)).powersetCard (a + 1),
                (holeSites U_R (c × c)).symProjAt false T' h₁.1 h₂.1 := by
            refine Finset.sum_nbij' toT' liftT ?_ ?_ ?_ ?_ ?_
            · intro T hT
              obtain ⟨hsub, hcardT⟩ := Finset.mem_powersetCard.mp hT
              refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
              · intro he; subst he
                exact (Finset.mem_erase.mp (hsub (Finset.mem_filter.mp hx).2)).1 rfl
              · have hc := congrArg Finset.card (hlift_toT' T hsub)
                dsimp only [liftT] at hc
                rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
                exact hc.trans hcardT
            · intro T' hT'
              obtain ⟨hsub, hcardT⟩ := Finset.mem_powersetCard.mp hT'
              refine Finset.mem_powersetCard.mpr ⟨fun s hs => ?_, ?_⟩
              · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
                exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp (hsub hx)).1 (Subtype.ext he), x.2⟩
              · dsimp only [liftT]
                rw [Finset.card_image_of_injective _ Subtype.val_injective, hcardT]
            · intro T hT; exact hlift_toT' T (Finset.mem_powersetCard.mp hT).1
            · intro T' _; exact htoT'_lift T'
            · intro T hT
              set T' := toT' T
              have hsub : T ⊆ U_R.erase t₁ := (Finset.mem_powersetCard.mp hT).1
              have hT_eq : T = liftT T' := (hlift_toT' T hsub).symm
              have ht1_not : (⟨t₁, ht₁⟩ : U_R) ∉ T' := fun hm =>
                (Finset.mem_erase.mp (hsub (Finset.mem_filter.mp hm).2)).1 rfl
              let eT : T' ≃ T :=
                { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
                  invFun := fun y => ⟨⟨y.1, Finset.mem_of_mem_erase (hsub y.2)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
              have hget_h : ∀ (h : {h : HoleIdx U_R (c × c) // h.1 = ⟨t₁, ht₁⟩}),
                  ∃ g : T' → c × c,
                    ((holeSites U_R (c × c)).lensOn T').get h.1 = some g ∧
                    ((envJointSites P k κ).lensOn T).get (emb_t h) = some (g ∘ eT.symm) ∧
                    (∀ x : T', h.1.2 ⟨x.1, by rw [h.2]; exact fun he => ht1_not (he ▸ x.2)⟩ = g x) := fun h => by
                have hcH : ∀ i : T', (((holeSites U_R (c × c)).lens i.1).get h.1).isSome = true := fun i => by
                  have hne : i.1 ≠ h.1.1 := by rw [h.2]; exact fun he => ht1_not (he ▸ i.2)
                  simp [holeSites_lens, holeLens_get, hne]
                have hcE : ∀ i : T, (((envJointSites P k κ).lens i.1).get (emb_t h)).isSome = true := fun i => by
                  rw [envJointSites_get_eq]
                  have hiUR : i.1 ∈ U_R := Finset.mem_of_mem_erase (hsub i.2)
                  have hne : (⟨i.1, hiUR⟩ : U_R) ≠ h.1.1 := by
                    rw [h.2]; exact fun he => (Finset.mem_erase.mp (hsub i.2)).1 (congrArg Subtype.val he)
                  have hn1 := Finset.disjoint_right.mp hU1R hiUR
                  have hn2 := Finset.disjoint_right.mp hU2R hiUR
                  simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hiUR, dif_pos hiUR,
                    dif_neg hne, (getTagP'_eq_some_iff P i.1 _ _ _).mpr rfl]; rfl
                let g : T' → c × c := fun i => (((holeSites U_R (c × c)).lens i.1).get h.1).get (hcH i)
                refine ⟨g, ?_, ?_, fun x => ?_⟩
                · dsimp only [SiteFamily.lensOn]; rw [dif_pos hcH]
                · simp only [SiteFamily.lensOn, dif_pos hcE, Option.some.injEq]
                  funext i
                  have hiUR : i.1 ∈ U_R := Finset.mem_of_mem_erase (hsub i.2)
                  have hne : (⟨i.1, hiUR⟩ : U_R) ≠ h.1.1 := by
                    rw [h.2]; exact fun he => (Finset.mem_erase.mp (hsub i.2)).1 (congrArg Subtype.val he)
                  have hn1 : i.1 ∉ U₁ := Finset.disjoint_right.mp hU1R hiUR
                  have hn2 : i.1 ∉ U₂ := Finset.disjoint_right.mp hU2R hiUR
                  have hgetE : ((envJointSites P k κ).lens i.1).get (emb_t h) = some (h.1.2 ⟨⟨i.1, hiUR⟩, hne⟩) := by
                    rw [envJointSites_get_eq]
                    simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hiUR, dif_pos hiUR,
                      dif_neg hne, (getTagP'_eq_some_iff P i.1 _ _ _).mpr rfl]
                    exact congrArg some (Prod.eta _)
                  have hgetH : ((holeSites U_R (c × c)).lens (eT.symm i).1).get h.1 =
                      some (h.1.2 ⟨⟨i.1, hiUR⟩, hne⟩) := by
                    simp [holeSites_lens, holeLens_get, hne, eT]
                  have hL : (((envJointSites P k κ).lens i.1).get (emb_t h)).get (hcE i) =
                      h.1.2 ⟨⟨i.1, hiUR⟩, hne⟩ :=
                    Option.some.inj ((Option.some_get (hcE i)).trans hgetE)
                  have hR : g (eT.symm i) = h.1.2 ⟨⟨i.1, hiUR⟩, hne⟩ :=
                    Option.some.inj ((Option.some_get (hcH (eT.symm i))).trans hgetH)
                  exact hL.trans hR.symm
                · have hne : x.1 ≠ h.1.1 := by rw [h.2]; exact fun he => ht1_not (he ▸ x.2)
                  simp [g, holeSites_lens, holeLens_get, hne]
              obtain ⟨g₁, hg1H, hg1E, hg1val⟩ := hget_h h₁
              obtain ⟨g₂, hg2H, hg2E, hg2val⟩ := hget_h h₂
              change ((envJointSites P k κ).lensOn T).op _ (emb_t h₁) (emb_t h₂) =
                ((holeSites U_R (c × c)).lensOn T').op _ h₁.1 h₂.1
              rw [TC.Lens.op_apply, TC.Lens.op_apply]
              have hfoldE : ∀ (l : List T) (e : LowEnv P k κ), l.Nodup →
                  (∀ i : T, (getTagP' P i.1 (e i.1)).isSome = true) →
                  ∀ s : Fin P.L,
                  (l.foldr (fun (i : T) e' => ((envJointSites P k κ).lens i.1).set e' ((g₂ ∘ eT.symm) i)) e) s =
                    if hs : s ∈ T then
                      if ⟨s, hs⟩ ∈ l then
                        some (slotLab P s (.tagP (g₂ (eT.symm ⟨s, hs⟩)).1 (g₂ (eT.symm ⟨s, hs⟩)).2))
                      else e s
                    else e s := fun l e hnd hok s => by
                induction l with
                | nil => simp
                | cons i tl ih =>
                  have hnd_tl := (List.nodup_cons.mp hnd).2
                  have hi_not := (List.nodup_cons.mp hnd).1
                  simp only [List.foldr_cons]
                  by_cases his : i.1 = s
                  · have hsT : s ∈ T := his ▸ i.2
                    have hsubi : i = ⟨s, hsT⟩ := Subtype.ext his
                    subst hsubi
                    have hpre : getTagP' P s ((tl.foldr (fun (i : T) e' =>
                        ((envJointSites P k κ).lens i.1).set e' ((g₂ ∘ eT.symm) i)) e) s) =
                        getTagP' P s (e s) := by
                      have hih := ih hnd_tl; rw [dif_pos hsT, if_neg hi_not] at hih; rw [hih]
                    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (hpre ▸ hok ⟨s, hsT⟩)
                    rw [envJointSites_set_of_some P s _ hp', Function.update_self, dif_pos hsT]; simp
                  · have hset_i : ∀ e₀, ((envJointSites P k κ).lens i.1).set e₀ ((g₂ ∘ eT.symm) i) =
                        Function.update e₀ i.1 _ := fun _ => rfl
                    rw [hset_i, Function.update_of_ne (Ne.symm his), ih hnd_tl]
                    by_cases hsT : s ∈ T
                    · have hne : i ≠ ⟨s, hsT⟩ := fun he => his (congrArg Subtype.val he)
                      simp [hsT, hne.symm]
                    · simp [hsT]
              have hfoldH_pos : ∀ (l : List T') (h : HoleIdx U_R (c × c)),
                  (l.foldr (fun (i : T') h' => ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h).1 = h.1 :=
                fun l h => by
                  induction l with
                  | nil => rfl
                  | cons i tl ih =>
                    simp only [List.foldr_cons, holeSites_lens, holeLens_set]
                    split_ifs <;> exact ih
              have hfoldH_val : ∀ (l : List T') (h : HoleIdx U_R (c × c)), h.1 = ⟨t₁, ht₁⟩ → l.Nodup →
                  ∀ (x : U_R) (hx : x ≠ h.1),
                  (l.foldr (fun (i : T') h' => ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h).2
                    ⟨x, by rw [hfoldH_pos]; exact hx⟩ =
                  if hxm : x ∈ T' then
                    if ⟨x, hxm⟩ ∈ l then g₂ ⟨x, hxm⟩ else h.2 ⟨x, hx⟩
                  else h.2 ⟨x, hx⟩ := fun l h hh hnd x hx => by
                induction l with
                | nil => simp
                | cons i tl ih =>
                  have hnd_tl := (List.nodup_cons.mp hnd).2
                  have hi_not := (List.nodup_cons.mp hnd).1
                  set rest := tl.foldr (fun (i : T') h' => ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h
                  have hrest_pos : rest.1 = h.1 := hfoldH_pos tl h
                  have hne_ih : i.1 ≠ rest.1 := by
                    rw [hrest_pos, hh]; exact fun he => ht1_not (he ▸ i.2)
                  rcases hrest : rest with ⟨rp, rf⟩
                  rw [hrest] at hrest_pos hne_ih
                  subst hrest_pos
                  have hset_val : ∀ (p : U_R) (qf : {y : U_R // y ≠ p} → c × c) (hni : i.1 ≠ p) (hxp : x ≠ p),
                      (((holeSites U_R (c × c)).lens i.1).set ⟨p, qf⟩ (g₂ i)).2
                        ⟨x, by dsimp [holeSites, holeLens]; split_ifs <;> exact hxp⟩ =
                      Function.update qf ⟨i.1, hni⟩ (g₂ i) ⟨x, hxp⟩ := by
                    intro p qf hni hxp
                    dsimp only [holeSites, holeLens]
                    have hd : (if h' : i.1 = p then (⟨p, qf⟩ : HoleIdx U_R (c × c))
                        else ⟨p, Function.update qf ⟨i.1, h'⟩ (g₂ i)⟩) =
                        ⟨p, Function.update qf ⟨i.1, hni⟩ (g₂ i)⟩ := dif_neg hni
                    have hq' : ∀ (a₁ a₂ : HoleIdx U_R (c × c)) (ha : a₁ = a₂)
                        (hx1 : x ≠ a₁.1) (hx2 : x ≠ a₂.1), a₁.2 ⟨x, hx1⟩ = a₂.2 ⟨x, hx2⟩ := by
                      rintro a₁ a₂ rfl hx1 hx2; rfl
                    exact hq' _ _ hd _ _
                  have hq' : ∀ (a₁ a₂ : HoleIdx U_R (c × c)) (ha : a₁ = a₂)
                      (hx1 : x ≠ a₁.1) (hx2 : x ≠ a₂.1), a₁.2 ⟨x, hx1⟩ = a₂.2 ⟨x, hx2⟩ := by
                    rintro a₁ a₂ rfl hx1 hx2; rfl
                  have hstep_eq :
                      (((holeSites U_R (c × c)).lens i.1).set
                        (tl.foldr (fun (i : T') h' => ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h)
                        (g₂ i)) =
                      (((holeSites U_R (c × c)).lens i.1).set ⟨h.1, rf⟩ (g₂ i)) :=
                    congrArg (fun q => ((holeSites U_R (c × c)).lens i.1).set q (g₂ i)) hrest
                  simp only [List.foldr_cons]
                  refine (hq' _ _ hstep_eq
                    (by rw [hstep_eq]; dsimp [holeSites, holeLens]; split_ifs <;> exact hx)
                    (by dsimp [holeSites, holeLens]; split_ifs <;> exact hx)).trans
                    ((hset_val h.1 rf hne_ih hx).trans ?_)
                  by_cases hix : i.1 = x
                  · have hxm : x ∈ T' := hix ▸ i.2
                    have hsubi : i = ⟨x, hxm⟩ := Subtype.ext hix
                    subst hsubi
                    simp [Function.update_self, hxm]
                  · have hne_sub : (⟨x, hx⟩ : {y : U_R // y ≠ h.1}) ≠ ⟨i.1, hne_ih⟩ :=
                      fun he => hix (congrArg Subtype.val he).symm
                    rw [Function.update_of_ne hne_sub]
                    have hrest_val : rf ⟨x, hx⟩ =
                        (tl.foldr (fun (i : T') h' => ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h).2
                          ⟨x, by rw [hfoldH_pos]; exact hx⟩ :=
                      hq' ⟨h.1, rf⟩ _ hrest.symm hx _
                    rw [hrest_val, ih hnd_tl]
                    by_cases hxm : x ∈ T'
                    · have hne : i ≠ ⟨x, hxm⟩ := fun he => hix (congrArg Subtype.val he)
                      simp [hxm, hne.symm]
                    · simp [hxm]
              have hagree_iff_E : ((envJointSites P k κ).lensOn T).set (emb_t h₁) (g₂ ∘ eT.symm) = emb_t h₂ ↔
                  ∀ x : {x : U_R // x ≠ ⟨t₁, ht₁⟩}, x.1 ∉ T' →
                    h₁.1.2 ⟨x.1, by rw [h₁.2]; exact x.2⟩ = h₂.1.2 ⟨x.1, by rw [h₂.2]; exact x.2⟩ := by
                have hcE : ∀ i : T, (((envJointSites P k κ).lens i.1).get (emb_t h₁)).isSome = true := by
                  simp only [SiteFamily.lensOn] at hg1E
                  by_contra hnc; rw [dif_neg hnc] at hg1E; cases hg1E
                have hok1 : ∀ i : T, (getTagP' P i.1 (emb_t h₁ i.1)).isSome = true := fun i => by
                  have := hcE i; rwa [envJointSites_get_eq] at this
                constructor
                · intro hE ⟨⟨s, hsUR⟩, hne⟩ hnsT'
                  have hsT : s ∉ T := fun hm =>
                    hnsT' (by rw [show T' = toT' T from rfl]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                  have h := congrFun hE s
                  simp only [SiteFamily.lensOn, if_pos hcE, SiteFamily.writeOn] at h
                  rw [hfoldE T.attach.toList (emb_t h₁) (Finset.nodup_toList _) hok1 s, dif_neg hsT] at h
                  have hn1 := Finset.disjoint_right.mp hU1R hsUR
                  have hn2 := Finset.disjoint_right.mp hU2R hsUR
                  have hne1 : (⟨s, hsUR⟩ : U_R) ≠ h₁.1.1 := by rw [h₁.2]; exact hne
                  have hne2 : (⟨s, hsUR⟩ : U_R) ≠ h₂.1.1 := by rw [h₂.2]; exact hne
                  simp only [emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hsUR, dif_pos hsUR,
                    dif_neg hne1, dif_neg hne2, Option.some.injEq] at h
                  have htag := slotLab_injective P s h
                  injection htag with hfst hsnd
                  exact Prod.ext hfst hsnd
                · intro hagree
                  simp only [SiteFamily.lensOn, if_pos hcE, SiteFamily.writeOn]
                  funext s
                  rw [hfoldE T.attach.toList (emb_t h₁) (Finset.nodup_toList _) hok1 s]
                  by_cases hsT : s ∈ T
                  · have hsUR : s ∈ U_R := Finset.mem_of_mem_erase (hsub hsT)
                    have hne2 : (⟨s, hsUR⟩ : U_R) ≠ h₂.1.1 := by
                      rw [h₂.2]; exact fun he => (Finset.mem_erase.mp (hsub hsT)).1 (congrArg Subtype.val he)
                    have hn1 : s ∉ U₁ := Finset.disjoint_right.mp hU1R hsUR
                    have hn2 : s ∉ U₂ := Finset.disjoint_right.mp hU2R hsUR
                    simp only [dif_pos hsT, Finset.mem_toList, Finset.mem_attach, ↓reduceIte,
                      emb_t, buildEnv, dif_neg hn1, dif_neg hn2, if_pos hsUR, dif_pos hsUR, dif_neg hne2]
                    have hv : g₂ (eT.symm ⟨s, hsT⟩) = h₂.1.2 ⟨⟨s, hsUR⟩, hne2⟩ :=
                      (hg2val (eT.symm ⟨s, hsT⟩)).symm
                    exact congrArg (fun p => some (slotLab P s (.tagP p.1 p.2))) hv
                  · rw [dif_neg hsT]
                    by_cases hs1 : s ∈ U₁
                    · simp [emb_t, buildEnv, hs1]
                    · by_cases hs2 : s ∈ U₂
                      · simp [emb_t, buildEnv, hs1, hs2]
                      · by_cases hsUR : s ∈ U_R
                        · simp only [emb_t, buildEnv, dif_neg hs1, dif_neg hs2, if_pos hsUR, dif_pos hsUR]
                          by_cases hst : (⟨s, hsUR⟩ : U_R) = ⟨t₁, ht₁⟩
                          · rw [dif_pos (hst.trans h₁.2.symm), dif_pos (hst.trans h₂.2.symm)]
                          · have hne1 : (⟨s, hsUR⟩ : U_R) ≠ h₁.1.1 := by rw [h₁.2]; exact hst
                            have hne2 : (⟨s, hsUR⟩ : U_R) ≠ h₂.1.1 := by rw [h₂.2]; exact hst
                            rw [dif_neg hne1, dif_neg hne2]
                            have hnsT' : (⟨s, hsUR⟩ : U_R) ∉ T' := fun hm => hsT (Finset.mem_filter.mp hm).2
                            exact congrArg (fun p => some (slotLab P s (.tagP p.1 p.2)))
                              (hagree ⟨⟨s, hsUR⟩, hst⟩ hnsT')
                        · simp [emb_t, buildEnv, hs1, hs2, hsUR]
              have hagree_iff_H : ((holeSites U_R (c × c)).lensOn T').set h₁.1 g₂ = h₂.1 ↔
                  ∀ x : {x : U_R // x ≠ ⟨t₁, ht₁⟩}, x.1 ∉ T' →
                    h₁.1.2 ⟨x.1, by rw [h₁.2]; exact x.2⟩ = h₂.1.2 ⟨x.1, by rw [h₂.2]; exact x.2⟩ := by
                have hcH : ∀ i : T', (((holeSites U_R (c × c)).lens i.1).get h₁.1).isSome = true := by
                  simp only [SiteFamily.lensOn] at hg1H
                  by_contra hnc; rw [dif_neg hnc] at hg1H; cases hg1H
                constructor
                · intro hH ⟨x, hne⟩ hnsT'
                  have hne1 : x ≠ h₁.1.1 := by rw [h₁.2]; exact hne
                  have hpos_eq : (((holeSites U_R (c × c)).lensOn T').set h₁.1 g₂).1 = h₁.1.1 := by
                    simp only [SiteFamily.lensOn, if_pos hcH, SiteFamily.writeOn]; exact hfoldH_pos _ _
                  have hne_lhs : x ≠ (((holeSites U_R (c × c)).lensOn T').set h₁.1 g₂).1 := by
                    rw [hpos_eq]; exact hne1
                  have hne_rhs : x ≠ h₂.1.1 := by rw [h₂.2]; exact hne
                  have hv : (T'.attach.toList.foldr (fun (i : T') h' =>
                        ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h₁.1).2
                        ⟨x, by rw [hfoldH_pos]; exact hne1⟩ =
                      h₂.1.2 ⟨x, hne_rhs⟩ := by
                    have hq : ∀ (q₁ q₂ : HoleIdx U_R (c × c)) (hq : q₁ = q₂)
                        (hx1 : x ≠ q₁.1) (hx2 : x ≠ q₂.1), q₁.2 ⟨x, hx1⟩ = q₂.2 ⟨x, hx2⟩ := by
                      rintro q₁ q₂ rfl hx1 hx2; rfl
                    have hH' : T'.attach.toList.foldr (fun (i : T') h' =>
                        ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h₁.1 = h₂.1 := by
                      simp only [SiteFamily.lensOn, SiteFamily.writeOn] at hH
                      rwa [if_pos hcH] at hH
                    exact hq _ _ hH' (by rw [hfoldH_pos]; exact hne1) hne_rhs
                  have hval := hfoldH_val T'.attach.toList h₁.1 h₁.2 (Finset.nodup_toList _) x hne1
                  rw [dif_neg hnsT'] at hval
                  exact hval.symm.trans hv
                · intro hagree
                  simp only [SiteFamily.lensOn, if_pos hcH, SiteFamily.writeOn]
                  have hp : (T'.attach.toList.foldr (fun (i : T') h' =>
                      ((holeSites U_R (c × c)).lens i.1).set h' (g₂ i)) h₁.1).1 = h₂.1.1 := by
                    rw [hfoldH_pos, h₁.2, h₂.2]
                  rcases h₂ with ⟨⟨p2, f2⟩, hp2⟩
                  rcases h₁ with ⟨⟨p1, f1⟩, hp1⟩
                  have hp12 : p1 = p2 := hp1.trans hp2.symm
                  subst hp12
                  have hfp : ∀ (a' : HoleIdx U_R (c × c)) (ha' : a'.1 = p1),
                      (∀ x : {x : U_R // x ≠ p1}, a'.2 ⟨x.1, by rw [ha']; exact x.2⟩ = f2 ⟨x.1, x.2⟩) →
                      a' = ⟨p1, f2⟩ := fun ⟨p', f'⟩ ha' hf' => by
                    cases ha'; congr 1; funext x; exact hf' x
                  refine hfp _ (by rw [hfoldH_pos]) fun ⟨x, hne⟩ => ?_
                  rw [hfoldH_val T'.attach.toList ⟨p1, f1⟩ hp1 (Finset.nodup_toList _) x hne]
                  by_cases hxm : x ∈ T'
                  · simp only [dif_pos hxm, Finset.mem_toList, Finset.mem_attach, ↓reduceIte]
                    exact (hg2val ⟨x, hxm⟩).symm
                  · rw [dif_neg hxm]; exact hagree ⟨x, by rwa [← hp1]⟩ hxm
              rw [TC.Lens.link_of_get hg1E hg2E, TC.Lens.link_of_get hg1H hg2H]
              by_cases hag : ∀ x : {x : U_R // x ≠ ⟨t₁, ht₁⟩}, x.1 ∉ T' →
                  h₁.1.2 ⟨x.1, by rw [h₁.2]; exact x.2⟩ = h₂.1.2 ⟨x.1, by rw [h₂.2]; exact x.2⟩
              · rw [if_pos (hagree_iff_E.mpr hag), if_pos (hagree_iff_H.mpr hag)]
                exact symMat_false_comp_equiv eT.symm g₁ g₂
              · rw [if_neg (mt hagree_iff_E.mp hag), if_neg (mt hagree_iff_H.mp hag)]; rfl
          have hhole_eq : ∑ T' ∈ (Finset.univ.erase (⟨t₁, ht₁⟩ : U_R)).powersetCard (a + 1),
                (holeSites U_R (c × c)).symProjAt false T' h₁.1 h₂.1 =
              ∑ T' ∈ (Finset.univ : Finset U_R).powersetCard (a + 1),
                (holeSites U_R (c × c)).symProjAt false T' h₁.1 h₂.1 := by
            refine Finset.sum_subset (Finset.powersetCard_mono (Finset.erase_subset _ _)) ?_
            intro T' hT' hnot
            have hmem : (⟨t₁, ht₁⟩ : U_R) ∈ T' := by
              by_contra hn; exact hnot (Finset.mem_powersetCard.mpr
                ⟨fun x hx => Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hx), Finset.mem_univ x⟩,
                 (Finset.mem_powersetCard.mp hT').2⟩)
            have hget_none : ((holeSites U_R (c × c)).lensOn T').get h₁.1 = none := by
              simp only [SiteFamily.lensOn]; refine dif_neg fun hc => ?_
              have := hc ⟨⟨t₁, ht₁⟩, hmem⟩
              simp [holeSites_lens, holeLens_get, h₁.2] at this
            change ((holeSites U_R (c × c)).lensOn T').op _ h₁.1 h₂.1 = 0
            rw [TC.Lens.op_apply]; simp [TC.Lens.link, hget_none]
          exact hbij.trans hhole_eq
        have hsec_eq :
            ((envJointSites P k κ).sectorProj false a (R.erase t₁)).submatrix emb_t emb_t =
            ((holeSites U_R (c × c)).sectorProj false a Finset.univ).submatrix Subtype.val Subtype.val := by
          rw [SiteFamily.sectorProj_def, SiteFamily.sectorProj_def]
          rw [show emb_t = fun x => (emb_tE x).1 from rfl]
          rw [nullProj_submatrix_of_block key_t true emb_tE
            ((envJointSites P k κ).Nsym_isHermitian false (a + 1) (R.erase t₁)) hN_blk_t]
          rw [show (fun x => (emb_tE x).1) = emb_t from rfl, hN_sub]
          let emb_h : {h : HoleIdx U_R (c × c) // h.1 = ⟨t₁, ht₁⟩} ≃
              {h : HoleIdx U_R (c × c) // h.1 = ⟨t₁, ht₁⟩} := Equiv.refl _
          exact (nullProj_submatrix_of_block (fun h : HoleIdx U_R (c × c) => h.1) ⟨t₁, ht₁⟩ emb_h
            ((holeSites U_R (c × c)).Nsym_isHermitian false (a + 1) Finset.univ) hhole_blk).symm
        exact (congrFun (congrFun hsec_eq ⟨⟨⟨t₁, ht₁⟩, fR₁⟩, rfl⟩) ⟨⟨⟨t₁, ht₁⟩, fR₂⟩, rfl⟩).trans
          (mul_one _).symm
      · rw [if_neg hw, mul_zero]
        rw [SiteFamily.sectorProj_def]
        refine nullProj_eq_zero_of_block key_w
          ((envJointSites P k κ).Nsym_isHermitian false (a + 1) (R.erase t₁)) hN_blk_w ?_
        intro hkw; apply hw
        have hw1 : w₁.1 = w₂.1 := (tensorPowerEquiv r₁).injective (funext fun i => by
          have hs := (u1Equiv i).2
          have h := congrFun hkw (u1Equiv i).1
          simp only [key_w, if_pos (Finset.mem_union_left U₂ hs), buildEnv, dif_pos hs,
            Option.some.injEq] at h
          have htag := slotLab_injective P _ h
          have : tensorPowerEquiv r₁ w₁.1 (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) =
              tensorPowerEquiv r₁ w₂.1 (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) := by
            injection htag with hfst _
          simpa using this)
        have hw2 : w₁.2 = w₂.2 := (tensorPowerEquiv r₂).injective (funext fun i => by
          have hs := (u2Equiv i).2
          have hn1 := Finset.disjoint_right.mp hU12 hs
          have h := congrFun hkw (u2Equiv i).1
          simp only [key_w, if_pos (Finset.mem_union_right U₁ hs), buildEnv, dif_neg hn1, dif_pos hs,
            Option.some.injEq] at h
          have htag := slotLab_injective P _ h
          have : tensorPowerEquiv r₂ w₁.2 (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) =
              tensorPowerEquiv r₂ w₂.2 (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) := by
            injection htag with hfst _
          simpa using this)
        exact Prod.ext hw1 hw2
    · have hneR : (⟨t₁, hURR ht₁⟩ : R) ≠ ⟨t₂, hURR ht₂⟩ := fun h => ht (congrArg Subtype.val h)
      have hneU : (⟨t₁, ht₁⟩ : U_R) ≠ ⟨t₂, ht₂⟩ := fun h => ht (congrArg Subtype.val h)
      rw [if_neg hneR, SiteFamily.sectorProj_def,
        nullProj_eq_zero_of_block (fun h : HoleIdx U_R (c × c) => h.1)
          ((holeSites U_R (c × c)).Nsym_isHermitian false (a + 1) Finset.univ) hhole_blk hneU,
        zero_mul]
  have hK_sub : ∀ (B : Finset (Fin P.L)), B ⊆ A ∪ J →
      (U₁ ⊆ B ∨ Disjoint U₁ B) → (U₂ ⊆ B ∨ Disjoint U₂ B) →
      (KsetMid P k κ B θ).submatrix embM_raw embM_raw =
        liftFirstCenter U_R c r₁ r₂
          (1 + (θ : ℂ) •
            ((if U₁ ⊆ B then bellSitesLeft c r₁ r₂ else 0) +
             (if U₂ ⊆ B then bellSitesRight c r₁ r₂ else 0)))⁻¹ := by
    intro B hB hU1_d hU2_d
    have hK_blk : ∀ ω₁ ω₂ : MidCfg P k κ, keyM P A J R ω₁ ≠ keyM P A J R ω₂ →
        (1 + (θ : ℂ) • ∑ j ∈ B, LtMid P k κ j) ω₁ ω₂ = 0 := fun ω₁ ω₂ hne => by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.sum_apply, show ω₁ ≠ ω₂ from fun h => hne (h ▸ rfl), ↓reduceIte, zero_add]
      rw [Finset.sum_eq_zero fun j hj => by
        by_contra h0; exact hne (LtMid_preserves_keyM P hAR hJR (hB hj) h0), mul_zero]
    have hpos : (1 + (θ : ℂ) • ∑ j ∈ B, LtMid P k κ j).PosDef := by
      have hLpsd : (∑ j ∈ B, LtMid P k κ j).PosSemidef :=
        Matrix.posSemidef_sum _ fun j _ =>
          weightL_posSemidef (midRegs P k κ) (tagPProjMid P k κ)
            (midTagProjData P k κ).tagP_isHermitian (midTagProjData P k κ).tagP_mul_self
            (midTagProjData P k κ).tagP_commute_op1 j
      exact Matrix.PosDef.one.add_posSemidef (hLpsd.smul (Complex.zero_le_real.mpr hθ0.le))
    have hdet : IsUnit (1 + (θ : ℂ) • ∑ j ∈ B, LtMid P k κ j).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
    rw [KsetMid]
    change (1 + (θ : ℂ) • ∑ j ∈ B, LtMid P k κ j)⁻¹.submatrix
        (fun x => (embM x).1) (fun x => (embM x).1) = _
    rw [inv_submatrix_of_block (keyM P A J R) b embM hdet hK_blk]
    have hmat_eq : (1 + (θ : ℂ) • ∑ j ∈ B, LtMid P k κ j).submatrix embM_raw embM_raw =
        liftFirstCenter U_R c r₁ r₂
          (1 + (θ : ℂ) •
            ((if U₁ ⊆ B then bellSitesLeft c r₁ r₂ else 0) +
             (if U₂ ⊆ B then bellSitesRight c r₁ r₂ else 0))) := by
      have hLt_entry : ∀ (j : Fin P.L) (y₁ y₂ : FullIdx U_R (c × c) × (E₁ × E₂)),
          j ∈ B →
          LtMid P k κ j (embM_raw y₁) (embM_raw y₂) =
            if hs1 : j ∈ U₁ then
              if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.2 = y₂.2.2 then
                (Fintype.card c : ℂ)⁻¹ *
                  (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                    siteOp r₁ (u1Equiv.symm ⟨j, hs1⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                  (y₁.1.1.1, y₁.2.1) (y₂.1.1.1, y₂.2.1)
              else 0
            else if hs2 : j ∈ U₂ then
              if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.1 = y₂.2.1 then
                (Fintype.card c : ℂ)⁻¹ *
                  (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                    siteOp r₂ (u2Equiv.symm ⟨j, hs2⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                  (y₁.1.1.1, y₁.2.2) (y₂.1.1.1, y₂.2.2)
              else 0
            else 0 := by
        have hin_get : ∀ (j : Fin P.L) (d i₀ : c),
            (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get
              (some (slotLab P j (.tagP d i₀))) = some d :=
          fun j d i₀ => by cases hpat : P.pattern j <;>
            simp [slotLab, hpat, TC.HasData.inField, TC.Lens.option, TC.Lens.sum, LC.Lab1.inLens]
        have hin_set : ∀ (j : Fin P.L) (d d' i₀ : c),
            (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.set
              (some (slotLab P j (.tagP d i₀))) d' =
              some (slotLab P j (.tagP d' i₀)) :=
          fun j d d' i₀ => by cases hpat : P.pattern j <;>
            simp [slotLab, hpat, TC.HasData.inField, TC.Lens.option, TC.Lens.sum, LC.Lab1.inLens]
        have hbell_eval : ∀ (j : Fin P.L) (y₁ y₂ : FullIdx U_R (c × c) × (E₁ × E₂)) (d₁ d₂ i₀ : c),
            (embM_raw y₁).2.2 j = some (slotLab P j (.tagP d₁ i₀)) →
            (embM_raw y₂).2.2 j = some (slotLab P j (.tagP d₂ i₀)) →
            ((midRegs P k κ).bellAt .ref (Ireg j)) (embM_raw y₁) (embM_raw y₂) =
              if y₁.1.1.2 = y₂.1.1.2 ∧
                  Function.update (embM_raw y₁).2.2 j (some (slotLab P j (.tagP d₂ i₀))) = (embM_raw y₂).2.2 ∧
                  y₁.1.1.1 = d₁ ∧ y₂.1.1.1 = d₂
              then (Fintype.card c : ℂ)⁻¹ else 0 := by
          intro j y₁ y₂ d₁ d₂ i₀ hj1 hj2
          rw [TC.Regs.bellAt, TC.Regs.op2_apply]
          have hg1 : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).get (embM_raw y₁) =
              some (y₁.1.1.1, d₁) := by
            have h1 : ((midRegs P k κ).lens .ref).get (embM_raw y₁) = some y₁.1.1.1 := rfl
            have h2 : ((midRegs P k κ).lens (Ireg j)).get (embM_raw y₁) = some d₁ := by
              change (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get ((embM_raw y₁).2.2 j) = some d₁
              rw [hj1, hin_get]
            simp only [TC.Lens.pair, h1, h2]; rfl
          have hg2 : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).get (embM_raw y₂) =
              some (y₂.1.1.1, d₂) := by
            have h1 : ((midRegs P k κ).lens .ref).get (embM_raw y₂) = some y₂.1.1.1 := rfl
            have h2 : ((midRegs P k κ).lens (Ireg j)).get (embM_raw y₂) = some d₂ := by
              change (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get ((embM_raw y₂).2.2 j) = some d₂
              rw [hj2, hin_get]
            simp only [TC.Lens.pair, h1, h2]; rfl
          rw [TC.Lens.link_of_get hg1 hg2]
          have hset_pair : (((midRegs P k κ).lens .ref).pair ((midRegs P k κ).lens (Ireg j))).set
              (embM_raw y₁) (y₂.1.1.1, d₂) =
              ((y₁.1.1.2, b.out), ((b.ref2.1, (y₂.1.1.1, b.ref2.2)),
                Function.update (embM_raw y₁).2.2 j (some (slotLab P j (.tagP d₂ i₀))))) := by
            have h1 : ((midRegs P k κ).lens .ref).get (embM_raw y₁) = some y₁.1.1.1 := rfl
            have h2 : ((midRegs P k κ).lens (Ireg j)).get (embM_raw y₁) = some d₁ := by
              change (TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.get ((embM_raw y₁).2.2 j) = some d₁
              rw [hj1, hin_get]
            simp only [TC.Lens.pair, h1, h2, Option.isSome_some, and_self, ↓reduceIte]
            show ((y₁.1.1.2, b.out), ((b.ref2.1, (y₂.1.1.1, b.ref2.2)),
              Function.update (embM_raw y₁).2.2 j
                ((TC.HasData.inField (Lab := LC.Lab1 k κ ⊕ LC.Lab1 k κ) (k := k)).option.set ((embM_raw y₁).2.2 j) d₂))) = _
            rw [hj1, hin_set]
          rw [hset_pair]
          have heq_iff : (((y₁.1.1.2, b.out), ((b.ref2.1, (y₂.1.1.1, b.ref2.2)),
              Function.update (embM_raw y₁).2.2 j (some (slotLab P j (.tagP d₂ i₀))))) = embM_raw y₂) ↔
              y₁.1.1.2 = y₂.1.1.2 ∧
              Function.update (embM_raw y₁).2.2 j (some (slotLab P j (.tagP d₂ i₀))) = (embM_raw y₂).2.2 := by
            constructor
            · intro h; exact ⟨congrArg (fun ω => ω.1.1) h, congrArg (fun ω => ω.2.2) h⟩
            · rintro ⟨hi, henv⟩
              exact Prod.ext (Prod.ext hi rfl) (Prod.ext rfl henv)
          by_cases h1 : y₁.1.1.2 = y₂.1.1.2 ∧
              Function.update (embM_raw y₁).2.2 j (some (slotLab P j (.tagP d₂ i₀))) = (embM_raw y₂).2.2
          · rw [if_pos (heq_iff.mpr h1)]; dsimp only [Option.elim]
            rw [LC.bellProj_apply]
            by_cases h2 : y₁.1.1.1 = d₁ ∧ y₂.1.1.1 = d₂
            · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩]
            · rw [if_neg h2, if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
          · rw [if_neg (mt heq_iff.mp h1), if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]; rfl
        rintro j ⟨⟨⟨r₁', i₁'⟩, f₁⟩, ⟨w1₁, w2₁⟩⟩ ⟨⟨⟨r₂', i₂'⟩, f₂⟩, ⟨w1₂, w2₂⟩⟩ hjB
        rw [LtMid_apply_of_ne]
        by_cases hs1 : j ∈ U₁
        · rw [dif_pos hs1]
          have htag : isSlotTagP P j (buildEnv (fun s => if hs : s ∈ U_R then some (f₁ ⟨s, hs⟩) else none) (w1₁, w2₁) j) = true :=
            (isSome_getTagP'_iff P j _).mp
              ((hbuild_tag (fun s => if hs : s ∈ U_R then some (f₁ ⟨s, hs⟩) else none) (w1₁, w2₁) j).1 hs1)
          rw [if_pos htag]
          have hj1 : (embM_raw ⟨⟨⟨r₁', i₁'⟩, f₁⟩, ⟨w1₁, w2₁⟩⟩).2.2 j =
              some (slotLab P j (.tagP (tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨j, hs1⟩)) (b.outLegs j))) := by
            simp [embM_raw, buildEnv, hs1]
          have hj2 : (embM_raw ⟨⟨⟨r₂', i₂'⟩, f₂⟩, ⟨w1₂, w2₂⟩⟩).2.2 j =
              some (slotLab P j (.tagP (tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨j, hs1⟩)) (b.outLegs j))) := by
            simp [embM_raw, buildEnv, hs1]
          rw [hbell_eval j ⟨⟨⟨r₁', i₁'⟩, f₁⟩, ⟨w1₁, w2₁⟩⟩ ⟨⟨⟨r₂', i₂'⟩, f₂⟩, ⟨w1₂, w2₂⟩⟩
            (tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨j, hs1⟩))
            (tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨j, hs1⟩)) (b.outLegs j) hj1 hj2]
          have hupd_iff : Function.update (embM_raw ⟨⟨⟨r₁', i₁'⟩, f₁⟩, ⟨w1₁, w2₁⟩⟩).2.2 j
                (some (slotLab P j (.tagP (tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨j, hs1⟩)) (b.outLegs j)))) =
                (embM_raw ⟨⟨⟨r₂', i₂'⟩, f₂⟩, ⟨w1₂, w2₂⟩⟩).2.2 ↔
              f₁ = f₂ ∧ w2₁ = w2₂ ∧
              ∀ s : Fin r₁, s ≠ u1Equiv.symm ⟨j, hs1⟩ →
                tensorPowerEquiv r₁ w1₁ s = tensorPowerEquiv r₁ w1₂ s := by
            constructor
            · intro hupd
              have hf : f₁ = f₂ := funext fun ⟨s, hs⟩ => by
                have hsj : s ≠ j := fun he => Finset.disjoint_left.mp hU1R hs1 (he ▸ hs)
                have h := congrFun hupd s
                have hn1 := Finset.disjoint_right.mp hU1R hs
                have hn2 := Finset.disjoint_right.mp hU2R hs
                simp only [Function.update_of_ne hsj, embM_raw, buildEnv, dif_neg hn1, dif_neg hn2,
                  if_pos hs, dif_pos hs, Option.some.injEq] at h
                have := slotLab_injective P s h; injection this with hfst hsnd; exact Prod.ext hfst hsnd
              have hw2 : w2₁ = w2₂ := (tensorPowerEquiv r₂).injective (funext fun i => by
                have hs := (u2Equiv i).2
                have hsj : (u2Equiv i).1 ≠ j := fun he => Finset.disjoint_left.mp hU12 hs1 (he ▸ hs)
                have hn1 := Finset.disjoint_right.mp hU12 hs
                have h := congrFun hupd (u2Equiv i).1
                simp only [Function.update_of_ne hsj, embM_raw, buildEnv, dif_neg hn1, dif_pos hs,
                  Option.some.injEq] at h
                have := slotLab_injective P _ h
                have : tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) =
                    tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨(u2Equiv i).1, hs⟩) := by
                  injection this with hfst _
                simpa using this)
              have hw1 : ∀ s : Fin r₁, s ≠ u1Equiv.symm ⟨j, hs1⟩ →
                  tensorPowerEquiv r₁ w1₁ s = tensorPowerEquiv r₁ w1₂ s := fun s hsne => by
                have hs := (u1Equiv s).2
                have hsj : (u1Equiv s).1 ≠ j := fun he => hsne (by
                  have : u1Equiv s = ⟨j, hs1⟩ := Subtype.ext he
                  rw [← this, Equiv.symm_apply_apply])
                have h := congrFun hupd (u1Equiv s).1
                simp only [Function.update_of_ne hsj, embM_raw, buildEnv, dif_pos hs,
                  Option.some.injEq] at h
                have := slotLab_injective P _ h
                have : tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨(u1Equiv s).1, hs⟩) =
                    tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨(u1Equiv s).1, hs⟩) := by
                  injection this with hfst _
                simpa using this
              exact ⟨hf, hw2, hw1⟩
            · rintro ⟨hf, hw2, hw1⟩; subst hf; subst hw2
              funext s
              by_cases hsj : s = j
              · subst hsj; rw [Function.update_self, hj2]
              · rw [Function.update_of_ne hsj]; dsimp only [embM_raw, buildEnv]
                by_cases h1 : s ∈ U₁
                · simp only [dif_pos h1, Option.some.injEq]
                  have hsne : u1Equiv.symm ⟨s, h1⟩ ≠ u1Equiv.symm ⟨j, hs1⟩ := fun he =>
                    hsj (congrArg Subtype.val (u1Equiv.symm.injective he))
                  rw [hw1 _ hsne]
                · simp [h1]
          simp only [hupd_iff, Matrix.kroneckerMap_apply, Matrix.single_apply, true_and, siteOp_apply]
          by_cases hc : i₁' = i₂' ∧ f₁ = f₂ ∧ w2₁ = w2₂
          · rw [if_pos hc]
            by_cases h1 : (∀ s, s ≠ u1Equiv.symm ⟨j, hs1⟩ → tensorPowerEquiv r₁ w1₁ s = tensorPowerEquiv r₁ w1₂ s) ∧
                r₁' = tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨j, hs1⟩) ∧
                r₂' = tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨j, hs1⟩)
            · simp [hc, h1]
            · rw [if_neg (fun h => h1 ⟨h.2.1.2.2, h.2.2.1, h.2.2.2⟩)]
              by_cases hs : ∀ s, s ≠ u1Equiv.symm ⟨j, hs1⟩ → tensorPowerEquiv r₁ w1₁ s = tensorPowerEquiv r₁ w1₂ s
              · have hnr : ¬ (r₁' = tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨j, hs1⟩) ∧
                    r₂' = tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨j, hs1⟩)) := fun h => h1 ⟨hs, h⟩
                simp [hs, hnr]
              · simp [hs]
          · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1.1, h.2.1.2.1⟩)]
        · rw [dif_neg hs1]
          by_cases hs2 : j ∈ U₂
          · rw [dif_pos hs2]
            have htag : isSlotTagP P j (buildEnv (fun s => if hs : s ∈ U_R then some (f₁ ⟨s, hs⟩) else none) (w1₁, w2₁) j) = true :=
              (isSome_getTagP'_iff P j _).mp
                ((hbuild_tag (fun s => if hs : s ∈ U_R then some (f₁ ⟨s, hs⟩) else none) (w1₁, w2₁) j).2.1 hs2)
            rw [if_pos htag]
            have hjn1 : j ∉ U₁ := Finset.disjoint_right.mp hU12 hs2
            have hj1 : (embM_raw ⟨⟨⟨r₁', i₁'⟩, f₁⟩, ⟨w1₁, w2₁⟩⟩).2.2 j =
                some (slotLab P j (.tagP (tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨j, hs2⟩)) (b.outLegs j))) := by
              simp [embM_raw, buildEnv, hjn1, hs2]
            have hj2 : (embM_raw ⟨⟨⟨r₂', i₂'⟩, f₂⟩, ⟨w1₂, w2₂⟩⟩).2.2 j =
                some (slotLab P j (.tagP (tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨j, hs2⟩)) (b.outLegs j))) := by
              simp [embM_raw, buildEnv, hjn1, hs2]
            rw [hbell_eval j ⟨⟨⟨r₁', i₁'⟩, f₁⟩, ⟨w1₁, w2₁⟩⟩ ⟨⟨⟨r₂', i₂'⟩, f₂⟩, ⟨w1₂, w2₂⟩⟩
              (tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨j, hs2⟩))
              (tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨j, hs2⟩)) (b.outLegs j) hj1 hj2]
            have hupd_iff : Function.update (embM_raw ⟨⟨⟨r₁', i₁'⟩, f₁⟩, ⟨w1₁, w2₁⟩⟩).2.2 j
                  (some (slotLab P j (.tagP (tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨j, hs2⟩)) (b.outLegs j)))) =
                  (embM_raw ⟨⟨⟨r₂', i₂'⟩, f₂⟩, ⟨w1₂, w2₂⟩⟩).2.2 ↔
                f₁ = f₂ ∧ w1₁ = w1₂ ∧
                ∀ s : Fin r₂, s ≠ u2Equiv.symm ⟨j, hs2⟩ →
                  tensorPowerEquiv r₂ w2₁ s = tensorPowerEquiv r₂ w2₂ s := by
              constructor
              · intro hupd
                have hf : f₁ = f₂ := funext fun ⟨s, hs⟩ => by
                  have hsj : s ≠ j := fun he => Finset.disjoint_left.mp hU2R hs2 (he ▸ hs)
                  have h := congrFun hupd s
                  have hn1 := Finset.disjoint_right.mp hU1R hs
                  have hn2 := Finset.disjoint_right.mp hU2R hs
                  simp only [Function.update_of_ne hsj, embM_raw, buildEnv, dif_neg hn1, dif_neg hn2,
                    if_pos hs, dif_pos hs, Option.some.injEq] at h
                  have := slotLab_injective P s h; injection this with hfst hsnd; exact Prod.ext hfst hsnd
                have hw1 : w1₁ = w1₂ := (tensorPowerEquiv r₁).injective (funext fun i => by
                  have hs := (u1Equiv i).2
                  have hsj : (u1Equiv i).1 ≠ j := fun he => Finset.disjoint_left.mp hU12 hs (he ▸ hs2)
                  have h := congrFun hupd (u1Equiv i).1
                  simp only [Function.update_of_ne hsj, embM_raw, buildEnv, dif_pos hs,
                    Option.some.injEq] at h
                  have := slotLab_injective P _ h
                  have : tensorPowerEquiv r₁ w1₁ (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) =
                      tensorPowerEquiv r₁ w1₂ (u1Equiv.symm ⟨(u1Equiv i).1, hs⟩) := by
                    injection this with hfst _
                  simpa using this)
                have hw2 : ∀ s : Fin r₂, s ≠ u2Equiv.symm ⟨j, hs2⟩ →
                    tensorPowerEquiv r₂ w2₁ s = tensorPowerEquiv r₂ w2₂ s := fun s hsne => by
                  have hs := (u2Equiv s).2
                  have hn1 := Finset.disjoint_right.mp hU12 hs
                  have hsj : (u2Equiv s).1 ≠ j := fun he => hsne (by
                    have : u2Equiv s = ⟨j, hs2⟩ := Subtype.ext he
                    rw [← this, Equiv.symm_apply_apply])
                  have h := congrFun hupd (u2Equiv s).1
                  simp only [Function.update_of_ne hsj, embM_raw, buildEnv, dif_neg hn1, dif_pos hs,
                    Option.some.injEq] at h
                  have := slotLab_injective P _ h
                  have : tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨(u2Equiv s).1, hs⟩) =
                      tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨(u2Equiv s).1, hs⟩) := by
                    injection this with hfst _
                  simpa using this
                exact ⟨hf, hw1, hw2⟩
              · rintro ⟨hf, hw1, hw2⟩; subst hf; subst hw1
                funext s
                by_cases hsj : s = j
                · subst hsj; rw [Function.update_self, hj2]
                · rw [Function.update_of_ne hsj]; dsimp only [embM_raw, buildEnv]
                  by_cases h1 : s ∈ U₁
                  · simp [h1]
                  · by_cases h2 : s ∈ U₂
                    · simp only [dif_neg h1, dif_pos h2, Option.some.injEq]
                      have hsne : u2Equiv.symm ⟨s, h2⟩ ≠ u2Equiv.symm ⟨j, hs2⟩ := fun he =>
                        hsj (congrArg Subtype.val (u2Equiv.symm.injective he))
                      rw [hw2 _ hsne]
                    · simp [h1, h2]
            simp only [hupd_iff, Matrix.kroneckerMap_apply, Matrix.single_apply, true_and, siteOp_apply]
            by_cases hc : i₁' = i₂' ∧ f₁ = f₂ ∧ w1₁ = w1₂
            · rw [if_pos hc]
              by_cases h1 : (∀ s, s ≠ u2Equiv.symm ⟨j, hs2⟩ → tensorPowerEquiv r₂ w2₁ s = tensorPowerEquiv r₂ w2₂ s) ∧
                  r₁' = tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨j, hs2⟩) ∧
                  r₂' = tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨j, hs2⟩)
              · simp [hc, h1]
              · rw [if_neg (fun h => h1 ⟨h.2.1.2.2, h.2.2.1, h.2.2.2⟩)]
                by_cases hs : ∀ s, s ≠ u2Equiv.symm ⟨j, hs2⟩ → tensorPowerEquiv r₂ w2₁ s = tensorPowerEquiv r₂ w2₂ s
                · have hnr : ¬ (r₁' = tensorPowerEquiv r₂ w2₁ (u2Equiv.symm ⟨j, hs2⟩) ∧
                      r₂' = tensorPowerEquiv r₂ w2₂ (u2Equiv.symm ⟨j, hs2⟩)) := fun h => h1 ⟨hs, h⟩
                  simp [hs, hnr]
                · simp [hs]
            · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1.1, h.2.1.2.1⟩)]
          · rw [dif_neg hs2]
            have hnf : isSlotTagP P j (buildEnv (fun s => if hs : s ∈ U_R then some (f₁ ⟨s, hs⟩) else none) (w1₁, w2₁) j) = false := by
              rcases Finset.mem_union.mp (hB hjB) with hjA | hjJ
              · have hb := (hbuild_tag (fun s => if hs : s ∈ U_R then some (f₁ ⟨s, hs⟩) else none)
                  (w1₁, w2₁) j).2.2.1 (Finset.mem_sdiff.mpr ⟨hjA, hs1⟩)
                rw [hb.1, hb.2]
              · have hb := (hbuild_tag (fun s => if hs : s ∈ U_R then some (f₁ ⟨s, hs⟩) else none)
                  (w1₁, w2₁) j).2.2.2.1 (Finset.mem_sdiff.mpr ⟨hjJ, hs2⟩)
                rw [hb.1, hb.2]
            rw [if_neg (by dsimp only [embM_raw]; simp [hnf])]
      have hbell_entry : ∀ (m : ℕ) (a₁ a₂ : c) (w₁ w₂ : TensorPower c m),
          bellSites (c := c) m (a₁, w₁) (a₂, w₂) =
            ∑ t : Fin m, (Fintype.card c : ℂ)⁻¹ *
              (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ siteOp m t (Matrix.single a₁ a₂ (1 : ℂ))) (a₁, w₁) (a₂, w₂) := by
        intro m a₁ a₂ w₁ w₂
        simp only [bellSites, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, siteSum,
          kronecker_sum_right', Matrix.kroneckerMap_apply, Matrix.single_apply, Finset.mul_sum]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₂]
          · simp
          · intro j _ hj; simp [hj]
          · intro hm; exact absurd (Finset.mem_univ a₂) hm
        · intro i _ hi; simp [hi]
        · intro hm; exact absurd (Finset.mem_univ a₁) hm
      have hsum_L : ∀ (y₁ y₂ : FullIdx U_R (c × c) × (E₁ × E₂)),
          (∑ j ∈ B, LtMid P k κ j (embM_raw y₁) (embM_raw y₂)) =
            liftFirstCenter U_R c r₁ r₂
              ((if U₁ ⊆ B then bellSitesLeft c r₁ r₂ else 0) +
               (if U₂ ⊆ B then bellSitesRight c r₁ r₂ else 0)) y₁ y₂ := by
        intro y₁ y₂
        rw [Finset.sum_congr rfl fun j hj => hLt_entry j y₁ y₂ hj]
        have hsplit : ∑ j ∈ B,
            (if hs1 : j ∈ U₁ then
              if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.2 = y₂.2.2 then
                (Fintype.card c : ℂ)⁻¹ *
                  (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                    siteOp r₁ (u1Equiv.symm ⟨j, hs1⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                  (y₁.1.1.1, y₁.2.1) (y₂.1.1.1, y₂.2.1)
              else 0
            else if hs2 : j ∈ U₂ then
              if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.1 = y₂.2.1 then
                (Fintype.card c : ℂ)⁻¹ *
                  (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                    siteOp r₂ (u2Equiv.symm ⟨j, hs2⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                  (y₁.1.1.1, y₁.2.2) (y₂.1.1.1, y₂.2.2)
              else 0
            else 0) =
            (∑ j ∈ B ∩ U₁, if hs1 : j ∈ U₁ then
              if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.2 = y₂.2.2 then
                (Fintype.card c : ℂ)⁻¹ *
                  (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                    siteOp r₁ (u1Equiv.symm ⟨j, hs1⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                  (y₁.1.1.1, y₁.2.1) (y₂.1.1.1, y₂.2.1)
              else 0 else 0) +
            (∑ j ∈ B ∩ U₂, if hs2 : j ∈ U₂ then
              if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.1 = y₂.2.1 then
                (Fintype.card c : ℂ)⁻¹ *
                  (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                    siteOp r₂ (u2Equiv.symm ⟨j, hs2⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                  (y₁.1.1.1, y₁.2.2) (y₂.1.1.1, y₂.2.2)
              else 0 else 0) := by
          rw [← Finset.sum_inter_add_sum_diff B U₁]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => by
              rw [dif_pos (Finset.mem_inter.mp hj).2, dif_pos (Finset.mem_inter.mp hj).2]
          · rw [← Finset.sum_inter_add_sum_diff (B \ U₁) U₂]
            have hz : ∑ j ∈ (B \ U₁) \ U₂,
                (if hs1 : j ∈ U₁ then
                  if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.2 = y₂.2.2 then
                    (Fintype.card c : ℂ)⁻¹ *
                      (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                        siteOp r₁ (u1Equiv.symm ⟨j, hs1⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                      (y₁.1.1.1, y₁.2.1) (y₂.1.1.1, y₂.2.1)
                  else 0
                else if hs2 : j ∈ U₂ then
                  if y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2 ∧ y₁.2.1 = y₂.2.1 then
                    (Fintype.card c : ℂ)⁻¹ *
                      (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ) ⊗ₖ
                        siteOp r₂ (u2Equiv.symm ⟨j, hs2⟩) (Matrix.single y₁.1.1.1 y₂.1.1.1 (1 : ℂ)))
                      (y₁.1.1.1, y₁.2.2) (y₂.1.1.1, y₂.2.2)
                  else 0
                else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have h1 : j ∉ U₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
                have h2 : j ∉ U₂ := (Finset.mem_sdiff.mp hj).2
                simp [h1, h2]
            rw [hz, add_zero]
            have heq_set : (B \ U₁) ∩ U₂ = B ∩ U₂ := by
              ext j; simp only [Finset.mem_inter, Finset.mem_sdiff]
              exact ⟨fun ⟨⟨hb, _⟩, h2⟩ => ⟨hb, h2⟩, fun ⟨hb, h2⟩ => ⟨⟨hb, Finset.disjoint_right.mp hU12 h2⟩, h2⟩⟩
            rw [heq_set]
            refine Finset.sum_congr rfl fun j hj => by
              have h2 := (Finset.mem_inter.mp hj).2
              simp [Finset.disjoint_right.mp hU12 h2, h2]
        rw [hsplit]
        simp only [liftFirstCenter, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.add_apply,
          Matrix.one_apply, add_mul]
        congr 1
        · by_cases h1 : U₁ ⊆ B
          · rw [if_pos h1, Finset.inter_eq_right.mpr h1]
            simp only [bellSitesLeft, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, hbell_entry]
            by_cases h12 : y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2
            · by_cases h22 : y₁.2.2 = y₂.2.2
              · simp only [h12.1, h12.2, h22, and_self, ↓reduceIte, mul_one]
                rw [← Finset.sum_coe_sort U₁, ← Equiv.sum_comp u1Equiv]
                refine Finset.sum_congr rfl fun t _ => by simp [(u1Equiv t).2]
              · simp only [h12.1, h12.2, h22, and_false, ↓reduceIte, mul_zero, zero_mul]
                refine Finset.sum_eq_zero fun j hj => by rw [dif_pos hj]
            · simp only [h12, ↓reduceIte, mul_zero]
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [dif_pos hj, if_neg (by rintro ⟨h1, h2, _⟩; exact h12 ⟨h1, h2⟩)]
          · rcases hU1_d with hsub1 | hdisj1
            · exact absurd hsub1 h1
            · rw [if_neg h1, Matrix.zero_apply, zero_mul,
                Finset.disjoint_iff_inter_eq_empty.mp hdisj1.symm, Finset.sum_empty]
        · by_cases h2 : U₂ ⊆ B
          · rw [if_pos h2, Finset.inter_eq_right.mpr h2]
            simp only [bellSitesRight, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Prod.mk.injEq, hbell_entry]
            by_cases h12 : y₁.1.1.2 = y₂.1.1.2 ∧ y₁.1.2 = y₂.1.2
            · by_cases h21 : y₁.2.1 = y₂.2.1
              · simp only [h12.1, h12.2, h21, and_self, ↓reduceIte, mul_one]
                rw [← Finset.sum_coe_sort U₂, ← Equiv.sum_comp u2Equiv]
                refine Finset.sum_congr rfl fun t _ => by simp [(u2Equiv t).2]
              · simp only [h12.1, h12.2, h21, and_false, ↓reduceIte, mul_zero, zero_mul]
                refine Finset.sum_eq_zero fun j hj => by rw [dif_pos hj]
            · simp only [h12, ↓reduceIte, mul_zero]
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [dif_pos hj, if_neg (by rintro ⟨h1, h2, _⟩; exact h12 ⟨h1, h2⟩)]
          · rcases hU2_d with hsub2 | hdisj2
            · exact absurd hsub2 h2
            · rw [if_neg h2, Matrix.zero_apply, zero_mul,
                Finset.disjoint_iff_inter_eq_empty.mp hdisj2.symm, Finset.sum_empty]
      ext y₁ y₂
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.sum_apply, hsum_L y₁ y₂, liftFirstCenter, Matrix.kroneckerMap_apply]
      have hinj : embM_raw y₁ = embM_raw y₂ ↔
          (y₁.1.1.1, y₁.2) = (y₂.1.1.1, y₂.2) ∧ (y₁.1.1.2, y₁.1.2) = (y₂.1.1.2, y₂.1.2) := by
        constructor
        · intro h; have := hembM_inj h; subst this; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨ha, hb⟩ := Prod.mk.inj h1
          obtain ⟨hc, hd⟩ := Prod.mk.inj h2
          cases y₁ with | mk f₁ w₁ =>
          cases y₂ with | mk f₂ w₂ =>
          cases f₁ with | mk p₁ g₁ =>
          cases f₂ with | mk p₂ g₂ =>
          cases p₁; cases p₂; dsimp at ha hb hc hd; subst ha hb hc hd; rfl
      by_cases h1 : (y₁.1.1.2, y₁.1.2) = (y₂.1.1.2, y₂.1.2)
      · by_cases h2 : (y₁.1.1.1, y₁.2) = (y₂.1.1.1, y₂.2)
        · simp [hinj.mpr ⟨h2, h1⟩, h1, h2]
        · simp [mt hinj.mp (fun h => h2 h.1), h1, h2]
      · simp [mt hinj.mp (fun h => h1 h.2), h1]
    rw [show (fun x => (embM x).1) = embM_raw from rfl, hmat_eq]
    set MB : CMatrix (c × (TensorPower c r₁ × TensorPower c r₂)) :=
      1 + (θ : ℂ) •
        ((if U₁ ⊆ B then bellSitesLeft c r₁ r₂ else 0) +
         (if U₂ ⊆ B then bellSitesRight c r₁ r₂ else 0))
    have hpos_s : MB.PosDef := by
      have hL : (bellSitesLeft c r₁ r₂).PosSemidef := by
        rw [bellSitesLeft]
        exact ((bellSites_posSemidef c r₁).kronecker Matrix.PosSemidef.one).submatrix _
      have hR : (bellSitesRight c r₁ r₂).PosSemidef := by
        rw [bellSitesRight]
        exact ((bellSites_posSemidef c r₂).kronecker Matrix.PosSemidef.one).submatrix _
      have hs1 : (if U₁ ⊆ B then bellSitesLeft c r₁ r₂ else 0).PosSemidef := by
        split_ifs; exact hL; exact Matrix.PosSemidef.zero
      have hs2 : (if U₂ ⊆ B then bellSitesRight c r₁ r₂ else 0).PosSemidef := by
        split_ifs; exact hR; exact Matrix.PosSemidef.zero
      exact Matrix.PosDef.one.add_posSemidef ((hs1.add hs2).smul (Complex.zero_le_real.mpr hθ0.le))
    have hdet_s : IsUnit MB.det := (Matrix.isUnit_iff_isUnit_det MB).mp hpos_s.isUnit
    convert inv_liftFirstCenter (ι := U_R) (c := c) (M := MB) hdet_s
  have hΔ_eq : (ΔMid P k κ A J θ).submatrix embM_raw embM_raw =
      liftFirstCenter U_R c r₁ r₂ (bellRes2Diff c r₁ r₂ θ) := by
    have hU2_notA : ¬ (U₂ ⊆ A) ∨ U₂ = ∅ := by
      by_cases he : U₂ = ∅
      · exact Or.inr he
      · left; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
        exact fun h => Finset.disjoint_left.mp hAJ (h hx) (hU2J hx)
    have hbell_zero : bellSitesRight c r₁ 0 = 0 := by
      simp [bellSitesRight, bellSites, siteSum]
    have hA_term : (if U₁ ⊆ A then bellSitesLeft c r₁ r₂ else 0) +
        (if U₂ ⊆ A then bellSitesRight c r₁ r₂ else 0) = bellSitesLeft c r₁ r₂ := by
      rw [if_pos hU1A]
      rcases hU2_notA with hnot | he
      · rw [if_neg hnot, add_zero]
      · split_ifs
        · have hr2_zero : r₂ = 0 := Finset.card_eq_zero.mpr he
          rw [hr2_zero, hbell_zero, add_zero]
        · rw [add_zero]
    have hAJ_term : (if U₁ ⊆ A ∪ J then bellSitesLeft c r₁ r₂ else 0) +
        (if U₂ ⊆ A ∪ J then bellSitesRight c r₁ r₂ else 0) =
        bellSitesLeft c r₁ r₂ + bellSitesRight c r₁ r₂ := by
      rw [if_pos (hU1A.trans Finset.subset_union_left),
        if_pos (hU2J.trans Finset.subset_union_right)]
    have h1 := hK_sub A Finset.subset_union_left (Or.inl hU1A) (Or.inr (Disjoint.mono_left hU2J hAJ.symm))
    have h2 := hK_sub (A ∪ J) subset_rfl
      (Or.inl (hU1A.trans Finset.subset_union_left)) (Or.inl (hU2J.trans Finset.subset_union_right))
    rw [hA_term] at h1; rw [hAJ_term] at h2
    ext y₁ y₂
    have he1 := congrFun (congrFun h1 y₁) y₂
    have he2 := congrFun (congrFun h2 y₁) y₂
    simp only [ΔMid, Matrix.submatrix_apply, Matrix.sub_apply] at he1 he2 ⊢
    rw [he1, he2]
    simp only [liftFirstCenter, bellRes2Diff, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.sub_apply, sub_mul]
  have hΔU_eq : (ΔMid P k κ U₁ U₂ θ).submatrix embM_raw embM_raw =
      liftFirstCenter U_R c r₁ r₂ (bellRes2Diff c r₁ r₂ θ) := by
    have hU2_notU1 : ¬ (U₂ ⊆ U₁) ∨ U₂ = ∅ := by
      by_cases he : U₂ = ∅
      · exact Or.inr he
      · left; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
        exact fun h => Finset.disjoint_left.mp hU12 (h hx) hx
    have hbell_zero : bellSitesRight c r₁ 0 = 0 := by
      simp [bellSitesRight, bellSites, siteSum]
    have h1_term : (if U₁ ⊆ U₁ then bellSitesLeft c r₁ r₂ else 0) +
        (if U₂ ⊆ U₁ then bellSitesRight c r₁ r₂ else 0) = bellSitesLeft c r₁ r₂ := by
      rw [if_pos subset_rfl]
      rcases hU2_notU1 with hnot | he
      · rw [if_neg hnot, add_zero]
      · split_ifs
        · have hr2_zero : r₂ = 0 := Finset.card_eq_zero.mpr he
          rw [hr2_zero, hbell_zero, add_zero]
        · rw [add_zero]
    have h2_term : (if U₁ ⊆ U₁ ∪ U₂ then bellSitesLeft c r₁ r₂ else 0) +
        (if U₂ ⊆ U₁ ∪ U₂ then bellSitesRight c r₁ r₂ else 0) =
        bellSitesLeft c r₁ r₂ + bellSitesRight c r₁ r₂ := by
      rw [if_pos Finset.subset_union_left, if_pos Finset.subset_union_right]
    have h1 := hK_sub U₁ (hU1A.trans Finset.subset_union_left) (Or.inl subset_rfl) (Or.inr hU12.symm)
    have h2 := hK_sub (U₁ ∪ U₂) (Finset.union_subset_union hU1A hU2J)
      (Or.inl Finset.subset_union_left) (Or.inl Finset.subset_union_right)
    rw [h1_term] at h1; rw [h2_term] at h2
    ext y₁ y₂
    have he1 := congrFun (congrFun h1 y₁) y₂
    have he2 := congrFun (congrFun h2 y₁) y₂
    simp only [ΔMid, Matrix.submatrix_apply, Matrix.sub_apply] at he1 he2 ⊢
    rw [he1, he2]
    simp only [liftFirstCenter, bellRes2Diff, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.sub_apply, sub_mul]
  have hM_sub : M.submatrix embH_raw embH_raw =
      (holeSitesE U_R (c × c) (E₁ × E₂)).sectorProj false a Finset.univ *
        ((insertVE U_R (c × c) (E₁ × E₂))ᴴ *
          liftFirstCenter U_R c r₁ r₂ (bellRes2Diff c r₁ r₂ θ) *
          insertVE U_R (c × c) (E₁ × E₂)) *
        (holeSitesE U_R (c × c) (E₁ × E₂)).sectorProj false a Finset.univ := by
    have hG_mul : ∀ (X : CMatrix (RestCfg P k κ × R)) (x₁ x₂ : HoleIdx U_R (c × c) × (E₁ × E₂)),
        (restJointHoleProj P k κ R a * X * restJointHoleProj P k κ R a) (embH_raw x₁) (embH_raw x₂) =
        ((restJointHoleProj P k κ R a).submatrix embH_raw embH_raw *
          X.submatrix embH_raw embH_raw *
          (restJointHoleProj P k κ R a).submatrix embH_raw embH_raw) x₁ x₂ := fun X x₁ x₂ => by
      rw [Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q => keyR P A J R q = b ∧ q.1.2.2 q.2.1 = none)]
      have hz2 : ∑ q ∈ Finset.univ.filter (fun q => ¬ (keyR P A J R q = b ∧ q.1.2.2 q.2.1 = none)),
          (restJointHoleProj P k κ R a * X) (embH_raw x₁) q *
            restJointHoleProj P k κ R a q (embH_raw x₂) = 0 :=
        Finset.sum_eq_zero fun q hq => by
          have hnq := (Finset.mem_filter.mp hq).2
          by_contra h0
          have hpr := restJointHoleProj_preserves_key P hAR hJR a (right_ne_zero_of_mul h0)
          exact hnq ⟨hpr.1.trans (hembH_mem x₂).1, hpr.2.mpr (hembH_mem x₂).2⟩
      rw [hz2, add_zero, Finset.sum_subtype _
        (p := fun q => keyR P A J R q = b ∧ q.1.2.2 q.2.1 = none) (fun _ => by simp),
        ← Equiv.sum_comp embH]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y₂ _ => congrArg (· * restJointHoleProj P k κ R a (embH_raw y₂) (embH_raw x₂)) ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      change (∑ p : RestCfg P k κ × R, restJointHoleProj P k κ R a (embH_raw x₁) p * X p (embH_raw y₂)) = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p => keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none)]
      have hz1 : ∑ p ∈ Finset.univ.filter (fun p => ¬ (keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none)),
          restJointHoleProj P k κ R a (embH_raw x₁) p * X p (embH_raw y₂) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hnp := (Finset.mem_filter.mp hp).2
          by_contra h0
          have hpr := restJointHoleProj_preserves_key P hAR hJR a (left_ne_zero_of_mul h0)
          exact hnp ⟨hpr.1.symm.trans (hembH_mem x₁).1, hpr.2.mp (hembH_mem x₁).2⟩
      rw [hz1, add_zero, Finset.sum_subtype _
        (p := fun p => keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none) (fun _ => by simp),
        ← Equiv.sum_comp embH]; rfl
    have hVΔV_sub : (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ).submatrix embH_raw embH_raw =
        (insertVE U_R (c × c) (E₁ × E₂))ᴴ *
          liftFirstCenter U_R c r₁ r₂ (bellRes2Diff c r₁ r₂ θ) *
          insertVE U_R (c × c) (E₁ × E₂) := by
      have hVh_eq : (braPairVec P k κ R)ᴴ.submatrix embM_raw embH_raw =
          insertVE U_R (c × c) (E₁ × E₂) := by
        ext y x
        have := congrFun (congrFun hV_eq x) y
        simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply] at this ⊢
        rw [this, star_star]
      ext x₁ x₂
      rw [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω₂ : MidCfg P k κ => keyM P A J R ω₂ = b)]
      have hz2 : ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => ¬ keyM P A J R ω₂ = b),
          (braPairVec P k κ R * ΔMid P k κ A J θ) (embH_raw x₁) ω₂ *
            (braPairVec P k κ R)ᴴ ω₂ (embH_raw x₂) = 0 :=
        Finset.sum_eq_zero fun ω₂ hω2 => by
          have hn2 := (Finset.mem_filter.mp hω2).2
          by_contra h0
          have hV2 : braPairVec P k κ R (embH_raw x₂) ω₂ ≠ 0 := fun hzero => by
            apply right_ne_zero_of_mul h0; change star _ = 0; simp [hzero]
          exact hn2 ((braPairVec_preserves_key P hAR hJR hV2).1.symm.trans (hembH_mem x₂).1)
      rw [hz2, add_zero, Finset.sum_subtype _ (p := fun ω₂ => keyM P A J R ω₂ = b) (fun _ => by simp),
        ← Equiv.sum_comp embM]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      have hstep1 : (braPairVec P k κ R * ΔMid P k κ A J θ) (embH_raw x₁) (embM_raw y₂) =
          ((insertVE U_R (c × c) (E₁ × E₂))ᴴ * liftFirstCenter U_R c r₁ r₂ (bellRes2Diff c r₁ r₂ θ)) x₁ y₂ := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω₁ : MidCfg P k κ => keyM P A J R ω₁ = b)]
        have hz1 : ∑ ω₁ ∈ Finset.univ.filter (fun ω₁ => ¬ keyM P A J R ω₁ = b),
            braPairVec P k κ R (embH_raw x₁) ω₁ * ΔMid P k κ A J θ ω₁ (embM_raw y₂) = 0 :=
          Finset.sum_eq_zero fun ω₁ hω1 => by
            have hn1 := (Finset.mem_filter.mp hω1).2
            by_contra h0
            exact hn1 ((braPairVec_preserves_key P hAR hJR (left_ne_zero_of_mul h0)).1.symm.trans (hembH_mem x₁).1)
        rw [hz1, add_zero, Finset.sum_subtype _ (p := fun ω₁ => keyM P A J R ω₁ = b) (fun _ => by simp),
          ← Equiv.sum_comp embM]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        have h1 := congrFun (congrFun hV_eq x₁) y₁
        have h2 := congrFun (congrFun hΔ_eq y₁) y₂
        exact congrArg₂ (· * ·) h1 h2
      have h3 := congrFun (congrFun hVh_eq y₂) x₂
      exact congrArg₂ (· * ·) hstep1 h3
    ext x₁ x₂
    change (restJointHoleProj P k κ R a *
        (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) *
        restJointHoleProj P k κ R a) (embH_raw x₁) (embH_raw x₂) = _
    rw [hG_mul, hG_eq, hVΔV_sub]
  have hr_sum : (r₁ + r₂ : ℝ) ≤ 2 * y * (Fintype.card c : ℝ) ^ 2 := by
    rw [hc_sq]
    have hnat : r₁ + r₂ ≤ A.card + J.card := Nat.add_le_add (Finset.card_le_card hU1A) (Finset.card_le_card hU2J)
    exact (by exact_mod_cast hnat : _ ≤ (A.card + J.card : ℝ)).trans hcard
  have hdiag : avgFirst c (E₁ × E₂) (bellRes2Diff c r₁ r₂ θ) ≤
      ((2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (E₁ × E₂)) := by
    haveI : Nonempty c := Fintype.card_pos_iff.mp (by rw [hc_card]; positivity)
    let z₀ : c := Classical.arbitrary c
    let r₀ : c × (U_R → c × c) := (z₀, fun _ => (z₀, z₀))
    let embC : E₁ × E₂ → MidCfg P k κ := fun e => embM_raw ⟨((z₀, r₀.1), r₀.2), e⟩
    have havg_eq : avgFirst c (E₁ × E₂) (bellRes2Diff c r₁ r₂ θ) =
        ((midRegs P k κ).avAt .ref (ΔMid P k κ U₁ U₂ θ)).submatrix embC embC := by
      ext e₁ e₂
      simp only [avgFirst, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
        Matrix.submatrix_apply, TC.Regs.avAt_apply, Matrix.add_apply]
      have hQ0 : ((1 : CMatrix (MidCfg P k κ)) - (midRegs P k κ).op1 .ref 1) = 0 := by
        ext u₁ u₂
        rw [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero, Matrix.one_apply,
          show (midRegs P k κ).op1 .ref 1 = ((midRegs P k κ).lens .ref).op 1 from rfl,
          TC.Lens.op_apply]
        have hg1 : ((midRegs P k κ).lens .ref).get u₁ = some u₁.2.1.2.1 := rfl
        have hg2 : ((midRegs P k κ).lens .ref).get u₂ = some u₂.2.1.2.1 := rfl
        have hs1 : ((midRegs P k κ).lens .ref).set u₁ u₂.2.1.2.1 =
            (u₁.1, ((u₁.2.1.1, (u₂.2.1.2.1, u₁.2.1.2.2)), u₁.2.2)) := rfl
        simp only [TC.Lens.link, hg1, hg2, hs1, Matrix.one_apply]
        by_cases h : u₁ = u₂
        · subst h; simp
        · simp only [if_neg h]; split_ifs with hs
          · by_cases hr : u₂.2.1.2.1 = u₁.2.1.2.1
            · exact absurd (by
                rw [← hs]
                exact Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext hr.symm rfl)) rfl)) h
            · simp [Ne.symm hr]
          · rfl
      rw [hQ0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply, add_zero, hc_card]
      have hop : ∀ (w₁ w₂ : c) (ω₁ ω₂ : MidCfg P k κ),
          (midRegs P k κ).op1 .ref (Matrix.single w₁ w₂ (1 : ℂ)) ω₁ ω₂ =
            if ω₁.2.1.2.1 = w₁ ∧ ω₂.2.1.2.1 = w₂ ∧
                ω₁.1 = ω₂.1 ∧ ω₁.2.1.1 = ω₂.2.1.1 ∧ ω₁.2.1.2.2 = ω₂.2.1.2.2 ∧
                ω₁.2.2 = ω₂.2.2
            then 1 else 0 := fun w₁ w₂ ω₁ ω₂ => by
        rw [show (midRegs P k κ).op1 .ref _ = ((midRegs P k κ).lens .ref).op _ from rfl,
          TC.Lens.op_apply]
        have hg1 : ((midRegs P k κ).lens .ref).get ω₁ = some ω₁.2.1.2.1 := rfl
        have hg2 : ((midRegs P k κ).lens .ref).get ω₂ = some ω₂.2.1.2.1 := rfl
        rw [TC.Lens.link_of_get hg1 hg2]
        have hs : ((midRegs P k κ).lens .ref).set ω₁ ω₂.2.1.2.1 =
            (ω₁.1, ((ω₁.2.1.1, (ω₂.2.1.2.1, ω₁.2.1.2.2)), ω₁.2.2)) := rfl
        rw [hs]
        have heq_iff : (ω₁.1, ((ω₁.2.1.1, (ω₂.2.1.2.1, ω₁.2.1.2.2)), ω₁.2.2)) = ω₂ ↔
            ω₁.1 = ω₂.1 ∧ ω₁.2.1.1 = ω₂.2.1.1 ∧ ω₁.2.1.2.2 = ω₂.2.1.2.2 ∧ ω₁.2.2 = ω₂.2.2 := by
          constructor
          · intro h
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
            rcases Prod.mk.inj h2a with ⟨h2a1, h2a2⟩
            rcases Prod.mk.inj h2a2 with ⟨_, h2a22⟩
            exact ⟨h1, h2a1, h2a22, h2b⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact Prod.ext h1 (Prod.ext (Prod.ext h2 (Prod.ext rfl h3)) h4)
        by_cases h1 : ω₁.1 = ω₂.1 ∧ ω₁.2.1.1 = ω₂.2.1.1 ∧ ω₁.2.1.2.2 = ω₂.2.1.2.2 ∧ ω₁.2.2 = ω₂.2.2
        · rw [if_pos (heq_iff.mpr h1)]; dsimp only [Option.elim]; rw [Matrix.single_apply]
          by_cases h2 : ω₁.2.1.2.1 = w₁ ∧ ω₂.2.1.2.1 = w₂
          · rw [if_pos ⟨h2.1.symm, h2.2.symm⟩, if_pos ⟨h2.1, h2.2, h1⟩]
          · rw [if_neg (fun h => h2 ⟨h.1.symm, h.2.symm⟩), if_neg (fun h => h2 ⟨h.1, h.2.1⟩)]
        · rw [if_neg (mt heq_iff.mp h1), if_neg (fun h => h1 h.2.2)]; rfl
      congr 1
      · push_cast; rfl
      · have hsum_rhs :
            ∑ x : c, ∑ w : c,
              ((midRegs P k κ).op1 .ref (Matrix.single x w (1 : ℂ)) *
                ΔMid P k κ U₁ U₂ θ *
                (midRegs P k κ).op1 .ref (Matrix.single w x (1 : ℂ))) (embC e₁) (embC e₂) =
            ∑ w : c,
              ((midRegs P k κ).op1 .ref (Matrix.single z₀ w (1 : ℂ)) *
                ΔMid P k κ U₁ U₂ θ *
                (midRegs P k κ).op1 .ref (Matrix.single w z₀ (1 : ℂ))) (embC e₁) (embC e₂) :=
          Finset.sum_eq_single z₀ (fun v _ hv => by
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun ω₂ _ => ?_
            rw [Matrix.mul_apply]
            refine mul_eq_zero_of_left (Finset.sum_eq_zero fun ω₁ _ => ?_) _
            rw [hop v w, if_neg (by rintro ⟨h, _⟩; exact hv (by simpa [embC, embM_raw] using h.symm)),
              zero_mul])
            (fun hm => absurd (Finset.mem_univ z₀) hm)
        rw [hsum_rhs]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (embM_raw ⟨((w, r₀.1), r₀.2), e₂⟩)]
        · rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single (embM_raw ⟨((w, r₀.1), r₀.2), e₁⟩)]
          · rw [hop z₀ w, hop w z₀, if_pos (by simp [embC, embM_raw]),
              if_pos (by simp [embC, embM_raw]), one_mul, mul_one]
            have hd := congrFun (congrFun hΔU_eq ⟨((w, r₀.1), r₀.2), e₁⟩) ⟨((w, r₀.1), r₀.2), e₂⟩
            simpa [Matrix.submatrix_apply, liftFirstCenter, Matrix.kroneckerMap_apply] using hd.symm
          · intro ω₁ _ hne
            rw [hop z₀ w, if_neg, zero_mul]
            rintro ⟨_, hw, h1, h2, h3, h4⟩
            apply hne
            exact Prod.ext h1.symm (Prod.ext (Prod.ext h2.symm (Prod.ext hw h3.symm)) h4.symm)
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ω₂ _ hne
          rw [hop w z₀, if_neg, mul_zero]
          rintro ⟨hw, _, h1, h2, h3, h4⟩
          apply hne
          exact Prod.ext h1 (Prod.ext (Prod.ext h2 (Prod.ext hw h3)) h4)
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [havg_eq]
    have hbd := (avAt_ref_ΔMid_le P (k := k) (κ := κ) hU12 hθ0.le).2
    have hsub : ((midRegs P k κ).avAt .ref (ΔMid P k κ U₁ U₂ θ)).submatrix embC embC ≤
        ((θ * (1 + θ) ^ 2 * (r₂ : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (E₁ × E₂)) := by
      rw [Matrix.le_iff] at hbd ⊢
      have h1 := hbd.submatrix embC
      have heq : ((((θ * (1 + θ) ^ 2 * (r₂ : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) •
            (1 : CMatrix (MidCfg P k κ)) -
            (midRegs P k κ).avAt .ref (ΔMid P k κ U₁ U₂ θ)).submatrix embC embC) =
          (((θ * (1 + θ) ^ 2 * (r₂ : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) • (1 : CMatrix (E₁ × E₂)) -
            ((midRegs P k κ).avAt .ref (ΔMid P k κ U₁ U₂ θ)).submatrix embC embC) := by
        ext e₁ e₂
        have hinj : embC e₁ = embC e₂ ↔ e₁ = e₂ :=
          ⟨fun h => congrArg Prod.snd
            (hembM_inj (a₁ := ⟨((z₀, r₀.1), r₀.2), e₁⟩) (a₂ := ⟨((z₀, r₀.1), r₀.2), e₂⟩) h),
           fun h => h ▸ rfl⟩
        simp [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hinj]
      rwa [heq] at h1
    refine hsub.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    refine Matrix.PosSemidef.one.smul ?_
    have hreal : θ * (1 + θ) ^ 2 * (r₂ : ℝ) / (4 : ℝ) ^ k ≤
        2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 := by
      rw [hc_sq]
      have hsq2 : (1 + θ) ^ 2 ≤ 2 := by nlinarith
      have hθr2 : 0 ≤ θ * (r₂ : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    rw [show ((2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 : ℝ) : ℂ) -
        ((θ * (1 + θ) ^ 2 * (r₂ : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) =
        ((2 * θ * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 -
          θ * (1 + θ) ^ 2 * (r₂ : ℝ) / (4 : ℝ) ^ k : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hreal)
  haveI : Nonempty c := Fintype.card_pos_iff.mp (by rw [hc_card]; positivity)
  have hr2_le : (r₂ : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr ((Finset.card_le_card hU2J).trans hJ)
  set c_ell : ℝ := 2 * θ * (ℓ : ℝ) / (4 : ℝ) ^ k + 24 * θ + 6 * (a : ℝ) / (4 : ℝ) ^ k
  have hc_le : 2 * (lam / y) * (r₂ : ℝ) / (Fintype.card c : ℝ) ^ 2 + 24 * (lam / y) +
      6 * (a : ℝ) / (Fintype.card c : ℝ) ^ 2 ≤ c_ell := by
    simp only [c_ell, θ, hc_sq]
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr2_le (by positivity : 0 ≤ 2 * (lam / y)))
      (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k)
    linarith
  have hcore' : M.submatrix embH_raw embH_raw ≤ (c_ell : ℂ) • (1 : CMatrix (HoleIdx U_R (c × c) × (E₁ × E₂))) := by
    have h1 := dyadic_core_mono (hPB a) U_R c r₁ r₂ hlam0 hlam1 hy hr_sum hdiag hc_le
    rw [hM_sub]
    dsimp only [E₁, E₂, θ] at h1 ⊢
    rw [Matrix.le_iff] at h1 ⊢
    convert h1 using 8 <;> first | rfl | exact Subsingleton.elim _ _ | exact heq_of_eq (Subsingleton.elim _ _)
  let w : HoleIdx U_R (c × c) × (E₁ × E₂) → ℂ := fun x => vb (embH_raw x)
  have hL_eq : (star vb ⬝ᵥ (M *ᵥ vb)).re = (star w ⬝ᵥ ((M.submatrix embH_raw embH_raw) *ᵥ w)).re := by
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, w, Pi.star_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none)]
    have hz1 : ∑ p ∈ Finset.univ.filter (fun p => ¬ (keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none)),
        star (vb p) * ∑ q, M p q * vb q = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [vb, (Finset.mem_filter.mp hp).2]
    rw [hz1, add_zero]
    rw [Finset.sum_subtype (Finset.univ.filter (fun p => keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none))
      (p := fun p => keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none) (fun _ => by simp)]
    rw [← Equiv.sum_comp embH]
    refine Finset.sum_congr rfl fun x _ => congrArg (star (vb (embH_raw x)) * ·) ?_
    change (∑ q, M (embH_raw x) q * vb q) = ∑ y, M (embH_raw x) (embH_raw y) * vb (embH_raw y)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => keyR P A J R q = b ∧ q.1.2.2 q.2.1 = none)]
    have hz2 : ∑ q ∈ Finset.univ.filter (fun q => ¬ (keyR P A J R q = b ∧ q.1.2.2 q.2.1 = none)),
        M (embH_raw x) q * vb q = 0 :=
      Finset.sum_eq_zero fun q hq => by simp [vb, (Finset.mem_filter.mp hq).2]
    rw [hz2, add_zero]
    rw [Finset.sum_subtype (Finset.univ.filter (fun q => keyR P A J R q = b ∧ q.1.2.2 q.2.1 = none))
      (p := fun q => keyR P A J R q = b ∧ q.1.2.2 q.2.1 = none) (fun _ => by simp)]
    rw [← Equiv.sum_comp embH]; rfl
  have hR_eq : ∑ p : RestCfg P k κ × R, ‖vb p‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none)]
    have hz : ∑ p ∈ Finset.univ.filter (fun p => ¬ (keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none)),
        ‖vb p‖ ^ 2 = 0 := Finset.sum_eq_zero fun p hp => by simp [vb, (Finset.mem_filter.mp hp).2]
    rw [hz, add_zero, Finset.sum_subtype _ (p := fun p => keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none) (fun _ => by simp),
      ← Equiv.sum_comp embH]
    rfl
  rw [hL_eq, hR_eq]
  exact TC.re_dotProduct_mulVec_le_of_le hcore' w

end LAppDyadicAux

section Main

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **Long-interval bound (`[L19]`(4)):** on `MidCfg`, compressing `ΔMid A J (lam / y)` between
`G V†` and `V G` costs at most `2 θ ℓ / N + 24 θ + 6 a / N`. -/
theorem dyadic_long_step (hPB : PortBound) {A J R : Finset (Fin P.L)}
    (hAJ : Disjoint A J) (hAR : Disjoint A R) (hJR : Disjoint J R) {ℓ a : ℕ} (hJ : J.card ≤ ℓ)
    {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hcard : (A.card + J.card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k) :
    ‖restJointHoleProj P k κ R a *
        (braPairVec P k κ R * ΔMid P k κ A J (lam / y) * (braPairVec P k κ R)ᴴ) *
        restJointHoleProj P k κ R a‖ ≤
      2 * (lam / y) * (ℓ : ℝ) / (4 : ℝ) ^ k + 24 * (lam / y) + 6 * (a : ℝ) / (4 : ℝ) ^ k := by
  set θ := lam / y
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy
  have hθ0 : 0 < θ := div_pos hlam0 hy_pos
  set G := restJointHoleProj P k κ R a
  set Vh := braPairVec P k κ R
  set Δ := ΔMid P k κ A J θ
  set M := G * (Vh * Δ * Vhᴴ) * G
  set c_rhs : ℝ := 2 * θ * (ℓ : ℝ) / (4 : ℝ) ^ k + 24 * θ + 6 * (a : ℝ) / (4 : ℝ) ^ k
  have hc0 : 0 ≤ c_rhs := by positivity
  have hGH : Gᴴ = G := (restJointHoleProj_isHermitian P R a).eq
  have hM_psd : M.PosSemidef := by
    have hΔpsd : Δ.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (ΔMid_nonneg P hAJ hθ0.le)
    have h1 := hΔpsd.conjTranspose_mul_mul_same (Vhᴴ * G)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGH] at h1
    simpa only [M, Matrix.mul_assoc] using h1
  have hM_pres : ∀ p₁ p₂, M p₁ p₂ ≠ 0 →
      LAppDyadicAux.keyR P A J R p₁ = LAppDyadicAux.keyR P A J R p₂ ∧
      p₁.1.2.2 p₁.2.1 = none ∧ p₂.1.2.2 p₂.2.1 = none := by
    intro p₁ p₂ hne
    change (G * (Vh * Δ * Vhᴴ) * G) p₁ p₂ ≠ 0 at hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨q₂, _, hq2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hG2 := right_ne_zero_of_mul hq2
    have hl := left_ne_zero_of_mul hq2
    rw [Matrix.mul_apply] at hl
    obtain ⟨q₁, _, hq1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hG1 := left_ne_zero_of_mul hq1
    have hmid := right_ne_zero_of_mul hq1
    rw [Matrix.mul_apply] at hmid
    obtain ⟨ω₂, _, hω2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmid
    have hV2 : Vh q₂ ω₂ ≠ 0 := fun h0 => by
      apply right_ne_zero_of_mul hω2
      change star (Vh q₂ ω₂) = 0; simp [h0]
    have hml := left_ne_zero_of_mul hω2
    rw [Matrix.mul_apply] at hml
    obtain ⟨ω₁, _, hω1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hml
    have hV1 := left_ne_zero_of_mul hω1
    have hΔ0 := right_ne_zero_of_mul hω1
    have h1 := LAppDyadicAux.restJointHoleProj_preserves_key P hAR hJR a hG1
    have h2 := LAppDyadicAux.braPairVec_preserves_key P hAR hJR hV1
    have h3 := LAppDyadicAux.ΔMid_preserves_keyM P hAR hJR θ ω₁ ω₂ hΔ0
    have h4 := LAppDyadicAux.braPairVec_preserves_key P hAR hJR hV2
    have h5 := LAppDyadicAux.restJointHoleProj_preserves_key P hAR hJR a hG2
    exact ⟨h1.1.trans (h2.1.trans (h3.trans (h4.1.symm.trans h5.1))),
      h1.2.mpr h2.2, h5.2.mp h4.2⟩
  have hM_le : M ≤ (c_rhs : ℂ) • (1 : CMatrix (RestCfg P k κ × R)) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((LAppDyadicAux.isHermitian_real_smul_one c_rhs).sub hM_psd.isHermitian) fun v => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, LAppDyadicAux.re_star_dotProduct_self']
      let active : Finset (LAppDyadicAux.BlockKey P k κ) :=
        (Finset.univ.filter fun p : RestCfg P k κ × R => p.1.2.2 p.2.1 = none).image
          (LAppDyadicAux.keyR P A J R)
      let vb : LAppDyadicAux.BlockKey P k κ → RestCfg P k κ × R → ℂ := fun b p =>
        if LAppDyadicAux.keyR P A J R p = b ∧ p.1.2.2 p.2.1 = none then v p else 0
      have hL_split : (star v ⬝ᵥ (M *ᵥ v)).re = ∑ b ∈ active, (star (vb b) ⬝ᵥ (M *ᵥ vb b)).re := by
        have hsum_eq : star v ⬝ᵥ (M *ᵥ v) = ∑ b ∈ active, star (vb b) ⬝ᵥ (M *ᵥ vb b) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          have hpair : ∀ p q : RestCfg P k κ × R,
              star (v p) * (M p q * v q) = ∑ b ∈ active, star (vb b p) * (M p q * vb b q) := by
            intro p q
            by_cases hM0 : M p q = 0
            · simp [hM0]
            · obtain ⟨hk, hn1, hn2⟩ := hM_pres p q hM0
              have hmem : LAppDyadicAux.keyR P A J R p ∈ active :=
                Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn1⟩, rfl⟩
              rw [Finset.sum_eq_single (LAppDyadicAux.keyR P A J R p)]
              · simp [vb, hk, hn1, hn2]
              · intro b _ hb; simp [vb, hb.symm]
              · intro hm; exact absurd hmem hm
          calc ∑ p, ∑ q, star (v p) * (M p q * v q)
              = ∑ p, ∑ q, ∑ b ∈ active, star (vb b p) * (M p q * vb b q) :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hpair p q
            _ = ∑ p, ∑ b ∈ active, ∑ q, star (vb b p) * (M p q * vb b q) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ b ∈ active, ∑ p, ∑ q, star (vb b p) * (M p q * vb b q) := Finset.sum_comm
        rw [hsum_eq, Complex.re_sum]
      have hR_split : ∑ b ∈ active, ∑ p : RestCfg P k κ × R, ‖vb b p‖ ^ 2 ≤
          ∑ p : RestCfg P k κ × R, ‖v p‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hn : p.1.2.2 p.2.1 = none
        · have hmem : LAppDyadicAux.keyR P A J R p ∈ active :=
            Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
          rw [Finset.sum_eq_single (LAppDyadicAux.keyR P A J R p)]
          · simp [vb, hn]
          · intro b _ hb; simp [vb, hb.symm]
          · intro hm; exact absurd hmem hm
        · have : ∑ b ∈ active, ‖vb b p‖ ^ 2 = 0 := Finset.sum_eq_zero fun b _ => by simp [vb, hn]
          rw [this]; exact sq_nonneg _
      rw [hL_split]
      calc ∑ b ∈ active, (star (vb b) ⬝ᵥ (M *ᵥ vb b)).re
          ≤ ∑ b ∈ active, c_rhs * ∑ p, ‖vb b p‖ ^ 2 := by
            refine Finset.sum_le_sum fun b hb => ?_
            obtain ⟨p₀, hp₀f, hp₀k⟩ := Finset.mem_image.mp hb
            exact LAppDyadicAux.dyadic_long_step_block P hPB hAJ hAR hJR hJ hlam0 hlam1 hy hcard
              b p₀ hp₀k (Finset.mem_filter.mp hp₀f).2 v
        _ = c_rhs * ∑ b ∈ active, ∑ p, ‖vb b p‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ c_rhs * ∑ p, ‖v p‖ ^ 2 := mul_le_mul_of_nonneg_left hR_split hc0
    · have h' := ((LAppDyadicAux.isHermitian_real_smul_one c_rhs).sub hM_psd.isHermitian).im_star_dotProduct_mulVec_self v
      rw [RCLike.im_to_complex] at h'; exact h'.symm
  exact TC.norm_le_of_le_le hM_psd.isHermitian hc0
    (le_trans (neg_nonpos.mpr (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hc0)).nonneg) hM_psd.nonneg)
    hM_le

/-- **Plan `dyadic_step`** (`[L19]`, `eq:dyadic`, FL24):
`‖G V† ΔMid(A, J, λ / y) V G‖ ≤ C_d * d_ℓ`, with `G = restJointHoleProj R (jointRow (2^k) ℓ)`
on both sides. -/
theorem dyadic_step (hPB : PortBound) {A J R : Finset (Fin P.L)}
    (hAJ : Disjoint A J) (hAR : Disjoint A R) (hJR : Disjoint J R) {ℓ : ℕ}
    (hJ : J.card ≤ ℓ) (hR : R.card ≤ ℓ)
    {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hcard : (A.card + J.card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k) :
    ‖restJointHoleProj P k κ R (jointRow (2 ^ k) ℓ) *
        (braPairVec P k κ R * ΔMid P k κ A J (lam / y) * (braPairVec P k κ R)ᴴ) *
        restJointHoleProj P k κ R (jointRow (2 ^ k) ℓ)‖ ≤
      Cd * dyadicD lam y k ℓ := by
  set θ := lam / y
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy
  have hθ0 : 0 ≤ θ := div_nonneg hlam0.le hy_pos.le
  have hθ1 : θ ≤ 1 / 4 := (div_le_iff₀ hy_pos).mpr (by nlinarith)
  set a := jointRow (2 ^ k) ℓ
  have hshort : ‖restJointHoleProj P k κ R a *
        (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) *
        restJointHoleProj P k κ R a‖ ≤
      Cd * (lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k) + (ℓ : ℝ) / (4 : ℝ) ^ k) := by
    have hG := norm_restJointHoleProj_le P (k := k) (κ := κ) R a
    have h1 := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (Matrix.l2_opNorm_mul _ _ |>.trans
        (mul_le_mul hG (norm_braPairVec_ΔMid_le P hAJ hAR hJR hθ0) (norm_nonneg _) zero_le_one))
        hG (norm_nonneg _) (by positivity))
    simp only [one_mul, mul_one] at h1
    refine h1.trans ?_
    have hJ' : (J.card : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hJ
    have hR' : (R.card : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hR
    have hsq : (1 + θ) ^ 2 ≤ 2 := by nlinarith
    have hlin : 1 + θ ≤ 2 := by linarith
    have ht1 : θ * (1 + θ) ^ 2 * (J.card : ℝ) / (4 : ℝ) ^ k ≤
        2 * (lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k)) := by
      rw [show lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k) = θ * (ℓ : ℝ) / (4 : ℝ) ^ k by
        simp only [θ]; ring]
      calc θ * (1 + θ) ^ 2 * (J.card : ℝ) / (4 : ℝ) ^ k
          ≤ θ * 2 * (ℓ : ℝ) / (4 : ℝ) ^ k :=
            div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hsq hθ0) hJ' (Nat.cast_nonneg _) (by positivity))
              (by positivity)
        _ = 2 * (θ * (ℓ : ℝ) / (4 : ℝ) ^ k) := by ring
    have ht2 : (1 + θ) * (R.card : ℝ) / (4 : ℝ) ^ k ≤ 2 * ((ℓ : ℝ) / (4 : ℝ) ^ k) := by
      calc (1 + θ) * (R.card : ℝ) / (4 : ℝ) ^ k
          ≤ 2 * (ℓ : ℝ) / (4 : ℝ) ^ k :=
            div_le_div_of_nonneg_right
              (mul_le_mul hlin hR' (Nat.cast_nonneg _) (by norm_num)) (by positivity)
        _ = 2 * ((ℓ : ℝ) / (4 : ℝ) ^ k) := by ring
    rw [Cd_eq]
    have hnn1 : 0 ≤ lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k) := by positivity
    have hnn2 : 0 ≤ (ℓ : ℝ) / (4 : ℝ) ^ k := by positivity
    linarith
  have hlong : ‖restJointHoleProj P k κ R a *
        (braPairVec P k κ R * ΔMid P k κ A J θ * (braPairVec P k κ R)ᴴ) *
        restJointHoleProj P k κ R a‖ ≤
      Cd * (lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k) + (θ + ((a : ℝ) + 1) / (4 : ℝ) ^ k)) := by
    have h := dyadic_long_step P hPB (k := k) (κ := κ) (a := a) hAJ hAR hJR hJ hlam0 hlam1 hy hcard
    refine h.trans ?_
    rw [Cd_eq]
    have heq : 2 * θ * (ℓ : ℝ) / (4 : ℝ) ^ k = 2 * (lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k)) := by
      simp only [θ]; ring
    rw [heq]
    have hnn1 : 0 ≤ lam * (ℓ : ℝ) / (y * (4 : ℝ) ^ k) := by positivity
    have hnn2 : 0 ≤ (a : ℝ) / (4 : ℝ) ^ k := by positivity
    have hnn3 : 0 ≤ 1 / (4 : ℝ) ^ k := by positivity
    rw [show 6 * (a : ℝ) / (4 : ℝ) ^ k = 6 * ((a : ℝ) / (4 : ℝ) ^ k) by ring, add_div]
    linarith
  rw [dyadicD]
  rcases le_total ((ℓ : ℝ) / (4 : ℝ) ^ k) (θ + ((a : ℝ) + 1) / (4 : ℝ) ^ k) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- `dyadic_step` specialized to `Δ P k κ S J (lam / y)` for a left sibling `J ⊆ S` strictly
before its right sibling `R ⊆ S`. -/
theorem dyadic_step_Δ (hPB : PortBound) {S J R : Finset (Fin P.L)}
    (hJS : J ⊆ S) (hRS : R ⊆ S) (hord : ∀ x ∈ J, ∀ z ∈ R, x < z) {ℓ : ℕ}
    (hJ : J.card ≤ ℓ) (hR : R.card ≤ ℓ)
    {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hS : (S.card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k) :
    ‖restJointHoleProj P k κ R (jointRow (2 ^ k) ℓ) *
        (braPairVec P k κ R * Δ P k κ S J (lam / y) * (braPairVec P k κ R)ᴴ) *
        restJointHoleProj P k κ R (jointRow (2 ^ k) ℓ)‖ ≤
      Cd * dyadicD lam y k ℓ := by
  by_cases hne : J.Nonempty
  · have hAR : Disjoint (dyadicPrefix S J) R := by
      obtain ⟨j₀, hj₀⟩ := hne
      refine Finset.disjoint_left.mpr fun x hxA hxR => ?_
      exact not_lt.mpr (hord j₀ hj₀ x hxR).le ((Finset.mem_filter.mp hxA).2 j₀ hj₀)
    have hJR : Disjoint J R :=
      Finset.disjoint_left.mpr fun x hxJ hxR => lt_irrefl x (hord x hxJ x hxR)
    have hcard : ((dyadicPrefix S J).card + J.card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k := by
      have hsub : dyadicPrefix S J ∪ J ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ _) hJS
      have hnat : (dyadicPrefix S J).card + J.card ≤ S.card := by
        rw [← Finset.card_union_of_disjoint (dyadicPrefix_disjoint_self S J)]
        exact Finset.card_le_card hsub
      exact (by exact_mod_cast hnat : _ ≤ (S.card : ℝ)).trans hS
    exact dyadic_step P hPB (dyadicPrefix_disjoint_self S J) hAR hJR hJ hR hlam0 hlam1 hy hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Δ_empty, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.zero_mul, norm_zero]
    exact mul_nonneg Cd_pos.le (dyadicD_nonneg hlam0.le (by linarith) k ℓ)

/-- **One dyadic pair applied to a typical vector (`[L19]`(5), `weights.tex` eq. (198–200)):**
if `x` lies in the full-list sector of first row `≤ jointRow (2^k) ℓ` on `R`, then
`∑_{t ∈ R} ‖braPair t * ΔMid(A, J, λ / y) * x‖² ≤ (C_d d_ℓ) * ⟨ΔMid(A, J, λ / y)⟩_x`. -/
theorem dyadic_scale_step (hPB : PortBound) {A J R : Finset (Fin P.L)}
    (hAJ : Disjoint A J) (hAR : Disjoint A R) (hJR : Disjoint J R) {ℓ : ℕ}
    (hJ : J.card ≤ ℓ) (hR : R.card ≤ ℓ)
    {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hcard : (A.card + J.card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k)
    (x : MidCfg P k κ → ℂ)
    (hx : midJointSectorProj P k κ (jointRow (2 ^ k) ℓ) R *ᵥ x = x) :
    ∑ t ∈ R, ∑ ω'' : RestCfg P k κ,
        ‖(braPair P k κ t *ᵥ (ΔMid P k κ A J (lam / y) *ᵥ x)) ω''‖ ^ 2 ≤
      Cd * dyadicD lam y k ℓ * (star x ⬝ᵥ (ΔMid P k κ A J (lam / y) *ᵥ x)).re := by
  set θ := lam / y
  have hθ0 : 0 ≤ θ := div_nonneg hlam0.le (by linarith)
  set a := jointRow (2 ^ k) ℓ
  set Δ := ΔMid P k κ A J θ
  set Vh := braPairVec P k κ R
  set G := restJointHoleProj P k κ R a
  set Gf := midJointSectorProj P k κ a R
  have hΔpsd : Δ.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (ΔMid_nonneg P hAJ hθ0)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hΔpsd.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have hGH : Gᴴ = G := (restJointHoleProj_isHermitian P R a).eq
  have hGG : G * G = G := restJointHoleProj_mul_self P R a
  have hcomm : Δ * Gf = Gf * Δ := (ΔMid_commute_midJointSectorProj P hAR hJR θ a).eq
  have hvec : Vh *ᵥ (Δ *ᵥ x) = (G * Vh * Bᴴ) *ᵥ (B *ᵥ x) := by
    calc Vh *ᵥ (Δ *ᵥ x) = Vh *ᵥ (Δ *ᵥ (Gf *ᵥ x)) := by rw [hx]
      _ = (Vh * Gf) *ᵥ (Δ *ᵥ x) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hcomm]
      _ = (G * Vh * Gf) *ᵥ (Δ *ᵥ x) := by rw [braPairVec_mul_midJointSectorProj]
      _ = G *ᵥ (Vh *ᵥ (Δ *ᵥ (Gf *ᵥ x))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hcomm]
      _ = (G * Vh * Bᴴ) *ᵥ (B *ᵥ x) := by
          rw [hx, hB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← normSq_braPairVec_mulVec, hvec]
  set M := G * Vh * Bᴴ
  have hMM : M * Mᴴ = G * (Vh * Δ * Vhᴴ) * G := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGH, hB,
      Matrix.mul_assoc]
  have hnorm_sq : ‖M‖ ^ 2 ≤ Cd * dyadicD lam y k ℓ := by
    have hsq : ‖M‖ ^ 2 = ‖M * Mᴴ‖ := by
      have h0 := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h0
      rw [sq, ← h0]
    rw [hsq, hMM]
    exact dyadic_step P hPB hAJ hAR hJR hJ hR hlam0 hlam1 hy hcard
  have hBx : ∑ i, ‖(B *ᵥ x) i‖ ^ 2 = (star x ⬝ᵥ (Δ *ᵥ x)).re := by
    rw [TC.sum_norm_sq_mulVec_eq, ← hB]
  calc ∑ p : RestCfg P k κ × R, ‖(M *ᵥ (B *ᵥ x)) p‖ ^ 2
      ≤ ‖M‖ ^ 2 * ∑ i, ‖(B *ᵥ x) i‖ ^ 2 := TC.sum_norm_sq_mulVec_le M (B *ᵥ x)
    _ ≤ Cd * dyadicD lam y k ℓ * (star x ⬝ᵥ (Δ *ᵥ x)).re := by
        rw [hBx]
        exact mul_le_mul_of_nonneg_right hnorm_sq (Complex.nonneg_iff.mp (hΔpsd.dotProduct_mulVec_nonneg x)).1

set_option maxHeartbeats 800000 in
/-- **Combined dyadic bound (`[L19]`(5)–(6), for `LAppRetained` `[L20]`):**
if `x` lies in the full-list typical sector `jointRow (2^k) (2^j)` on every dyadic right sibling
`dyadicRight S j r` (`j < p`, `r < 2^(p - 1 - j)`), then
`√(∑_{t ∈ S} ‖braPair t * (1 - K_t) * x‖²) ≤ √C_d C_dSum (√λ + √(λ/y) log(2y²/λ) + (y/n)^{1/4}
+ n^{-1/2} log n) ‖x‖`. -/
theorem sum_normSq_braPair_one_sub_K_le (hPB : PortBound) (S : Finset (Fin P.L)) {p : ℕ}
    (hk : 1 ≤ k) (hSp : S.card ≤ 2 ^ p) (hpM : 2 ^ p ≤ 2 * (2 ^ k) ^ 3)
    {lam y : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hy : 1 ≤ y)
    (hSy : (S.card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k)
    (hpy : ((2 ^ p : ℕ) : ℝ) ≤ 4 * y * (4 : ℝ) ^ k)
    (x : MidCfg P k κ → ℂ)
    (hx : ∀ j ∈ Finset.range p, ∀ r ∈ Finset.range (2 ^ (p - 1 - j)),
      midJointSectorProj P k κ (jointRow (2 ^ k) (2 ^ j)) (dyadicRight S j r) *ᵥ x = x) :
    Real.sqrt (∑ t ∈ S, ∑ ω'' : RestCfg P k κ,
        ‖(braPair P k κ t *ᵥ
          ((1 - weightK (midRegs P k κ) (tagPProjMid P k κ) S (lam / y) t) *ᵥ x)) ω''‖ ^ 2) ≤
      Real.sqrt Cd * CdSum *
        (Real.sqrt lam + Real.sqrt (lam / y) * Real.log (2 * y ^ 2 / lam) +
          (y / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) +
          ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k)) *
        Real.sqrt (∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2) := by
  set θ := lam / y
  have hθ0 : 0 ≤ θ := div_nonneg hlam0.le (by linarith)
  let v : ℕ → EuclideanSpace ℂ (S × RestCfg P k κ) := fun j =>
    WithLp.toLp 2 fun q =>
      ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
        if q.1.1 ∈ dyadicRight S j r then
          (braPair P k κ q.1.1 *ᵥ
            (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) q.2
        else 0
  have htot : (WithLp.toLp 2 fun q : S × RestCfg P k κ =>
        (braPair P k κ q.1.1 *ᵥ
          ((1 - weightK (midRegs P k κ) (tagPProjMid P k κ) S θ q.1.1) *ᵥ x)) q.2) =
      ∑ j ∈ Finset.range p, v j := by
    ext ⟨⟨t, ht⟩, ω''⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, v, WithLp.ofLp_toLp]
    rw [one_sub_weightK_eq_sum_dyadic P S hSp ht θ, Matrix.sum_mulVec, Matrix.mulVec_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hmem : t ∈ dyadicRight S j r <;> simp [hmem]
  have hnorm_tot : Real.sqrt (∑ t ∈ S, ∑ ω'' : RestCfg P k κ,
        ‖(braPair P k κ t *ᵥ
          ((1 - weightK (midRegs P k κ) (tagPProjMid P k κ) S θ t) *ᵥ x)) ω''‖ ^ 2) =
      ‖∑ j ∈ Finset.range p, v j‖ := by
    rw [← htot, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort S]
  have hscale : ∀ j ∈ Finset.range p,
      ‖v j‖ ≤ Real.sqrt Cd * Real.sqrt (dyadicD lam y k (2 ^ j)) *
        Real.sqrt (∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2) := by
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    have hsq_eq : ‖v j‖ ^ 2 = ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
        ∑ t ∈ dyadicRight S j r, ∑ ω'' : RestCfg P k κ,
          ‖(braPair P k κ t *ᵥ
            (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hdisj : ∀ (t : Fin P.L) (ω'' : RestCfg P k κ),
          ‖∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
            if t ∈ dyadicRight S j r then
              (braPair P k κ t *ᵥ
                (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''
            else 0‖ ^ 2 =
          ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
            if t ∈ dyadicRight S j r then
              ‖(braPair P k κ t *ᵥ
                (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
            else 0 := by
        intro t ω''
        by_cases hex : ∃ r ∈ Finset.range (2 ^ (p - 1 - j)), t ∈ dyadicRight S j r
        · obtain ⟨r₀, hr₀, ht₀⟩ := hex
          rw [Finset.sum_eq_single r₀, Finset.sum_eq_single r₀]
          · simp [ht₀]
          · intro r _ hr
            have hn : t ∉ dyadicRight S j r := fun h =>
              Finset.disjoint_left.mp
                (dyadicRight_pairwise_disjoint S j (Set.mem_univ r₀) (Set.mem_univ r) hr.symm)
                ht₀ h
            simp [hn]
          · intro hm; exact absurd hr₀ hm
          · intro r _ hr
            have hn : t ∉ dyadicRight S j r := fun h =>
              Finset.disjoint_left.mp
                (dyadicRight_pairwise_disjoint S j (Set.mem_univ r₀) (Set.mem_univ r) hr.symm)
                ht₀ h
            simp [hn]
          · intro hm; exact absurd hr₀ hm
        · push_neg at hex
          have h1 : ∀ r ∈ Finset.range (2 ^ (p - 1 - j)),
              (if t ∈ dyadicRight S j r then
                (braPair P k κ t *ᵥ
                  (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''
              else 0) = 0 := fun r hr => if_neg (hex r hr)
          have h2 : ∀ r ∈ Finset.range (2 ^ (p - 1 - j)),
              (if t ∈ dyadicRight S j r then
                ‖(braPair P k κ t *ᵥ
                  (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
              else 0) = 0 := fun r hr => if_neg (hex r hr)
          rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2, norm_zero, zero_pow two_ne_zero]
      simp only [v]; simp_rw [hdisj]
      rw [show (∑ t : S, ∑ ω'' : RestCfg P k κ, ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
            if t.1 ∈ dyadicRight S j r then
              ‖(braPair P k κ t.1 *ᵥ
                (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
            else 0) =
          ∑ t ∈ S, ∑ r ∈ Finset.range (2 ^ (p - 1 - j)), ∑ ω'' : RestCfg P k κ,
            if t ∈ dyadicRight S j r then
              ‖(braPair P k κ t *ᵥ
                (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
            else 0 by
        trans ∑ t : S, ∑ r ∈ Finset.range (2 ^ (p - 1 - j)), ∑ ω'' : RestCfg P k κ,
          if t.1 ∈ dyadicRight S j r then
            ‖(braPair P k κ t.1 *ᵥ
              (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
          else 0
        · exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
        · exact Finset.sum_coe_sort S (fun t => ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
            ∑ ω'' : RestCfg P k κ, if t ∈ dyadicRight S j r then
              ‖(braPair P k κ t *ᵥ
                (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
            else 0)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : dyadicRight S j r ⊆ S := dyadicSlotSet_subset S _ _
      let g : Fin P.L → ℝ := fun t =>
        ∑ ω'' : RestCfg P k κ,
          ‖(braPair P k κ t *ᵥ
            (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
      have hite : ∀ t, (∑ ω'' : RestCfg P k κ,
          if t ∈ dyadicRight S j r then
            ‖(braPair P k κ t *ᵥ
              (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
          else 0) = if t ∈ dyadicRight S j r then g t else 0 := fun t => by
        by_cases ht : t ∈ dyadicRight S j r <;> simp [ht, g]
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have hsq_le : ‖v j‖ ^ 2 ≤
        Cd * dyadicD lam y k (2 ^ j) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
      rw [hsq_eq]
      calc ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
              ∑ t ∈ dyadicRight S j r, ∑ ω'' : RestCfg P k κ,
                ‖(braPair P k κ t *ᵥ
                  (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ *ᵥ x)) ω''‖ ^ 2
          ≤ ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
              Cd * dyadicD lam y k (2 ^ j) *
                (star x ⬝ᵥ (ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j))
                  (dyadicLeft S j r) θ *ᵥ x)).re := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hAJ : Disjoint (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) :=
              dyadicSlotSet_disjoint S le_rfl
            have hAR : Disjoint (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicRight S j r) :=
              dyadicSlotSet_disjoint S (Nat.mul_le_mul_right _ (by omega))
            have hJR : Disjoint (dyadicLeft S j r) (dyadicRight S j r) :=
              dyadicSlotSet_disjoint S le_rfl
            have hcard : ((dyadicSlotSet S 0 (2 * r * 2 ^ j)).card +
                (dyadicLeft S j r).card : ℝ) ≤ 2 * y * (4 : ℝ) ^ k := by
              have hsub : dyadicSlotSet S 0 (2 * r * 2 ^ j) ∪ dyadicLeft S j r ⊆ S :=
                Finset.union_subset (dyadicSlotSet_subset S _ _) (dyadicSlotSet_subset S _ _)
              have hnat : (dyadicSlotSet S 0 (2 * r * 2 ^ j)).card +
                  (dyadicLeft S j r).card ≤ S.card := by
                rw [← Finset.card_union_of_disjoint hAJ]
                exact Finset.card_le_card hsub
              exact (by exact_mod_cast hnat : _ ≤ (S.card : ℝ)).trans hSy
            exact dyadic_scale_step P hPB hAJ hAR hJR (dyadicLeft_card_le S j r)
              (dyadicRight_card_le S j r) hlam0 hlam1 hy hcard x (hx j hj r hr)
        _ = Cd * dyadicD lam y k (2 ^ j) *
              (star x ⬝ᵥ ((∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
                ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ) *ᵥ x)).re := by
            rw [← Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        _ ≤ Cd * dyadicD lam y k (2 ^ j) * ∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg Cd_pos.le (dyadicD_nonneg hlam0.le (by linarith) k (2 ^ j)))
            have hle : ∑ r ∈ Finset.range (2 ^ (p - 1 - j)),
                ΔMid P k κ (dyadicSlotSet S 0 (2 * r * 2 ^ j)) (dyadicLeft S j r) θ ≤
                ((1 : ℝ) : ℂ) • (1 : CMatrix (MidCfg P k κ)) := by
              simpa only [Complex.ofReal_one, one_smul] using
                sum_ΔMid_scale_le P (k := k) (κ := κ) S hjp hθ0
            have h := TC.re_dotProduct_mulVec_le_of_le hle x
            simpa only [one_mul] using h
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by
        exact mul_nonneg Cd_pos.le (dyadicD_nonneg hlam0.le (by linarith) k (2 ^ j))),
      Real.sqrt_mul Cd_pos.le] at hsqrt
    exact hsqrt
  rw [hnorm_tot]
  calc ‖∑ j ∈ Finset.range p, v j‖
      ≤ ∑ j ∈ Finset.range p, ‖v j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range p, Real.sqrt Cd * Real.sqrt (dyadicD lam y k (2 ^ j)) *
          Real.sqrt (∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2) := Finset.sum_le_sum hscale
    _ = Real.sqrt Cd * (∑ j ∈ Finset.range p, Real.sqrt (dyadicD lam y k (2 ^ j))) *
          Real.sqrt (∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ Real.sqrt Cd * (CdSum *
          (Real.sqrt lam + Real.sqrt (lam / y) * Real.log (2 * y ^ 2 / lam) +
            (y / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) +
            ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) * Real.log ((2 : ℝ) ^ k))) *
          Real.sqrt (∑ ω' : MidCfg P k κ, ‖x ω'‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (dyadic_sum hk hlam0 (by linarith) hy hpy hpM) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
    _ = _ := by ring

end Main

end

end Indefinite.LApp
