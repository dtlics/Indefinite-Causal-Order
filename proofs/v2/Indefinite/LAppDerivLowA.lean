import Indefinite.LAppNormLow
import Indefinite.LCBackward

/-!
# Low-range derivative helpers: `[L24]`, `χ_s`, `avgY`, and `O_t → Y` (`LAppDerivLowA`)

First, self-contained part of Tier C module `LAppDerivLow` (row `LAppDerivLow` of
Tier C outline Part 5.7, Lemma 9 chain; split at a lemma boundary
as in Part 3.2).  `Indefinite/LAppDerivLow.lean` imports and re-exports
this file; consumers (`LAppLemma9`) import `Indefinite.LAppDerivLow` only.

**Paper.**  Appendix D (`sections/weights.tex`), subsection `app:derivlow` (lines 267–305), and
Appendix F (`sections/unequal.tex`, lines 86–90):
* `[L24]`: for the full slot isometry `T_i` of the returning box and Paulis `H, G ≠ I`,
  `T_i† T'_{i, H} = 0` and `(T'_{i, H})† T'_{i, G} = p_x δ_{H G} |1⟩⟨1|_{path}`, hence
  `‖∂_H v(t)‖₂² ≤ m_x p_x` on every prefix (in two-list form, `r_ret p_ret = retProb pA pB r π`,
  summing to `δ N` in both orders);
* the tag-`C` return bound `‖Π^C_s S_s x‖₂² ≤ retProb pA pB r π · ‖x‖₂²` (used in cases `i < s` and
  `i = s`);
* the Pauli cancellation at `i = s`: `Hᵀ_{O_s} dS_{s, H} = i Π^C_s S_s Z_h`, giving the `H`-free
  vector `χ_s` with `‖χ_s‖₂² ≤ retProb pA pB r π · ‖ψ‖₂²`;
* the `avgY` interface for `av_Y`, the `embedY` / `embedYOut` intertwinings, the sum version of the
  `O_t → Y` replacement (`normSq_sum_liftRun_BHtSet_eq_auxY`), and `BHt_orthogonal_pair` (allowing
  distinct Paulis `H₁ ≠ H₂`).

**Plan.**  Tier C outline Part 5.7 (row `LAppDerivLow`: imports `LAppNormLow`,
`LCBackward`; adds `slotDeriv_gram`, `[L24]`), R12; lower-bound appendix outline `[L24]`, `[L25]`,
and §5.3 entry `LAppDerivLow`.

## Conventions

* `dVA1` and `dVB1` are written identically to `TC.lowDVA` and `TC.lowDVB` (`TCInterfacesA`), so
  they unify definitionally (`rfl`) without importing `TCInterfaces`.
* `retProb pA pB r π = if π then pA else r * pB` is the per-slot successful-return probability of
  the returning box `!π`: `pA` at box `A` (`π = true`) and `r * pB` at box `B` (`π = false`).
* All statements hold for arbitrary `k, D : ℕ`, `κ : Type`, `pA, ηA, pB, ηB, r ∈ [0, 1]`,
  `0 < θ`, `0 < lam`, and all `H : LC.PIdx k` (with `H ≠ 0` only where centering is used).
* `slotDeriv_gram` and `derivHist_normSq_le` are polymorphic in the reference type `R`, serving
  both `R = LC.Ref k` and the enlarged reference `R' = TC.Dat k × LC.Ref k` used with `embedY`.

## Proof routes

* `box1_deriv_gram`: expand `derivBox1` via `LC.box1` and `LC.outGen`; only `.ret u a` survives
  (`coreOp` kills `.out`, `.fail`, `.bot`, `.unused`; `activeProj` kills `.idle`), and
  `LC.envC_orthonormal` collapses `(u, a) = (u', a')`.  Summing over `a` yields
  `Tr(H G) = if H = G then 2^k else 0` (`LC.trace_pauli_mul`), canceling `(√(2^k))⁻²`.
* `slotDeriv_gram`: `LC.slotOp_conjTranspose_mul_slotOp` + `LC.slotBox_gram_of_false`/`_true` +
  `box1_deriv_gram`.
* `slotDeriv_normSq_le`: `star (S' *ᵥ x) ⬝ᵥ (S' *ᵥ x) = star x ⬝ᵥ ((S'ᴴ * S') *ᵥ x)`, apply
  `slotDeriv_gram`, and note `liftData (S.pathProj .one) * blankProj i ≤ 1`.
* `derivHist_normSq_le`: `LC.derivHist_normSq`, `dSlot_eq_zero_of_notMem`, `slotDeriv_normSq_le`,
  and `LC.history_norm` (isometry preservation of `‖history i‖² = ‖ψ‖²`).
* `normSq_tagCProj_slotOp_le`: `LC.slot_compression` with `Z = 1` and `Q = labProj` for `tagC`,
  using `LC.kraus_box1_tagC` to get `(1 - η) r p • S.pathProj .one ≤ retProb • 1`.
* `pauli_slotOut_mul_slotDeriv`: entrywise; only `e' s = some (slotLab P s (.tagC u a))` survives
  (`outGen` kills `tagP`, `op1 (Oreg s)` kills non-tagged labels).  On `tagC u a`,
  `∑_{a'} (pauli H)ᵀ a a' • (pauli H * single a' u 1) = (pauli H * pauli H) * single a u 1 =
  single a u 1` (`LC.pauli_mul_self`), and `flowSign h` matches `S.Zh` on `|1, h⟩`.
* `normSq_chiOut_le`: `postOp`, `midOp j`, `slotOp j` (`j > s`) preserve squared norms on vectors
  blank from `s + 1`; apply `normSq_tagCProj_slotOp_le` and `S.Zhᴴ * S.Zh = 1`.
* `avgY_*`: direct entrywise from `TC.Regs.avAt_apply_of_get` (since `refEnvYRegs.lens .out =
  TC.Lens.whole.fst` is total) and `embedY`/`embedYOut` definitions; for `avgY_le_smul_one`, apply
  `avAt_posSemidef` to `(c : ℂ) • 1 - M`.
* `embedY_slotOp_mulVec`, `embedY_midOp_mulVec`, `embedYOut_postOp_mulVec`: entrywise (`slotOp`,
  `midOp`, `postOp` act as the identity on the reference register).
* `normSq_sum_liftRun_BHtSet_eq_auxY`: identical entrywise computation to
  `LAppNormLow.normSq_liftRun_BHtSet_eq_auxY`, using `BHtSet_apply_eq_auxY`, linearity in `p ∈ I`,
  and `LC.kraus_box1_tagP` (amplitude independent of `v`).
* `BHt_orthogonal_pair`: for `t₁ < t₂`, `LC.test_last` at `t₂` with `(BHt H₁ t₁)ᴴ * BHt H₂ t₂`
  (`BHt_suppLE`, `BHt_centered`); for `t₂ < t₁`, take conjugate transpose and swap.

Private helpers go in the namespace `Indefinite.LApp.LAppDerivLowAAux`.
-/

set_option autoImplicit false

open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp

noncomputable section

namespace LAppDerivLowAAux

open TC

theorem star_dotProduct_self {α : Type*} [Fintype α] (v : α → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sum_normSq_mulVec_of_isometry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (A : Matrix β α ℂ) (hA : Aᴴ * A = 1) (v : α → ℂ) :
    ∑ b, ‖(A *ᵥ v) b‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  have hc : ((∑ b, ‖(A *ᵥ v) b‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← star_dotProduct_self, ← star_dotProduct_self, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  exact_mod_cast hc

theorem sum_omega_eq {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : ((α × β) × (γ × δ)) → M) :
    ∑ ω, f ω = ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f ((a, b), (c, d)) := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Fintype.sum_prod_type (fun cd : γ × δ => f ((a, b), cd))

theorem sum_omega_pair_eq {α β γ δ ε M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [AddCommMonoid M] (f : ((α × β) × (γ × δ) × ε) → M) :
    ∑ ω, f ω = ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε, f ((a, b), (c, d), e) := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]

theorem sum_refEnvY_eq {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : (α × β × γ) → M) :
    ∑ q, f q = ∑ a : α, ∑ b : β, ∑ c : γ, f (a, b, c) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type (fun bc : β × γ => f (a, bc))

theorem sum_subtype_eq {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    ∑ x : {a : α // p a}, f x.1 = ∑ a : α, if p a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_nbij Subtype.val
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

theorem star_ofReal_sqrt_mul {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]

theorem star_inv_sqrt_mul {s : ℝ} (hs : 0 ≤ s) :
    star (Real.sqrt s : ℂ)⁻¹ * (Real.sqrt s : ℂ)⁻¹ = (s : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hs]

theorem single_mul_single_path (i j j' l : Path) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

theorem single_mul_single_fin2 (i j j' l : Fin 2) (a b : ℂ) :
    Matrix.single i j a * Matrix.single j' l b =
      if j = j' then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; exact Matrix.single_mul_single_same a i j l b
  · exact Matrix.single_mul_single_of_ne a i j j' h b

theorem coreOp_sum_right {k D : ℕ} (S : Sectors k D) (P : Matrix Path Path ℂ)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) {β : Type*} (s : Finset β) (f : β → CMatrix (Dat k)) :
    S.coreOp P Q (∑ a ∈ s, f a) = ∑ a ∈ s, S.coreOp P Q (f a) :=
  map_sum (AddMonoidHom.mk' (S.coreOp P Q) (S.coreOp_add_right P Q)) f s

theorem coreOp_sum_mid {k D : ℕ} (S : Sectors k D) (P : Matrix Path Path ℂ)
    (A : CMatrix (Dat k)) {β : Type*} (s : Finset β) (f : β → CMatrix (Fin 2)) :
    S.coreOp P (∑ a ∈ s, f a) A = ∑ a ∈ s, S.coreOp P (f a) A :=
  map_sum (AddMonoidHom.mk' (fun Q => S.coreOp P Q A) (fun Q Q' => S.coreOp_add_mid P Q Q' A)) f s

theorem activeProj_isHermitian {k : ℕ} {κ : Type} [DecidableEq κ] :
    (LC.activeProj : CMatrix (LC.Lab1 k κ)).IsHermitian := by
  show (1 - LC.idleProj : CMatrix (LC.Lab1 k κ))ᴴ = 1 - LC.idleProj
  simp [LC.idleProj, Matrix.conjTranspose_single]

theorem activeProj_mul_self {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] :
    (LC.activeProj : CMatrix (LC.Lab1 k κ)) * LC.activeProj = LC.activeProj := by
  have hi : (LC.idleProj : CMatrix (LC.Lab1 k κ)) * LC.idleProj = LC.idleProj := by
    simp [LC.idleProj]
  simp only [LC.activeProj, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hi]
  abel

theorem activeProj_mulVec_idle {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] :
    (LC.activeProj : CMatrix (LC.Lab1 k κ)) *ᵥ Pi.single LC.Lab1.idle (1 : ℂ) = 0 := by
  ext l
  by_cases hl : l = .idle
  · subst hl; simp [LC.activeProj, LC.idleProj]
  · simp [LC.activeProj, LC.idleProj, hl, eq_comm]

theorem activeProj_mulVec_of_ne_idle {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : LC.Lab1 k κ → ℂ) (h0 : v .idle = 0) :
    (LC.activeProj : CMatrix (LC.Lab1 k κ)) *ᵥ v = v := by
  ext l
  rw [LC.activeProj, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    show (LC.idleProj *ᵥ v) l = 0 by
      simp only [LC.idleProj, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, one_mul,
        zero_mul]
      exact Finset.sum_eq_zero fun l' _ => by
        by_cases h1 : LC.Lab1.idle = l'
        · subst h1; simp [h0]
        · simp [h1],
    sub_zero]

theorem box1_e_idle_eq_zero {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : LC.U (Dat k ⊕ κ)) (T : LC.Pair (Dat k))
    {b : LC.Br1 k} (hb : b ≠ .idle) :
    (LC.box1 S p η r X Z T).e b .idle = 0 := by
  cases b with
  | idle => exact absurd rfl hb
  | out j v => simp [LC.box1, LC.envP, LC.coreVec]
  | ret u a => simp [LC.box1, LC.envC, LC.coreVec]
  | fail u => simp [LC.box1]
  | bot => simp [LC.box1]
  | unused => simp [LC.box1]

theorem outGen_conjTranspose_mul_outGen {k D : ℕ} (S : Sectors k D) (T : LC.Pair (Dat k))
    (H G : LC.PIdx k) :
    (LC.outGen S T (LC.pauli H))ᴴ * LC.outGen S T (LC.pauli G) =
      ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        ((T.get h : CMatrix (Dat k)) * (LC.pauli H * LC.pauli G) *
          (T.get h : CMatrix (Dat k))ᴴ) := by
  have hsign : ∀ h : Fin 2, (LC.flowSign h : ℂ) * star (LC.flowSign h : ℂ) = 1 := by
    intro h; fin_cases h <;> simp [LC.flowSign]
  simp only [LC.outGen, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
    Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (LC.pauli_isHermitian H).eq, Sectors.coreOp_mul_coreOp, single_mul_single_path,
    single_mul_single_fin2, if_true, mul_one]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single h]
  · simp only [if_true, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsign h, one_smul]
    have hu : (T.get h : CMatrix (Dat k))ᴴ * (T.get h : CMatrix (Dat k)) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (T.get h).2
    refine congrArg (S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)) ?_
    calc (T.get h : CMatrix (Dat k)) * (LC.pauli H * (T.get h : CMatrix (Dat k))ᴴ) *
            ((T.get h : CMatrix (Dat k)) * LC.pauli G * (T.get h : CMatrix (Dat k))ᴴ)
        = (T.get h : CMatrix (Dat k)) * LC.pauli H *
            ((T.get h : CMatrix (Dat k))ᴴ * (T.get h : CMatrix (Dat k))) *
            LC.pauli G * (T.get h : CMatrix (Dat k))ᴴ := by simp only [Matrix.mul_assoc]
      _ = (T.get h : CMatrix (Dat k)) * (LC.pauli H * LC.pauli G) *
            (T.get h : CMatrix (Dat k))ᴴ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · intro h' _ hh'; rw [if_neg hh', Sectors.coreOp_zero_mid]
  · intro hm; exact absurd (Finset.mem_univ h) hm

theorem outGen_mul_coreOp_of_ne_zero {k D : ℕ} (S : Sectors k D) (T : LC.Pair (Dat k))
    (H : CMatrix (Dat k)) {p₁ p₂ : Path} (hp : p₁ ≠ .zero)
    (Q : CMatrix (Fin 2)) (A : CMatrix (Dat k)) :
    LC.outGen S T H * S.coreOp (Matrix.single p₁ p₂ 1) Q A = 0 := by
  simp only [LC.outGen, Finset.sum_mul, Sectors.coreOp_mul_coreOp, single_mul_single_path,
    if_neg hp.symm, Sectors.coreOp_zero_left, Finset.sum_const_zero]

theorem outGen_conj_mul_outGen_mul_coreOp_of_ne_zero {k D : ℕ} (S : Sectors k D)
    (T : LC.Pair (Dat k)) (H G : LC.PIdx k) {p₁ p₂ : Path} (hp : p₁ ≠ .zero)
    (Q : CMatrix (Fin 2)) (A : CMatrix (Dat k)) :
    ((LC.outGen S T (LC.pauli H))ᴴ * LC.outGen S T (LC.pauli G)) *
        S.coreOp (Matrix.single p₁ p₂ 1) Q A = 0 := by
  rw [Matrix.mul_assoc, outGen_mul_coreOp_of_ne_zero S T _ hp, Matrix.mul_zero]

theorem conjTranspose_coreOp_mul_outGen_conj_mul_outGen_of_ne_zero {k D : ℕ} (S : Sectors k D)
    (T : LC.Pair (Dat k)) (H G : LC.PIdx k) {p₁ p₂ : Path} (hp : p₁ ≠ .zero)
    (Q : CMatrix (Fin 2)) (A : CMatrix (Dat k)) :
    (S.coreOp (Matrix.single p₁ p₂ 1) Q A)ᴴ *
        ((LC.outGen S T (LC.pauli H))ᴴ * LC.outGen S T (LC.pauli G)) = 0 := by
  rw [outGen_conjTranspose_mul_outGen, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  simp [Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, Sectors.coreOp_mul_coreOp, hp]

theorem envC_orthonormal_self {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (Dat k ⊕ κ)) (u a u' a' : Dat k) :
    star (LC.envC η X Z u a) ⬝ᵥ LC.envC η X Z u' a' = if u = u' ∧ a = a' then 1 else 0 := by
  simpa using LC.envC_orthonormal hη X Z u a u' a'

theorem liftData_pathProj_blankProj_mulVec_normSq_le {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {R : Type} [Fintype R] [DecidableEq R]
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : Sectors k D) (i : Fin P.L)
    (x : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ) :
    (star x ⬝ᵥ ((LC.liftData P R (LC.Lab1 k κ) (LC.Lab1 k κ) (S.pathProj .one) *
      LC.blankProj P R (LC.Lab1 k κ) (LC.Lab1 k κ) i) *ᵥ x)).re ≤ ∑ ω, ‖x ω‖ ^ 2 := by
  have hdiag : ∀ ω : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ),
      ((LC.liftData P R (LC.Lab1 k κ) (LC.Lab1 k κ) (S.pathProj .one) *
        LC.blankProj P R (LC.Lab1 k κ) (LC.Lab1 k κ) i) *ᵥ x) ω =
      if S.path ω.1.1 = some .one ∧ ω.2.2 i = none then x ω else 0 := by
    intro ⟨⟨d, m⟩, r, e⟩
    rw [← Matrix.mulVec_mulVec, LC.liftData, Matrix.mulVec]
    simp only [dotProduct]
    rw [sum_omega_eq]
    simp_rw [LC.blankProj_mulVec_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single e]
          · simp only [if_true, mul_one]
            rcases S.lvl_or_unusedLvl d with ⟨p, h, u, rfl⟩ | ⟨a, rfl⟩
            · by_cases hp : p = .one
              · subst hp; simp [Sectors.pathProj]
              · simp [Sectors.pathProj, hp, Ne.symm hp]
            · simp [Sectors.pathProj]
          · intro e' _ he'; simp [he'.symm]
          · intro hm; exact absurd (Finset.mem_univ e) hm
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr'.symm]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      · intro m' _ hm'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hm'.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · intro d' _ hd'
      exact Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun r' _ =>
        Finset.sum_eq_zero fun e' _ => by
          have h0 : S.pathProj .one d d' = 0 := by
            rcases S.lvl_or_unusedLvl d with ⟨p, h, u, rfl⟩ | ⟨a, rfl⟩
            · rcases S.lvl_or_unusedLvl d' with ⟨p', h', u', rfl⟩ | ⟨a', rfl⟩
              · simp only [Sectors.pathProj, Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
                  Matrix.one_apply]
                split_ifs with h1 h2 h3
                · exfalso; apply hd'; rcases h1 with ⟨hp1, hp2⟩; subst h2; subst h3; rw [← hp1, ← hp2]
                · simp
                · simp
                · simp
                · simp
                · simp
                · simp
                · simp
              · simp [Sectors.pathProj]
            · simp [Sectors.pathProj]
          simp [h0]
    · intro hm; exact absurd (Finset.mem_univ d) hm
  calc (star x ⬝ᵥ ((LC.liftData P R (LC.Lab1 k κ) (LC.Lab1 k κ) (S.pathProj .one) *
          LC.blankProj P R (LC.Lab1 k κ) (LC.Lab1 k κ) i) *ᵥ x)).re
      = ∑ ω, (star (x ω) * (if S.path ω.1.1 = some .one ∧ ω.2.2 i = none then x ω else 0)).re := by
          simp only [dotProduct, hdiag, Pi.star_apply, Complex.re_sum]
    _ ≤ ∑ ω, ‖x ω‖ ^ 2 := by
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs
          · have hsq : (star (x ω) * x ω).re = ‖x ω‖ ^ 2 := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
                Complex.normSq_eq_norm_sq]
            exact hsq.le
          · simp

theorem tagC_sum_kraus_adj_mul {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) {p η r : ℝ} (hp : 0 ≤ p) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (X Z : LC.U (Dat k ⊕ κ)) (T : LC.Pair (Dat k)) :
    ∑ u : Dat k, ∑ a : Dat k,
        ((LC.box1 S p η r X Z T).kraus (.tagC u a))ᴴ *
          (LC.box1 S p η r X Z T).kraus (.tagC u a) =
      (((1 - η) * (r * p) : ℝ) : ℂ) • S.pathProj .one := by
  have hterm : ∀ u a : Dat k,
      ((LC.box1 S p η r X Z T).kraus (.tagC u a))ᴴ * (LC.box1 S p η r X Z T).kraus (.tagC u a) =
        (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) •
          S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) := by
    intro u a
    rw [LC.kraus_box1_tagC]
    simp only [LC.box1, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum,
      Sectors.conjTranspose_coreOp, Matrix.conjTranspose_single, star_one,
      Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
      single_mul_single_fin2, ← Finset.smul_sum]
    have hsc :
        (Real.sqrt (1 - η) : ℂ) *
            ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
          star ((Real.sqrt (1 - η) : ℂ) *
            ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)) =
        (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) := by
      have h1 := star_ofReal_sqrt_mul (sub_nonneg.mpr hη.2)
      have h2 := star_ofReal_sqrt_mul hr
      have h3 := star_ofReal_sqrt_mul hp
      have h4 := star_inv_sqrt_mul (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k)
      simp only [star_mul']
      calc _ = (star (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ)) *
                (star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
                (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
                (star (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹) := by ring
        _ = ((1 - η : ℝ) : ℂ) * (r : ℂ) * (p : ℂ) * ((2 ^ k : ℝ) : ℂ)⁻¹ := by rw [h1, h2, h3, h4]
        _ = (((1 - η) * r * p / (2 ^ k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hsum : ∑ h' : Fin 2, ∑ h : Fin 2,
          S.coreOp (Matrix.single .one .one 1) (if h = h' then Matrix.single h h' 1 else 0)
            (((T.get h : CMatrix (Dat k)) * Matrix.single a u 1)ᴴ *
              ((T.get h' : CMatrix (Dat k)) * Matrix.single a u 1)) =
        S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) := by
      calc _ = ∑ h' : Fin 2,
              S.coreOp (Matrix.single .one .one 1) (Matrix.single h' h' 1) (Matrix.single u u 1) := by
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Finset.sum_eq_single h']
            · rw [if_pos rfl]
              have hu : (T.get h' : CMatrix (Dat k))ᴴ * (T.get h' : CMatrix (Dat k)) = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp (T.get h').2
              congr 1
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
              calc Matrix.single u a (1 : ℂ) * (T.get h' : CMatrix (Dat k))ᴴ *
                      ((T.get h' : CMatrix (Dat k)) * Matrix.single a u 1)
                  = Matrix.single u a (1 : ℂ) *
                      ((T.get h' : CMatrix (Dat k))ᴴ * (T.get h' : CMatrix (Dat k))) *
                      Matrix.single a u 1 := by simp only [Matrix.mul_assoc]
                _ = Matrix.single u u 1 := by
                      rw [hu, Matrix.mul_one, Matrix.single_mul_single_same, mul_one]
            · intro h _ hh; rw [if_neg hh, Sectors.coreOp_zero_mid]
            · intro hm; exact absurd (Finset.mem_univ h') hm
        _ = S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) := by
            rw [← coreOp_sum_mid, Matrix.sum_single_one]
    rw [hsc, hsum]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, TC.card_dat, ← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.smul_sum, ← coreOp_sum_right, Matrix.sum_single_one,
    smul_smul]
  congr 1
  have h2 : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)
  push_cast
  field_simp [h2]

theorem sum_env_eq_sum_option {L : ℕ} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (t : Fin L) (κ₀ : Env L Lab) (f : Env L Lab → ℂ)
    (hf : ∀ κ, Function.update κ t none ≠ Function.update κ₀ t none → f κ = 0) :
    ∑ κ : Env L Lab, f κ = ∑ w : Option Lab, f (Function.update κ₀ t w) := by
  have hinj : Function.Injective (Function.update κ₀ t) := by
    intro w₁ w₂ h; simpa using congrFun h t
  refine (Fintype.sum_of_injective (Function.update κ₀ t) hinj _ _ (fun κ hκ => ?_)
    (fun _ => rfl)).symm
  refine hf κ fun heq => hκ ⟨κ t, ?_⟩
  funext j
  by_cases hj : j = t
  · subst hj; simp
  · simpa [Function.update_of_ne hj] using (congrFun heq j).symm

theorem update_none_eq_self {L : ℕ} {α : Type*} [DecidableEq α] {s : Fin L}
    {env : Fin L → Option α} (hs : env s = none) : Function.update env s none = env := by
  funext j
  by_cases hj : j = s
  · subst hj; simp [hs]
  · simp [Function.update_of_ne hj]

theorem tagCProjEnv_suppLT {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [DecidableEq κ] (s : Fin P.L) :
    LC.SuppLT ((s : ℕ) + 1) (tagCProjEnv P k κ s) := by
  intro r₁ r₂ e₁ e₂
  simp only [tagCProjEnv, Matrix.diagonal_apply]
  by_cases h : ∀ j : Fin P.L, (s : ℕ) + 1 ≤ (j : ℕ) → e₁ j = e₂ j
  · rw [if_pos h]
    have he_iff : (r₁, e₁) = (r₂, e₂) ↔
        (r₁, LC.cutEnv ((s : ℕ) + 1) e₁) = (r₂, LC.cutEnv ((s : ℕ) + 1) e₂) := by
      simp only [Prod.mk.injEq]
      refine and_congr_right fun _ => ⟨fun he => by rw [he], fun hc => funext fun j => ?_⟩
      by_cases hj : (j : ℕ) < (s : ℕ) + 1
      · have := congrFun hc j; simpa [LC.cutEnv_apply, hj] using this
      · exact h j (not_lt.mp hj)
    rw [if_congr he_iff rfl rfl]
    simp only [LC.cutEnv_apply, if_pos (Nat.lt_succ_self (s : ℕ))]
  · rw [if_neg h, if_neg]
    intro he; exact h fun j _ => congrFun (Prod.mk.inj he).2 j

theorem sum_normSq_propagate_of_blank {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {R : Type} [Fintype R] [DecidableEq R] {κ : Type} [Fintype κ] [DecidableEq κ]
    {VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ}
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) {τ : ℕ}
    {x : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ} (hx : LC.BlankFrom P τ x) :
    ∑ ω, ‖LC.propagate P VA VB τ x ω‖ ^ 2 = ∑ ω, ‖x ω‖ ^ 2 := by
  have h := LC.suffix_cancel P VA VB hA hB (LC.suppLT_one τ) x hx
  rw [LC.lift_one, LC.liftRun_one, Matrix.one_mulVec, Matrix.one_mulVec,
    star_dotProduct_self, star_dotProduct_self] at h
  exact_mod_cast h

theorem refEnv_lens_slotOut_eq {L k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (s : Fin L) :
    (refEnvRegs L k κ).lens (Oreg s) =
      (Lens.pi s (Lens.option HasData.outField)).snd := rfl

theorem op1_slotOut_mul_slotOp_apply {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (VA VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (s : Fin P.L) (A : CMatrix (Dat k))
    (x' x : Fin D) (m' m : P.Mem) (r' r : LC.Ref k) (e' e : LowEnv P k κ) :
    (LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) A) *
      LC.slotOp P (LC.Ref k) VA VB s) ((x', m'), r', e') ((x, m), r, e) =
    if m' = m ∧ r' = r ∧ Function.update e' s none = e then
      match ((refEnvRegs P.L k κ).lens (Oreg s)).get (r', e') with
      | none => 0
      | some v => ∑ v' : Dat k, A v v' *
          (((((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').2 s).elim 0 fun l =>
            P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x)
    else 0 := by
  have hℓ : ((refEnvRegs P.L k κ).lens (Oreg s)).Lawful := (refEnvRegs P.L k κ).lawful (Oreg s)
  rw [Matrix.mul_apply, sum_omega_eq]
  simp_rw [LC.liftRun_apply, LC.slotOp_apply]
  rw [Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single m']
    · simp only [if_true]
      have hpull : ∑ r'' : LC.Ref k, ∑ e'' : LowEnv P k κ,
            (refEnvRegs P.L k κ).op1 (Oreg s) A (r', e') (r'', e'') *
              (if m' = m ∧ r'' = r ∧ Function.update e'' s none = e then
                (e'' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x
              else 0) =
          (((refEnvRegs P.L k κ).op1 (Oreg s) A) *
            Matrix.of fun (q : LC.Ref k × LowEnv P k κ) (_ : LC.Ref k × LowEnv P k κ) =>
              if m' = m ∧ q.1 = r ∧ Function.update q.2 s none = e then
                (q.2 s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x
              else 0) (r', e') (r', e') := by
        rw [Matrix.mul_apply]
        exact (Fintype.sum_prod_type (fun q : LC.Ref k × LowEnv P k κ =>
          (refEnvRegs P.L k κ).op1 (Oreg s) A (r', e') q *
            (if m' = m ∧ q.1 = r ∧ Function.update q.2 s none = e then
              (q.2 s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l x' x
            else 0))).symm
      rw [hpull, TC.Regs.op1]
      cases hg : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r', e') with
      | none =>
        rw [TC.Lens.op_mul_apply_of_get_eq_none hg]
        by_cases hcond : m' = m ∧ r' = r ∧ Function.update e' s none = e <;> simp [hcond]
      | some v =>
        rw [TC.Lens.op_mul_apply_of_get hℓ hg]
        have hset_eq : ∀ v' : Dat k,
            (((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').1 = r' ∧
            Function.update (((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').2 s none =
              Function.update e' s none := by
          intro v'
          rw [refEnv_lens_slotOut_eq]
          simp only [Lens.snd, Lens.pi, Lens.option, Function.update_idem]
          cases he' : e' s with
          | none => simp
          | some w => simp
        simp_rw [Matrix.of_apply, (hset_eq _).1, (hset_eq _).2]
        by_cases hcond : m' = m ∧ r' = r ∧ Function.update e' s none = e <;> simp [hcond]
    · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [hm''.symm]
    · intro hm; exact absurd (Finset.mem_univ m') hm
  · intro x'' _ hx''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hx''.symm]
  · intro hm; exact absurd (Finset.mem_univ x') hm

theorem slotLab_out_set {D k : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {κ : Type} [Fintype κ] [DecidableEq κ] (s : Fin P.L) (l : LC.Lab1 k κ) (v' : Dat k)
    (r' : LC.Ref k) (e' : LowEnv P k κ) (he' : e' s = some (slotLab P s l)) :
    (((refEnvRegs P.L k κ).lens (Oreg s)).get (r', e') = LC.Lab1.outLens.get l) ∧
    (((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').2 s =
      some (slotLab P s (LC.Lab1.outLens.set l v')) := by
  rw [refEnv_lens_slotOut_eq]
  cases hpat : P.pattern s <;>
    simp [Lens.snd, Lens.pi, Lens.option, he', slotLab, hpat, HasData.outField, Lens.sum]

theorem one_kron_BtEnv_mul_LHAux_tagP_left {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (Dat k)) (H : LC.PIdx k)
    (S : Finset (Fin P.L)) (t : Fin P.L) :
    tagPProjRefEnvY P k κ t *
        (((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S) =
      ((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S := by
  rw [← Matrix.mul_assoc, tagPProjRefEnvY, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    tagPProjEnv_mul_BtEnv]

theorem one_kron_RsEnv_comm_tagP {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (lam : ℝ) (s t : Fin P.L) :
    Commute ((1 : CMatrix (Dat k)) ⊗ₖ RsEnv P k κ π lam s) (tagPProjRefEnvY P k κ t) := by
  have hbase : Commute (tagPProjEnv P k κ t) (RsEnv P k κ π lam s) :=
    weightRAt_commute_of_commute (ℛ := refEnvRegs P.L k κ) (retSlots := slotSet P (!π))
      (refEnvTagProjData P k κ) (Ireg s) s lam
      (fun i => (refEnvTagProjData P k κ).tagP_commute_tagC t i)
      (fun a A => (refEnvTagProjData P k κ).tagP_commute_op1 t a A)
  change ((1 : CMatrix (Dat k)) ⊗ₖ RsEnv P k κ π lam s) *
      ((1 : CMatrix (Dat k)) ⊗ₖ tagPProjEnv P k κ t) =
    ((1 : CMatrix (Dat k)) ⊗ₖ tagPProjEnv P k κ t) *
      ((1 : CMatrix (Dat k)) ⊗ₖ RsEnv P k κ π lam s)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hbase.eq]

theorem one_kron_BtEnv_mul_LHAux_tagP_right {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) {θ : ℝ} (hθ : 0 ≤ θ) (lam : ℝ) (D₀ E₀ : CMatrix (Dat k)) (H : LC.PIdx k)
    (S : Finset (Fin P.L)) (t : Fin P.L) :
    (((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S) *
        tagPProjRefEnvY P k κ t =
      ((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S := by
  have hBt_env : BtEnv P k κ π θ D₀ t * tagPProjEnv P k κ t = BtEnv P k κ π θ D₀ t := by
    have h2 := congrArg (fun M : CMatrix (LC.Ref k × LowEnv P k κ) => Mᴴ)
      (tagPProjEnv_mul_BtEnv P π θ D₀ t)
    dsimp only at h2
    rwa [Matrix.conjTranspose_mul, (tagPProjEnv_isHermitian P t).eq,
      (BtEnv_posSemidef P π hθ D₀ t).isHermitian.eq] at h2
  have hBt : ((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * tagPProjRefEnvY P k κ t =
      (1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t := by
    change ((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *
        ((1 : CMatrix (Dat k)) ⊗ₖ tagPProjEnv P k κ t) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hBt_env]
  have hcO_all : ∀ a A, Commute ((refEnvYRegs P k κ).op1 a A) (tagPProjRefEnvY P k κ t) :=
    fun a A => ((refEnvYTagProjData P k κ).tagP_commute_op1 t a A).symm
  have hcC_all : ∀ s, Commute (tagCProjRefEnvY P k κ s) (tagPProjRefEnvY P k κ t) :=
    fun s => ((refEnvYTagProjData P k κ).tagP_commute_tagC t s).symm
  have hcB_all : ∀ s, Commute ((refEnvYRegs P k κ).bellAt (Ireg s) .out)
      (tagPProjRefEnvY P k κ t) :=
    fun s => (commute_bellAt_of_commute_op1 (refEnvYRegs P k κ)
      ((refEnvYTagProjData P k κ).tagP_commute_op1 t) (by intro h; cases h)).symm
  have hcL : Commute (LHAux P k κ π lam E₀ H S) (tagPProjRefEnvY P k κ t) := by
    rw [LHAux]
    refine Commute.sum_left _ _ _ fun s _ => ?_
    have hcW : Commute (WsAux P k κ π lam E₀ s) (tagPProjRefEnvY P k κ t) := by
      have hcD : Commute (DsAux P k κ π lam E₀ s) (tagPProjRefEnvY P k κ t) := by
        rw [DsAux_eq_Rs_bell_Rs]
        have hcR := one_kron_RsEnv_comm_tagP (k := k) (κ := κ) P π lam s t
        have hcOh' : Commute ((refEnvYRegs P k κ).op1 .out E₀)ᴴ (tagPProjRefEnvY P k κ t) := by
          rw [(refEnvYRegs P k κ).op1_conjTranspose]; exact hcO_all .out E₀ᴴ
        exact (((hcOh'.mul_left hcR).mul_left ((hcC_all s).mul_left (hcB_all s))).mul_left
          hcR).mul_left (hcO_all .out E₀)
      have hcA : Commute ((refEnvYRegs P k κ).avAt .out (DsAux P k κ π lam E₀ s))
          (tagPProjRefEnvY P k κ t) := by
        show _ * _ = _ * _
        ext ⟨y₁, r₁, e₁⟩ ⟨y₂, r₂, e₂⟩
        have hdiag : ∀ (a b : TC.Dat k) (M : CMatrix (RefEnvYCfg P k κ)),
            (M * tagPProjRefEnvY P k κ t) (a, r₁, e₁) (b, r₂, e₂) =
              M (a, r₁, e₁) (b, r₂, e₂) * (if isSlotTagP P t (e₂ t) then 1 else 0) ∧
            (tagPProjRefEnvY P k κ t * M) (a, r₁, e₁) (b, r₂, e₂) =
              (if isSlotTagP P t (e₁ t) then 1 else 0) * M (a, r₁, e₁) (b, r₂, e₂) := by
          intro a b M
          have hkr : tagPProjRefEnvY P k κ t =
              Matrix.diagonal (fun p : RefEnvYCfg P k κ =>
                if isSlotTagP P t (p.2.2 t) then (1 : ℂ) else 0) := by
            ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
            by_cases ha : a₁ = a₂ <;> by_cases hbc : (b₁, c₁) = (b₂, c₂) <;>
              simp [ha, hbc, tagPProjRefEnvY, tagPProjEnv, Matrix.kroneckerMap_apply]
          rw [hkr, Matrix.mul_diagonal, Matrix.diagonal_mul]
          exact ⟨rfl, rfl⟩
        rw [(hdiag y₁ y₂ _).1, (hdiag y₁ y₂ _).2]
        have hget : ∀ (y : TC.Dat k) (q : LC.Ref k × LowEnv P k κ),
            ((refEnvYRegs P k κ).lens .out).get (y, q) = some y := fun _ _ => rfl
        have hset : ∀ (y v : TC.Dat k) (q : LC.Ref k × LowEnv P k κ),
            ((refEnvYRegs P k κ).lens .out).set (y, q) v = (v, q) := fun _ _ _ => rfl
        rw [(refEnvYRegs P k κ).avAt_apply_of_get (hget y₁ (r₁, e₁)) (hget y₂ (r₂, e₂))]
        simp only [hset]
        by_cases hy : y₁ = y₂
        · subst hy; simp only [if_true, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hDv := congrFun (congrFun hcD.eq (v, r₁, e₁)) (v, r₂, e₂)
          rw [(hdiag v v _).1, (hdiag v v _).2] at hDv
          calc (2 ^ k : ℂ)⁻¹ * DsAux P k κ π lam E₀ s (v, r₁, e₁) (v, r₂, e₂) *
                (if isSlotTagP P t (e₂ t) then (1 : ℂ) else 0)
              = (2 ^ k : ℂ)⁻¹ * (DsAux P k κ π lam E₀ s (v, r₁, e₁) (v, r₂, e₂) *
                (if isSlotTagP P t (e₂ t) then (1 : ℂ) else 0)) := by ring
            _ = (2 ^ k : ℂ)⁻¹ * ((if isSlotTagP P t (e₁ t) then (1 : ℂ) else 0) *
                DsAux P k κ π lam E₀ s (v, r₁, e₁) (v, r₂, e₂)) := by rw [hDv]
            _ = _ := by ring
        · simp [hy]
      exact hcD.sub_left hcA
    exact (hcO_all (Oreg s) (LC.pauli H)ᵀ).mul_left hcW
  rw [Matrix.mul_assoc, hcL.eq, ← Matrix.mul_assoc, hBt]

theorem one_kron_BtEnv_mul_LHAux_comm_op1_slotOut_of_lt {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (Dat k)) (H : LC.PIdx k)
    {S : Finset (Fin P.L)} {t : Fin P.L} (hS : ∀ s ∈ S, s < t) (A : CMatrix (Dat k)) :
    Commute (((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ H S)
      ((refEnvYRegs P k κ).op1 (Oreg t) A) := by
  have hcB_env : Commute (BtEnv P k κ π θ D₀ t) ((refEnvRegs P.L k κ).op1 (Oreg t) A) := by
    dsimp only [BtEnv]
    exact weightB_commute_op1 (refEnvRegs P.L k κ) (tagPProjEnv P k κ) (slotSet P π)
      (tagPProjEnv_commute_op1 P) θ D₀ t (ref_ne_Oreg t).symm
      (fun j _ => (Ireg_ne_Oreg j t).symm) (Ireg_ne_Oreg t t).symm A
  have hcB : Commute ((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
      ((refEnvYRegs P k κ).op1 (Oreg t) A) := by
    rw [refEnvYRegs, TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by intro h; cases h)]
    change ((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) *
        ((1 : CMatrix (Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 (Oreg t) A) =
      ((1 : CMatrix (Dat k)) ⊗ₖ (refEnvRegs P.L k κ).op1 (Oreg t) A) *
        ((1 : CMatrix (Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hcB_env.eq]
  have hcL : Commute (LHAux P k κ π lam E₀ H S) ((refEnvYRegs P k κ).op1 (Oreg t) A) := by
    rw [LHAux]
    refine Commute.sum_left _ _ _ fun s hs => ?_
    have hst : s ≠ t := ne_of_lt (hS s hs)
    have hcO : Commute ((refEnvYRegs P k κ).op1 (Oreg s) (LC.pauli H)ᵀ)
        ((refEnvYRegs P k κ).op1 (Oreg t) A) :=
      (refEnvYRegs P k κ).op1_commute (fun h => hst (Oreg_injective h)) _ _
    exact hcO.mul_left (WsAux_commute_op1_slotOut P π lam E₀ s t A)
  exact hcB.mul_left hcL

theorem slotOp_out_tagP_mulVec {D k : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (S_sec : Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ) (π : Bool)
    {t : Fin P.L} (ht : t ∈ slotSet P π) {x : LowOmega P k κ → ℂ}
    (hx : LC.blankProj P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ x = x)
    (x' : Fin D) (m' : P.Mem) (r' : LC.Ref k) (e' : LowEnv P k κ) (j v : Dat k)
    (he' : e' t = some (slotLab P t (.tagP j v))) :
    (LC.slotOp P (LC.Ref k) (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso t *ᵥ x)
      ((x', m'), r', e') =
    (Real.sqrt (1 - if π then ηB else ηA) : ℂ) *
      ((Real.sqrt (if π then r else 1) : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) *
      match S_sec.path x', S_sec.qubit x', S_sec.data x' with
      | some .one, some h, some d =>
          if d = v then x ((S_sec.lvl .zero h j, m'), r', Function.update e' t none) else 0
      | _, _, _ => 0 := by
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  have hkraus : P.slotKraus (TC.krausOf VA) (TC.krausOf VB) t (slotLab P t (.tagP j v)) =
      ((Real.sqrt (1 - if π then ηB else ηA) : ℂ) *
        ((Real.sqrt (if π then r else 1) : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)) •
        S_sec.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1) := by
    cases π
    · have hpat : P.pattern t = false := mem_slotSet.mp ht
      simp only [VA, VB, Protocol.slotKraus, hpat, slotLab_of_false P hpat, TC.EnvBox.krausOf_iso,
        Bool.false_eq_true, if_false]
      show (LC.boxA1 S_sec pA ηA ϕ).kraus (.tagP j v) = _
      rw [LC.boxA1, LC.kraus_box1_tagP]
      change (Real.sqrt (1 - ηA) : ℂ) • (((Real.sqrt 1 : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _) = _
      rw [smul_smul]
    · have hpat : P.pattern t = true := mem_slotSet.mp ht
      simp only [VA, VB, Protocol.slotKraus, hpat, slotLab_of_true P hpat, TC.EnvBox.krausOf_iso,
        if_true]
      show (LC.boxB1 S_sec pB ηB r ϕ).kraus (.tagP j v) = _
      rw [LC.boxB1, LC.kraus_box1_tagP]
      change (Real.sqrt (1 - ηB) : ℂ) • (((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) • _) = _
      rw [smul_smul]
  rw [Matrix.mulVec]
  simp only [dotProduct]
  rw [sum_omega_eq]
  dsimp only [VA, VB] at hkraus
  simp_rw [LC.slotOp_apply, he', Option.elim_some, hkraus]
  have hswap : ∀ f : Fin D → P.Mem → LC.Ref k → LowEnv P k κ → ℂ,
      ∑ y, ∑ m'', ∑ r'', ∑ e'', f y m'' r'' e'' =
        ∑ m'', ∑ r'', ∑ e'', ∑ y, f y m'' r'' e'' := fun f => by
    calc ∑ y, ∑ m'', ∑ r'', ∑ e'', f y m'' r'' e''
        = ∑ m'', ∑ y, ∑ r'', ∑ e'', f y m'' r'' e'' := Finset.sum_comm
      _ = ∑ m'', ∑ r'', ∑ y, ∑ e'', f y m'' r'' e'' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m'', ∑ r'', ∑ e'', ∑ y, f y m'' r'' e'' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap, Finset.sum_eq_single m']
  · rw [Finset.sum_eq_single r']
    · rw [Finset.sum_eq_single (Function.update e' t none)]
      · simp only [true_and, if_true, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        congr 1
        rcases S_sec.lvl_or_unusedLvl x' with ⟨p', h', d', rfl⟩ | ⟨a', rfl⟩
        · by_cases hp : p' = .one
          · subst hp
            simp only [Sectors.path_lvl, Sectors.qubit_lvl, Sectors.data_lvl]
            by_cases hd : d' = v
            · subst hd
              rw [if_pos rfl, Finset.sum_eq_single (S_sec.lvl .zero h' j)]
              · simp [Sectors.coreOp_apply_lvl_lvl]
              · intro y _ hy
                rcases S_sec.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨a, rfl⟩
                · simp only [Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.one_apply,
                    true_and]
                  split_ifs with h1 h2 h3
                  · exfalso; apply hy; rw [h1, h2, h3]
                  all_goals simp
                · simp
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [if_neg hd, mul_zero]
              suffices h0 : ∑ y, S_sec.coreOp (Matrix.single TC.Path.one TC.Path.zero 1) 1
                  (Matrix.single v j 1) (S_sec.lvl TC.Path.one h' d') y *
                  x ((y, m'), r', Function.update e' t none) = 0 by
                rw [h0, mul_zero]
              refine Finset.sum_eq_zero fun y _ => ?_
              rcases S_sec.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨a, rfl⟩
              · simp [Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Ne.symm hd]
              · simp
          · simp only [Sectors.path_lvl, Sectors.qubit_lvl, Sectors.data_lvl]
            cases p' with
            | zero =>
              simp only [mul_zero]
              suffices h0 : ∑ y, S_sec.coreOp (Matrix.single TC.Path.one TC.Path.zero 1) 1
                  (Matrix.single v j 1) (S_sec.lvl TC.Path.zero h' d') y *
                  x ((y, m'), r', Function.update e' t none) = 0 by
                rw [h0, mul_zero, mul_zero]
              refine Finset.sum_eq_zero fun y _ => ?_
              rcases S_sec.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨a, rfl⟩
              · simp [Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
              · simp
            | bot =>
              simp only [mul_zero]
              suffices h0 : ∑ y, S_sec.coreOp (Matrix.single TC.Path.one TC.Path.zero 1) 1
                  (Matrix.single v j 1) (S_sec.lvl TC.Path.bot h' d') y *
                  x ((y, m'), r', Function.update e' t none) = 0 by
                rw [h0, mul_zero, mul_zero]
              refine Finset.sum_eq_zero fun y _ => ?_
              rcases S_sec.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨a, rfl⟩
              · simp [Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply]
              · simp
            | one => exact absurd rfl hp
        · simp
      · intro e'' _ he''; exact Finset.sum_eq_zero fun _ _ => by simp [he''.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [hr''.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hm''.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end LAppDerivLowAAux



/-! ### Returning-box success probability and derivative box operators -/

section DerivDefs

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Per-slot successful-return probability of the returning box `!π`: `pA` when `A` returns
(`π = true`, activation `1`) and `r * pB` when `B` returns (`π = false`, activation `r`). -/
def retProb (pA pB r : ℝ) (π : Bool) : ℝ :=
  if π then pA else r * pB

@[simp] theorem retProb_false (pA pB r : ℝ) : retProb pA pB r false = r * pB := rfl
@[simp] theorem retProb_true (pA pB r : ℝ) : retProb pA pB r true = pA := rfl

theorem retProb_nonneg {pA pB r : ℝ} (hpA : 0 ≤ pA) (hpB : 0 ≤ pB) (hr : 0 ≤ r) (π : Bool) :
    0 ≤ retProb pA pB r π := by
  cases π
  · exact mul_nonneg hr hpB
  · exact hpA

theorem retProb_le_one {pA pB r : ℝ} (hpA : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB : pB ≤ 1)
    (hr1 : r ≤ 1) (π : Bool) : retProb pA pB r π ≤ 1 := by
  cases π
  · exact mul_le_one₀ hr1 hpB0 hpB
  · exact hpA

theorem card_retSlots_mul_retProb_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hP : P.CountLE LP.mA LP.mB) (π : Bool) :
    ((slotSet P (!π)).card : ℝ) * retProb (LP.p LP.β) (LP.p LP.c) LP.r π ≤ cs.δ * 4 ^ k := by
  cases π
  · simp only [Bool.not_false, retProb_false, card_slotSet]
    have hcard : (P.slots true : ℝ) ≤ LP.mB := by exact_mod_cast hP.2
    calc (P.slots true : ℝ) * (LP.r * LP.p LP.c)
        ≤ (LP.mB : ℝ) * (LP.r * LP.p LP.c) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg LP.r_pos.le (LP.p_pos LP.c_pos).le)
      _ = LP.r * LP.mB * LP.p LP.c := by ring
      _ = cs.δ * 4 ^ k := LP.expected_successes.2
  · simp only [Bool.not_true, retProb_true, card_slotSet]
    have hcard : (P.slots false : ℝ) ≤ LP.mA := by exact_mod_cast hP.1
    calc (P.slots false : ℝ) * LP.p LP.β
        ≤ (LP.mA : ℝ) * LP.p LP.β :=
          mul_le_mul_of_nonneg_right hcard (LP.p_pos LP.β_pos).le
      _ = cs.δ * 4 ^ k := LP.expected_successes.1

/-- Derivative of a regime-1 box `LC.box1` along `rightFlow` of Pauli `H`:
`((i • outGen S T H) ⊗ₖ activeProj) * V`. -/
def derivBox1 (S : TC.Sectors k D) (p η r : ℝ) (X Z : Matrix.unitaryGroup (TC.Dat k ⊕ κ) ℂ)
    (T : LC.Pair (TC.Dat k)) (H : LC.PIdx k) : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ :=
  ((Complex.I • LC.outGen S T (LC.pauli H)) ⊗ₖ
    (LC.activeProj : CMatrix (LC.Lab1 k κ))) * (LC.box1 S p η r X Z T).iso

/-- Derivative of box `A` along the returning-box flow (definitionally equal to `TC.lowDVA`). -/
def dVA1 (S : TC.Sectors k D) (pA ηA : ℝ) (π : Bool) (H : LC.PIdx k) (ϕ : LC.Theta1 k κ) :
    Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ :=
  if π then
    ((Complex.I • LC.outGen S ϕ.UA (LC.pauli H)) ⊗ₖ
      (LC.activeProj : CMatrix (LC.Lab1 k κ))) * (LC.boxA1 S pA ηA ϕ).iso
  else 0

/-- Derivative of box `B` along the returning-box flow (definitionally equal to `TC.lowDVB`). -/
def dVB1 (S : TC.Sectors k D) (pB ηB r : ℝ) (π : Bool) (H : LC.PIdx k) (ϕ : LC.Theta1 k κ) :
    Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ :=
  if π then 0
  else
    ((Complex.I • LC.outGen S ϕ.VB (LC.pauli H)) ⊗ₖ
      (LC.activeProj : CMatrix (LC.Lab1 k κ))) * (LC.boxB1 S pB ηB r ϕ).iso

theorem dVA1_true (S : TC.Sectors k D) (pA ηA : ℝ) (H : LC.PIdx k) (ϕ : LC.Theta1 k κ) :
    dVA1 S pA ηA true H ϕ = derivBox1 S pA ηA 1 ϕ.Xh ϕ.Zh ϕ.UA H := rfl

theorem dVB1_false (S : TC.Sectors k D) (pB ηB r : ℝ) (H : LC.PIdx k) (ϕ : LC.Theta1 k κ) :
    dVB1 S pB ηB r false H ϕ =
      derivBox1 S pB ηB r ϕ.Yh (Matrix.UnitaryGroup.transpose ϕ.Zh) ϕ.VB H := rfl

end DerivDefs

namespace LAppDerivLowAAux

open TC

theorem krausOf_derivBox1 {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : LC.U (Dat k ⊕ κ)) (T : LC.Pair (Dat k))
    (H : LC.PIdx k) (l : LC.Lab1 k κ) :
    TC.krausOf (derivBox1 S p η r X Z T H) l =
      if l = .idle then 0
      else (Complex.I • LC.outGen S T (LC.pauli H)) * (LC.box1 S p η r X Z T).kraus l := by
  ext x y
  simp only [TC.krausOf, Matrix.of_apply, derivBox1, Matrix.mul_apply, Fintype.sum_prod_type_right,
    Matrix.kroneckerMap_apply, LC.activeProj, LC.idleProj, Matrix.sub_apply, Matrix.one_apply,
    Matrix.single_apply, TC.EnvBox.iso_apply]
  by_cases hl : l = .idle
  · subst hl
    simp only [if_true, true_and, sub_self, mul_zero, zero_mul, Finset.sum_const_zero,
      Matrix.zero_apply]
  · simp only [if_neg hl, show ¬(LC.Lab1.idle = l) from fun h => hl h.symm, false_and, if_false,
      sub_zero]
    rw [Finset.sum_eq_single l]
    · simp only [if_true, mul_one, Matrix.mul_apply]
    · intro l' _ hl'
      exact Finset.sum_eq_zero fun x' _ => by simp [hl'.symm]
    · intro hm; exact absurd (Finset.mem_univ l) hm

theorem outGen_mul_kraus_tagP {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : LC.U (Dat k ⊕ κ)) (T : LC.Pair (Dat k))
    (H : LC.PIdx k) (j v : Dat k) :
    (Complex.I • LC.outGen S T (LC.pauli H)) * (LC.box1 S p η r X Z T).kraus (.tagP j v) = 0 := by
  rw [LC.kraus_box1_tagP, LC.box1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    outGen_mul_coreOp_of_ne_zero S T _ (by decide), smul_zero, smul_zero, smul_zero]

theorem sum_pauli_outGen_kraus_tagC {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Sectors k D) (p η r : ℝ) (X Z : LC.U (Dat k ⊕ κ)) (T : LC.Pair (Dat k))
    (H : LC.PIdx k) (u a : Dat k) :
    ∑ a' : Dat k, (LC.pauli H)ᵀ a a' •
        ((Complex.I • LC.outGen S T (LC.pauli H)) * (LC.box1 S p η r X Z T).kraus (.tagC u a')) =
      Complex.I • ((LC.box1 S p η r X Z T).kraus (.tagC u a) * S.Zh) := by
  let cs : ℂ := (Real.sqrt (1 - η) : ℂ) *
    ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)
  have hsingle_term : ∀ a' : Dat k,
      LC.outGen S T (LC.pauli H) * (LC.box1 S p η r X Z T).kraus (.tagC u a') =
        cs • ∑ h : Fin 2, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
          ((LC.flowSign h : ℂ) • ((T.get h : CMatrix (Dat k)) *
            (LC.pauli H * Matrix.single a' u 1))) := by
    intro a'
    rw [LC.kraus_box1_tagC, LC.box1]
    simp only [cs, LC.outGen, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
      Sectors.coreOp_mul_coreOp, single_mul_single_path, single_mul_single_fin2,
      if_true, mul_one, smul_smul, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single h]
    · simp only [if_true, Matrix.smul_mul, Sectors.coreOp_smul_right]
      have hu : (T.get h : CMatrix (Dat k))ᴴ * (T.get h : CMatrix (Dat k)) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (T.get h).2
      congr 2
      calc (T.get h : CMatrix (Dat k)) * LC.pauli H * (T.get h : CMatrix (Dat k))ᴴ *
              ((T.get h : CMatrix (Dat k)) * Matrix.single a' u 1)
          = (T.get h : CMatrix (Dat k)) * LC.pauli H *
              ((T.get h : CMatrix (Dat k))ᴴ * (T.get h : CMatrix (Dat k))) *
              Matrix.single a' u 1 := by simp only [Matrix.mul_assoc]
        _ = (T.get h : CMatrix (Dat k)) * (LC.pauli H * Matrix.single a' u 1) := by
              rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    · intro h' _ hh'; rw [if_neg hh', Sectors.coreOp_zero_mid]
    · intro hm; exact absurd (Finset.mem_univ h) hm
  have hsum_single : ∑ a' : Dat k, (LC.pauli H)ᵀ a a' • (LC.pauli H * Matrix.single a' u 1) =
      Matrix.single a u 1 := by
    have h1 : ∑ a' : Dat k, (LC.pauli H)ᵀ a a' • Matrix.single a' u (1 : ℂ) =
        LC.pauli H * Matrix.single a u 1 := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
        Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single a]
        · by_cases hy : y = u <;> simp [hy]
        · intro b _ hb; simp [hb.symm]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      · intro a' _ ha'; simp [ha']
      · intro hm; exact absurd (Finset.mem_univ x) hm
    have h2 : ∑ a' : Dat k, (LC.pauli H)ᵀ a a' • (LC.pauli H * Matrix.single a' u 1) =
        LC.pauli H * ∑ a' : Dat k, (LC.pauli H)ᵀ a a' • Matrix.single a' u 1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => (Matrix.mul_smul _ _ _).symm
    rw [h2, h1, ← Matrix.mul_assoc, LC.pauli_mul_self, Matrix.one_mul]
  have hZh_mul : ∀ h : Fin 2,
      S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
          ((LC.flowSign h : ℂ) • ((T.get h : CMatrix (Dat k)) * Matrix.single a u 1)) =
        S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
          ((T.get h : CMatrix (Dat k)) * Matrix.single a u 1) * S.Zh := by
    intro h
    ext x y
    rw [Matrix.mul_apply]
    rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨i, rfl⟩
    · rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨j, rfl⟩
      · rw [Finset.sum_eq_single (S.lvl py hy uy)]
        · rw [Sectors.coreOp_apply_lvl_lvl, Sectors.coreOp_apply_lvl_lvl, Sectors.Zh,
            Sectors.qubitOp_apply_lvl_lvl, if_pos ⟨rfl, rfl⟩,
            Matrix.smul_apply, smul_eq_mul]
          by_cases hh : h = hy
          · subst hh; fin_cases h <;> simp [LC.flowSign]
          · simp [Matrix.single_apply, hh]
        · intro z _ hz
          rcases S.lvl_or_unusedLvl z with ⟨pz, hzz, uz, rfl⟩ | ⟨j, rfl⟩
          · rw [Sectors.Zh, Sectors.qubitOp_apply_lvl_lvl]
            split_ifs with hpz
            · rcases hpz with ⟨rfl, rfl⟩
              have hne : hzz ≠ hy := fun hh => hz (by subst hh; rfl)
              fin_cases hzz <;> fin_cases hy <;> simp_all
            · simp
          · simp [Sectors.Zh, Sectors.qubitOp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Sectors.coreOp_apply_unusedLvl_right]
        symm
        refine Finset.sum_eq_zero fun z _ => ?_
        rcases S.lvl_or_unusedLvl z with ⟨pz, hzz, uz, rfl⟩ | ⟨j', rfl⟩
        · simp [Sectors.Zh, Sectors.qubitOp]
        · rw [Sectors.coreOp_apply_unusedLvl_right, zero_mul]
    · rw [Sectors.coreOp_apply_unusedLvl_left]
      symm
      exact Finset.sum_eq_zero fun z _ => by rw [Sectors.coreOp_apply_unusedLvl_left, zero_mul]
  calc ∑ a' : Dat k, (LC.pauli H)ᵀ a a' •
          ((Complex.I • LC.outGen S T (LC.pauli H)) * (LC.box1 S p η r X Z T).kraus (.tagC u a'))
      = Complex.I • (cs • ∑ h : Fin 2,
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
            ((LC.flowSign h : ℂ) • ((T.get h : CMatrix (Dat k)) *
              ∑ a' : Dat k, (LC.pauli H)ᵀ a a' • (LC.pauli H * Matrix.single a' u 1)))) := by
          simp_rw [Matrix.smul_mul, hsingle_term, smul_comm _ Complex.I, smul_comm _ cs,
            ← Finset.smul_sum]
          congr 2
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.smul_sum, coreOp_sum_right]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [← Sectors.coreOp_smul_right, smul_comm _ (LC.flowSign h : ℂ), Matrix.mul_smul]
    _ = Complex.I • (cs • ∑ h : Fin 2,
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single h h 1)
            ((T.get h : CMatrix (Dat k)) * Matrix.single a u 1) * S.Zh) := by
          rw [hsum_single]
          congr 2
          exact Finset.sum_congr rfl fun h _ => hZh_mul h
    _ = Complex.I • ((LC.box1 S p η r X Z T).kraus (.tagC u a) * S.Zh) := by
          rw [← Finset.sum_mul, LC.kraus_box1_tagC, LC.box1]
          simp only [cs, Matrix.smul_mul, smul_smul]

end LAppDerivLowAAux

/-! ### `[L24]`: slot-derivative centering, Gram orthogonality and prefix norm -/

section L24

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Box-level centering of `derivBox1` for traceless Paulis `H ≠ 0`. -/
theorem box1_deriv_centered (S : TC.Sectors k D) (p η r : ℝ)
    (X Z : Matrix.unitaryGroup (TC.Dat k ⊕ κ) ℂ) (T : LC.Pair (TC.Dat k))
    {H : LC.PIdx k} (hH : H ≠ 0) :
    (LC.box1 S p η r X Z T).isoᴴ * derivBox1 S p η r X Z T H = 0 := by
  have htr : (LC.pauli H).trace = 0 := by rw [LC.trace_pauli, if_neg hH]
  simp only [derivBox1, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]
  rw [LC.box1_centered S p η r X Z T (LC.pauli H) htr, smul_zero]

/-- **Box-level `[L24]`** (`weights.tex` line 273):
`(T'_{H})ᴴ T'_{G} = r p δ_{H G} Π_1` for all `H, G : LC.PIdx k` and `p, η, r ∈ [0, 1]`. -/
theorem box1_deriv_gram (S : TC.Sectors k D) {p η r : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : Matrix.unitaryGroup (TC.Dat k ⊕ κ) ℂ) (T : LC.Pair (TC.Dat k)) (H G : LC.PIdx k) :
    (derivBox1 S p η r X Z T H)ᴴ * derivBox1 S p η r X Z T G =
      (if H = G then ((r * p : ℝ) : ℂ) else 0) • S.pathProj .one := by
  have hη_sq : star (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ) +
      star (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) = 1 := by
    rw [LAppDerivLowAAux.star_ofReal_sqrt_mul (sub_nonneg.mpr hη.2),
      LAppDerivLowAAux.star_ofReal_sqrt_mul hη.1, ← Complex.ofReal_add]
    norm_num
  have hsc :
      (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
        star ((Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) =
      ((r * p / (2 ^ k : ℝ) : ℝ) : ℂ) := by
    simp only [star_mul']
    calc (Real.sqrt r : ℂ) * (Real.sqrt p : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹ *
            (star (Real.sqrt r : ℂ) * star (Real.sqrt p : ℂ) * star (Real.sqrt (2 ^ k) : ℂ)⁻¹)
        = (star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
            (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
            (star (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹) := by ring
      _ = (r : ℂ) * (p : ℂ) * ((2 ^ k : ℝ) : ℂ)⁻¹ := by
            rw [LAppDerivLowAAux.star_ofReal_sqrt_mul hr.1,
              LAppDerivLowAAux.star_ofReal_sqrt_mul hp.1,
              LAppDerivLowAAux.star_inv_sqrt_mul (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k)]
      _ = ((r * p / (2 ^ k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  let Xb := LC.box1 S p η r X Z T
  let KH : CMatrix (Fin D) := LC.outGen S T (LC.pauli H)
  let KG : CMatrix (Fin D) := LC.outGen S T (LC.pauli G)
  have hprod : (derivBox1 S p η r X Z T H)ᴴ * derivBox1 S p η r X Z T G =
      Xb.isoᴴ * (((KHᴴ * KG) ⊗ₖ (LC.activeProj : CMatrix (LC.Lab1 k κ))) * Xb.iso) := by
    simp only [derivBox1, Xb, KH, KG, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      LAppDerivLowAAux.activeProj_isHermitian.eq]
    calc Xb.isoᴴ * ((-Complex.I • KHᴴ) ⊗ₖ LC.activeProj) *
            (((Complex.I • KG) ⊗ₖ LC.activeProj) * Xb.iso)
        = Xb.isoᴴ * ((((-Complex.I • KHᴴ) * (Complex.I • KG)) ⊗ₖ
            (LC.activeProj * LC.activeProj)) * Xb.iso) := by
              rw [Matrix.mul_assoc Xb.isoᴴ, ← Matrix.mul_assoc ((-Complex.I • KHᴴ) ⊗ₖ _),
                ← Matrix.mul_kronecker_mul]
      _ = Xb.isoᴴ * (((KHᴴ * KG) ⊗ₖ LC.activeProj) * Xb.iso) := by
              rw [LAppDerivLowAAux.activeProj_mul_self, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                show -Complex.I * Complex.I = 1 by simp [Complex.I_mul_I], one_smul]
  rw [hprod, ← Matrix.mul_assoc, TC.EnvBox.gram_insertion]
  have hterm_zero : ∀ b b' : LC.Br1 k,
      (∀ u a, b ≠ .ret u a) ∨ (∀ u a, b' ≠ .ret u a) →
      Xb.gramWith LC.activeProj b b' • ((Xb.B b)ᴴ * (KHᴴ * KG) * Xb.B b') = 0 := by
    intro b b' hnb
    rcases hnb with h | h
    · cases b with
      | ret u a => exact absurd rfl (h u a)
      | idle =>
        have hg : Xb.gramWith LC.activeProj .idle b' = 0 := by
          rw [TC.EnvBox.gramWith_apply]
          by_cases hb' : b' = .idle
          · subst hb'
            change star (Pi.single LC.Lab1.idle (1 : ℂ)) ⬝ᵥ
              (LC.activeProj *ᵥ Pi.single LC.Lab1.idle (1 : ℂ)) = 0
            rw [LAppDerivLowAAux.activeProj_mulVec_idle, dotProduct_zero]
          · have hidle : Xb.e b' .idle = 0 :=
              LAppDerivLowAAux.box1_e_idle_eq_zero S p η r X Z T hb'
            rw [LAppDerivLowAAux.activeProj_mulVec_of_ne_idle _ hidle]
            change star (Pi.single LC.Lab1.idle (1 : ℂ)) ⬝ᵥ Xb.e b' = 0
            simp [hidle]
        rw [hg, zero_smul]
      | out j v =>
        simp only [Xb, LC.box1, Matrix.conjTranspose_smul, Matrix.smul_mul]
        rw [LAppDerivLowAAux.conjTranspose_coreOp_mul_outGen_conj_mul_outGen_of_ne_zero
          S T H G (by decide), Matrix.zero_mul, smul_zero, smul_zero]
      | fail u =>
        simp only [Xb, LC.box1, Matrix.conjTranspose_smul, Matrix.smul_mul]
        rw [LAppDerivLowAAux.conjTranspose_coreOp_mul_outGen_conj_mul_outGen_of_ne_zero
          S T H G (by decide), Matrix.zero_mul, smul_zero, smul_zero]
      | bot =>
        simp only [Xb, LC.box1, TC.Sectors.pathProj, Matrix.conjTranspose_smul, Matrix.smul_mul]
        rw [LAppDerivLowAAux.conjTranspose_coreOp_mul_outGen_conj_mul_outGen_of_ne_zero
          S T H G (by decide), Matrix.zero_mul, smul_zero, smul_zero]
      | unused =>
        have hB : Xb.B .unused = (Real.sqrt r : ℂ) • S.unusedProj := rfl
        have hz : S.unusedProj * (KHᴴ * KG) = 0 := by
          dsimp only [KH, KG]
          rw [LAppDerivLowAAux.outGen_conjTranspose_mul_outGen, Finset.mul_sum]
          exact Finset.sum_eq_zero fun h _ => TC.Sectors.unusedProj_mul_coreOp _ _ _ _
        rw [hB, Matrix.conjTranspose_smul, TC.Sectors.conjTranspose_unusedProj,
          Matrix.smul_mul, Matrix.smul_mul, hz, Matrix.zero_mul, smul_zero, smul_zero]
    · cases b' with
      | ret u a => exact absurd rfl (h u a)
      | idle =>
        have hg : Xb.gramWith LC.activeProj b .idle = 0 := by
          rw [TC.EnvBox.gramWith_apply]
          change star (Xb.e b) ⬝ᵥ (LC.activeProj *ᵥ Pi.single LC.Lab1.idle (1 : ℂ)) = 0
          rw [LAppDerivLowAAux.activeProj_mulVec_idle, dotProduct_zero]
        rw [hg, zero_smul]
      | out j v =>
        have hB : Xb.B (.out j v) = ((Real.sqrt r : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹) •
            S.coreOp (Matrix.single .one .zero 1) 1 (Matrix.single v j 1) := rfl
        rw [hB, Matrix.mul_smul, Matrix.mul_assoc _ (KHᴴ * KG),
          LAppDerivLowAAux.outGen_conj_mul_outGen_mul_coreOp_of_ne_zero S T H G (by decide),
          Matrix.mul_zero, smul_zero, smul_zero]
      | fail u =>
        have hB : Xb.B (.fail u) = ((Real.sqrt r : ℂ) * (Real.sqrt (1 - p) : ℂ)) •
            S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single 0 u 1) := rfl
        rw [hB, Matrix.mul_smul, Matrix.mul_assoc _ (KHᴴ * KG),
          LAppDerivLowAAux.outGen_conj_mul_outGen_mul_coreOp_of_ne_zero S T H G (by decide),
          Matrix.mul_zero, smul_zero, smul_zero]
      | bot =>
        have hB : Xb.B .bot = (Real.sqrt r : ℂ) •
            S.coreOp (Matrix.single .bot .bot 1) 1 1 := rfl
        rw [hB, Matrix.mul_smul, Matrix.mul_assoc _ (KHᴴ * KG),
          LAppDerivLowAAux.outGen_conj_mul_outGen_mul_coreOp_of_ne_zero S T H G (by decide),
          Matrix.mul_zero, smul_zero, smul_zero]
      | unused =>
        have hB : Xb.B .unused = (Real.sqrt r : ℂ) • S.unusedProj := rfl
        have hz : (KHᴴ * KG) * S.unusedProj = 0 := by
          dsimp only [KH, KG]
          rw [LAppDerivLowAAux.outGen_conjTranspose_mul_outGen, Finset.sum_mul]
          exact Finset.sum_eq_zero fun h _ => TC.Sectors.coreOp_mul_unusedProj _ _ _ _
        rw [hB, Matrix.mul_smul, Matrix.mul_assoc _ (KHᴴ * KG) S.unusedProj, hz, Matrix.mul_zero,
          smul_zero, smul_zero]
  rw [LC.Br1.sum_univ]
  have hkill_row : ∀ b : LC.Br1 k, (∀ u a, b ≠ .ret u a) →
      ∑ b', Xb.gramWith LC.activeProj b b' • ((Xb.B b)ᴴ * (KHᴴ * KG) * Xb.B b') = 0 :=
    fun b hb => Finset.sum_eq_zero fun b' _ => hterm_zero b b' (Or.inl hb)
  rw [show (∑ j : TC.Dat k, ∑ v : TC.Dat k, ∑ b',
        Xb.gramWith LC.activeProj (.out j v) b' •
          ((Xb.B (.out j v))ᴴ * (KHᴴ * KG) * Xb.B b')) = 0 from
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => hkill_row _ (by simp),
    show (∑ u : TC.Dat k, ∑ b',
        Xb.gramWith LC.activeProj (.fail u) b' •
          ((Xb.B (.fail u))ᴴ * (KHᴴ * KG) * Xb.B b')) = 0 from
      Finset.sum_eq_zero fun u _ => hkill_row _ (by simp),
    hkill_row .idle (by simp), hkill_row .bot (by simp), hkill_row .unused (by simp)]
  simp only [zero_add, add_zero]
  have hret_sum : ∀ u a : TC.Dat k,
      ∑ b', Xb.gramWith LC.activeProj (.ret u a) b' •
          ((Xb.B (.ret u a))ᴴ * (KHᴴ * KG) * Xb.B b') =
        (Xb.B (.ret u a))ᴴ * (KHᴴ * KG) * Xb.B (.ret u a) := by
    intro u a
    rw [LC.Br1.sum_univ]
    have hkill_col : ∀ b' : LC.Br1 k, (∀ u' a', b' ≠ .ret u' a') →
        Xb.gramWith LC.activeProj (.ret u a) b' •
          ((Xb.B (.ret u a))ᴴ * (KHᴴ * KG) * Xb.B b') = 0 :=
      fun b' hb' => hterm_zero (.ret u a) b' (Or.inr hb')
    rw [show (∑ j : TC.Dat k, ∑ v : TC.Dat k,
          Xb.gramWith LC.activeProj (.ret u a) (.out j v) •
            ((Xb.B (.ret u a))ᴴ * (KHᴴ * KG) * Xb.B (.out j v))) = 0 from
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => hkill_col _ (by simp),
      show (∑ u' : TC.Dat k,
          Xb.gramWith LC.activeProj (.ret u a) (.fail u') •
            ((Xb.B (.ret u a))ᴴ * (KHᴴ * KG) * Xb.B (.fail u'))) = 0 from
        Finset.sum_eq_zero fun u' _ => hkill_col _ (by simp),
      hkill_col .idle (by simp), hkill_col .bot (by simp), hkill_col .unused (by simp)]
    simp only [zero_add, add_zero]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single a]
      · have hg : Xb.gramWith LC.activeProj (.ret u a) (.ret u a) = 1 := by
          rw [TC.EnvBox.gramWith_apply, LAppDerivLowAAux.activeProj_mulVec_of_ne_idle _
            (LAppDerivLowAAux.box1_e_idle_eq_zero S p η r X Z T (by simp))]
          simpa [Xb, LC.box1] using LAppDerivLowAAux.envC_orthonormal_self hη X Z u a u a
        rw [hg, one_smul]
      · intro a' _ ha'
        have hg : Xb.gramWith LC.activeProj (.ret u a) (.ret u a') = 0 := by
          rw [TC.EnvBox.gramWith_apply, LAppDerivLowAAux.activeProj_mulVec_of_ne_idle _
            (LAppDerivLowAAux.box1_e_idle_eq_zero S p η r X Z T (by simp))]
          simpa [Xb, LC.box1, ha'.symm] using
            LAppDerivLowAAux.envC_orthonormal_self hη X Z u a u a'
        rw [hg, zero_smul]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun a' _ => by
        have hg : Xb.gramWith LC.activeProj (.ret u a) (.ret u' a') = 0 := by
          rw [TC.EnvBox.gramWith_apply, LAppDerivLowAAux.activeProj_mulVec_of_ne_idle _
            (LAppDerivLowAAux.box1_e_idle_eq_zero S p η r X Z T (by simp))]
          simpa [Xb, LC.box1, hu'.symm] using
            LAppDerivLowAAux.envC_orthonormal_self hη X Z u a u' a'
        rw [hg, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ u) hm
  simp_rw [hret_sum]
  have hret_val : ∀ u a : TC.Dat k,
      (Xb.B (.ret u a))ᴴ * (KHᴴ * KG) * Xb.B (.ret u a) =
        ((r * p / (2 ^ k : ℝ) : ℝ) : ℂ) •
          ((LC.pauli H * LC.pauli G) a a •
            S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1)) := by
    intro u a
    simp only [Xb, LC.box1, KH, KG, LAppDerivLowAAux.outGen_conjTranspose_mul_outGen,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Finset.sum_mul, Finset.mul_sum, TC.Sectors.conjTranspose_coreOp,
      Matrix.conjTranspose_single, star_one, TC.Sectors.coreOp_mul_coreOp,
      LAppDerivLowAAux.single_mul_single_path, LAppDerivLowAAux.single_mul_single_fin2,
      if_true, mul_one, ← Finset.smul_sum]
    rw [hsc, mul_smul]
    congr 1
    calc ∑ h₂ : Fin 2, ∑ h : Fin 2, ∑ h₁ : Fin 2,
          S.coreOp (Matrix.single .one .one 1)
            ((if h₁ = h then Matrix.single h₁ h 1 else 0) * Matrix.single h₂ h₂ 1)
            (((T.get h₁ : CMatrix (TC.Dat k)) * Matrix.single a u 1)ᴴ *
              ((T.get h : CMatrix (TC.Dat k)) * (LC.pauli H * LC.pauli G) *
                (T.get h : CMatrix (TC.Dat k))ᴴ) *
              ((T.get h₂ : CMatrix (TC.Dat k)) * Matrix.single a u 1))
        = ∑ h : Fin 2,
            S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
              ((LC.pauli H * LC.pauli G) a a • Matrix.single u u 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_eq_single h]
          · rw [Finset.sum_eq_single h]
            · simp only [if_true, LAppDerivLowAAux.single_mul_single_fin2, mul_one]
              congr 1
              have hu : (T.get h : CMatrix (TC.Dat k))ᴴ * (T.get h : CMatrix (TC.Dat k)) = 1 := by
                simpa [Matrix.star_eq_conjTranspose] using
                  Matrix.mem_unitaryGroup_iff'.mp (T.get h).2
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
              calc Matrix.single u a (1 : ℂ) * (T.get h : CMatrix (TC.Dat k))ᴴ *
                      ((T.get h : CMatrix (TC.Dat k)) * (LC.pauli H * LC.pauli G) *
                        (T.get h : CMatrix (TC.Dat k))ᴴ) *
                      ((T.get h : CMatrix (TC.Dat k)) * Matrix.single a u 1)
                  = Matrix.single u a (1 : ℂ) *
                      ((T.get h : CMatrix (TC.Dat k))ᴴ * (T.get h : CMatrix (TC.Dat k))) *
                      (LC.pauli H * LC.pauli G) *
                      ((T.get h : CMatrix (TC.Dat k))ᴴ * (T.get h : CMatrix (TC.Dat k))) *
                      Matrix.single a u 1 := by simp only [Matrix.mul_assoc]
                _ = Matrix.single u a (1 : ℂ) * (LC.pauli H * LC.pauli G) *
                      Matrix.single a u 1 := by rw [hu, Matrix.mul_one, Matrix.mul_one]
                _ = (LC.pauli H * LC.pauli G) a a • Matrix.single u u 1 := by
                      generalize LC.pauli H * LC.pauli G = M
                      ext x y
                      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply,
                        smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
                      rw [Finset.sum_eq_single a]
                      · rw [Finset.sum_eq_single a]
                        · by_cases hx : u = x <;> by_cases hy : u = y <;> simp [hx, hy, eq_comm]
                        · intro b _ hb; simp [hb.symm]
                        · intro hm; exact absurd (Finset.mem_univ a) hm
                      · intro b _ hb; simp [hb.symm]
                      · intro hm; exact absurd (Finset.mem_univ a) hm
            · intro h₁ _ hh₁; simp [hh₁]
            · intro hm; exact absurd (Finset.mem_univ h) hm
          · intro h₂ _ hh₂
            refine Finset.sum_eq_zero fun h₁ _ => ?_
            by_cases hh : h₁ = h
            · subst hh; simp [hh₂.symm]
            · simp [hh]
          · intro hm; exact absurd (Finset.mem_univ h) hm
      _ = S.coreOp (Matrix.single .one .one 1) 1
            ((LC.pauli H * LC.pauli G) a a • Matrix.single u u 1) := by
          rw [← LAppDerivLowAAux.coreOp_sum_mid, Matrix.sum_single_one]
      _ = (LC.pauli H * LC.pauli G) a a •
            S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) :=
          TC.Sectors.coreOp_smul_right _ _ _ _ _
  have hsum_ret :
      ∑ u : TC.Dat k, ∑ a : TC.Dat k,
          ((r * p / (2 ^ k : ℝ) : ℝ) : ℂ) •
            ((LC.pauli H * LC.pauli G) a a •
              S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1)) =
        (((r * p / (2 ^ k : ℝ) : ℝ) : ℂ) * ∑ a : TC.Dat k, (LC.pauli H * LC.pauli G) a a) •
          S.pathProj .one := by
    have hinner : ∀ u : TC.Dat k,
        ∑ a : TC.Dat k, ((r * p / (2 ^ k : ℝ) : ℝ) : ℂ) •
            ((LC.pauli H * LC.pauli G) a a •
              S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1)) =
          (((r * p / (2 ^ k : ℝ) : ℝ) : ℂ) * ∑ a : TC.Dat k, (LC.pauli H * LC.pauli G) a a) •
            S.coreOp (Matrix.single .one .one 1) 1 (Matrix.single u u 1) := by
      intro u
      rw [← Finset.smul_sum, ← Finset.sum_smul, mul_smul]
    simp_rw [hinner]
    rw [← Finset.smul_sum, ← LAppDerivLowAAux.coreOp_sum_right, Matrix.sum_single_one]
    rfl
  simp_rw [hret_val]
  rw [hsum_ret]
  have htr : ∑ a : TC.Dat k, (LC.pauli H * LC.pauli G) a a =
      if H = G then (2 ^ k : ℂ) else 0 := by
    simpa [Matrix.trace, Matrix.diag] using LC.trace_pauli_mul H G
  rw [htr]
  by_cases hHG : H = G
  · rw [if_pos hHG, if_pos hHG]
    congr 1
    have h2 : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)
    push_cast
    field_simp [h2]
  · rw [if_neg hHG, if_neg hHG, mul_zero, zero_smul]

theorem dSlot_eq_zero_of_notMem {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) (H : LC.PIdx k) (ϕ : LC.Theta1 k κ)
    {i : Fin P.L} (hi : i ∉ slotSet P (!π)) :
    LC.slotOp P R (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) i = 0 := by
  cases π
  · have hpat : P.pattern i = false := by
      cases hp : P.pattern i <;> simp [hp] at hi ⊢
    exact LC.slotOp_eq_zero_of_false P _ hpat
  · have hpat : P.pattern i = true := by
      cases hp : P.pattern i <;> simp [hp] at hi ⊢
    exact LC.slotOp_eq_zero_of_true P _ hpat

theorem slotDeriv_centered {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (π : Bool) {H : LC.PIdx k} (hH : H ≠ 0)
    (ϕ : LC.Theta1 k κ) (i : Fin P.L) :
    LC.CenteredIns P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso i
      (LC.slotOp P R (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) i) := by
  by_cases hi : i ∈ slotSet P (!π)
  · cases π
    · have hpat : P.pattern i = true := mem_slotSet.mp hi
      exact LC.centeredIns_of_gram_of_true P _ _ hpat _
        (box1_deriv_centered S pB ηB r _ _ _ hH)
    · have hpat : P.pattern i = false := mem_slotSet.mp hi
      exact LC.centeredIns_of_gram_of_false P _ _ hpat _
        (box1_deriv_centered S pA ηA 1 _ _ _ hH)
  · rw [dSlot_eq_zero_of_notMem P S pA ηA pB ηB r π H ϕ hi]
    simp [LC.CenteredIns]

/-- **Plan `slotDeriv_gram`** (`[L24]`, `weights.tex` lines 272–274):
`(T'_{i, H})† T'_{i, G} = retProb · δ_{H G} · Π_1 · blankProj i` at every returning slot `i`,
and `0` at every outward slot. -/
theorem slotDeriv_gram {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (ϕ : LC.Theta1 k κ)
    (H G : LC.PIdx k) (i : Fin P.L) :
    (LC.slotOp P R (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) i)ᴴ *
        LC.slotOp P R (dVA1 S pA ηA π G ϕ) (dVB1 S pB ηB r π G ϕ) i =
      if P.pattern i = !π ∧ H = G then
        ((retProb pA pB r π : ℝ) : ℂ) •
          (LC.liftData P R (LC.Lab1 k κ) (LC.Lab1 k κ) (S.pathProj .one) *
            LC.blankProj P R (LC.Lab1 k κ) (LC.Lab1 k κ) i)
      else 0 := by
  rw [LC.slotOp_conjTranspose_mul_slotOp]
  cases hpat : P.pattern i <;> cases π
  · rw [LC.slotBox_gram_of_false P _ _ hpat]
    simp [dVA1]
  · rw [LC.slotBox_gram_of_false P _ _ hpat]
    simp only [Bool.not_true, true_and, retProb_true]
    rw [dVA1_true, dVA1_true, box1_deriv_gram S hpA hηA ⟨zero_le_one, le_rfl⟩ _ _ _ H G]
    by_cases hHG : H = G
    · rw [if_pos hHG, if_pos hHG, one_mul]
      ext a b
      simp [LC.liftData, Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [hHG]
  · rw [LC.slotBox_gram_of_true P _ _ hpat]
    simp only [Bool.not_false, true_and, retProb_false]
    rw [dVB1_false, dVB1_false, box1_deriv_gram S hpB hηB hr _ _ _ H G]
    by_cases hHG : H = G
    · rw [if_pos hHG, if_pos hHG]
      ext a b
      simp [LC.liftData, Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [hHG]
  · rw [LC.slotBox_gram_of_true P _ _ hpat]
    simp [dVB1]

/-- Per-slot squared-norm bound from `slotDeriv_gram`:
`‖∂S_{i, H} x‖² ≤ retProb · ‖x‖²`. -/
theorem slotDeriv_normSq_le {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (ϕ : LC.Theta1 k κ)
    (H : LC.PIdx k) (i : Fin P.L) (x : LC.Omega P R (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ) :
    ∑ ω, ‖(LC.slotOp P R (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) i *ᵥ x) ω‖ ^ 2 ≤
      retProb pA pB r π * ∑ ω, ‖x ω‖ ^ 2 := by
  let S' := LC.slotOp P R (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) i
  have hnorm : ∑ ω, ‖(S' *ᵥ x) ω‖ ^ 2 = (star x ⬝ᵥ ((S'ᴴ * S') *ᵥ x)).re := by
    have hc : ((∑ ω, ‖(S' *ᵥ x) ω‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ ((S'ᴴ * S') *ᵥ x) := by
      rw [← LAppDerivLowAAux.star_dotProduct_self, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    have := congrArg Complex.re hc
    simpa only [Complex.ofReal_re] using this
  rw [hnorm, slotDeriv_gram P S hpA hηA hpB hηB hr π ϕ H H i]
  by_cases hpat : P.pattern i = !π
  · rw [if_pos ⟨hpat, rfl⟩, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left
      (LAppDerivLowAAux.liftData_pathProj_blankProj_mulVec_normSq_le P S i x)
      (retProb_nonneg hpA.1 hpB.1 hr.1 π)
  · rw [if_neg (fun h => hpat h.1), Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
    exact mul_nonneg (retProb_nonneg hpA.1 hpB.1 hr.1 π)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **`[L24]`(4), prefix derivative bound** (`weights.tex` line 276):
`‖∂_H v(τ)‖² ≤ |{i ∈ slotSet P (!π) | i < τ}| · retProb · ‖ψ‖²`. -/
theorem derivHist_normSq_le {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (ϕ : LC.Theta1 k κ)
    {H : LC.PIdx k} (hH : H ≠ 0) (ψ : (Fin 2 × Fin D) × R → ℂ) (τ : ℕ) :
    ∑ ω, ‖LC.derivHist P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso
        (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) ψ τ ω‖ ^ 2 ≤
      (((slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < τ)).card : ℝ) *
        retProb pA pB r π * ∑ x, ‖ψ x‖ ^ 2 := by
  have hA := LC.boxA1_iso S hpA hηA ϕ
  have hB := LC.boxB1_iso S hpB hηB hr ϕ
  rw [LC.derivHist_normSq P _ _ _ _ hA hB (slotDeriv_centered P S pA ηA pB ηB r π hH ϕ) ψ τ]
  have hfilt : ∑ j ∈ Finset.univ.filter (fun j : Fin P.L => (j : ℕ) < τ),
        ∑ ω, ‖(LC.slotOp P R (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) j *ᵥ
          LC.history P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso ψ (j : ℕ)) ω‖ ^ 2 =
      ∑ j ∈ (slotSet P (!π)).filter (fun j : Fin P.L => (j : ℕ) < τ),
        ∑ ω, ‖(LC.slotOp P R (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) j *ᵥ
          LC.history P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso ψ (j : ℕ)) ω‖ ^ 2 := by
    refine (Finset.sum_subset (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2) ?_).symm
    intro j hj hnot
    have hnotmem : j ∉ slotSet P (!π) := fun hm =>
      hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hj).2⟩)
    rw [dSlot_eq_zero_of_notMem P S pA ηA pB ηB r π H ϕ hnotmem, Matrix.zero_mulVec]
    simp
  rw [hfilt]
  calc _ ≤ ∑ _j ∈ (slotSet P (!π)).filter (fun j : Fin P.L => (j : ℕ) < τ),
          (retProb pA pB r π * ∑ x, ‖ψ x‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := slotDeriv_normSq_le P S hpA hηA hpB hηB hr π ϕ H j
            (LC.history P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso ψ (j : ℕ))
          have h2 : ∑ ω, ‖LC.history P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso
              ψ (j : ℕ) ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
            have hk := LC.history_inner P _ _ hA hB ψ ψ (j : ℕ)
            rw [LAppDerivLowAAux.star_dotProduct_self, LAppDerivLowAAux.star_dotProduct_self] at hk
            exact_mod_cast hk
          rwa [h2] at h1
    _ = (((slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < τ)).card : ℝ) *
          retProb pA pB r π * ∑ x, ‖ψ x‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem derivHist_normSq_le_card {R : Type} [Fintype R] [DecidableEq R]
    (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (ϕ : LC.Theta1 k κ)
    {H : LC.PIdx k} (hH : H ≠ 0) (ψ : (Fin 2 × Fin D) × R → ℂ) (τ : ℕ) :
    ∑ ω, ‖LC.derivHist P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso
        (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) ψ τ ω‖ ^ 2 ≤
      ((slotSet P (!π)).card : ℝ) * retProb pA pB r π * ∑ x, ‖ψ x‖ ^ 2 := by
  refine (derivHist_normSq_le P S hpA hηA hpB hηB hr π ϕ hH ψ τ).trans ?_
  have hcard : (((slotSet P (!π)).filter (fun i : Fin P.L => (i : ℕ) < τ)).card : ℝ) ≤
      (slotSet P (!π)).card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hrp : 0 ≤ retProb pA pB r π := retProb_nonneg hpA.1 hpB.1 hr.1 π
  have hψ : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hrp) hψ

end L24

/-! ### Tag-`C` return norm, Pauli cancellation at `i = s`, and `χ_s` -/

section Chi

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- At a returning slot `s ∈ slotSet P (!π)`, restricting `slotOp s` to the `C`-tag sector costs
at most `retProb pA pB r π` in squared norm. -/
theorem normSq_tagCProj_slotOp_le (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (ϕ : LC.Theta1 k κ)
    {s : Fin P.L} (hs : s ∈ slotSet P (!π)) (x : LowOmega P k κ → ℂ) :
    ∑ ω, ‖(LC.liftRun P (tagCProjEnv P k κ s) *ᵥ
        (LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso s *ᵥ x)) ω‖
        ^ 2 ≤
      retProb pA pB r π * ∑ ω, ‖x ω‖ ^ 2 := by
  let VA := (LC.boxA1 S pA ηA ϕ).iso
  let VB := (LC.boxB1 S pB ηB r ϕ).iso
  let Ts := LC.liftRun P (tagCProjEnv P k κ s) * LC.slotOp P (LC.Ref k) VA VB s
  have hnorm : ∑ ω, ‖(LC.liftRun P (tagCProjEnv P k κ s) *ᵥ (LC.slotOp P (LC.Ref k) VA VB s *ᵥ x))
      ω‖ ^ 2 = (star x ⬝ᵥ ((Tsᴴ * Ts) *ᵥ x)).re := by
    have hc : ((∑ ω, ‖(Ts *ᵥ x) ω‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ ((Tsᴴ * Ts) *ᵥ x) := by
      rw [← LAppDerivLowAAux.star_dotProduct_self, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec]
    have := congrArg Complex.re hc
    simpa only [Complex.ofReal_re] using this
  have hgram : Tsᴴ * Ts =
      (((1 - if π then ηA else ηB) * retProb pA pB r π : ℝ) : ℂ) •
        (LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) (S.pathProj .one) *
          LC.blankProj P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) s) := by
    have htag : (LC.liftRun P (tagCProjEnv P k κ s))ᴴ * LC.liftRun P (tagCProjEnv P k κ s) =
        LC.liftRun P (tagCProjEnv P k κ s) := by
      rw [LC.liftRun_conjTranspose, (tagCProjEnv_isHermitian P s).eq, ← LC.liftRun_mul,
        tagCProjEnv_mul_self]
    have hTsTs : Tsᴴ * Ts =
        (LC.slotOp P (LC.Ref k) VA VB s)ᴴ * LC.liftRun P (tagCProjEnv P k κ s) *
          LC.slotOp P (LC.Ref k) VA VB s := by
      simp only [Ts, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (LC.liftRun P (tagCProjEnv P k κ s))ᴴ, htag]
    rw [hTsTs]
    have hmat_eq :
        (LC.slotOp P (LC.Ref k) VA VB s)ᴴ * LC.liftRun P (tagCProjEnv P k κ s) *
            LC.slotOp P (LC.Ref k) VA VB s =
          LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ)
            (∑ u : TC.Dat k, ∑ a : TC.Dat k,
              (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)))ᴴ *
                P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a))) *
            LC.blankProj P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) s := by
      ext ⟨⟨x₁, m₁⟩, r₁, e₁⟩ ⟨⟨x₂, m₂⟩, r₂, e₂⟩
      rw [Matrix.mul_apply, LAppDerivLowAAux.sum_omega_eq]
      have hmul_entry : ∀ (y : Fin D) (m' : P.Mem) (r' : LC.Ref k) (e' : LowEnv P k κ),
          ((LC.slotOp P (LC.Ref k) VA VB s)ᴴ * LC.liftRun P (tagCProjEnv P k κ s))
            ((x₁, m₁), r₁, e₁) ((y, m'), r', e') =
          if m' = m₁ ∧ r' = r₁ ∧ Function.update e' s none = e₁ ∧ isSlotTagC P s (e' s) = true then
            star ((e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l y x₁)
          else 0 := by
        intro y m' r' e'
        rw [Matrix.mul_apply, LAppDerivLowAAux.sum_omega_eq]
        simp_rw [Matrix.conjTranspose_apply, LC.slotOp_apply, LC.liftRun_apply]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single m']
          · rw [Finset.sum_eq_single r']
            · rw [Finset.sum_eq_single e']
              · simp only [if_true, tagCProjEnv, Matrix.diagonal_apply]
                by_cases hm : m' = m₁ <;> by_cases hr' : r' = r₁ <;>
                  by_cases he : Function.update e' s none = e₁ <;>
                  by_cases ht : isSlotTagC P s (e' s) = true <;> simp [hm, hr', he, ht]
              · intro e'' _ he''; simp [tagCProjEnv, he'']
              · intro hm; exact absurd (Finset.mem_univ e') hm
            · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by
                simp [tagCProjEnv, hr'']
            · intro hm; exact absurd (Finset.mem_univ r') hm
          · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hm'']
          · intro hm; exact absurd (Finset.mem_univ m') hm
        · intro x'' _ hx''; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx'']
        · intro hm; exact absurd (Finset.mem_univ y) hm
      simp_rw [hmul_entry, LC.slotOp_apply]
      rw [LC.blankProj, Matrix.mul_diagonal]
      simp only [LC.liftData, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hcond : m₁ = m₂ ∧ r₁ = r₂ ∧ e₁ = e₂ ∧ e₂ s = none
      · obtain ⟨rfl, rfl, rfl, he₁⟩ := hcond
        simp only [and_self, if_true, mul_one]
        have heq_s : ∀ y : Fin D,
            ∑ m' : P.Mem, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
              (if m' = m₁ ∧ r' = r₁ ∧ Function.update e' s none = e₁ ∧
                  isSlotTagC P s (e' s) = true then
                star ((e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l y x₁)
              else 0) *
              (if m' = m₁ ∧ r' = r₁ ∧ Function.update e' s none = e₁ then
                (e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l y x₂
              else 0) =
            ∑ u : TC.Dat k, ∑ a : TC.Dat k,
              star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)) y x₁) *
                P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)) y x₂ := by
          intro y
          rw [Finset.sum_eq_single m₁]
          · rw [Finset.sum_eq_single r₁]
            · rw [LAppDerivLowAAux.sum_env_eq_sum_option s e₁ _ (fun e' hne => by
                rw [LAppDerivLowAAux.update_none_eq_self he₁] at hne; simp [hne])]
              simp only [true_and, Function.update_idem,
                LAppDerivLowAAux.update_none_eq_self he₁, Function.update_self, if_true]
              rw [Fintype.sum_option]
              simp only [show isSlotTagC P s none = false by simp [isSlotTagC],
                Bool.false_eq_true, if_false, zero_mul, zero_add, Option.elim_some]
              have hlab_sum :
                  ∑ l : LC.Lab1 k κ ⊕ LC.Lab1 k κ,
                    (if isSlotTagC P s (some l) = true then
                      star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l y x₁)
                    else 0) * P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l y x₂ =
                  ∑ u : TC.Dat k, ∑ a : TC.Dat k,
                    star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                      (slotLab P s (.tagC u a)) y x₁) *
                    P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                      (slotLab P s (.tagC u a)) y x₂ := by
                have hinj : Function.Injective (fun p : TC.Dat k × TC.Dat k =>
                    slotLab P s (LC.Lab1.tagC (κ := κ) p.1 p.2)) := by
                  intro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h
                  have := slotLab_injective P s h
                  obtain ⟨hu, ha⟩ := LC.Lab1.tagC.inj this
                  subst hu; subst ha; rfl
                rw [← Fintype.sum_prod_type']
                refine (Fintype.sum_of_injective _ hinj _ _ (fun l hl => ?_) (fun ⟨u, a⟩ => ?_)).symm
                · have hnot : isSlotTagC P s (some l) ≠ true := fun ht => by
                    obtain ⟨u, a, hua⟩ := (isSlotTagC_eq_true_iff P s (some l)).mp ht
                    exact hl ⟨(u, a), (Option.some.inj hua).symm⟩
                  simp [hnot]
                · have ht : isSlotTagC P s (some (slotLab P s (LC.Lab1.tagC (κ := κ) u a))) = true :=
                    (isSlotTagC_eq_true_iff P s
                      (some (slotLab P s (LC.Lab1.tagC (κ := κ) u a)))).mpr ⟨u, a, rfl⟩
                  simp [ht]
              exact hlab_sum
            · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
            · intro hm; exact absurd (Finset.mem_univ r₁) hm
          · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hm']
          · intro hm; exact absurd (Finset.mem_univ m₁) hm
        simp_rw [heq_s]
        calc ∑ y : Fin D, ∑ u : TC.Dat k, ∑ a : TC.Dat k,
                star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                  (slotLab P s (.tagC u a)) y x₁) *
                  P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                    (slotLab P s (.tagC u a)) y x₂
            = ∑ u : TC.Dat k, ∑ y : Fin D, ∑ a : TC.Dat k,
                star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                  (slotLab P s (.tagC u a)) y x₁) *
                  P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                    (slotLab P s (.tagC u a)) y x₂ := Finset.sum_comm
          _ = ∑ u : TC.Dat k, ∑ a : TC.Dat k, ∑ y : Fin D,
                star (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                  (slotLab P s (.tagC u a)) y x₁) *
                  P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s
                    (slotLab P s (.tagC u a)) y x₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = (∑ u : TC.Dat k, ∑ a : TC.Dat k,
                (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)))ᴴ *
                  P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)))
                x₁ x₂ := by
              simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp [he₁]
      · have hlhs : ∑ y : Fin D, ∑ m' : P.Mem, ∑ r' : LC.Ref k, ∑ e' : LowEnv P k κ,
              (if m' = m₁ ∧ r' = r₁ ∧ Function.update e' s none = e₁ ∧
                  isSlotTagC P s (e' s) = true then
                star ((e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l y x₁)
              else 0) *
              (if m' = m₂ ∧ r' = r₂ ∧ Function.update e' s none = e₂ then
                (e' s).elim 0 fun l => P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s l y x₂
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m' _ =>
            Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => ?_
          by_cases h1 : m' = m₁ ∧ r' = r₁ ∧ Function.update e' s none = e₁ ∧
              isSlotTagC P s (e' s) = true
          · by_cases h2 : m' = m₂ ∧ r' = r₂ ∧ Function.update e' s none = e₂
            · exfalso; apply hcond
              refine ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1,
                h1.2.2.1.symm.trans h2.2.2, ?_⟩
              simpa using (congrFun h2.2.2 s).symm
            · simp [h2]
          · simp [h1]
        rw [hlhs]
        by_cases h2 : e₂ s = none
        · rw [if_pos h2, mul_one]
          by_cases hm : m₁ = m₂
          · by_cases hr' : r₁ = r₂
            · by_cases he : e₁ = e₂
              · exact absurd ⟨hm, hr', he, h2⟩ hcond
              · simp [he]
            · simp [hr']
          · simp [hm]
        · simp [h2]
    rw [hmat_eq]
    have hsum_k :
        ∑ u : TC.Dat k, ∑ a : TC.Dat k,
          (P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)))ᴴ *
            P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)) =
        (((1 - if π then ηA else ηB) * retProb pA pB r π : ℝ) : ℂ) • S.pathProj .one := by
      cases π
      · have hpat : P.pattern s = true := mem_slotSet.mp hs
        have hterm : ∀ u a : TC.Dat k,
            P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)) =
              (LC.boxB1 S pB ηB r ϕ).kraus (.tagC u a) := fun u a => by
          rw [TC.Protocol.slotKraus, hpat, slotLab_of_true P hpat]
          exact congrFun (TC.EnvBox.krausOf_iso (LC.boxB1 S pB ηB r ϕ)) (.tagC u a)
        simp_rw [hterm]
        simp only [Bool.false_eq_true, if_false, retProb_false, LC.boxB1]
        exact LAppDerivLowAAux.tagC_sum_kraus_adj_mul S hpB.1 hηB hr.1 _ _ _
      · have hpat : P.pattern s = false := mem_slotSet.mp hs
        have hterm : ∀ u a : TC.Dat k,
            P.slotKraus (TC.krausOf VA) (TC.krausOf VB) s (slotLab P s (.tagC u a)) =
              (LC.boxA1 S pA ηA ϕ).kraus (.tagC u a) := fun u a => by
          rw [TC.Protocol.slotKraus, hpat, slotLab_of_false P hpat]
          exact congrFun (TC.EnvBox.krausOf_iso (LC.boxA1 S pA ηA ϕ)) (.tagC u a)
        simp_rw [hterm]
        simp only [if_true, retProb_true, LC.boxA1]
        simpa [one_mul] using LAppDerivLowAAux.tagC_sum_kraus_adj_mul S hpA.1 hηA zero_le_one _ _ _
    rw [hsum_k]
    ext a b
    simp [LC.liftData, Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hnorm, hgram, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h1m : 1 - (if π then ηA else ηB) ≤ 1 := by
    cases π <;> simp <;> linarith [hηA.1, hηB.1]
  have h1m0 : 0 ≤ 1 - (if π then ηA else ηB) := by
    cases π <;> simp <;> linarith [hηA.2, hηB.2]
  have hrp0 : 0 ≤ retProb pA pB r π := retProb_nonneg hpA.1 hpB.1 hr.1 π
  calc (1 - if π then ηA else ηB) * retProb pA pB r π *
          (star x ⬝ᵥ ((LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) (S.pathProj .one) *
            LC.blankProj P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) s) *ᵥ x)).re
      ≤ (1 - if π then ηA else ηB) * retProb pA pB r π * ∑ ω, ‖x ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (LAppDerivLowAAux.liftData_pathProj_blankProj_mulVec_normSq_le P S s x)
          (mul_nonneg h1m0 hrp0)
    _ ≤ (1 * retProb pA pB r π) * ∑ ω, ‖x ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1m hrp0)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = retProb pA pB r π * ∑ ω, ‖x ω‖ ^ 2 := by rw [one_mul]

/-- **Pauli cancellation at `i = s`** (`weights.tex` lines 294–296): at a returning slot `s`,
`Hᵀ_{O_s} ∂S_{s, H} = i Π^C_s S_s Z_h`, independent of `H`. -/
theorem pauli_slotOut_mul_slotDeriv (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ)
    (π : Bool) (ϕ : LC.Theta1 k κ) (H : LC.PIdx k) {s : Fin P.L} (hs : s ∈ slotSet P (!π)) :
    LC.liftRun P ((refEnvRegs P.L k κ).op1 (Oreg s) (LC.pauli H)ᵀ) *
        LC.slotOp P (LC.Ref k) (dVA1 S pA ηA π H ϕ) (dVB1 S pB ηB r π H ϕ) s =
      Complex.I • (LC.liftRun P (tagCProjEnv P k κ s) *
        LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso s *
        LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) S.Zh) := by
  ext ⟨⟨x', m'⟩, r', e'⟩ ⟨⟨x, m⟩, r₀, e⟩
  rw [LAppDerivLowAAux.op1_slotOut_mul_slotOp_apply]
  -- Evaluate RHS entrywise
  have hrhs :
      (Complex.I • (LC.liftRun P (tagCProjEnv P k κ s) *
        LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso s *
        LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) S.Zh))
        ((x', m'), r', e') ((x, m), r₀, e) =
      if m' = m ∧ r' = r₀ ∧ Function.update e' s none = e ∧ isSlotTagC P s (e' s) = true then
        Complex.I * (((e' s).elim 0 fun l =>
          P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA ϕ).iso)
            (TC.krausOf (LC.boxB1 S pB ηB r ϕ).iso) s l) * S.Zh) x' x
      else 0 := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, LAppDerivLowAAux.sum_omega_eq]
    have h2 : ∀ (y : Fin D) (m'' : P.Mem) (r'' : LC.Ref k) (e'' : LowEnv P k κ),
        (LC.liftRun P (tagCProjEnv P k κ s) *
          LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso s)
          ((x', m'), r', e') ((y, m''), r'', e'') =
        if m' = m'' ∧ r' = r'' ∧ Function.update e' s none = e'' ∧ isSlotTagC P s (e' s) = true then
          (e' s).elim 0 fun l =>
            P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA ϕ).iso)
              (TC.krausOf (LC.boxB1 S pB ηB r ϕ).iso) s l x' y
        else 0 := by
      intro y m'' r'' e''
      rw [Matrix.mul_apply, LAppDerivLowAAux.sum_omega_eq]
      simp_rw [LC.liftRun_apply, LC.slotOp_apply]
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single m']
        · rw [Finset.sum_eq_single r']
          · rw [Finset.sum_eq_single e']
            · simp only [if_true, tagCProjEnv, Matrix.diagonal_apply]
              by_cases hm : m' = m'' <;> by_cases hr' : r' = r'' <;>
                by_cases he : Function.update e' s none = e'' <;>
                by_cases ht : isSlotTagC P s (e' s) = true <;> simp [hm, hr', he, ht]
            · intro e''' _ he'''; simp [tagCProjEnv, Ne.symm he''']
            · intro hm; exact absurd (Finset.mem_univ e') hm
          · intro r''' _ hr'''; exact Finset.sum_eq_zero fun _ _ => by
              simp [tagCProjEnv, Ne.symm hr''']
          · intro hm; exact absurd (Finset.mem_univ r') hm
        · intro m''' _ hm'''; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hm''']
        · intro hm; exact absurd (Finset.mem_univ m') hm
      · intro x''' _ hx'''; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx''']
      · intro hm; exact absurd (Finset.mem_univ x') hm
    simp_rw [h2, LC.liftData, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hcond : m' = m ∧ r' = r₀ ∧ Function.update e' s none = e ∧
        isSlotTagC P s (e' s) = true
    · rw [if_pos hcond]
      refine congrArg (Complex.I * ·) ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single e]
          · cases he's : e' s <;> (rw [he's] at hcond; simp [hcond])
          · intro e'' _ he''; simp [he'']
          · intro hm; exact absurd (Finset.mem_univ e) hm
        · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by simp [hr'']
        · intro hm; exact absurd (Finset.mem_univ r₀) hm
      · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hm'']
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · rw [if_neg hcond]
      apply mul_eq_zero_of_right
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single e]
          · cases he's : e' s <;> (rw [he's] at hcond; simp [hcond])
          · intro e'' _ he''; simp [he'']
          · intro hm; exact absurd (Finset.mem_univ e) hm
        · intro r'' _ hr''; exact Finset.sum_eq_zero fun _ _ => by simp [hr'']
        · intro hm; exact absurd (Finset.mem_univ r₀) hm
      · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hm'']
      · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hrhs]
  by_cases hcond : m' = m ∧ r' = r₀ ∧ Function.update e' s none = e
  · rw [if_pos hcond]
    cases he' : e' s with
    | none =>
      have hg : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r', e') = none := by
        rw [LAppDerivLowAAux.refEnv_lens_slotOut_eq]
        simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, he']
      simp [hg, isSlotTagC]
    | some w =>
      by_cases hw : ∃ l : LC.Lab1 k κ, w = slotLab P s l
      · obtain ⟨l, rfl⟩ := hw
        have hget : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r', e') = LC.Lab1.outLens.get l :=
          (LAppDerivLowAAux.slotLab_out_set P s l (fun _ => 0) r' e' he').1
        have hset : ∀ v' : TC.Dat k,
            (((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').2 s =
              some (slotLab P s (LC.Lab1.outLens.set l v')) := fun v' =>
          (LAppDerivLowAAux.slotLab_out_set P s l v' r' e' he').2
        rw [hget]
        cases l with
        | tagP j v =>
          have hnotC : isSlotTagC P s (some (slotLab P s (LC.Lab1.tagP (κ := κ) j v))) = false := by
            cases hpat : P.pattern s <;> simp [isSlotTagC, slotLab, hpat, isTagCLab]
          simp only [LC.Lab1.outLens, Option.elim_some, hnotC, Bool.false_eq_true, and_false,
            if_false]
          refine Finset.sum_eq_zero fun v' _ => ?_
          rw [hset v', Option.elim_some]
          have hk0 : P.slotKraus (TC.krausOf (dVA1 S pA ηA π H ϕ))
              (TC.krausOf (dVB1 S pB ηB r π H ϕ)) s (slotLab P s (.tagP j v')) = 0 := by
            cases π
            · have hpat : P.pattern s = true := mem_slotSet.mp hs
              simp only [TC.Protocol.slotKraus, hpat, slotLab_of_true P hpat,
                TC.Protocol.boxKraus, Sum.elim_inr, dVB1_false, LAppDerivLowAAux.krausOf_derivBox1,
                show (LC.Lab1.tagP j v' : LC.Lab1 k κ) ≠ .idle by simp, if_false]
              exact LAppDerivLowAAux.outGen_mul_kraus_tagP S pB ηB r ϕ.Yh
                (Matrix.UnitaryGroup.transpose ϕ.Zh) ϕ.VB H j v'
            · have hpat : P.pattern s = false := mem_slotSet.mp hs
              simp only [TC.Protocol.slotKraus, hpat, slotLab_of_false P hpat,
                TC.Protocol.boxKraus, Sum.elim_inl, dVA1_true, LAppDerivLowAAux.krausOf_derivBox1,
                show (LC.Lab1.tagP j v' : LC.Lab1 k κ) ≠ .idle by simp, if_false]
              exact LAppDerivLowAAux.outGen_mul_kraus_tagP S pA ηA 1 ϕ.Xh ϕ.Zh ϕ.UA H j v'
          rw [show LC.Lab1.outLens.set (LC.Lab1.tagP (κ := κ) j v) v' =
            LC.Lab1.tagP (κ := κ) j v' from rfl, hk0]; simp
        | tagC u a =>
          have htag : isSlotTagC P s (some (slotLab P s (LC.Lab1.tagC (κ := κ) u a))) = true :=
            (isSlotTagC_eq_true_iff P s
              (some (slotLab P s (LC.Lab1.tagC (κ := κ) u a)))).mpr ⟨u, a, rfl⟩
          simp only [LC.Lab1.outLens, Option.elim_some, hcond.1, hcond.2.1, hcond.2.2, htag,
            and_self, if_true]
          have hsum_eq : ∑ a' : TC.Dat k, (LC.pauli H)ᵀ a a' *
                P.slotKraus (TC.krausOf (dVA1 S pA ηA π H ϕ))
                  (TC.krausOf (dVB1 S pB ηB r π H ϕ)) s (slotLab P s (.tagC u a')) x' x =
              (∑ a' : TC.Dat k, (LC.pauli H)ᵀ a a' •
                P.slotKraus (TC.krausOf (dVA1 S pA ηA π H ϕ))
                  (TC.krausOf (dVB1 S pB ηB r π H ϕ)) s (slotLab P s (.tagC u a'))) x' x := by
            simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          have hstep : ∀ v' : TC.Dat k,
              (LC.pauli H)ᵀ a v' * ((((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').2 s).elim 0
                (fun l => P.slotKraus (TC.krausOf (dVA1 S pA ηA π H ϕ))
                  (TC.krausOf (dVB1 S pB ηB r π H ϕ)) s l x' x) =
              (LC.pauli H)ᵀ a v' * P.slotKraus (TC.krausOf (dVA1 S pA ηA π H ϕ))
                (TC.krausOf (dVB1 S pB ηB r π H ϕ)) s (slotLab P s (.tagC u v')) x' x := by
            intro v'; rw [hset v', Option.elim_some]; rfl
          refine (Finset.sum_congr rfl fun v' _ => hstep v').trans ?_
          rw [hsum_eq]
          cases π
          · have hpat : P.pattern s = true := mem_slotSet.mp hs
            have hbox : ∑ a' : TC.Dat k, (LC.pauli H)ᵀ a a' •
                  P.slotKraus (TC.krausOf (dVA1 S pA ηA false H ϕ))
                    (TC.krausOf (dVB1 S pB ηB r false H ϕ)) s (slotLab P s (.tagC u a')) =
                Complex.I • (P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA ϕ).iso)
                  (TC.krausOf (LC.boxB1 S pB ηB r ϕ).iso) s (slotLab P s (.tagC u a)) * S.Zh) := by
              simp only [TC.Protocol.slotKraus, hpat, slotLab_of_true P hpat,
                TC.Protocol.boxKraus, Sum.elim_inr, dVB1_false, LAppDerivLowAAux.krausOf_derivBox1,
                show (LC.Lab1.tagC u _ : LC.Lab1 k κ) ≠ .idle by simp, if_false,
                TC.EnvBox.krausOf_iso, LC.boxB1]
              exact LAppDerivLowAAux.sum_pauli_outGen_kraus_tagC S pB ηB r ϕ.Yh
                (Matrix.UnitaryGroup.transpose ϕ.Zh) ϕ.VB H u a
            rw [hbox, Matrix.smul_apply, smul_eq_mul]
          · have hpat : P.pattern s = false := mem_slotSet.mp hs
            have hbox' : ∑ a' : TC.Dat k, (LC.pauli H)ᵀ a a' •
                  P.slotKraus (TC.krausOf (dVA1 S pA ηA true H ϕ))
                    (TC.krausOf (dVB1 S pB ηB r true H ϕ)) s (slotLab P s (.tagC u a')) =
                Complex.I • (P.slotKraus (TC.krausOf (LC.boxA1 S pA ηA ϕ).iso)
                  (TC.krausOf (LC.boxB1 S pB ηB r ϕ).iso) s (slotLab P s (.tagC u a)) * S.Zh) := by
              simp only [TC.Protocol.slotKraus, hpat, slotLab_of_false P hpat,
                TC.Protocol.boxKraus, Sum.elim_inl, dVA1_true, LAppDerivLowAAux.krausOf_derivBox1,
                show (LC.Lab1.tagC u _ : LC.Lab1 k κ) ≠ .idle by simp, if_false,
                TC.EnvBox.krausOf_iso, LC.boxA1]
              exact LAppDerivLowAAux.sum_pauli_outGen_kraus_tagC S pA ηA 1 ϕ.Xh ϕ.Zh ϕ.UA H u a
            rw [hbox', Matrix.smul_apply, smul_eq_mul]
        | core x₀ y₀ | fail u | idle | bot | unused =>
          have htag : isSlotTagC P s (e' s) = false := by
            rw [he']; cases hpat : P.pattern s <;> simp [isSlotTagC, slotLab, hpat, isTagCLab]
          rw [he'] at htag
          simp [LC.Lab1.outLens, htag]
      · have hnotC : isSlotTagC P s (some w) = false := by
          by_contra hc
          have ht : isSlotTagC P s (some w) = true := by cases h : isSlotTagC P s (some w) <;> simp_all
          obtain ⟨u, a, hua⟩ := (isSlotTagC_eq_true_iff P s (some w)).mp ht
          exact hw ⟨.tagC u a, Option.some.inj hua⟩
        rw [if_neg (fun h => by simp [hnotC] at h)]
        cases hpat : P.pattern s <;> rcases w with l | l
        · exact absurd ⟨l, by simp [slotLab, hpat]⟩ hw
        · have hset_other : ∀ v' : TC.Dat k,
              (((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').2 s =
                some (Sum.inr (LC.Lab1.outLens.set l v')) := by
            intro v'
            rw [LAppDerivLowAAux.refEnv_lens_slotOut_eq]
            simp only [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, Function.update_self, he',
              Option.map_some]
            rfl
          cases hg : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r', e')
          · rfl
          · refine Finset.sum_eq_zero fun v' _ => ?_
            rw [hset_other v', Option.elim_some]
            simp [TC.Protocol.slotKraus, hpat]
        · have hset_other : ∀ v' : TC.Dat k,
              (((refEnvRegs P.L k κ).lens (Oreg s)).set (r', e') v').2 s =
                some (Sum.inl (LC.Lab1.outLens.set l v')) := by
            intro v'
            rw [LAppDerivLowAAux.refEnv_lens_slotOut_eq]
            simp only [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, Function.update_self, he',
              Option.map_some]
            rfl
          cases hg : ((refEnvRegs P.L k κ).lens (Oreg s)).get (r', e')
          · rfl
          · refine Finset.sum_eq_zero fun v' _ => ?_
            rw [hset_other v', Option.elim_some]
            simp [TC.Protocol.slotKraus, hpat]
        · exact absurd ⟨l, by simp [slotLab, hpat]⟩ hw
  · rw [if_neg hcond, if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]

/-- The `i = s` insertion operator `Π^C_s S_s Z_h` (`weights.tex` line 295). -/
def chiIns (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ) (s : Fin P.L) :
    CMatrix (LowOmega P k κ) :=
  LC.liftRun P (tagCProjEnv P k κ s) *
    LC.slotOp P (LC.Ref k) (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso s *
    LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) S.Zh

/-- The `i = s` history vector `χ_s(τ)` (selected `C`-tagged return at `s` with `Z_h` on the
input, propagated to time `τ`). -/
def chiHist (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (s : Fin P.L) (τ : ℕ) : LowOmega P k κ → ℂ :=
  LC.runHist P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso
    (LC.insAt P s (chiIns P S pA ηA pB ηB r ϕ s)) ψ τ

/-- The `i = s` output vector `χ_s = χ_s(end)` (`weights.tex` line 295). -/
def chiOut (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) (s : Fin P.L) : LowOmegaOut P k κ → ℂ :=
  LC.runWith P (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso
    (LC.insAt P s (chiIns P S pA ηA pB ηB r ϕ s)) ψ

theorem chiIns_keepsBlank (S : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (s : Fin P.L) : LC.KeepsBlank P s (chiIns P S pA ηA pB ηB r ϕ s) := by
  have hslot := LC.keepsBlank_slotOp P (R := LC.Ref k)
    (LC.boxA1 S pA ηA ϕ).iso (LC.boxB1 S pB ηB r ϕ).iso s
  intro x hx
  rw [chiIns, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : LC.BlankFrom P s (LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) S.Zh *ᵥ x) := by
    intro j hj
    ext ⟨⟨d, m⟩, r₀, e⟩
    rw [LC.blankProj_mulVec_apply]
    by_cases he : e j = none
    · simp [he]
    · simp only [he, if_false, LC.liftData, Matrix.mulVec, dotProduct]
      rw [LAppDerivLowAAux.sum_omega_eq]
      symm
      refine Finset.sum_eq_zero fun d' _ => Finset.sum_eq_zero fun m' _ =>
        Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun e' _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hre : (r₀, e) = (r', e')
      · have he_eq : e = e' := (Prod.mk.inj hre).2
        subst he_eq
        have hx0 := congrFun (hx j hj) ((d', m'), r', e)
        rw [LC.blankProj_mulVec_apply, if_neg he] at hx0
        simp [hx0.symm]
      · simp [hre]
  exact (hslot _ h1).liftRun_mulVec (LAppDerivLowAAux.tagCProjEnv_suppLT P s)

/-- `‖χ_s‖₂² ≤ retProb pA pB r π · ‖ψ‖₂²` (`weights.tex` line 305). -/
theorem normSq_chiOut_le (S : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (π : Bool) (ϕ : LC.Theta1 k κ)
    {s : Fin P.L} (hs : s ∈ slotSet P (!π)) (ψ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    ∑ ω, ‖chiOut P S pA ηA pB ηB r ϕ ψ s ω‖ ^ 2 ≤
      retProb pA pB r π * ∑ x, ‖ψ x‖ ^ 2 := by
  let VA := (LC.boxA1 S pA ηA ϕ).iso
  let VB := (LC.boxB1 S pB ηB r ϕ).iso
  have hA := LC.boxA1_iso S hpA hηA ϕ
  have hB := LC.boxB1_iso S hpB hηB hr ϕ
  have hprop : chiOut P S pA ηA pB ηB r ϕ ψ s =
      LC.propagate P VA VB ((s : ℕ) + 1)
        (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) s *ᵥ
          (chiIns P S pA ηA pB ηB r ϕ s *ᵥ LC.history P VA VB ψ (s : ℕ))) := by
    rw [chiOut, LC.runWith_eq_propagate P VA VB (τ := (s : ℕ) + 1)
      (fun j hj => LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
      LC.runHist_succ P VA VB _ ψ s.isLt,
      LC.insOps_of_eq_some P VA VB (LC.insAt_self P s _),
      LC.runHist_congr P VA VB ψ (ins' := fun _ => none) (fun j hj =>
        LC.insAt_of_ne P (fun heq => by subst heq; omega) _),
      LC.runHist_none]
  have hbl : LC.BlankFrom P ((s : ℕ) + 1)
      (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) s *ᵥ
        (chiIns P S pA ηA pB ηB r ϕ s *ᵥ LC.history P VA VB ψ (s : ℕ))) :=
    (chiIns_keepsBlank P S pA ηA pB ηB r ϕ s _ (LC.history_blankFrom P VA VB ψ s)).midOp_mulVec s
  rw [hprop, LAppDerivLowAAux.sum_normSq_propagate_of_blank P hA hB hbl,
    LAppDerivLowAAux.sum_normSq_mulVec_of_isometry _ (LC.midOp_isometry P s),
    chiIns, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine (normSq_tagCProj_slotOp_le P S hpA hηA hpB hηB hr π ϕ hs _).trans_eq ?_
  congr 1
  have hZh_iso : (LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) S.Zh)ᴴ *
      LC.liftData P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) S.Zh = 1 := by
    rw [LC.liftData, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one, S.conjTranspose_Zh,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, S.Zh_mul_Zh,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  rw [LAppDerivLowAAux.sum_normSq_mulVec_of_isometry _ hZh_iso]
  have hk := LC.history_inner P VA VB hA hB ψ ψ (s : ℕ)
  rw [LAppDerivLowAAux.star_dotProduct_self, LAppDerivLowAAux.star_dotProduct_self] at hk
  exact_mod_cast hk

end Chi

/-! ### Auxiliary-`Y` averaging, embeddings, sum `O_t → Y` replacement and orthogonality -/

section AuxHelpers

variable {D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

variable (k κ) in
/-- Partial normalized trace over the auxiliary `Y` register on `RefEnvYCfg`, landing in
`Ref k × LowEnv P k κ`. -/
def avgY (M : CMatrix (RefEnvYCfg P k κ)) : CMatrix (LC.Ref k × LowEnv P k κ) :=
  Matrix.of fun q₁ q₂ => (2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k, M (y, q₁) (y, q₂)

theorem avAt_out_eq_one_kron_avgY (M : CMatrix (RefEnvYCfg P k κ)) :
    (refEnvYRegs P k κ).avAt .out M = (1 : CMatrix (TC.Dat k)) ⊗ₖ avgY P k κ M := by
  ext ⟨y₁, q₁⟩ ⟨y₂, q₂⟩
  have hget : ∀ (y : TC.Dat k) (q : LC.Ref k × LowEnv P k κ),
      ((refEnvYRegs P k κ).lens .out).get (y, q) = some y := fun _ _ => rfl
  have hset : ∀ (y v : TC.Dat k) (q : LC.Ref k × LowEnv P k κ),
      ((refEnvYRegs P k κ).lens .out).set (y, q) v = (v, q) := fun _ _ _ => rfl
  rw [(refEnvYRegs P k κ).avAt_apply_of_get (hget y₁ q₁) (hget y₂ q₂)]
  simp only [hset, Matrix.kroneckerMap_apply, Matrix.one_apply, avgY, Matrix.of_apply]
  by_cases hy : y₁ = y₂ <;> simp [hy]

theorem sum_inner_embedY_eq_avgY (M : CMatrix (RefEnvYCfg P k κ)) (u v : LowOmega P k κ → ℂ) :
    (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        (star (embedY P k κ y u) ⬝ᵥ (LC.liftRun P (toRefY P k κ M) *ᵥ embedY P k κ y v)).re =
      (star u ⬝ᵥ (LC.liftRun P (avgY P k κ M) *ᵥ v)).re := by
  have hc : ((2 ^ k : ℂ)⁻¹) * ∑ y : TC.Dat k,
        star (embedY P k κ y u) ⬝ᵥ (LC.liftRun P (toRefY P k κ M) *ᵥ embedY P k κ y v) =
      star u ⬝ᵥ (LC.liftRun P (avgY P k κ M) *ᵥ v) := by
    have hL : ∀ y : TC.Dat k,
        star (embedY P k κ y u) ⬝ᵥ (LC.liftRun P (toRefY P k κ M) *ᵥ embedY P k κ y v) =
        ∑ x₁ : Fin D, ∑ m₁ : P.Mem, ∑ r₁ : LC.Ref k, ∑ e₁ : LowEnv P k κ,
          ∑ r₂ : LC.Ref k, ∑ e₂ : LowEnv P k κ,
            star (u ((x₁, m₁), r₁, e₁)) * (M (y, r₁, e₁) (y, r₂, e₂) * v ((x₁, m₁), r₂, e₂)) := by
      intro y
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      rw [LAppDerivLowAAux.sum_omega_pair_eq]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
        simp only [embedY, if_true]
        rw [LAppDerivLowAAux.sum_omega_pair_eq, Finset.mul_sum, Finset.sum_eq_single x₁]
        · rw [Finset.mul_sum, Finset.sum_eq_single m₁]
          · rw [Finset.mul_sum, Finset.sum_eq_single y]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e₂ _ => ?_
              simp [LC.liftRun_apply, toRefY_apply]
            · intro y₂ _ hy₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hy₂]
            · intro hm; exact absurd (Finset.mem_univ y) hm
          · intro m₂ _ hm₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [LC.liftRun_apply, Ne.symm hm₂]
          · intro hm; exact absurd (Finset.mem_univ m₁) hm
        · intro x₂ _ hx₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [LC.liftRun_apply, Ne.symm hx₂]
        · intro hm; exact absurd (Finset.mem_univ x₁) hm
      · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [embedY, hy₁]
      · intro hm; exact absurd (Finset.mem_univ y) hm
    have hR : star u ⬝ᵥ (LC.liftRun P (avgY P k κ M) *ᵥ v) =
        ∑ x₁ : Fin D, ∑ m₁ : P.Mem, ∑ r₁ : LC.Ref k, ∑ e₁ : LowEnv P k κ,
          ∑ r₂ : LC.Ref k, ∑ e₂ : LowEnv P k κ,
            star (u ((x₁, m₁), r₁, e₁)) *
              (((2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k, M (y, r₁, e₁) (y, r₂, e₂)) *
                v ((x₁, m₁), r₂, e₂)) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      rw [LAppDerivLowAAux.sum_omega_eq]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun m₁ _ =>
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
      rw [LAppDerivLowAAux.sum_omega_eq, Finset.mul_sum, Finset.sum_eq_single x₁]
      · rw [Finset.mul_sum, Finset.sum_eq_single m₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          simp [LC.liftRun_apply, avgY, Matrix.of_apply]
        · intro m₂ _ hm₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [LC.liftRun_apply, Ne.symm hm₂]
        · intro hm; exact absurd (Finset.mem_univ m₁) hm
      · intro x₂ _ hx₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [LC.liftRun_apply, Ne.symm hx₂]
      · intro hm; exact absurd (Finset.mem_univ x₁) hm
    rw [Finset.sum_congr rfl fun y _ => hL y, hR]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hre := congrArg Complex.re hc
  simpa only [Complex.re_sum, show (2 ^ k : ℂ)⁻¹ = (((2 ^ k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul] using hre

theorem sum_inner_embedYOut_eq_avgY (M : CMatrix (RefEnvYCfg P k κ))
    (u v : LowOmegaOut P k κ → ℂ) :
    (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
        (star (embedYOut P k κ y u) ⬝ᵥ (LC.lift P (toRefY P k κ M) *ᵥ embedYOut P k κ y v)).re =
      (star u ⬝ᵥ (LC.lift P (avgY P k κ M) *ᵥ v)).re := by
  have hc : ((2 ^ k : ℂ)⁻¹) * ∑ y : TC.Dat k,
        star (embedYOut P k κ y u) ⬝ᵥ (LC.lift P (toRefY P k κ M) *ᵥ embedYOut P k κ y v) =
      star u ⬝ᵥ (LC.lift P (avgY P k κ M) *ᵥ v) := by
    have hL : ∀ y : TC.Dat k,
        star (embedYOut P k κ y u) ⬝ᵥ (LC.lift P (toRefY P k κ M) *ᵥ embedYOut P k κ y v) =
        ∑ o₁ : Fin 2 × Fin D, ∑ z₁ : P.Junk, ∑ r₁ : LC.Ref k, ∑ e₁ : LowEnv P k κ,
          ∑ r₂ : LC.Ref k, ∑ e₂ : LowEnv P k κ,
            star (u ((o₁, z₁), r₁, e₁)) * (M (y, r₁, e₁) (y, r₂, e₂) * v ((o₁, z₁), r₂, e₂)) := by
      intro y
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      rw [LAppDerivLowAAux.sum_omega_pair_eq]
      refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
        simp only [embedYOut, if_true]
        rw [LAppDerivLowAAux.sum_omega_pair_eq, Finset.mul_sum, Finset.sum_eq_single o₁]
        · rw [Finset.mul_sum, Finset.sum_eq_single z₁]
          · rw [Finset.mul_sum, Finset.sum_eq_single y]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e₂ _ => ?_
              simp [LC.lift_apply, toRefY_apply]
            · intro y₂ _ hy₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hy₂]
            · intro hm; exact absurd (Finset.mem_univ y) hm
          · intro z₂ _ hz₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [LC.lift_apply, Ne.symm hz₂]
          · intro hm; exact absurd (Finset.mem_univ z₁) hm
        · intro o₂ _ ho₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [LC.lift_apply, Ne.symm ho₂]
        · intro hm; exact absurd (Finset.mem_univ o₁) hm
      · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [embedYOut, hy₁]
      · intro hm; exact absurd (Finset.mem_univ y) hm
    have hR : star u ⬝ᵥ (LC.lift P (avgY P k κ M) *ᵥ v) =
        ∑ o₁ : Fin 2 × Fin D, ∑ z₁ : P.Junk, ∑ r₁ : LC.Ref k, ∑ e₁ : LowEnv P k κ,
          ∑ r₂ : LC.Ref k, ∑ e₂ : LowEnv P k κ,
            star (u ((o₁, z₁), r₁, e₁)) *
              (((2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k, M (y, r₁, e₁) (y, r₂, e₂)) *
                v ((o₁, z₁), r₂, e₂)) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      rw [LAppDerivLowAAux.sum_omega_eq]
      refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun z₁ _ =>
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
      rw [LAppDerivLowAAux.sum_omega_eq, Finset.mul_sum, Finset.sum_eq_single o₁]
      · rw [Finset.mul_sum, Finset.sum_eq_single z₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          simp [LC.lift_apply, avgY, Matrix.of_apply]
        · intro z₂ _ hz₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [LC.lift_apply, Ne.symm hz₂]
        · intro hm; exact absurd (Finset.mem_univ z₁) hm
      · intro o₂ _ ho₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [LC.lift_apply, Ne.symm ho₂]
      · intro hm; exact absurd (Finset.mem_univ o₁) hm
    rw [Finset.sum_congr rfl fun y _ => hL y, hR]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hre := congrArg Complex.re hc
  simpa only [Complex.re_sum, show (2 ^ k : ℂ)⁻¹ = (((2 ^ k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul] using hre

theorem avgY_le_smul_one {M : CMatrix (RefEnvYCfg P k κ)} {c : ℝ}
    (hM : M ≤ ((c : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ))) :
    avgY P k κ M ≤ ((c : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) := by
  have hpsd : (((c : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) - M).PosSemidef :=
    Matrix.le_iff.mp hM
  have havg_eq : ((c : ℝ) : ℂ) • (1 : CMatrix (LC.Ref k × LowEnv P k κ)) - avgY P k κ M =
      avgY P k κ (((c : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) - M) := by
    ext q₁ q₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, avgY, Matrix.of_apply,
      Finset.sum_sub_distrib, Matrix.one_apply, Prod.mk.injEq]
    have h1 : (2 ^ k : ℂ)⁻¹ * ∑ _y : TC.Dat k, (c : ℂ) * (if q₁ = q₂ then (1 : ℂ) else 0) =
        (c : ℂ) * (if q₁ = q₂ then 1 else 0) := by
      simp only [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have h2 : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)
      field_simp [h2]
    simp only [true_and]
    rw [mul_sub, h1]
  rw [Matrix.le_iff, havg_eq]
  set N := ((c : ℝ) : ℂ) • (1 : CMatrix (RefEnvYCfg P k κ)) - M
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext q₁ q₂
    simp only [Matrix.conjTranspose_apply, avgY, Matrix.of_apply, star_mul', star_inv₀,
      star_pow, star_ofNat, star_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => congrFun (congrFun hpsd.isHermitian.eq (y, q₁)) (y, q₂)
  · intro u
    have hsum_eq : star u ⬝ᵥ (avgY P k κ N *ᵥ u) =
        (2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k,
          star (fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) ⬝ᵥ
            (N *ᵥ fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) := by
      have hR : ∀ y : TC.Dat k,
          star (fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) ⬝ᵥ
            (N *ᵥ fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) =
          ∑ q₁ : LC.Ref k × LowEnv P k κ, ∑ q₂ : LC.Ref k × LowEnv P k κ,
            star (u q₁) * (N (y, q₁) (y, q₂) * u q₂) := by
        intro y
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
        rw [Fintype.sum_prod_type (f := fun p : RefEnvYCfg P k κ => _), Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun q₁ _ => ?_
          simp only [if_true]
          rw [Fintype.sum_prod_type (f := fun p : RefEnvYCfg P k κ => _), Finset.mul_sum,
            Finset.sum_eq_single y]
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q₂ _ => by simp only [if_true]
          · intro y₂ _ hy₂; rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun _ _ => by
              simp [hy₂]
          · intro hm; exact absurd (Finset.mem_univ y) hm
        · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => by simp [hy₁]
        · intro hm; exact absurd (Finset.mem_univ y) hm
      rw [Finset.sum_congr rfl fun y _ => hR y]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, avgY, Matrix.of_apply]
      symm
      calc (2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k, ∑ q₁, ∑ q₂, star (u q₁) * (N (y, q₁) (y, q₂) * u q₂)
          = ∑ q₁, ∑ q₂, (2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k, star (u q₁) * (N (y, q₁) (y, q₂) * u q₂) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ q₁, star (u q₁) * ∑ q₂, ((2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k, N (y, q₁) (y, q₂)) * u q₂ := by
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
    have hsum_eq' : star u ⬝ᵥ (avgY P k κ N *ᵥ u) =
        (((2 ^ k : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y : TC.Dat k,
          star (fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) ⬝ᵥ
            (N *ᵥ fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) := by
      have hc : (2 ^ k : ℂ)⁻¹ = (((2 ^ k : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [← hc]; exact hsum_eq
    rw [hsum_eq']
    have hnn : 0 ≤ ∑ y : TC.Dat k,
        star (fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) ⬝ᵥ
          (N *ᵥ fun p : RefEnvYCfg P k κ => if p.1 = y then u p.2 else 0) :=
      Finset.sum_nonneg fun y _ => hpsd.dotProduct_mulVec_nonneg _
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) hnn

theorem avgY_tagC_mul_mul_tagC (s : Fin P.L) (M : CMatrix (RefEnvYCfg P k κ)) :
    avgY P k κ (tagCProjRefEnvY P k κ s * M * tagCProjRefEnvY P k κ s) =
      tagCProjEnv P k κ s * avgY P k κ M * tagCProjEnv P k κ s := by
  ext q₁ q₂
  simp only [avgY, Matrix.of_apply, tagCProjRefEnvY, tagCProjEnv,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h1 : ∀ y : TC.Dat k,
      (Matrix.diagonal (fun p : RefEnvYCfg P k κ =>
        if isSlotTagC P s (p.2.2 s) then (1 : ℂ) else 0) * M *
       Matrix.diagonal (fun p : RefEnvYCfg P k κ =>
        if isSlotTagC P s (p.2.2 s) then (1 : ℂ) else 0)) (y, q₁) (y, q₂) =
      (if isSlotTagC P s (q₁.2 s) then (1 : ℂ) else 0) *
        (M (y, q₁) (y, q₂) * (if isSlotTagC P s (q₂.2 s) then (1 : ℂ) else 0)) := by
    intro y; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hkr : ((1 : CMatrix (TC.Dat k)) ⊗ₖ
        Matrix.diagonal (fun q : LC.Ref k × LowEnv P k κ =>
          if isSlotTagC P s (q.2 s) then (1 : ℂ) else 0)) =
      Matrix.diagonal (fun p : RefEnvYCfg P k κ =>
        if isSlotTagC P s (p.2.2 s) then (1 : ℂ) else 0) := by
    ext ⟨y₁, r₁, e₁⟩ ⟨y₂, r₂, e₂⟩
    by_cases hy : y₁ = y₂ <;> by_cases hre : (r₁, e₁) = (r₂, e₂) <;>
      simp [hy, hre, Matrix.kroneckerMap_apply]
  change (2 ^ k : ℂ)⁻¹ * ∑ y : TC.Dat k,
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ
        Matrix.diagonal (fun q : LC.Ref k × LowEnv P k κ =>
          if isSlotTagC P s (q.2 s) then (1 : ℂ) else 0)) * M *
       ((1 : CMatrix (TC.Dat k)) ⊗ₖ
        Matrix.diagonal (fun q : LC.Ref k × LowEnv P k κ =>
          if isSlotTagC P s (q.2 s) then (1 : ℂ) else 0))) (y, q₁) (y, q₂) = _
  simp_rw [hkr, h1, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem embedY_slotOp_mulVec (VA : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ)
    (VB : Matrix (Fin D × LC.Lab1 k κ) (Fin D) ℂ) (j : Fin P.L) (y : TC.Dat k)
    (x : LowOmega P k κ → ℂ) :
    embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB j *ᵥ x) =
      LC.slotOp P (TC.Dat k × LC.Ref k) VA VB j *ᵥ embedY P k κ y x := by
  ext ⟨⟨x', m'⟩, ⟨y', r'⟩, e'⟩
  simp only [embedY, Matrix.mulVec, dotProduct]
  rw [LAppDerivLowAAux.sum_omega_eq, LAppDerivLowAAux.sum_omega_pair_eq]
  simp_rw [LC.slotOp_apply]
  by_cases hy : y' = y
  · subst hy
    simp only [if_true]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_eq_single y']
    · simp only [if_true]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
      simp [Prod.mk.injEq]
    · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [hy₁]
    · intro hm; exact absurd (Finset.mem_univ y') hm
  · simp only [if_neg hy]
    symm
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun m₁ _ =>
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun r₁ _ =>
        Finset.sum_eq_zero fun e₁ _ => ?_
    by_cases h1 : y₁ = y
    · subst h1; simp [hy]
    · simp [h1]

theorem embedY_midOp_mulVec (j : Fin P.L) (y : TC.Dat k) (x : LowOmega P k κ → ℂ) :
    embedY P k κ y (LC.midOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ x) =
      LC.midOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) j *ᵥ embedY P k κ y x := by
  ext ⟨⟨x', m'⟩, ⟨y', r'⟩, e'⟩
  simp only [embedY, Matrix.mulVec, dotProduct]
  rw [LAppDerivLowAAux.sum_omega_eq, LAppDerivLowAAux.sum_omega_pair_eq]
  simp_rw [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hy : y' = y
  · subst hy
    simp only [if_true]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_eq_single y']
    · simp only [if_true]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
      simp [Prod.mk.injEq]
    · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [hy₁]
    · intro hm; exact absurd (Finset.mem_univ y') hm
  · simp only [if_neg hy]
    symm
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun m₁ _ =>
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun r₁ _ =>
        Finset.sum_eq_zero fun e₁ _ => ?_
    by_cases h1 : y₁ = y
    · subst h1; simp [hy]
    · simp [h1]

theorem embedYOut_postOp_mulVec (y : TC.Dat k) (x : LowOmega P k κ → ℂ) :
    embedYOut P k κ y (LC.postOp P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ x) =
      LC.postOp P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) *ᵥ embedY P k κ y x := by
  ext ⟨⟨o', z'⟩, ⟨y', r'⟩, e'⟩
  simp only [embedYOut, embedY, Matrix.mulVec, dotProduct]
  rw [LAppDerivLowAAux.sum_omega_eq, LAppDerivLowAAux.sum_omega_pair_eq]
  simp_rw [LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hy : y' = y
  · subst hy
    simp only [if_true]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_eq_single y']
    · simp only [if_true]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
      simp [Prod.mk.injEq]
    · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [hy₁]
    · intro hm; exact absurd (Finset.mem_univ y') hm
  · simp only [if_neg hy]
    symm
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun m₁ _ =>
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun r₁ _ =>
        Finset.sum_eq_zero fun e₁ _ => ?_
    by_cases h1 : y₁ = y
    · subst h1; simp [hy]
    · simp [h1]

theorem BHtSet_union_of_disjoint (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k))
    (H : LC.PIdx k) {S₁ S₂ : Finset (Fin P.L)} (hd : Disjoint S₁ S₂) (t : Fin P.L) :
    BHtSet P k κ π θ lam D₀ E₀ H (S₁ ∪ S₂) t =
      BHtSet P k κ π θ lam D₀ E₀ H S₁ t + BHtSet P k κ π θ lam D₀ E₀ H S₂ t := by
  by_cases ht : t ∈ slotSet P π
  · simp only [BHtSet, if_pos ht, Finset.filter_union,
      Finset.sum_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), smul_add]
  · simp [BHtSet, ht]

/-- **Sum version of `LAppNormLow.normSq_liftRun_BHtSet_eq_auxY`**: replaces `O_t` by the auxiliary
`Y` register simultaneously across a finite sum of `(H p, S p, x p)` terms. -/
theorem normSq_sum_liftRun_BHtSet_eq_auxY {ι : Type*} (I : Finset ι)
    (S_sec : TC.Sectors k D) (pA ηA pB ηB r : ℝ) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H : ι → LC.PIdx k) (S : ι → Finset (Fin P.L))
    {t : Fin P.L} (ht : t ∈ slotSet P π)
    (hS : ∀ p ∈ I, S p ⊆ (slotSet P (!π)).filter (· < t))
    (x : ι → LowOmega P k κ → ℂ)
    (hx : ∀ p ∈ I, LC.blankProj P (LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) t *ᵥ x p = x p) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    (4 ^ k : ℝ) ^ 2 *
      ∑ ω, ‖(∑ p ∈ I, LC.liftRun P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
        (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)) ω‖ ^ 2 =
    (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k,
      ∑ ω, ‖(LC.liftRun P (toRefY P k κ
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
        ∑ p ∈ I, LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ (H p) (S p))) *ᵥ
          embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)) ω‖ ^ 2 := by
  classical
  dsimp only
  let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
  let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
  let α : ℂ := (Real.sqrt (1 - if π then ηB else ηA) : ℂ) *
    ((Real.sqrt (if π then r else 1) : ℂ) * (Real.sqrt (2 ^ k) : ℂ)⁻¹)
  let M : ι → CMatrix (RefEnvYCfg P k κ) := fun p =>
    ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t) * LHAux P k κ π lam E₀ (H p) (S p)
  let srcVal (p : ι) (h : Fin 2) (m' : P.Mem) (r₂ : LC.Ref k) (e₀' : LowEnv P k κ)
      (j₂ : TC.Dat k) : ℂ :=
    α * x p ((S_sec.lvl .zero h j₂, m'), r₂, e₀')
  let F (h : Fin 2) (m' : P.Mem) (r₁ : LC.Ref k) (e₀ : LowEnv P k κ)
      (j₁ y₁ y₂ : TC.Dat k) : ℂ :=
    (4 ^ k : ℂ) * ∑ p ∈ I, ∑ r₂ : LC.Ref k, ∑ e₀' : LowEnv P k κ, ∑ j₂ : TC.Dat k,
      (if e₀' t = none then
        BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t
          (r₁, Function.update e₀ t (some (slotLab P t (.tagP j₁ y₁))))
          (r₂, Function.update e₀' t (some (slotLab P t (.tagP j₂ y₂)))) *
          srcVal p h m' r₂ e₀' j₂
       else 0)
  have hM_tagP : ∀ p ∈ I, ∀ y₁ y₂ r₁ r₂ e₁ e₂,
      isSlotTagP P t (e₁ t) = false → M p (y₁, r₁, e₁) (y₂, r₂, e₂) = 0 := by
    intro p _ y₁ y₂ r₁ r₂ e₁ e₂ hnot
    have heq := congrFun (congrFun (LAppDerivLowAAux.one_kron_BtEnv_mul_LHAux_tagP_left
      P π θ lam D₀ E₀ (H p) (S p) t) (y₁, r₁, e₁)) (y₂, r₂, e₂)
    rw [tagPProjRefEnvY] at heq
    have hdiag : ((1 : CMatrix (TC.Dat k)) ⊗ₖ tagPProjEnv P k κ t) * M p =
        Matrix.diagonal (fun q : RefEnvYCfg P k κ =>
          if isSlotTagP P t (q.2.2 t) then (1 : ℂ) else 0) * M p := by
      congr 1; ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hbc : (b₁, c₁) = (b₂, c₂) <;>
        simp [ha, hbc, tagPProjEnv, Matrix.kroneckerMap_apply]
    rw [hdiag, Matrix.diagonal_mul, hnot] at heq
    simpa using heq.symm
  have hM_v_ne : ∀ p ∈ I, ∀ y₁ y₂ r₁ r₂ e₁ e₂ j₁ v₁ j₂ v₂,
      e₁ t = some (slotLab P t (.tagP j₁ v₁)) →
      e₂ t = some (slotLab P t (.tagP j₂ v₂)) →
      v₁ ≠ v₂ → M p (y₁, r₁, e₁) (y₂, r₂, e₂) = 0 := by
    intro p hp y₁ y₂ r₁ r₂ e₁ e₂ j₁ v₁ j₂ v₂ he₁ he₂ hne
    have hcomm := (LAppDerivLowAAux.one_kron_BtEnv_mul_LHAux_comm_op1_slotOut_of_lt (κ := κ)
      P π θ lam D₀ E₀ (H p) (fun s hs => (Finset.mem_filter.mp (hS p hp hs)).2)
      (Matrix.single v₁ v₁ (1 : ℂ))).eq
    have heq := congrFun (congrFun hcomm (y₁, r₁, e₁)) (y₂, r₂, e₂)
    have hL : (M p * (refEnvYRegs P k κ).op1 (Oreg t) (Matrix.single v₁ v₁ (1 : ℂ)))
        (y₁, r₁, e₁) (y₂, r₂, e₂) = 0 := by
      have hℓ : ((refEnvYRegs P k κ).lens (Oreg t)).Lawful := (refEnvYRegs P k κ).lawful (Oreg t)
      have hg₂ : ((refEnvYRegs P k κ).lens (Oreg t)).get (y₂, r₂, e₂) = some v₂ := by
        change (TC.cfgLens (TC.Lens.whole (V := TC.Dat k)) (refDataLens k) (Oreg t)).get
          (y₂, r₂, e₂) = some v₂
        rw [TC.cfgLens_of_ne_out _ _ (by intro h; cases h)]
        change ((refEnvRegs P.L k κ).lens (Oreg t)).get (r₂, e₂) = some v₂
        rw [LAppDerivLowAAux.refEnv_lens_slotOut_eq]
        cases hpat : P.pattern t <;>
          (simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, he₂, slotLab, hpat]; rfl)
      rw [TC.Regs.op1, TC.Lens.mul_op_apply_of_get hℓ hg₂]
      refine Finset.sum_eq_zero fun v' _ => ?_
      simp [hne]
    have hR : ((refEnvYRegs P k κ).op1 (Oreg t) (Matrix.single v₁ v₁ (1 : ℂ)) * M p)
        (y₁, r₁, e₁) (y₂, r₂, e₂) = M p (y₁, r₁, e₁) (y₂, r₂, e₂) := by
      have hℓ : ((refEnvYRegs P k κ).lens (Oreg t)).Lawful := (refEnvYRegs P k κ).lawful (Oreg t)
      have hg₁ : ((refEnvYRegs P k κ).lens (Oreg t)).get (y₁, r₁, e₁) = some v₁ := by
        change (TC.cfgLens (TC.Lens.whole (V := TC.Dat k)) (refDataLens k) (Oreg t)).get
          (y₁, r₁, e₁) = some v₁
        rw [TC.cfgLens_of_ne_out _ _ (by intro h; cases h)]
        change ((refEnvRegs P.L k κ).lens (Oreg t)).get (r₁, e₁) = some v₁
        rw [LAppDerivLowAAux.refEnv_lens_slotOut_eq]
        cases hpat : P.pattern t <;>
          (simp [TC.Lens.snd, TC.Lens.pi, TC.Lens.option, he₁, slotLab, hpat]; rfl)
      have hset₁ : ((refEnvYRegs P k κ).lens (Oreg t)).set (y₁, r₁, e₁) v₁ = (y₁, r₁, e₁) :=
        hℓ.set_get _ _ hg₁
      rw [TC.Regs.op1, TC.Lens.op_mul_apply_of_get hℓ hg₁, Finset.sum_eq_single v₁]
      · rw [Matrix.single_apply_same, one_mul, hset₁]
      · intro v' _ hv'; simp [hv'.symm]
      · intro hm; exact absurd (Finset.mem_univ v₁) hm
    rw [hL, hR] at heq; exact heq.symm
  have hM_tagP_right : ∀ p ∈ I, ∀ y₁ y₂ r₁ r₂ e₁ e₂,
      isSlotTagP P t (e₂ t) = false → M p (y₁, r₁, e₁) (y₂, r₂, e₂) = 0 := by
    intro p _ y₁ y₂ r₁ r₂ e₁ e₂ hnot
    have heq := congrFun (congrFun (LAppDerivLowAAux.one_kron_BtEnv_mul_LHAux_tagP_right
      P π hθ lam D₀ E₀ (H p) (S p) t) (y₁, r₁, e₁)) (y₂, r₂, e₂)
    rw [tagPProjRefEnvY] at heq
    have hdiag : M p * ((1 : CMatrix (TC.Dat k)) ⊗ₖ tagPProjEnv P k κ t) =
        M p * Matrix.diagonal (fun q : RefEnvYCfg P k κ =>
          if isSlotTagP P t (q.2.2 t) then (1 : ℂ) else 0) := by
      congr 1; ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hbc : (b₁, c₁) = (b₂, c₂) <;>
        simp [ha, hbc, tagPProjEnv, Matrix.kroneckerMap_apply]
    rw [hdiag, Matrix.mul_diagonal, hnot] at heq
    simpa using heq.symm
  have hS_sub : ∀ p ∈ I, S p ⊆ slotSet P (!π) := fun p hp =>
    (hS p hp).trans (Finset.filter_subset _ _)
  -- Define the two clean index embeddings (no `choose` or `dite` anywhere!)
  let eIdx : (Fin 2 × P.Mem × LC.Ref k × {e₀ : LowEnv P k κ // e₀ t = none} ×
      TC.Dat k × TC.Dat k × TC.Dat k) → LowOmega P k κ :=
    fun ⟨h, m', r₁, e₀, j₁, y₁, y₂⟩ =>
      ((S_sec.lvl .one h y₂, m'), r₁, Function.update e₀.1 t (some (slotLab P t (.tagP j₁ y₁))))
  have hinj : Function.Injective eIdx := by
    rintro ⟨h₁, m₁, r₁, ⟨e₁, he₁⟩, j₁, y₁, y₂⟩ ⟨h₁', m₁', r₁', ⟨e₁', he₁'⟩, j₁', y₁', y₂'⟩ heq
    simp only [eIdx, Prod.mk.injEq] at heq
    obtain ⟨⟨hlvl, hm⟩, hr', hupd⟩ := heq
    obtain ⟨_, hh, hy₂⟩ := S_sec.lvl_inj.mp hlvl
    have ht_eq := congrFun hupd t
    simp only [Function.update_self, Option.some.injEq] at ht_eq
    obtain ⟨hj, hy⟩ := LC.Lab1.tagP.inj (slotLab_injective P t ht_eq)
    have he_eq : e₁ = e₁' := by
      funext s; by_cases hs : s = t
      · subst hs; rw [he₁, he₁']
      · simpa [Function.update_of_ne hs] using congrFun hupd s
    subst hh; subst hy₂; subst hm; subst hr'; subst he_eq; subst hj; subst hy; rfl
  let lhsVec : LowOmega P k κ → ℂ := fun ω =>
    (∑ p ∈ I, LC.liftRun P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
      (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)) ω
  have hLHS_term : ∀ p ∈ I, ∀ (x' : Fin D) (m' : P.Mem) (r₁ : LC.Ref k) (e₁ : LowEnv P k κ),
      (LC.liftRun P (BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t) *ᵥ
        (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)) ((x', m'), r₁, e₁) =
      ∑ r₂ : LC.Ref k, ∑ e₀' : LowEnv P k κ, ∑ j₂ : TC.Dat k, ∑ y₂ : TC.Dat k,
        if e₀' t = none then
          BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t (r₁, e₁)
            (r₂, Function.update e₀' t (some (slotLab P t (.tagP j₂ y₂)))) *
            (α * match S_sec.path x', S_sec.qubit x', S_sec.data x' with
              | some .one, some h, some d =>
                  if d = y₂ then x p ((S_sec.lvl .zero h j₂, m'), r₂, e₀') else 0
              | _, _, _ => 0)
        else 0 := by
    intro p hp x' m' r₁ e₁
    simp only [Matrix.mulVec, dotProduct]
    rw [LAppDerivLowAAux.sum_omega_eq]
    simp_rw [LC.liftRun_apply]
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single m']
      · simp only [if_true]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        have hkill_e₂ : ∀ e₂ : LowEnv P k κ, isSlotTagP P t (e₂ t) = false →
            BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t (r₁, e₁) (r₂, e₂) = 0 := by
          intro e₂ hnot
          have hB := congrFun (congrFun (BHtSet_mul_tagPProjEnv P π hθ hlam D₀ E₀
            (H p) (hS_sub p hp) t) (r₁, e₁)) (r₂, e₂)
          rw [tagPProjEnv, Matrix.mul_diagonal, hnot] at hB
          simpa using hB.symm
        let eMap : {e₀' : LowEnv P k κ // e₀' t = none} × (TC.Dat k × TC.Dat k) →
            LowEnv P k κ :=
          fun ⟨e₀', j₂, y₂⟩ => Function.update e₀'.1 t (some (slotLab P t (.tagP j₂ y₂)))
        have hinjE : Function.Injective eMap := by
          rintro ⟨⟨e₁', h₁'⟩, j₁', y₁'⟩ ⟨⟨e₂', h₂'⟩, j₂', y₂'⟩ heq
          have ht_eq := congrFun heq t
          simp only [eMap, Function.update_self, Option.some.injEq] at ht_eq
          obtain ⟨hj, hy⟩ := LC.Lab1.tagP.inj (slotLab_injective P t ht_eq)
          have he_eq : e₁' = e₂' := by
            funext s; by_cases hs : s = t
            · subst hs; rw [h₁', h₂']
            · simpa [eMap, Function.update_of_ne hs] using congrFun heq s
          subst he_eq; subst hj; subst hy; rfl
        have hsum_e : ∑ e₂ : LowEnv P k κ,
              BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t (r₁, e₁) (r₂, e₂) *
                ∑ x_2, LC.slotOp P (LC.Ref k) VA VB t ((x', m'), r₂, e₂) x_2 * x p x_2 =
            ∑ q : {e₀' : LowEnv P k κ // e₀' t = none} × (TC.Dat k × TC.Dat k),
              BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t (r₁, e₁) (r₂, eMap q) *
                ∑ x_2, LC.slotOp P (LC.Ref k) VA VB t ((x', m'), r₂, eMap q) x_2 * x p x_2 := by
          refine (Fintype.sum_of_injective eMap hinjE _ _ (fun e₂ he₂ => ?_)
            (fun _ => rfl)).symm
          have hnot : isSlotTagP P t (e₂ t) = false := by
            by_contra hc
            have ht' : isSlotTagP P t (e₂ t) = true := by
              cases h' : isSlotTagP P t (e₂ t) with
              | false => exact absurd h' hc
              | true => rfl
            obtain ⟨j₂, y₂, he₂'⟩ := (isSlotTagP_eq_true_iff P t (e₂ t)).mp ht'
            refine he₂ ⟨(⟨Function.update e₂ t none, by simp⟩, j₂, y₂), ?_⟩
            funext s; by_cases hs : s = t
            · subst hs; simp [eMap, he₂']
            · simp [eMap, Function.update_of_ne hs]
          rw [hkill_e₂ e₂ hnot, zero_mul]
        rw [hsum_e, Fintype.sum_prod_type]
        calc ∑ e₀' : {e₀' : LowEnv P k κ // e₀' t = none}, ∑ jy : TC.Dat k × TC.Dat k,
                BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t (r₁, e₁) (r₂, eMap (e₀', jy)) *
                  ∑ x_2, LC.slotOp P (LC.Ref k) VA VB t ((x', m'), r₂, eMap (e₀', jy)) x_2 * x p x_2
            = ∑ e₀' : LowEnv P k κ, if e₀' t = none then
                ∑ j₂ : TC.Dat k, ∑ y₂ : TC.Dat k,
                  BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t (r₁, e₁)
                    (r₂, Function.update e₀' t (some (slotLab P t (.tagP j₂ y₂)))) *
                    (α * match S_sec.path x', S_sec.qubit x', S_sec.data x' with
                      | some .one, some h, some d =>
                          if d = y₂ then x p ((S_sec.lvl .zero h j₂, m'), r₂, e₀') else 0
                      | _, _, _ => 0)
                else 0 := by
                rw [← LAppDerivLowAAux.sum_subtype_eq (fun e₀' : LowEnv P k κ => e₀' t = none)]
                refine Finset.sum_congr rfl fun ⟨e₀', he₀'⟩ _ => ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
                have hsl := LAppDerivLowAAux.slotOp_out_tagP_mulVec P S_sec pA ηA pB ηB r ϕ π ht
                  (hx p hp) x' m' r₂ (eMap (⟨e₀', he₀'⟩, j₂, y₂)) j₂ y₂ (by simp [eMap])
                simp only [eMap, Function.update_idem,
                  LAppDerivLowAAux.update_none_eq_self he₀'] at hsl
                exact congrArg _ hsl
          _ = ∑ e₀' : LowEnv P k κ, ∑ j₂ : TC.Dat k, ∑ y₂ : TC.Dat k,
                if e₀' t = none then _ else 0 := by
                refine Finset.sum_congr rfl fun e₀' _ => ?_
                by_cases he₀' : e₀' t = none <;> simp [he₀']
      · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hm''.symm]
      · intro hm; exact absurd (Finset.mem_univ m') hm
    · intro x'' _ hx''; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx''.symm]
    · intro hm; exact absurd (Finset.mem_univ x') hm
  have hLHS_at : ∀ q, (4 ^ k : ℂ) * lhsVec (eIdx q) =
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
    rintro ⟨h, m', r₁, ⟨e₀, he₀⟩, j₁, y₁, y₂⟩
    simp only [lhsVec, eIdx, Finset.sum_apply, Finset.mul_sum, F]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hLHS_term p hp]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₀' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ =>
      congrArg ((4 ^ k : ℂ) * ·) ?_
    by_cases he₀' : e₀' t = none
    · simp only [he₀', if_true, TC.Sectors.path_lvl, TC.Sectors.qubit_lvl, TC.Sectors.data_lvl]
      rw [Finset.sum_eq_single y₂]
      · simp [srcVal]
      · intro y' _ hy'; simp [hy'.symm]
      · intro hm; exact absurd (Finset.mem_univ y₂) hm
    · simp [he₀']
  have hLHS_zero : ∀ ω, ω ∉ Set.range eIdx → lhsVec ω = 0 := by
    rintro ⟨⟨x', m'⟩, r₁, e₁⟩ hnot
    simp only [lhsVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases htag₁ : isSlotTagP P t (e₁ t) = true
    · obtain ⟨j₁, y₁, he₁⟩ := (isSlotTagP_eq_true_iff P t (e₁ t)).mp htag₁
      rw [hLHS_term p hp]
      rcases S_sec.lvl_or_unusedLvl x' with ⟨p', h, y₂, rfl⟩ | ⟨a', rfl⟩
      · by_cases hp' : p' = .one
        · subst hp'
          exfalso; refine hnot ⟨⟨h, m', r₁, ⟨Function.update e₁ t none, by simp⟩, j₁, y₁, y₂⟩, ?_⟩
          simp only [eIdx, Prod.mk.injEq, true_and]
          funext s; by_cases hs : s = t
          · subst hs; simp [he₁]
          · simp [Function.update_of_ne hs]
        · simp [hp']
      · simp
    · have hnot' : isSlotTagP P t (e₁ t) = false := by
        cases h' : isSlotTagP P t (e₁ t) with
        | false => rfl
        | true => exact absurd h' htag₁
      have hB0 : ∀ r₂ e₂, BHtSet P k κ π θ lam D₀ E₀ (H p) (S p) t (r₁, e₁) (r₂, e₂) = 0 := by
        intro r₂ e₂
        have hB := congrFun (congrFun (tagPProjEnv_mul_BHtSet P π θ lam D₀ E₀
          (H p) (S p) t) (r₁, e₁)) (r₂, e₂)
        rw [tagPProjEnv, Matrix.diagonal_mul, hnot'] at hB
        simpa using hB.symm
      simp [Matrix.mulVec, dotProduct, LC.liftRun_apply, hB0]
  have hLHS : (4 ^ k : ℝ) ^ 2 * ∑ ω, ‖lhsVec ω‖ ^ 2 =
      ∑ h : Fin 2, ∑ m' : P.Mem, ∑ r₁ : LC.Ref k, ∑ e₀ : LowEnv P k κ,
        ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k, ∑ y₂ : TC.Dat k,
          if e₀ t = none then ‖F h m' r₁ e₀ j₁ y₁ y₂‖ ^ 2 else 0 := by
    have h4 : (4 ^ k : ℝ) ^ 2 = ‖(4 ^ k : ℂ)‖ ^ 2 := by norm_cast
    rw [h4, Finset.mul_sum]
    have hstep : ∑ ω, ‖(4 ^ k : ℂ)‖ ^ 2 * ‖lhsVec ω‖ ^ 2 =
        ∑ q, ‖(4 ^ k : ℂ) * lhsVec (eIdx q)‖ ^ 2 := by
      have hrw : ∀ ω, ‖(4 ^ k : ℂ)‖ ^ 2 * ‖lhsVec ω‖ ^ 2 = ‖(4 ^ k : ℂ) * lhsVec ω‖ ^ 2 :=
        fun ω => by rw [norm_mul, mul_pow]
      simp_rw [hrw]
      exact (Fintype.sum_of_injective eIdx hinj _ _ (fun ω hnot => by
        rw [hLHS_zero ω hnot, mul_zero, norm_zero, zero_pow two_ne_zero]) (fun _ => rfl)).symm
    rw [hstep]
    simp_rw [hLHS_at]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [LAppDerivLowAAux.sum_subtype_eq (fun e₀ : LowEnv P k κ => e₀ t = none)
      (fun e₀ => ∑ y : TC.Dat k × TC.Dat k × TC.Dat k, ‖F h m' r₁ e₀ y.1 y.2.1 y.2.2‖ ^ 2)]
    refine Finset.sum_congr rfl fun e₀ _ => ?_
    by_cases he₀ : e₀ t = none
    · simp only [he₀, if_true]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    · simp [he₀]
  -- Define RHS vector and clean index embedding (no `choose` or `dite`!)
  let rhsVec (y : TC.Dat k) :
      LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) → ℂ := fun ω =>
    (LC.liftRun P (toRefY P k κ ((1 : CMatrix (TC.Dat k)) ⊗ₖ BtEnv P k κ π θ D₀ t)) *ᵥ
      ∑ p ∈ I, LC.liftRun P (toRefY P k κ (LHAux P k κ π lam E₀ (H p) (S p))) *ᵥ
        embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)) ω
  have hRHS_push : ∀ (y : TC.Dat k) (x' : Fin D) (m' : P.Mem) (y₁ : TC.Dat k)
      (r₁ : LC.Ref k) (e₁ : LowEnv P k κ),
      rhsVec y ((x', m'), (y₁, r₁), e₁) =
        ∑ p ∈ I, (LC.liftRun P (toRefY P k κ (M p)) *ᵥ
          embedY P k κ y (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)) ((x', m'), (y₁, r₁), e₁) := by
    intro y x' m' y₁ r₁ e₁
    simp only [rhsVec, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_mulVec, ← LC.liftRun_mul, ← toRefY_mul]
  let eIdxR : (Fin 2 × TC.Dat k × P.Mem × TC.Dat k × LC.Ref k ×
      {e₀ : LowEnv P k κ // e₀ t = none} × TC.Dat k) →
      LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ) :=
    fun ⟨h, v_sys, m', y₁, r₁, e₀, j₁⟩ =>
      ((S_sec.lvl .one h v_sys, m'), (y₁, r₁),
        Function.update e₀.1 t (some (slotLab P t (.tagP j₁ v_sys))))
  have hinjR : Function.Injective eIdxR := by
    rintro ⟨h₁, v₁, m₁, y₁, r₁, ⟨e₁, he₁⟩, j₁⟩ ⟨h₁', v₁', m₁', y₁', r₁', ⟨e₁', he₁'⟩, j₁'⟩ heq
    simp only [eIdxR, Prod.mk.injEq] at heq
    obtain ⟨⟨hlvl, hm⟩, ⟨hy, hr'⟩, hupd⟩ := heq
    obtain ⟨_, hh, hv⟩ := S_sec.lvl_inj.mp hlvl
    have ht_eq := congrFun hupd t
    simp only [Function.update_self, Option.some.injEq] at ht_eq
    obtain ⟨hj, hv'⟩ := LC.Lab1.tagP.inj (slotLab_injective P t ht_eq)
    have he_eq : e₁ = e₁' := by
      funext s; by_cases hs : s = t
      · subst hs; rw [he₁, he₁']
      · simpa [Function.update_of_ne hs] using congrFun hupd s
    subst hh; subst hv; subst hm; subst hy; subst hr'; subst he_eq; subst hj; rfl
  have hRHS_at : ∀ (y : TC.Dat k) q, rhsVec y (eIdxR q) =
      F q.1 q.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1.1 q.2.2.2.2.2.2 q.2.2.2.1 y := by
    rintro y ⟨h, v_sys, m', y₁, r₁, ⟨e₀, he₀⟩, j₁⟩
    set e₁ : LowEnv P k κ := Function.update e₀ t (some (slotLab P t (.tagP j₁ v_sys)))
    have he₁ : e₁ t = some (slotLab P t (.tagP j₁ v_sys)) := by simp [e₁]
    rw [show eIdxR (h, v_sys, m', y₁, r₁, ⟨e₀, he₀⟩, j₁) =
        ((S_sec.lvl .one h v_sys, m'), (y₁, r₁), e₁) from rfl, hRHS_push]
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Matrix.mulVec, dotProduct]
    rw [LAppDerivLowAAux.sum_omega_pair_eq]
    simp_rw [LC.liftRun_apply, toRefY_apply, embedY]
    rw [Finset.sum_eq_single (S_sec.lvl .one h v_sys)]
    · rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single y]
        · simp only [if_true]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          let eMap : {e₀' : LowEnv P k κ // e₀' t = none} × TC.Dat k → LowEnv P k κ :=
            fun ⟨e₀', j₂⟩ => Function.update e₀'.1 t (some (slotLab P t (.tagP j₂ v_sys)))
          have hinjE : Function.Injective eMap := by
            rintro ⟨⟨e₁', h₁'⟩, j₁'⟩ ⟨⟨e₂', h₂'⟩, j₂'⟩ heq
            have ht_eq := congrFun heq t
            simp only [eMap, Function.update_self, Option.some.injEq] at ht_eq
            obtain ⟨hj, _⟩ := LC.Lab1.tagP.inj (slotLab_injective P t ht_eq)
            have he_eq : e₁' = e₂' := by
              funext s; by_cases hs : s = t
              · subst hs; rw [h₁', h₂']
              · simpa [eMap, Function.update_of_ne hs] using congrFun heq s
            subst he_eq; subst hj; rfl
          have hsum_e : ∑ e₂ : LowEnv P k κ,
                M p (y₁, r₁, e₁) (y, r₂, e₂) *
                  (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)
                    ((S_sec.lvl .one h v_sys, m'), r₂, e₂) =
              ∑ q : {e₀' : LowEnv P k κ // e₀' t = none} × TC.Dat k,
                M p (y₁, r₁, e₁) (y, r₂, eMap q) *
                  (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)
                    ((S_sec.lvl .one h v_sys, m'), r₂, eMap q) := by
            refine (Fintype.sum_of_injective eMap hinjE _ _ (fun e₂ he₂ => ?_)
              (fun _ => rfl)).symm
            by_cases ht' : isSlotTagP P t (e₂ t) = true
            · obtain ⟨j₂, v₂, he₂'⟩ := (isSlotTagP_eq_true_iff P t (e₂ t)).mp ht'
              by_cases hv₂ : v₂ = v_sys
              · subst hv₂
                exfalso; refine he₂ ⟨(⟨Function.update e₂ t none, by simp⟩, j₂), ?_⟩
                funext s; by_cases hs : s = t
                · subst hs; simp [eMap, he₂']
                · simp [eMap, Function.update_of_ne hs]
              · rw [hM_v_ne p hp y₁ y r₁ r₂ e₁ e₂ j₁ v_sys j₂ v₂ he₁ he₂' (Ne.symm hv₂), zero_mul]
            · have hnt : isSlotTagP P t (e₂ t) = false := by
                cases h' : isSlotTagP P t (e₂ t) with
                | false => rfl
                | true => exact absurd h' ht'
              rw [hM_tagP_right p hp y₁ y r₁ r₂ e₁ e₂ hnt, zero_mul]
          rw [hsum_e, Fintype.sum_prod_type]
          rw [LAppDerivLowAAux.sum_subtype_eq (fun e₀' : LowEnv P k κ => e₀' t = none)
            (fun e₀' => ∑ j₂ : TC.Dat k,
              M p (y₁, r₁, e₁) (y, r₂, Function.update e₀' t (some (slotLab P t (.tagP j₂ v_sys)))) *
                (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)
                  ((S_sec.lvl .one h v_sys, m'), r₂,
                    Function.update e₀' t (some (slotLab P t (.tagP j₂ v_sys)))))]
          refine Finset.sum_congr rfl fun e₀' _ => ?_
          by_cases he₀' : e₀' t = none
          · simp only [he₀', if_true]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            have heq_m := BHtSet_apply_eq_auxY P π hθ hlam D₀ E₀ (H p) ht (hS p hp)
              r₁ r₂
              (Function.update e₀ t (some (slotLab P t (.tagP j₁ y₁))))
              (Function.update e₀' t (some (slotLab P t (.tagP j₂ y))))
              j₁ j₂ y₁ y v_sys (by simp) (by simp)
            simp only [Function.update_idem] at heq_m
            have hsl := LAppDerivLowAAux.slotOp_out_tagP_mulVec P S_sec pA ηA pB ηB r ϕ π ht
              (hx p hp) (S_sec.lvl .one h v_sys) m' r₂ (eMap (⟨e₀', he₀'⟩, j₂)) j₂ v_sys
              (by simp [eMap])
            simp only [TC.Sectors.path_lvl, TC.Sectors.qubit_lvl, TC.Sectors.data_lvl,
              if_true, eMap, Function.update_idem,
              LAppDerivLowAAux.update_none_eq_self he₀'] at hsl
            change M p (y₁, r₁, e₁) (y, r₂, Function.update e₀' t (some (slotLab P t (.tagP j₂ v_sys)))) *
                (LC.slotOp P (LC.Ref k) VA VB t *ᵥ x p)
                  ((S_sec.lvl .one h v_sys, m'), r₂, Function.update e₀' t (some (slotLab P t (.tagP j₂ v_sys)))) = _
            dsimp only [M, srcVal]
            rw [hsl, ← heq_m]; ring
          · simp [he₀']
        · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hy₂]
        · intro hm; exact absurd (Finset.mem_univ y) hm
      · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hm''.symm]
      · intro hm; exact absurd (Finset.mem_univ m') hm
    · intro x'' _ hx''; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hx''.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hRHS_zero : ∀ (y : TC.Dat k) ω, ω ∉ Set.range eIdxR → rhsVec y ω = 0 := by
    rintro y ⟨⟨x', m'⟩, ⟨y₁, r₁⟩, e₁⟩ hnot
    rw [hRHS_push]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases htag₁ : isSlotTagP P t (e₁ t) = true
    · obtain ⟨j₁, v₀, he₁⟩ := (isSlotTagP_eq_true_iff P t (e₁ t)).mp htag₁
      simp only [Matrix.mulVec, dotProduct]
      rw [LAppDerivLowAAux.sum_omega_pair_eq]
      simp_rw [LC.liftRun_apply, toRefY_apply, embedY]
      refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun m'' _ =>
        Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun r₂ _ =>
          Finset.sum_eq_zero fun e₂ _ => ?_
      by_cases h1 : (x', m') = (x'', m'') ∧ y₂ = y
      · obtain ⟨hx'', rfl⟩ := h1
        have hx_eq : x' = x'' := (Prod.mk.inj hx'').1
        subst hx_eq
        by_cases ht' : isSlotTagP P t (e₂ t) = true
        · obtain ⟨j₂, v₂, he₂⟩ := (isSlotTagP_eq_true_iff P t (e₂ t)).mp ht'
          rcases S_sec.lvl_or_unusedLvl x' with ⟨p', h, v_sys, rfl⟩ | ⟨a', rfl⟩
          · by_cases hp' : p' = .one
            · subst hp'
              by_cases hv : v₀ = v_sys
              · subst hv
                exfalso; refine hnot ⟨⟨h, v₀, m', y₁, r₁, ⟨Function.update e₁ t none, by simp⟩, j₁⟩, ?_⟩
                simp only [eIdxR, Prod.mk.injEq, true_and]
                funext s; by_cases hs : s = t
                · subst hs; simp [he₁]
                · simp [Function.update_of_ne hs]
              · by_cases hv₂ : v₂ = v_sys
                · subst hv₂
                  rw [hM_v_ne p hp y₁ y₂ r₁ r₂ e₁ e₂ j₁ v₀ j₂ v₂ he₁ he₂ hv, if_pos hx'',
                    if_pos rfl, zero_mul]
                · have hsl := LAppDerivLowAAux.slotOp_out_tagP_mulVec P S_sec pA ηA pB ηB r ϕ π ht
                    (hx p hp) (S_sec.lvl .one h v_sys) m'' r₂ e₂ j₂ v₂ he₂
                  simp only [TC.Sectors.path_lvl, TC.Sectors.qubit_lvl, TC.Sectors.data_lvl,
                    if_neg (Ne.symm hv₂), mul_zero] at hsl
                  rw [hsl, if_pos rfl, mul_zero]
            · have hsl := LAppDerivLowAAux.slotOp_out_tagP_mulVec P S_sec pA ηA pB ηB r ϕ π ht
                (hx p hp) (S_sec.lvl p' h v_sys) m'' r₂ e₂ j₂ v₂ he₂
              simp [hp'] at hsl
              rw [hsl, if_pos rfl, mul_zero]
          · have hsl := LAppDerivLowAAux.slotOp_out_tagP_mulVec P S_sec pA ηA pB ηB r ϕ π ht
              (hx p hp) (S_sec.unusedLvl a') m'' r₂ e₂ j₂ v₂ he₂
            simp at hsl
            rw [hsl, if_pos rfl, mul_zero]
        · have hnt : isSlotTagP P t (e₂ t) = false := by
            cases h' : isSlotTagP P t (e₂ t) with
            | false => rfl
            | true => exact absurd h' ht'
          rw [hM_tagP_right p hp y₁ y₂ r₁ r₂ e₁ e₂ hnt, if_pos hx'', zero_mul]
      · by_cases hx'' : (x', m') = (x'', m'')
        · have hyne : y₂ ≠ y := fun hy => h1 ⟨hx'', hy⟩
          simp [hyne]
        · rw [if_neg hx'', zero_mul]
    · have hnot' : isSlotTagP P t (e₁ t) = false := by
        cases h' : isSlotTagP P t (e₁ t) with
        | false => rfl
        | true => exact absurd h' htag₁
      simp [Matrix.mulVec, dotProduct, LC.liftRun_apply, toRefY_apply,
        hM_tagP p hp y₁ _ r₁ _ e₁ _ hnot']
  rw [hLHS]
  have hRHS_y : ∀ y : TC.Dat k,
      ∑ ω : LC.Omega P (TC.Dat k × LC.Ref k) (LC.Lab1 k κ) (LC.Lab1 k κ), ‖rhsVec y ω‖ ^ 2 =
      (2 ^ k : ℝ) * ∑ h : Fin 2, ∑ m' : P.Mem, ∑ r₁ : LC.Ref k, ∑ e₀ : LowEnv P k κ,
        ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k,
          if e₀ t = none then ‖F h m' r₁ e₀ j₁ y₁ y‖ ^ 2 else 0 := by
    intro y
    have h1 := (Fintype.sum_of_injective eIdxR hinjR _ (fun ω => ‖rhsVec y ω‖ ^ 2)
      (fun ω hnot => by dsimp only; rw [hRHS_zero y ω hnot, norm_zero, zero_pow two_ne_zero])
      (fun _ => rfl)).symm
    rw [h1]
    simp_rw [hRHS_at]
    calc ∑ q : Fin 2 × TC.Dat k × P.Mem × TC.Dat k × LC.Ref k ×
            {e₀ : LowEnv P k κ // e₀ t = none} × TC.Dat k,
          ‖F q.1 q.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1.1 q.2.2.2.2.2.2 q.2.2.2.1 y‖ ^ 2
        = ∑ h : Fin 2, ∑ _v : TC.Dat k, ∑ m' : P.Mem, ∑ y₁ : TC.Dat k, ∑ r₁ : LC.Ref k,
            ∑ e₀ : {e₀ : LowEnv P k κ // e₀ t = none}, ∑ j₁ : TC.Dat k,
              ‖F h m' r₁ e₀.1 j₁ y₁ y‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m' _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Fintype.sum_prod_type]
      _ = (2 ^ k : ℝ) * ∑ h : Fin 2, ∑ m' : P.Mem, ∑ r₁ : LC.Ref k, ∑ e₀ : LowEnv P k κ,
            ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k,
              if e₀ t = none then ‖F h m' r₁ e₀ j₁ y₁ y‖ ^ 2 else 0 := by
            have hconst : ∀ a : ℝ, ∑ _v : TC.Dat k, a = (2 ^ k : ℝ) * a := fun a => by
              rw [Finset.sum_const, Finset.card_univ, TC.card_dat, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [hconst]
            refine congrArg ((2 ^ k : ℝ) * ·) (Finset.sum_congr rfl fun m' _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            calc ∑ y₁ : TC.Dat k, ∑ e₀ : {e₀ : LowEnv P k κ // e₀ t = none}, ∑ j₁ : TC.Dat k,
                    ‖F h m' r₁ e₀.1 j₁ y₁ y‖ ^ 2
                = ∑ e₀ : {e₀ : LowEnv P k κ // e₀ t = none}, ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k,
                    ‖F h m' r₁ e₀.1 j₁ y₁ y‖ ^ 2 := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ e₀ : LowEnv P k κ, if e₀ t = none then
                    ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k, ‖F h m' r₁ e₀ j₁ y₁ y‖ ^ 2 else 0 :=
                    LAppDerivLowAAux.sum_subtype_eq (fun e₀ : LowEnv P k κ => e₀ t = none)
                      (fun e₀ => ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k, ‖F h m' r₁ e₀ j₁ y₁ y‖ ^ 2)
              _ = ∑ e₀ : LowEnv P k κ, ∑ j₁ : TC.Dat k, ∑ y₁ : TC.Dat k,
                    if e₀ t = none then ‖F h m' r₁ e₀ j₁ y₁ y‖ ^ 2 else 0 := by
                    refine Finset.sum_congr rfl fun e₀ _ => ?_
                    by_cases he₀ : e₀ t = none <;> simp [he₀]
  change _ = (2 ^ k : ℝ)⁻¹ * ∑ y : TC.Dat k, ∑ ω, ‖rhsVec y ω‖ ^ 2
  simp_rw [hRHS_y, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)), one_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]

/-- Orthogonality of `BHt H₁ t₁` and `BHt H₂ t₂` for distinct outward slots `t₁ ≠ t₂` (allowing
`H₁ ≠ H₂`), whenever neither run has insertions at slots `j ≥ max t₁ t₂`. -/
theorem BHt_orthogonal_pair (S_sec : TC.Sectors k D) {pA ηA pB ηB r : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ϕ : LC.Theta1 k κ)
    (π : Bool) {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam)
    (D₀ E₀ : CMatrix (TC.Dat k)) (H₁ H₂ : LC.PIdx k) {t₁ t₂ : Fin P.L} (hne : t₁ ≠ t₂)
    {ins₁ ins₂ : Fin P.L → Option (CMatrix (LowOmega P k κ))}
    (h₁ : ∀ j : Fin P.L, max t₁ t₂ ≤ j → ins₁ j = none)
    (h₂ : ∀ j : Fin P.L, max t₁ t₂ ≤ j → ins₂ j = none)
    (hl₁ : LC.InsLocal P ins₁) (hl₂ : LC.InsLocal P ins₂)
    (ψ₁ ψ₂ : (Fin 2 × Fin D) × LC.Ref k → ℂ) :
    let VA := (LC.boxA1 S_sec pA ηA ϕ).iso
    let VB := (LC.boxB1 S_sec pB ηB r ϕ).iso
    star (LC.lift P (BHt P k κ π θ lam D₀ E₀ H₁ t₁) *ᵥ LC.runWith P VA VB ins₁ ψ₁) ⬝ᵥ
      (LC.lift P (BHt P k κ π θ lam D₀ E₀ H₂ t₂) *ᵥ LC.runWith P VA VB ins₂ ψ₂) = 0 := by
  dsimp only
  have hA := LC.boxA1_iso S_sec hpA hηA ϕ
  have hB := LC.boxB1_iso S_sec hpB hηB hr ϕ
  have hstep : ∀ (G₁ G₂ : LC.PIdx k) {a b : Fin P.L}, a < b →
      ∀ (j₁ j₂ : Fin P.L → Option (CMatrix (LowOmega P k κ))),
      (∀ j : Fin P.L, b ≤ j → j₁ j = none) →
      (∀ j : Fin P.L, b ≤ j → j₂ j = none) →
      LC.InsLocal P j₂ →
      ∀ (φ₁ φ₂ : (Fin 2 × Fin D) × LC.Ref k → ℂ),
      star (LC.lift P (BHt P k κ π θ lam D₀ E₀ G₁ a) *ᵥ
          LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso j₁ φ₁) ⬝ᵥ
        (LC.lift P (BHt P k κ π θ lam D₀ E₀ G₂ b) *ᵥ
          LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso j₂ φ₂) = 0 := by
    intro G₁ G₂ a b hab j₁ j₂ hj₁ hj₂ hloc₂ φ₁ φ₂
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      LC.lift_conjTranspose, ← LC.lift_mul]
    have hsupp : LC.SuppLE (b : ℕ)
        ((BHt P k κ π θ lam D₀ E₀ G₁ a)ᴴ * BHt P k κ π θ lam D₀ E₀ G₂ b) := by
      rw [LC.suppLE_iff]
      exact ((BHt_suppLE P π hθ hlam D₀ E₀ G₁ a).conjTranspose.mono (Nat.succ_le_succ hab.le)).mul
        (BHt_suppLE P π hθ hlam D₀ E₀ G₂ b).suppLT
    have hcent : LC.CenteredTest P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso b
        ((BHt P k κ π θ lam D₀ E₀ G₁ a)ᴴ * BHt P k κ π θ lam D₀ E₀ G₂ b) :=
      (BHt_centered P S_sec pA ηA pB ηB r ϕ π θ lam D₀ E₀ G₂ b).mul_left
        ((BHt_suppLE P π hθ hlam D₀ E₀ G₁ a).conjTranspose.mono hab)
    exact LC.test_last P _ _ hA hB hsupp hcent hj₁ hj₂ hloc₂ φ₁ φ₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le] at h₁ h₂
    exact hstep H₁ H₂ hlt ins₁ ins₂ h₁ h₂ hl₂ ψ₁ ψ₂
  · rw [max_eq_left hgt.le] at h₁ h₂
    have hswap :
        star (LC.lift P (BHt P k κ π θ lam D₀ E₀ H₁ t₁) *ᵥ
            LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso ins₁ ψ₁) ⬝ᵥ
          (LC.lift P (BHt P k κ π θ lam D₀ E₀ H₂ t₂) *ᵥ
            LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso ins₂ ψ₂) =
        star (star (LC.lift P (BHt P k κ π θ lam D₀ E₀ H₂ t₂) *ᵥ
            LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso ins₂ ψ₂) ⬝ᵥ
          (LC.lift P (BHt P k κ π θ lam D₀ E₀ H₁ t₁) *ᵥ
            LC.runWith P (LC.boxA1 S_sec pA ηA ϕ).iso (LC.boxB1 S_sec pB ηB r ϕ).iso ins₁ ψ₁)) := by
      simp [dotProduct, star_sum, star_mul, mul_comm]
    rw [hswap, hstep H₂ H₁ hgt ins₂ ins₁ h₂ h₁ hl₁ ψ₂ ψ₁, star_zero]

end AuxHelpers

end

end Indefinite.LApp
