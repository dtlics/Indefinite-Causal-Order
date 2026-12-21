import Indefinite.LAppLegA

/-!
# One leg of a Bell insertion (`LAppLeg`, claim `[L15]`)

Tier C module `LAppLeg` (Tier C outline, Part 5.6, row `LAppLeg`: deps `LAppPortBound`,
claim `[L15]`). It imports `LAppLegA` (center operators, site-wise powers, the finite layer cake)
and through it `LAppPortBound`; no other Tier C module.

**Paper.** Appendix D (`weights.tex`), subsection `app:symbols`, inequality `eq:leg`: let `V`
insert the two Bell pairs with center `(R, I_s)` at partners `(I_t, O_t)`, "the row of
Appendix C in dimension `N`". For any positive `X` on one center leg, on remaining-site sectors
of first row at most `a`,
`V† X V ⪯ (av X + a ‖X‖/N) I`.
Proof there: for a projection of rank `r` split the partners by membership in its conjugate
subspace; the insertion then has norm `√(r/n)`, the remaining members keep first row at most `a`,
and `eq:portbound` in dimension `rn` gives `(r/n)(1 + a/(rn)) = r/n + a/N`; integrate the spectral
projections. Uses: `app:lost` ("Apply eq:leg pointwise and compress" for the first term;
"Use eq:leg again to get eq:dyadic") and `app:gaussian-moments` ("The weight in eq:leg may also
act on a list of earlier inputs ... an average of matrices on the center alone. We can then apply
eq:leg to each matrix separately"), whence the spectator weight `F` below. Hypothesis: Appendix C
(`locations.tex`), `app:port`, `eq:portbound` (`PortBoundAt a`).

**Plan.** lower-bound appendix outline: claim `[L15]` (Part 1.B), its proof steps (1)–(5)
(Part 2.B: layer cake; `Q_R |Φ⟩ = Q^T_{I_t} |Φ⟩`; the compressed list keeps first row `≤ a`;
`[L6]` in dimension `rn`; `[L6]` restricted to a subspace of each site), §5.1 entry `LAppLeg`
(`leg_bound (hPB : PortBound) (hX : 0 ≤ X) : Vᴴ * op1 R X * V ≤ (avg X + a * ‖X‖ / N) • 1`, on
sector `a`). `LAppPortBound`, section "Use by the consumers" (pattern blocks as field maps).

## Names (plan → Lean)

* `leg_bound` → `leg_bound` (leg `R`, the first letter; same hypothesis `hPB : PortBound`, the
  sector level `a` explicit) and `leg_bound_snd` (leg `I_s`, the second letter);
* `V` → `insertVE ι (A × B) E`: the letters of a site are pairs (`A` for `R`/`I_t`, `B` for
  `I_s`/`O_t`), so `|Φ_{A×B}⟩ = |Φ_A⟩_{R I_t} |Φ_B⟩_{I_s O_t}`; `N = |A| |B|`; the remaining
  registers form the spectator `E`;
* `op1 R X` → `centerOp ι (A × B) E (X ⊗ₖ 1) 1`; `avg X` → `X.trace.re / Fintype.card A`;
* "on sector `a`" → compression by `P_a = (holeSitesE ι (A × B) E).sectorProj false a univ`;
* the general forms take `hPB : PortBoundAt a` (from `hPB : PortBound` pass `hPB a`).

## Conventions

* As in `LAppPortBound`: sites `ι`, letters `V` (`h = |V|`), spectator `E`, all in `Type` (the
  universe of `PortBoundAt`); vectors in `EuclideanSpace ℂ _`, matrices act by
  `Matrix.toEuclideanLin`; Loewner order of `MatrixOrder`; real scalars as `((x : ℝ) : ℂ)`.
* `centerOp ι V E X F = (X ⊗ 1) ⊗ F` (`LAppLegA`): `X` on the center letter, `F` on the spectator.
* `‖·‖` on matrices is the L2 operator norm (`open scoped Matrix.Norms.L2Operator`, only in the
  sections that use it).

## Main statements

For `0 ≤ X ≤ c` on the center letters and `0 ≤ F` on the spectator, on the one-hole sector of
first row at most `a` (`k = (Tr X + a c)/h`):
1. `PortBoundAt.inner_letterProj_le`: `⟨ψ, V† (Q_S)_c V ψ⟩ ≤ ((|S| + a)/h) ‖ψ‖²` for the
   coordinate projection `Q_S = letterProj S` (the case of a projection);
2. `PortBoundAt.inner_diagonal_le`: diagonal `X` (the layer cake);
3. `PortBoundAt.inner_centerOp_le`: `⟨ψ, V† X_c V ψ⟩ ≤ k ‖ψ‖²`;
4. `PortBoundAt.inner_centerOp_le_weighted`: `⟨ψ, V† (X_c ⊗ F) V ψ⟩ ≤ k ⟨ψ, (1 ⊗ F) ψ⟩`;
5. `PortBoundAt.sectorProj_mul_centerOp_mul_sectorProj_le`: `P_a V† (X_c ⊗ F) V P_a ⪯
   k P_a (1 ⊗ F) P_a`;
6. `PortBoundAt.norm_sectorProj_mul_centerOp_mul_sectorProj_le`: `‖P_a V† X_c V P_a‖ ≤ k`;
7. `PortBoundAt.leg_fst_le`, `PortBoundAt.leg_snd_le`: item 5 for `X ⊗ 1` resp. `1 ⊗ X`
   (letters `A × B`), constant `Tr X/|A| + a c/N` resp. `Tr X/|B| + a c/N`;
8. `leg_bound`, `leg_bound_snd`: `eq:leg` as in the plan (`hPB : PortBound`, `F = 1`,
   `c = ‖X‖`).

Helper: `LAppLegAux.isHermitian_le_norm_smul_one` (`X ⪯ ‖X‖ I` for Hermitian `X`).

## Use by the consumers

* `LAppFirstTerm` (`[L18]`): the weight `Eᵀ(I − H(g)⁻¹)Ē` is a positive contraction on the leg
  `I_s` for each Gaussian sample `g`, next to the weight `F(g) = |q(g)⟩⟨q(g)|` on the earlier
  inputs (spectator): `leg_snd_le` with `c = 1` pointwise, then integrate in `g` ("apply eq:leg
  pointwise and compress").
* `LAppDyadic` (`[L19]`): `‖G V† Δ_J V G‖` with `G = P_{a_ℓ}`: `leg_fst_le` / `leg_snd_le`
  pointwise in the Gaussian representation, or items 5–6 for a weight on the center alone.
* `LAppFixedWeights` (`[X3]`, `[X2b]`): any of the forms above.
* Register level: identify the register-level insertion with `insertVE` as prescribed in
  `LAppPortBound` (the registers other than the inserted site and the center form `E`).

## Proof routes

* `inner_letterProj_le` (paper's proof, plan steps (2)–(4)). For `S = ∅` the left side is `0`
  (`letterProj ∅ = 0`). Otherwise `r = |S| ≥ 1`; `Q = centerOp ι V E (letterProj S) 1` is a
  Hermitian idempotent, so the left side is `‖Q V ψ‖²`, and
  `(Q V ψ)((x₀, x), e) = h^{-1/2} [x₀ ∈ S] ∑_i [x₀ = x i] ψ(⟨i, x|_{≠i}⟩, e)`.
  For `U : Finset ι` put `E_U = ({j // j ∉ U} → {v // v ∉ S}) × E` and the injective index maps
  `φ_U : HoleIdx U S × E_U → HoleIdx ι V × E`, `(⟨i, y⟩, (z, e)) ↦ (⟨i, y ⊔ z⟩, e)`, and
  `φ'_U : FullIdx U S × E_U → FullIdx ι V × E` (letters through `Subtype.val`). The ranges of
  the `φ_U` partition `HoleIdx ι V × E` (`U = {i} ∪ {j | w j ∈ S}` for `(⟨i, w⟩, e)`), the
  ranges of the `φ'_U` are disjoint and carry `Q V ψ`, and on each block
  `(Q V ψ) ∘ φ'_U = √(r/h) · insertVE U S E_U (ψ ∘ φ_U)` (`insertV_apply`). `φ_U` is a field
  map (`SiteFamily.IsFieldMap`, `w = Subtype.val`) from `holeSitesE U S E_U` to
  `(holeSitesE ι V E).comap (Function.Embedding.subtype _)`, so `ψ ∘ φ_U` lies in
  `holeSectorE U S E_U false a` (`IsFieldMap.conjTranspose_mapsTo_sector`, `comap_sector`,
  `sector_mono`). Then `hPB {j // j ∈ U} {v // v ∈ S} E_U` (`Nonempty` from `S ≠ ∅`) gives
  `‖Q V ψ‖² ≤ (r/h)(1 + a/r) ∑_U ‖ψ ∘ φ_U‖² = ((r + a)/h) ‖ψ‖²`.
* `inner_diagonal_le`: `diagonal d = ∑ v, d v • letterProj {v}` and `letterProj S =
  ∑ v ∈ S, letterProj {v}`; with `μ v = re ⟨ψ, V† (letterProj {v})_c V ψ⟩` (`centerOp_add_left`,
  `centerOp_smul_left`, `Matrix.sum_mul`, `inner_sum`) item 1 is `∑_{v ∈ S} μ v ≤ (|S| + a) m`,
  `m = ‖ψ‖²/h`; apply `LAppLegAAux.sum_mul_le_of_subset_sum_le` (`s = univ`; `0 ≤ c` from
  `Nonempty V`).
* `inner_centerOp_le`: `Matrix.IsHermitian.spectral_theorem`: `X = U D Uᴴ` with `U` the
  eigenvector unitary and `D = diagonal λ`, `0 ≤ λ ≤ c` (`Matrix.PosSemidef.eigenvalues_nonneg`;
  `λ v = ⟨u_v, X u_v⟩ ≤ c` from `hXc`), `∑ λ = (Tr X).re`
  (`Matrix.IsHermitian.trace_eq_sum_eigenvalues`). By `holeKronPow_conj_gram`,
  `V† X_c V = 𝒲 (V† D_c V) 𝒲ᴴ` with `𝒲 = holeKronPow ι V (U.map star) ⊗ₖ 1` unitary
  (`holeKronPow_mem_unitaryGroup`); `𝒲ᴴ ψ` lies in the sector (`holeKronPow_conjTranspose`,
  `holeKronPow_kronecker_mapsTo`) and has norm `‖ψ‖`; apply `inner_diagonal_le`.
* `inner_centerOp_le_weighted`: `F = Bᴴ B` (`Matrix.posSemidef_iff_eq_conjTranspose_mul_self`);
  `centerOp X F = (1 ⊗ B)ᴴ (centerOp X 1) (1 ⊗ B)` (`Matrix.mul_kronecker_mul`) and
  `insertVE_mul_one_kronecker`, so the left side is item 3 at `(1 ⊗ B) ψ` (in the sector by
  `one_kronecker_mapsTo_holeSectorE`), and `‖(1 ⊗ B) ψ‖² = re ⟨ψ, (1 ⊗ F) ψ⟩`.
* Item 5: both sides are Hermitian (`sectorProj_isHermitian`, `centerOp_conjTranspose`); compare
  quadratic forms (`Matrix.le_iff`, `Matrix.PosSemidef` via `dotProduct_mulVec`) at `P_a φ`,
  which lies in the sector (`range_sectorProj`). Item 6: `0 ⪯ P_a M P_a ⪯ k P_a ⪯ k I`
  (`k ≥ 0`), and the norm of a positive matrix below `k I` is at most `k`.
* Items 7–8: `Matrix.trace_kronecker`, `Matrix.trace_one`, `Fintype.card_prod`,
  `Matrix.PosSemidef.kronecker`, `(c • 1 − X) ⊗ 1 = c • 1 − X ⊗ 1`; for item 8 `c = ‖X‖`
  (`LAppLegAux.isHermitian_le_norm_smul_one`), `F = 1`, `1 ⊗ₖ 1 = 1`, `sectorProj_mul_self`
  (written below).
* `isHermitian_le_norm_smul_one`: quadratic forms, `re ⟨v, X v⟩ ≤ ‖v‖ ‖X v‖ ≤ ‖X‖ ‖v‖²`
  (`Matrix.l2_opNorm_mulVec`); it copies `TC.isHermitian_le_norm_smul_one` of `TCOpNormA`, which
  is not in the import closure.

## Deviations

* The forms 1–7 take `hPB : PortBoundAt a` (the level used) instead of `PortBound`; `leg_bound`
  keeps `PortBound` and takes the level `a` explicitly.
* Stated on the abstract one-hole model (`insertVE`, the sectors of `holeSitesE`), not on
  register-level `V` and `op1 R X`; the identification is the consumers' (as for `LAppPortBound`).
* Generalised: any `0 ≤ X ≤ c` on the whole center letter with the exact constant
  `(Tr X + a c)/h`, and a positive spectator weight `F` (the paper applies `eq:leg` to each
  matrix of a Gaussian average next to weights on the earlier inputs); `eq:leg` itself is
  `leg_bound` / `leg_bound_snd`. The two legs may have different dimensions `|A|`, `|B|`
  (paper: `n` each, `N = n²`).
-/

namespace Indefinite.LApp

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

noncomputable section

/-! ### The one-leg bound on the whole center letter -/

section Center

variable {a : ℕ} (ι V E : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [Nonempty V] [Fintype E] [DecidableEq E]

private theorem centerOp_zero_left (F : Matrix E E ℂ) :
    centerOp ι V E (0 : Matrix V V ℂ) F = 0 := by
  simp only [centerOp, Matrix.zero_kronecker]

private theorem centerOp_sum_left {α : Type*} (s : Finset α) (f : α → Matrix V V ℂ)
    (F : Matrix E E ℂ) :
    centerOp ι V E (∑ x ∈ s, f x) F = ∑ x ∈ s, centerOp ι V E (f x) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [centerOp_zero_left]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, centerOp_add_left, ih]

private theorem inner_toEuclideanLin_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (M : Matrix m m ℂ)
    (ψ : EuclideanSpace ℂ n) :
    inner ℂ ψ (Matrix.toEuclideanLin (Aᴴ * M * A) ψ) =
      inner ℂ (Matrix.toEuclideanLin A ψ)
        (Matrix.toEuclideanLin M (Matrix.toEuclideanLin A ψ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, Matrix.star_mulVec]
  calc (Aᴴ * M * A) *ᵥ ψ.ofLp ⬝ᵥ star ψ.ofLp
      = star ψ.ofLp ⬝ᵥ (Aᴴ *ᵥ ((M * A) *ᵥ ψ.ofLp)) := by
        rw [dotProduct_comm, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (star ψ.ofLp ᵥ* Aᴴ) ⬝ᵥ (M *ᵥ (A *ᵥ ψ.ofLp)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = M *ᵥ (A *ᵥ ψ.ofLp) ⬝ᵥ (star ψ.ofLp ᵥ* Aᴴ) := dotProduct_comm _ _

private theorem inner_toEuclideanLin_conj_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (ψ : EuclideanSpace ℂ n) :
    (inner ℂ ψ (Matrix.toEuclideanLin (Aᴴ * A) ψ)).re = ‖Matrix.toEuclideanLin A ψ‖ ^ 2 := by
  have h1 : inner ℂ ψ (Matrix.toEuclideanLin (Aᴴ * A) ψ) =
      inner ℂ (Matrix.toEuclideanLin A ψ) (Matrix.toEuclideanLin A ψ) := by
    have h := inner_toEuclideanLin_conj A 1 ψ
    simpa [Matrix.mul_one, Matrix.toLpLin_one] using h
  rw [h1, inner_self_eq_norm_sq_to_K]
  norm_cast

private def patH (S : Finset V) (c : HoleIdx ι V × E) : Finset ι :=
  Finset.univ.filter fun j => if hj : j = c.1.1 then True else c.1.2 ⟨j, hj⟩ ∈ S

private def patF (S : Finset V) (p : FullIdx ι V × E) : Finset ι :=
  Finset.univ.filter fun j => p.1.2 j ∈ S

private abbrev CompSpec (S : Finset V) (U : Finset ι) :=
  ({j : ι // j ∉ U} → {v : V // v ∉ S}) × E

private def phiH (S : Finset V) (U : Finset ι) :
    HoleIdx ↥U ↥S × CompSpec ι V E S U → HoleIdx ι V × E
  | (⟨i, y⟩, (z, e)) =>
    (⟨i.1, fun j =>
      if hj : j.1 ∈ U then (y ⟨⟨j.1, hj⟩, fun h => j.2 (congrArg Subtype.val h)⟩).1
      else (z ⟨j.1, hj⟩).1⟩, e)

private def phiF (S : Finset V) (U : Finset ι) :
    FullIdx ↥U ↥S × CompSpec ι V E S U → FullIdx ι V × E
  | ((x₀, x), (z, e)) =>
    ((x₀.1, fun j => if hj : j ∈ U then (x ⟨j, hj⟩).1 else (z ⟨j, hj⟩).1), e)

private theorem patH_phiH (S : Finset V) (U : Finset ι) (u : HoleIdx ↥U ↥S × CompSpec ι V E S U) :
    patH ι V E S (phiH ι V E S U u) = U := by
  obtain ⟨⟨i, y⟩, ⟨z, e⟩⟩ := u
  ext j
  simp only [patH, phiH, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j = i.1
  · subst hj; simp [i.2]
  · simp only [hj, dite_false]
    by_cases hU : j ∈ U
    · simp [hU, (y _).2]
    · simp [hU, (z _).2]

private theorem patF_phiF (S : Finset V) (U : Finset ι) (u : FullIdx ↥U ↥S × CompSpec ι V E S U) :
    patF ι V E S (phiF ι V E S U u) = U := by
  obtain ⟨⟨x₀, x⟩, ⟨z, e⟩⟩ := u
  ext j
  simp only [patF, phiF, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hU : j ∈ U
  · simp [hU, (x _).2]
  · simp [hU, (z _).2]

private theorem phiH_injective (S : Finset V) (U : Finset ι) :
    Function.Injective (phiH ι V E S U) := by
  rintro ⟨⟨i₁, y₁⟩, ⟨z₁, e₁⟩⟩ ⟨⟨i₂, y₂⟩, ⟨z₂, e₂⟩⟩ h
  obtain ⟨h1, he⟩ := Prod.mk.inj h
  subst he
  have hi : i₁ = i₂ := Subtype.ext (Sigma.mk.inj h1).1
  subst hi
  have hyz := eq_of_heq (Sigma.mk.inj h1).2
  have hy : y₁ = y₂ := funext fun j => Subtype.ext <| by
    have := congrFun hyz ⟨j.1.1, fun h => j.2 (Subtype.ext h)⟩
    simpa [j.1.2] using this
  have hz : z₁ = z₂ := funext fun j => Subtype.ext <| by
    have hne : j.1 ≠ i₁.1 := fun h => j.2 (h ▸ i₁.2)
    have := congrFun hyz ⟨j.1, hne⟩
    simpa [j.2] using this
  subst hy hz
  rfl

private def equivH (S : Finset V) :
    (Σ U : Finset ι, HoleIdx ↥U ↥S × CompSpec ι V E S U) ≃ HoleIdx ι V × E where
  toFun p := phiH ι V E S p.1 p.2
  invFun c :=
    ⟨patH ι V E S c,
      (⟨⟨c.1.1, by simp [patH]⟩,
        fun j => ⟨c.1.2 ⟨j.1.1, fun h => j.2 (Subtype.ext h)⟩, by
          have hmem := j.1.2
          simp only [patH, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hne : j.1.1 ≠ c.1.1 := fun h => j.2 (Subtype.ext h)
          simpa [hne] using hmem⟩⟩,
       (fun j => ⟨c.1.2 ⟨j.1, fun h => j.2 (by simp [patH, h])⟩, by
          have hnm := j.2
          have hne : j.1 ≠ c.1.1 := fun h => hnm (by simp [patH, h])
          simpa [patH, hne] using hnm⟩,
        c.2))⟩
  left_inv := by
    rintro ⟨U, ⟨⟨i, y⟩, ⟨z, e⟩⟩⟩
    have hU : patH ι V E S (phiH ι V E S U (⟨i, y⟩, (z, e))) = U := patH_phiH ι V E S U _
    refine Sigma.ext hU ?_
    have h1 : ∀ (U₁ U₂ : Finset ι) (h : U₁ = U₂)
        (a : HoleIdx ↥U₁ ↥S × CompSpec ι V E S U₁)
        (b : HoleIdx ↥U₂ ↥S × CompSpec ι V E S U₂),
        phiH ι V E S U₁ a = phiH ι V E S U₂ b → HEq a b := by
      rintro U _ rfl a b hab
      exact heq_of_eq (phiH_injective ι V E S U hab)
    refine h1 _ _ hU _ _ ?_
    refine Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun j => ?_))) rfl
    dsimp only [phiH]
    split_ifs <;> rfl
  right_inv := by
    rintro ⟨⟨i, y⟩, e⟩
    refine Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun j => ?_))) rfl
    by_cases hU : j.1 ∈ patH ι V E S (⟨i, y⟩, e) <;> simp [phiH, hU]

private def equivF (S : Finset V) :
    (Σ U : Finset ι, FullIdx ↥U ↥S × CompSpec ι V E S U) ≃
      {p : FullIdx ι V × E // p.1.1 ∈ S} where
  toFun q := ⟨phiF ι V E S q.1 q.2, q.2.1.1.2⟩
  invFun p :=
    ⟨patF ι V E S p.1,
      ((⟨p.1.1.1, p.2⟩,
        fun j => ⟨p.1.1.2 j.1, (Finset.mem_filter.mp j.2).2⟩),
       (fun j => ⟨p.1.1.2 j.1, fun h => j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩,
        p.1.2))⟩
  left_inv := by
    rintro ⟨U, ⟨⟨x₀, x⟩, ⟨z, e⟩⟩⟩
    have hU : patF ι V E S (phiF ι V E S U ((x₀, x), (z, e))) = U := patF_phiF ι V E S U _
    refine Sigma.ext hU ?_
    have h1 : ∀ (U₁ U₂ : Finset ι) (h : U₁ = U₂)
        (a : FullIdx ↥U₁ ↥S × CompSpec ι V E S U₁)
        (b : FullIdx ↥U₂ ↥S × CompSpec ι V E S U₂),
        phiF ι V E S U₁ a = phiF ι V E S U₂ b → HEq a b := by
      rintro U _ rfl ⟨⟨a0, ax⟩, ⟨az, ae⟩⟩ ⟨⟨b0, bx⟩, ⟨bz, be⟩⟩ hab
      obtain ⟨h1, he⟩ := Prod.mk.inj hab
      obtain ⟨hx0, hx⟩ := Prod.mk.inj h1
      subst he
      have ha0 : a0 = b0 := Subtype.ext hx0
      subst ha0
      have hax : ax = bx := funext fun j => Subtype.ext (by simpa [j.2] using congrFun hx j.1)
      have haz : az = bz := funext fun j => Subtype.ext (by simpa [j.2] using congrFun hx j.1)
      subst hax haz
      rfl
    refine h1 _ _ hU _ _ ?_
    refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
    by_cases hU' : j ∈ patF ι V E S (phiF ι V E S U ((x₀, x), (z, e)))
    · simp [phiF, hU']
    · simp [phiF, hU']
  right_inv := by
    rintro ⟨⟨⟨x₀, x⟩, e⟩, hx₀⟩
    refine Subtype.ext (Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl)
    by_cases hU : j ∈ patF ι V E S ((x₀, x), e) <;> simp [phiF, hU]

private theorem isFieldMap_phiH (S : Finset V) (U : Finset ι) :
    (holeSitesE ↥U ↥S (CompSpec ι V E S U)).IsFieldMap
      ((holeSitesE ι V E).comap (Function.Embedding.subtype (· ∈ U)))
      Subtype.val (phiH ι V E S U) where
  get_map j u := by
    obtain ⟨⟨i, y⟩, ⟨z, e⟩⟩ := u
    show (holeLens ι V j.1).get (phiH ι V E S U (⟨i, y⟩, (z, e))).1 =
      ((holeLens ↥U ↥S j).get ⟨i, y⟩).map Subtype.val
    by_cases hji : j = i
    · subst hji; simp [phiH, holeLens_get]
    · have hval : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      simp [phiH, holeLens_get, hji, hval, j.2]
  set_map j u v := by
    obtain ⟨⟨i, y⟩, ⟨z, e⟩⟩ := u
    show ((holeLens ι V j.1).set (phiH ι V E S U (⟨i, y⟩, (z, e))).1 v.1, e) =
      phiH ι V E S U ((holeLens ↥U ↥S j).set ⟨i, y⟩ v, (z, e))
    by_cases hji : j = i
    · subst hji
      rw [holeLens_set, holeLens_set]
      dsimp only [phiH]
      rw [dif_pos rfl, dif_pos rfl]
    · have hval : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      rw [holeLens_set, holeLens_set]
      dsimp only [phiH]
      rw [dif_neg hval, dif_neg hji]
      refine Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun k => ?_))) rfl
      dsimp only
      by_cases hkU : k.1 ∈ U
      · simp only [hkU, dite_true]
        by_cases hkj : k.1 = j.1
        · have hsub : (⟨⟨k.1, hkU⟩, fun h => k.2 (congrArg Subtype.val h)⟩ : {l : ↥U // l ≠ i}) =
              ⟨j, hji⟩ := Subtype.ext (Subtype.ext hkj)
          have hsub' : (k : {j_1 // j_1 ≠ i.1}) = ⟨j.1, hval⟩ := Subtype.ext hkj
          rw [Function.update_apply, if_pos hsub', Function.update_apply, if_pos hsub]
        · have hsub : (⟨⟨k.1, hkU⟩, fun h => k.2 (congrArg Subtype.val h)⟩ : {l : ↥U // l ≠ i}) ≠
              ⟨j, hji⟩ := fun h => hkj (congrArg (fun t => t.1.1) h)
          have hsub' : (k : {j_1 // j_1 ≠ i.1}) ≠ ⟨j.1, hval⟩ :=
            fun h => hkj (congrArg Subtype.val h)
          rw [Function.update_apply, if_neg hsub', Function.update_apply, if_neg hsub]
          simp [hkU]
      · have hsub' : (k : {j_1 // j_1 ≠ i.1}) ≠ ⟨j.1, hval⟩ :=
          fun h => hkU (by rw [congrArg Subtype.val h]; exact j.2)
        rw [Function.update_apply, if_neg hsub']
        simp [hkU]

private theorem centerOp_letterProj_mul_insertVE_apply (S : Finset V)
    (ψ : EuclideanSpace ℂ (HoleIdx ι V × E)) (p : FullIdx ι V × E) :
    WithLp.ofLp (Matrix.toEuclideanLin (centerOp ι V E (letterProj S) 1 * insertVE ι V E) ψ) p =
      if p.1.1 ∈ S then
        ∑ i : ι, if p.1.1 = p.1.2 i then
          ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ *
            ψ (⟨i, fun j => p.1.2 j.1⟩, p.2)
        else 0
      else 0 := by
  obtain ⟨⟨x₀, x⟩, e⟩ := p
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single ((x₀, x), e) (fun q hq => by
    have : centerOp ι V E (letterProj S) 1 ((x₀, x), e) q = 0 := by
      obtain ⟨⟨x₀', x'⟩, e'⟩ := q
      simp only [centerOp, Matrix.kroneckerMap_apply, letterProj_apply, Matrix.one_apply]
      by_cases h1 : x₀ = x₀'
      · by_cases h2 : x = x'
        · have h3 : e ≠ e' := fun h => hq (by subst h1 h2 h; rfl)
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    simp [this])]
  have hdiag : centerOp ι V E (letterProj S) 1 ((x₀, x), e) ((x₀, x), e) =
      if x₀ ∈ S then 1 else 0 := by
    simp [centerOp, Matrix.kroneckerMap_apply, letterProj_apply]
  rw [hdiag]
  by_cases hx₀ : x₀ ∈ S
  · simp only [hx₀, if_true, one_mul, Matrix.mulVec, dotProduct, insertVE,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single (fun j : {j // j ≠ i} => x j.1)]
    · rw [Fintype.sum_eq_single e (fun e' he' => by simp [Ne.symm he'])]
      simp only [if_true, mul_one, insertV_apply]
      by_cases hxi : x₀ = x i
      · simp [hxi]
      · simp [hxi]
    · intro y hy
      refine Finset.sum_eq_zero fun e' _ => ?_
      have hne : ¬ ∀ (a : ι) (b : a ≠ i), x a = y ⟨a, b⟩ :=
        fun h => hy (funext fun j => (h j.1 j.2).symm)
      simp [insertV_apply, hne]
  · simp [hx₀]

/-- **Coordinate projections** (`[L15]` for a projection, plan steps (2)–(4)). For the projection
`Q_S` onto the letters of `S` on the center (rank `r = |S|`), on the one-hole sector of first row
at most `a`: `⟨ψ, V† (Q_S)_c V ψ⟩ ≤ ((r + a)/h) ‖ψ‖² = (r/h)(1 + a/r) ‖ψ‖²`. -/
theorem PortBoundAt.inner_letterProj_le (hPB : PortBoundAt a) (S : Finset V)
    (ψ : EuclideanSpace ℂ (HoleIdx ι V × E)) (hψ : ψ ∈ holeSectorE ι V E false a) :
    (inner ℂ ψ (Matrix.toEuclideanLin
        ((insertVE ι V E)ᴴ * centerOp ι V E (letterProj S) 1 * insertVE ι V E) ψ)).re ≤
      (((S.card : ℝ) + a) / Fintype.card V) * ‖ψ‖ ^ 2 := by
  letI : ∀ U : Finset ι, DecidableEq (CompSpec ι V E S U) := fun _ => Classical.decEq _
  by_cases hS : S.Nonempty
  · haveI : Nonempty ↥S := hS.to_subtype
    have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    set Q := centerOp ι V E (letterProj S) 1
    have hQH : Qᴴ = Q := by
      rw [centerOp_conjTranspose, Matrix.conjTranspose_one]
      congr 1
      ext v w
      simp only [Matrix.conjTranspose_apply, letterProj_apply]
      by_cases hvw : v = w
      · subst hvw; by_cases hv : v ∈ S <;> simp [hv]
      · simp [hvw, Ne.symm hvw]
    have hQQ : Q * Q = Q := by
      rw [centerOp_mul, Matrix.mul_one]
      congr 1
      rw [letterProj, Matrix.diagonal_mul_diagonal]
      congr 1; funext v; split_ifs <;> simp
    have hfac : (insertVE ι V E)ᴴ * Q * insertVE ι V E =
        (Q * insertVE ι V E)ᴴ * (Q * insertVE ι V E) := by
      calc (insertVE ι V E)ᴴ * Q * insertVE ι V E
          = (insertVE ι V E)ᴴ * (Q * Q) * insertVE ι V E := by rw [hQQ]
        _ = ((insertVE ι V E)ᴴ * Qᴴ) * (Q * insertVE ι V E) := by
            rw [hQH]; simp only [Matrix.mul_assoc]
        _ = (Q * insertVE ι V E)ᴴ * (Q * insertVE ι V E) := by rw [Matrix.conjTranspose_mul]
    rw [hfac, inner_toEuclideanLin_conj_mul]
    set ψU : (U : Finset ι) → EuclideanSpace ℂ (HoleIdx ↥U ↥S × CompSpec ι V E S U) :=
      fun U => WithLp.toLp 2 (fun u => ψ (phiH ι V E S U u))
    have hψU_mem : ∀ U : Finset ι, ψU U ∈ holeSectorE ↥U ↥S (CompSpec ι V E S U) false a := by
      intro U
      have hfm := isFieldMap_phiH ι V E S U
      set R : Matrix (HoleIdx ι V × E) (HoleIdx ↥U ↥S × CompSpec ι V E S U) ℂ :=
        (1 : Matrix (HoleIdx ι V × E) (HoleIdx ι V × E) ℂ).submatrix id (phiH ι V E S U)
      have hmat : ψU U = Matrix.toEuclideanLin Rᴴ ψ := by
        ext u
        simp only [ψU, R, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        rw [Fintype.sum_eq_single (phiH ι V E S U u) (fun c hc => by simp [hc])]
        simp
      rw [hmat]
      have hcomap : ψ ∈ ((holeSitesE ι V E).comap
          (Function.Embedding.subtype (· ∈ U))).sector false a Finset.univ := by
        rw [SiteFamily.comap_sector]
        exact SiteFamily.sector_mono _ false le_rfl (Finset.subset_univ _) hψ
      exact hfm.conjTranspose_mapsTo_sector Subtype.val_injective (phiH_injective ι V E S U)
        false a Finset.univ hcomap
    have hnorm_split : ∑ U : Finset ι, ‖ψU U‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      exact (Fintype.sum_sigma (f := fun q : Σ U : Finset ι, HoleIdx ↥U ↥S × CompSpec ι V E S U =>
        ‖ψU q.1 q.2‖ ^ 2)).symm.trans (Fintype.sum_equiv (equivH ι V E S) _ _ fun _ => rfl)
    have hlhs_split : ‖Matrix.toEuclideanLin (Q * insertVE ι V E) ψ‖ ^ 2 =
        ∑ U : Finset ι,
          ∑ u : FullIdx ↥U ↥S × CompSpec ι V E S U,
            ‖WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ)
              (phiF ι V E S U u)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : (∑ p : FullIdx ι V × E,
          ‖WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ) p‖ ^ 2) =
          ∑ p : {p : FullIdx ι V × E // p.1.1 ∈ S},
            ‖WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ) p.1‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : FullIdx ι V × E => p.1.1 ∈ S)]
        have hzero : (∑ p ∈ Finset.univ.filter (fun p : FullIdx ι V × E => p.1.1 ∉ S),
            ‖WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ) p‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hns : p.1.1 ∉ S := (Finset.mem_filter.mp hp).2
          rw [centerOp_letterProj_mul_insertVE_apply ι V E S ψ p, if_neg hns, norm_zero, zero_pow two_ne_zero]
        rw [hzero, add_zero, Finset.sum_subtype (Finset.univ.filter fun p : FullIdx ι V × E => p.1.1 ∈ S)
          (p := fun p : FullIdx ι V × E => p.1.1 ∈ S) (fun _ => by simp)]
      exact hsub.trans ((Fintype.sum_equiv (equivF ι V E S) _ _ fun _ => rfl).symm.trans
        (Fintype.sum_sigma (f := fun q : Σ U : Finset ι, FullIdx ↥U ↥S × CompSpec ι V E S U =>
          ‖WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ) (phiF ι V E S q.1 q.2)‖ ^ 2)))
    have hblock : ∀ (U : Finset ι) (u : FullIdx ↥U ↥S × CompSpec ι V E S U),
        WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ) (phiF ι V E S U u) =
          ((Real.sqrt ((S.card : ℝ) / Fintype.card V) : ℝ) : ℂ) *
            WithLp.ofLp (Matrix.toEuclideanLin (insertVE ↥U ↥S (CompSpec ι V E S U)) (ψU U)) u := by
      intro U u
      obtain ⟨⟨x₀, x⟩, ⟨z, e⟩⟩ := u
      rw [centerOp_letterProj_mul_insertVE_apply ι V E S ψ (phiF ι V E S U ((x₀, x), (z, e)))]
      simp only [phiF, x₀.2, if_true]
      have hrhs : WithLp.ofLp (Matrix.toEuclideanLin (insertVE ↥U ↥S (CompSpec ι V E S U)) (ψU U))
          ((x₀, x), (z, e)) =
          ∑ i : ↥U, if x₀ = x i then
            ((Real.sqrt (Fintype.card ↥S) : ℝ) : ℂ)⁻¹ *
              ψU U (⟨i, fun j => x j.1⟩, (z, e))
          else 0 := by
        rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, insertVE,
          Fintype.sum_prod_type]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_eq_single (fun j : {j : ↥U // j ≠ i} => x j.1)]
        · rw [Fintype.sum_eq_single (z, e) (fun ze' hze' => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hze'])]
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, mul_one, insertV_apply]
          by_cases hxi : x₀ = x i
          · simp [hxi]
          · simp [hxi]
        · intro y hy
          refine Finset.sum_eq_zero fun ze' _ => ?_
          have hne : ¬ ∀ (a : ι) (ha : a ∈ U) (b : (⟨a, ha⟩ : ↥U) ≠ i),
              x ⟨a, ha⟩ = y ⟨⟨a, ha⟩, b⟩ :=
            fun h => hy (funext fun j => (h j.1.1 j.1.2 j.2).symm)
          simp [Matrix.kroneckerMap_apply, insertV_apply, hne]
      rw [hrhs, Finset.mul_sum]
      have hsub_sum :
          (∑ i : ι, if x₀.1 = (if hi : i ∈ U then (x ⟨i, hi⟩).1 else (z ⟨i, hi⟩).1) then
            ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ *
              ψ (⟨i, fun j => if hj : j.1 ∈ U then (x ⟨j.1, hj⟩).1 else (z ⟨j.1, hj⟩).1⟩, e)
          else 0) =
          ∑ i : ↥U, if x₀ = x i then
            ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ *
              ψ (phiH ι V E S U (⟨i, fun j => x j.1⟩, (z, e)))
          else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => i ∈ U)]
        have hzero : (∑ i ∈ Finset.univ.filter (fun i : ι => i ∉ U),
            if x₀.1 = (if hi : i ∈ U then (x ⟨i, hi⟩).1 else (z ⟨i, hi⟩).1) then
              ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ *
                ψ (⟨i, fun j => if hj : j.1 ∈ U then (x ⟨j.1, hj⟩).1 else (z ⟨j.1, hj⟩).1⟩, e)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hni : i ∉ U := (Finset.mem_filter.mp hi).2
          have hne : x₀.1 ≠ (z ⟨i, hni⟩).1 := fun h => (z ⟨i, hni⟩).2 (h ▸ x₀.2)
          simp [hni, hne]
        rw [hzero, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter (fun i : ι => i ∈ U))]
        refine Fintype.sum_equiv
          { toFun := fun i => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
            invFun := fun i => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun i => ?_
        have hiU : i.1 ∈ U := (Finset.mem_filter.mp i.2).2
        simp only [Equiv.coe_fn_mk, hiU, dite_true, Subtype.ext_iff, phiH]
      rw [hsub_sum]
      have hsc : ((Real.sqrt ((S.card : ℝ) / Fintype.card V) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card ↥S) : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ := by
        rw [Fintype.card_coe]
        exact_mod_cast (by
          rw [Real.sqrt_div (le_of_lt hSpos), div_mul_eq_mul_div,
            mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hSpos), one_div] :
          Real.sqrt ((S.card : ℝ) / Fintype.card V) * (Real.sqrt (S.card : ℝ))⁻¹ =
            (Real.sqrt (Fintype.card V : ℝ))⁻¹)
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hxi : x₀ = x i
      · simp only [hxi, if_true, ψU, ← mul_assoc, hsc]
      · simp [hxi]
    rw [hlhs_split]
    have hterm : ∀ U : Finset ι,
        (∑ u : FullIdx ↥U ↥S × CompSpec ι V E S U,
          ‖WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ) (phiF ι V E S U u)‖ ^ 2) ≤
        (((S.card : ℝ) + a) / Fintype.card V) * ‖ψU U‖ ^ 2 := by
      intro U
      simp_rw [hblock U, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg (le_of_lt hSpos) (le_of_lt hVpos)),
        ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
      have hpb := hPB ↥U ↥S (CompSpec ι V E S U) (ψU U) (hψU_mem U)
      rw [Fintype.card_coe] at hpb
      calc (S.card : ℝ) / Fintype.card V *
              ‖Matrix.toEuclideanLin (insertVE ↥U ↥S (CompSpec ι V E S U)) (ψU U)‖ ^ 2
          ≤ (S.card : ℝ) / Fintype.card V *
              ((1 + (a : ℝ) / S.card) * ‖ψU U‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpb (div_nonneg (le_of_lt hSpos) (le_of_lt hVpos))
        _ = (((S.card : ℝ) + a) / Fintype.card V) * ‖ψU U‖ ^ 2 := by
            field_simp [ne_of_gt hSpos, ne_of_gt hVpos]
    calc ∑ U : Finset ι, ∑ u : FullIdx ↥U ↥S × CompSpec ι V E S U,
            ‖WithLp.ofLp (Matrix.toEuclideanLin (Q * insertVE ι V E) ψ) (phiF ι V E S U u)‖ ^ 2
        ≤ ∑ U : Finset ι, (((S.card : ℝ) + a) / Fintype.card V) * ‖ψU U‖ ^ 2 :=
          Finset.sum_le_sum fun U _ => hterm U
      _ = (((S.card : ℝ) + a) / Fintype.card V) * ∑ U : Finset ι, ‖ψU U‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (((S.card : ℝ) + a) / Fintype.card V) * ‖ψ‖ ^ 2 := by rw [hnorm_split]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    have h0 : letterProj (∅ : Finset V) = 0 := by
      ext v w; simp [letterProj_apply]
    simp only [h0, centerOp_zero_left, Matrix.mul_zero, Matrix.zero_mul, map_zero,
      LinearMap.zero_apply, inner_zero_right, Complex.zero_re, Finset.card_empty, Nat.cast_zero,
      zero_add]
    positivity

/-- **Diagonal weights** (`[L15]` step (5), the layer cake): for real weights `0 ≤ d ≤ c` on the
center letters, on the sector, `⟨ψ, V† diag(d)_c V ψ⟩ ≤ ((∑ d + a c)/h) ‖ψ‖²`. -/
theorem PortBoundAt.inner_diagonal_le (hPB : PortBoundAt a) {d : V → ℝ} {c : ℝ}
    (hd0 : ∀ v, 0 ≤ d v) (hdc : ∀ v, d v ≤ c) (ψ : EuclideanSpace ℂ (HoleIdx ι V × E))
    (hψ : ψ ∈ holeSectorE ι V E false a) :
    (inner ℂ ψ (Matrix.toEuclideanLin ((insertVE ι V E)ᴴ *
        centerOp ι V E (Matrix.diagonal fun v => (d v : ℂ)) 1 * insertVE ι V E) ψ)).re ≤
      ((∑ v, d v + a * c) / Fintype.card V) * ‖ψ‖ ^ 2 := by
  let μ : V → ℝ := fun v =>
    (inner ℂ ψ (Matrix.toEuclideanLin
      ((insertVE ι V E)ᴴ * centerOp ι V E (letterProj {v}) 1 * insertVE ι V E) ψ)).re
  have hdiag : Matrix.diagonal (fun v : V => (d v : ℂ)) =
      ∑ v : V, (d v : ℂ) • letterProj {v} := by
    ext v w
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, letterProj_apply,
      smul_eq_mul, Finset.mem_singleton]
    by_cases hvw : v = w
    · subst hvw
      rw [if_pos rfl, Fintype.sum_eq_single v (fun u hu => by simp [Ne.symm hu])]
      simp
    · simp [hvw]
  have hlp : ∀ S : Finset V, letterProj S = ∑ v ∈ S, letterProj {v} := by
    intro S; ext v w
    simp only [Matrix.sum_apply, letterProj_apply, Finset.mem_singleton]
    by_cases hvw : v = w
    · subst hvw
      by_cases hv : v ∈ S
      · rw [if_pos rfl, if_pos hv, Finset.sum_eq_single v (fun u _ hu => by simp [Ne.symm hu])
          (fun h => absurd hv h)]
        simp
      · rw [if_pos rfl, if_neg hv]
        exact (Finset.sum_eq_zero fun u hu => by
          have : v ≠ u := fun h => hv (h ▸ hu)
          simp [this]).symm
    · simp [hvw]
  have hlhs : (inner ℂ ψ (Matrix.toEuclideanLin ((insertVE ι V E)ᴴ *
      centerOp ι V E (Matrix.diagonal fun v => (d v : ℂ)) 1 * insertVE ι V E) ψ)).re =
      ∑ v : V, d v * μ v := by
    rw [hdiag, centerOp_sum_left, Matrix.mul_sum, Matrix.sum_mul, map_sum, LinearMap.sum_apply,
      inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [centerOp_smul_left, Matrix.mul_smul, Matrix.smul_mul, map_smul, LinearMap.smul_apply,
      inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsub : ∀ S ⊆ (Finset.univ : Finset V), S.Nonempty →
      ∑ v ∈ S, μ v ≤ ((S.card : ℝ) + a) * (‖ψ‖ ^ 2 / Fintype.card V) := by
    intro S _ _
    have hsum_eq : ∑ v ∈ S, μ v =
        (inner ℂ ψ (Matrix.toEuclideanLin
          ((insertVE ι V E)ᴴ * centerOp ι V E (letterProj S) 1 * insertVE ι V E) ψ)).re := by
      rw [hlp S, centerOp_sum_left, Matrix.mul_sum, Matrix.sum_mul, map_sum, LinearMap.sum_apply,
        inner_sum, Complex.re_sum]
    rw [hsum_eq]
    calc (inner ℂ ψ (Matrix.toEuclideanLin
            ((insertVE ι V E)ᴴ * centerOp ι V E (letterProj S) 1 * insertVE ι V E) ψ)).re
        ≤ (((S.card : ℝ) + a) / Fintype.card V) * ‖ψ‖ ^ 2 :=
          hPB.inner_letterProj_le ι V E S ψ hψ
      _ = ((S.card : ℝ) + a) * (‖ψ‖ ^ 2 / Fintype.card V) := by ring
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hc0 : 0 ≤ c := (hd0 v₀).trans (hdc v₀)
  rw [hlhs]
  calc ∑ v : V, d v * μ v
      ≤ (∑ v : V, d v + a * c) * (‖ψ‖ ^ 2 / Fintype.card V) :=
        LAppLegAAux.sum_mul_le_of_subset_sum_le Finset.univ (Nat.cast_nonneg a) hc0
          (by positivity) (fun v _ => hd0 v) (fun v _ => hdc v) hsub
    _ = ((∑ v, d v + a * c) / Fintype.card V) * ‖ψ‖ ^ 2 := by ring

/-- **`[L15]` on the whole center letter** (vector form): for `0 ≤ X ≤ c`, on the one-hole sector
of first row at most `a`, `⟨ψ, V† X_c V ψ⟩ ≤ ((Tr X + a c)/h) ‖ψ‖²`. -/
theorem PortBoundAt.inner_centerOp_le (hPB : PortBoundAt a) {X : Matrix V V ℂ} (hX : 0 ≤ X)
    {c : ℝ} (hXc : X ≤ (c : ℂ) • (1 : Matrix V V ℂ)) (ψ : EuclideanSpace ℂ (HoleIdx ι V × E))
    (hψ : ψ ∈ holeSectorE ι V E false a) :
    (inner ℂ ψ (Matrix.toEuclideanLin
        ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) ψ)).re ≤
      ((X.trace.re + a * c) / Fintype.card V) * ‖ψ‖ ^ 2 := by
  have hXp : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hX
  have hXh : X.IsHermitian := hXp.isHermitian
  set U : Matrix V V ℂ := (hXh.eigenvectorUnitary : Matrix V V ℂ)
  have hU : U ∈ Matrix.unitaryGroup V ℂ := hXh.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hdiagX : Uᴴ * X * U = Matrix.diagonal fun v => (hXh.eigenvalues v : ℂ) := by
    have hsp := hXh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    change X = U * Matrix.diagonal (RCLike.ofReal ∘ hXh.eigenvalues) * Uᴴ at hsp
    calc Uᴴ * X * U
        = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hXh.eigenvalues) * (Uᴴ * U) := by
          conv_lhs => rw [hsp]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun v => (hXh.eigenvalues v : ℂ) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]; rfl
  have hd0 : ∀ v, 0 ≤ hXh.eigenvalues v := hXp.eigenvalues_nonneg
  have hdc : ∀ v, hXh.eigenvalues v ≤ c := by
    intro v
    have hsub : ((c : ℂ) • (1 : Matrix V V ℂ) - X).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hXc)
    have hconj : (Uᴴ * ((c : ℂ) • (1 : Matrix V V ℂ) - X) * U).PosSemidef :=
      hsub.conjTranspose_mul_mul_same U
    have heq : Uᴴ * ((c : ℂ) • (1 : Matrix V V ℂ) - X) * U =
        Matrix.diagonal fun w => ((c - hXh.eigenvalues w : ℝ) : ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU,
        hdiagX]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      split_ifs <;> simp
    rw [heq] at hconj
    have hv := (Complex.nonneg_iff.mp (hconj.diag_nonneg (i := v))).1
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hv
    exact sub_nonneg.mp hv
  have htr : X.trace.re = ∑ v, hXh.eigenvalues v := by
    rw [hXh.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  set 𝒲 : Matrix (HoleIdx ι V × E) (HoleIdx ι V × E) ℂ :=
    holeKronPow ι V (U.map star) ⊗ₖ (1 : Matrix E E ℂ)
  have hW_unit : 𝒲 ∈ Matrix.unitaryGroup (HoleIdx ι V × E) ℂ := by
    have hUstar : U.map star ∈ Matrix.unitaryGroup V ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have hUU1 : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
      ext i j
      have h := congrFun (congrFun hUU1 j) i
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.map_apply, Matrix.one_apply, star_star] at h ⊢
      calc ∑ k : V, star (U i k) * U j k
          = if j = i then 1 else 0 := by convert h using 2 with k; ring
        _ = if i = j then 1 else 0 := by simp [eq_comm]
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := Matrix.mem_unitaryGroup_iff.mp (holeKronPow_mem_unitaryGroup ι V hUstar)
    simp only [𝒲, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [show holeKronPow ι V (U.map star) * (holeKronPow ι V (U.map star))ᴴ = 1 from by
      simpa [Matrix.star_eq_conjTranspose] using h1, Matrix.one_kronecker_one]
  have hWW' : 𝒲ᴴ * 𝒲 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_unit
  have hWW : 𝒲 * 𝒲ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_unit
  have hconj := holeKronPow_conj_gram ι V E hU X 1
  rw [hdiagX] at hconj
  have hM : (insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E =
      𝒲 * ((insertVE ι V E)ᴴ * centerOp ι V E (Matrix.diagonal fun v => (hXh.eigenvalues v : ℂ)) 1 *
        insertVE ι V E) * 𝒲ᴴ := by
    calc (insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E
        = (𝒲 * 𝒲ᴴ) * ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) * (𝒲 * 𝒲ᴴ) := by
          rw [hWW, Matrix.one_mul, Matrix.mul_one]
      _ = 𝒲 * (𝒲ᴴ * ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) * 𝒲) * 𝒲ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hconj]
  set φ := Matrix.toEuclideanLin 𝒲ᴴ ψ
  have hinner : inner ℂ ψ (Matrix.toEuclideanLin
      ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) ψ) =
      inner ℂ φ (Matrix.toEuclideanLin
        ((insertVE ι V E)ᴴ * centerOp ι V E (Matrix.diagonal fun v => (hXh.eigenvalues v : ℂ)) 1 *
          insertVE ι V E) φ) := by
    have h := inner_toEuclideanLin_conj 𝒲ᴴ
      ((insertVE ι V E)ᴴ * centerOp ι V E (Matrix.diagonal fun v => (hXh.eigenvalues v : ℂ)) 1 *
        insertVE ι V E) ψ
    rw [Matrix.conjTranspose_conjTranspose, ← hM] at h
    exact h
  have hφ_mem : φ ∈ holeSectorE ι V E false a := by
    have hWH : 𝒲ᴴ = holeKronPow ι V (U.map star)ᴴ ⊗ₖ (1 : Matrix E E ℂ) := by
      simp [𝒲, Matrix.conjTranspose_kronecker, holeKronPow_conjTranspose]
    change Matrix.toEuclideanLin 𝒲ᴴ ψ ∈ _
    rw [hWH]
    exact holeKronPow_kronecker_mapsTo ι V E (U.map star)ᴴ false a hψ
  have hφ_norm : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 : ‖φ‖ ^ 2 = (inner ℂ ψ (Matrix.toEuclideanLin (𝒲 * 𝒲ᴴ) ψ)).re := by
      rw [← Matrix.conjTranspose_conjTranspose 𝒲]
      conv_rhs => rw [Matrix.conjTranspose_conjTranspose]
      simpa [φ] using (inner_toEuclideanLin_conj_mul 𝒲ᴴ ψ).symm
    rw [h1, hWW, Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hinner, htr, ← hφ_norm]
  exact hPB.inner_diagonal_le ι V E hd0 hdc φ hφ_mem

/-- **`[L15]` with a spectator weight** (vector form; `app:gaussian-moments`: apply `eq:leg` to
each matrix of an average next to a weight on the earlier inputs): for `0 ≤ X ≤ c` on the center
and `0 ≤ F` on the spectator, on the sector,
`⟨ψ, V† (X_c ⊗ F) V ψ⟩ ≤ ((Tr X + a c)/h) ⟨ψ, (1 ⊗ F) ψ⟩`. -/
theorem PortBoundAt.inner_centerOp_le_weighted (hPB : PortBoundAt a) {X : Matrix V V ℂ}
    (hX : 0 ≤ X) {c : ℝ} (hXc : X ≤ (c : ℂ) • (1 : Matrix V V ℂ)) {F : Matrix E E ℂ}
    (hF : 0 ≤ F) (ψ : EuclideanSpace ℂ (HoleIdx ι V × E)) (hψ : ψ ∈ holeSectorE ι V E false a) :
    (inner ℂ ψ (Matrix.toEuclideanLin
        ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) ψ)).re ≤
      ((X.trace.re + a * c) / Fintype.card V) *
        (inner ℂ ψ (Matrix.toEuclideanLin
          ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) ψ)).re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF
  rw [Matrix.star_eq_conjTranspose] at hB
  have hfac : (insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E =
      ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B)ᴴ *
        ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) *
        ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B) := by
    have hc : centerOp ι V E X F =
        ((1 : Matrix (FullIdx ι V) (FullIdx ι V) ℂ) ⊗ₖ B)ᴴ * centerOp ι V E X 1 *
          ((1 : Matrix (FullIdx ι V) (FullIdx ι V) ℂ) ⊗ₖ B) := by
      simp only [centerOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← hB]
    have hcomm := insertVE_mul_one_kronecker ι V E B
    have hcommH : ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B)ᴴ * (insertVE ι V E)ᴴ =
        (insertVE ι V E)ᴴ * ((1 : Matrix (FullIdx ι V) (FullIdx ι V) ℂ) ⊗ₖ B)ᴴ := by
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm]
    calc (insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E
        = ((insertVE ι V E)ᴴ * ((1 : Matrix (FullIdx ι V) (FullIdx ι V) ℂ) ⊗ₖ B)ᴴ) *
            centerOp ι V E X 1 *
            (((1 : Matrix (FullIdx ι V) (FullIdx ι V) ℂ) ⊗ₖ B) * insertVE ι V E) := by
          rw [hc]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B)ᴴ *
            ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) *
            ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B) := by
          rw [← hcommH, ← hcomm]; simp only [Matrix.mul_assoc]
  set φ := Matrix.toEuclideanLin ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B) ψ
  have hφ_mem : φ ∈ holeSectorE ι V E false a :=
    one_kronecker_mapsTo_holeSectorE ι V E B false a hψ
  have hlhs : inner ℂ ψ (Matrix.toEuclideanLin
      ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) ψ) =
      inner ℂ φ (Matrix.toEuclideanLin
        ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) φ) := by
    rw [hfac]
    exact inner_toEuclideanLin_conj _ _ ψ
  have hnorm : ‖φ‖ ^ 2 = (inner ℂ ψ (Matrix.toEuclideanLin
      ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) ψ)).re := by
    have h1F : (1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F =
        ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B)ᴴ *
          ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ B) := by
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hB]
    rw [h1F, inner_toEuclideanLin_conj_mul]
  rw [hlhs, ← hnorm]
  exact hPB.inner_centerOp_le ι V E hX hXc φ hφ_mem

/-- **`[L15]` on the whole center letter, Loewner form**: with `P_a` the projection onto the
one-hole sector of first row at most `a`, for `0 ≤ X ≤ c` and `0 ≤ F`,
`P_a V† (X_c ⊗ F) V P_a ⪯ ((Tr X + a c)/h) P_a (1 ⊗ F) P_a`. -/
theorem PortBoundAt.sectorProj_mul_centerOp_mul_sectorProj_le (hPB : PortBoundAt a)
    {X : Matrix V V ℂ} (hX : 0 ≤ X) {c : ℝ} (hXc : X ≤ (c : ℂ) • (1 : Matrix V V ℂ))
    {F : Matrix E E ℂ} (hF : 0 ≤ F) :
    (holeSitesE ι V E).sectorProj false a Finset.univ *
        ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) *
        (holeSitesE ι V E).sectorProj false a Finset.univ ≤
      (((X.trace.re + a * c) / Fintype.card V : ℝ) : ℂ) •
        ((holeSitesE ι V E).sectorProj false a Finset.univ *
          ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) *
          (holeSitesE ι V E).sectorProj false a Finset.univ) := by
  set P := (holeSitesE ι V E).sectorProj false a Finset.univ
  set k : ℝ := (X.trace.re + a * c) / Fintype.card V
  have hP : Pᴴ = P := ((holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ).eq
  have hXh : Xᴴ = X := (Matrix.nonneg_iff_posSemidef.mp hX).isHermitian.eq
  have hFh : Fᴴ = F := (Matrix.nonneg_iff_posSemidef.mp hF).isHermitian.eq
  have hHerm : ((k : ℂ) • (P * ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) * P) -
      P * ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) * P).IsHermitian := by
    change _ᴴ = _
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, centerOp_conjTranspose,
      hP, hXh, hFh, Matrix.mul_assoc]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · set ψ := Matrix.toEuclideanLin P (WithLp.toLp 2 v)
    have hψ : ψ ∈ holeSectorE ι V E false a := by
      rw [holeSectorE, ← (holeSitesE ι V E).range_sectorProj false a Finset.univ]
      exact ⟨WithLp.toLp 2 v, rfl⟩
    have hq1 : (star v ⬝ᵥ ((P * ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) * P) *ᵥ v)).re =
        (inner ℂ ψ (Matrix.toEuclideanLin
          ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) ψ)).re := by
      have h := inner_toEuclideanLin_conj P
        ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) (WithLp.toLp 2 v)
      rw [hP] at h
      rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    have hq2 : (star v ⬝ᵥ ((P * ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) * P) *ᵥ v)).re =
        (inner ℂ ψ (Matrix.toEuclideanLin
          ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) ψ)).re := by
      have h := inner_toEuclideanLin_conj P
        ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) (WithLp.toLp 2 v)
      rw [hP] at h
      rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hq1, hq2]
    exact sub_nonneg.mpr (hPB.inner_centerOp_le_weighted ι V E hX hXc hF ψ hψ)
  · set D := (k : ℂ) • (P * ((1 : Matrix (HoleIdx ι V) (HoleIdx ι V) ℂ) ⊗ₖ F) * P) -
        P * ((insertVE ι V E)ᴴ * centerOp ι V E X F * insertVE ι V E) * P
    have hconj : star (star v ⬝ᵥ (D *ᵥ v)) = star v ⬝ᵥ (D *ᵥ v) := by
      rw [show star v ⬝ᵥ (D *ᵥ v) = ∑ i, star (v i) * (D *ᵥ v) i from rfl, star_sum]
      simp_rw [star_mul, star_star]
      rw [show ∑ i, star ((D *ᵥ v) i) * v i = star (D *ᵥ v) ⬝ᵥ v from rfl,
        Matrix.star_mulVec, hHerm.eq, ← Matrix.dotProduct_mulVec]
      rfl
    exact (Complex.conj_eq_iff_im.mp hconj).symm

end Center

/-! ### Operator norms -/

section Norm

open scoped Matrix.Norms.L2Operator

namespace LAppLegAux

/-- A Hermitian matrix lies below its operator norm times the identity (as
`TC.isHermitian_le_norm_smul_one` of `TCOpNormA`, outside the import closure). -/
theorem isHermitian_le_norm_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) : X ≤ ((‖X‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have heig : ∀ i : n, hX.eigenvalues i ≤ ‖X‖ := fun i => by
    have hnorm : ‖X‖ = ‖(RCLike.ofReal ∘ hX.eigenvalues : n → ℂ)‖ := by
      calc ‖X‖
          = ‖Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
              (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues))‖ := by
            conv_lhs => rw [hX.spectral_theorem]
        _ = ‖(hX.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
            ((star hX.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)‖ := by
            rw [Unitary.conjStarAlgAut_apply]; rfl
        _ = ‖(hX.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)‖ :=
            CStarRing.norm_mul_coe_unitary _ _
        _ = ‖Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)‖ :=
            CStarRing.norm_coe_unitary_mul _ _
        _ = ‖(RCLike.ofReal ∘ hX.eigenvalues : n → ℂ)‖ := Matrix.l2_opNorm_diagonal _
    have hi : ‖(RCLike.ofReal ∘ hX.eigenvalues : n → ℂ) i‖ ≤ ‖X‖ := by
      rw [hnorm]; exact norm_le_pi_norm _ i
    simp only [Function.comp_apply, RCLike.norm_ofReal] at hi
    exact (le_abs_self _).trans hi
  rw [Matrix.le_iff]
  have hsub : ((‖X‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - X =
      Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
        (Matrix.diagonal fun i => ((‖X‖ - hX.eigenvalues i : ℝ) : ℂ)) := by
    have h1 : ((‖X‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
          (((‖X‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by simp
    calc ((‖X‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - X
        = Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
            (((‖X‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) -
          Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) := by
          rw [← h1]; congr 1; exact hX.spectral_theorem
      _ = _ := by
          rw [← map_sub]
          congr 1
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
            smul_eq_mul, Function.comp_apply]
          split_ifs <;> simp
  rw [hsub, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal fun i : n => ((‖X‖ - hX.eigenvalues i : ℝ) : ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    change (0 : ℂ) ≤ ((‖X‖ - hX.eigenvalues i : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr (heig i)
  exact hd.mul_mul_conjTranspose_same _

end LAppLegAux

variable {a : ℕ} (ι V E : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [Nonempty V] [Fintype E] [DecidableEq E]

/-- **`[L15]`, operator norm form** (the form of `eq:dyadic`): for `0 ≤ X ≤ c`,
`‖P_a V† X_c V P_a‖ ≤ (Tr X + a c)/h`. -/
theorem PortBoundAt.norm_sectorProj_mul_centerOp_mul_sectorProj_le (hPB : PortBoundAt a)
    {X : Matrix V V ℂ} (hX : 0 ≤ X) {c : ℝ} (hXc : X ≤ (c : ℂ) • (1 : Matrix V V ℂ)) :
    ‖(holeSitesE ι V E).sectorProj false a Finset.univ *
        ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) *
        (holeSitesE ι V E).sectorProj false a Finset.univ‖ ≤
      (X.trace.re + a * c) / Fintype.card V := by
  set P := (holeSitesE ι V E).sectorProj false a Finset.univ
  set M := P * ((insertVE ι V E)ᴴ * centerOp ι V E X 1 * insertVE ι V E) * P
  set k : ℝ := (X.trace.re + a * c) / Fintype.card V
  have hXp : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hX
  have hc0 : 0 ≤ c := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hXc)
    have h1 : (0 : ℝ) ≤ (X v₀ v₀).re := (Complex.nonneg_iff.mp (hXp.diag_nonneg (i := v₀))).1
    have h2 : (0 : ℝ) ≤ (((c : ℂ) • (1 : Matrix V V ℂ) - X) v₀ v₀).re :=
      (Complex.nonneg_iff.mp (hsub.diag_nonneg (i := v₀))).1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h2
    linarith
  have htr0 : 0 ≤ X.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun v _ => (Complex.nonneg_iff.mp (hXp.diag_nonneg (i := v))).1
  have hk0 : 0 ≤ k := by positivity
  have hMp : M.PosSemidef := by
    have hcX : (centerOp ι V E X 1).PosSemidef :=
      (hXp.kronecker Matrix.PosSemidef.one).kronecker Matrix.PosSemidef.one
    have h1 := hcX.conjTranspose_mul_mul_same (insertVE ι V E)
    have h2 := h1.conjTranspose_mul_mul_same P
    rwa [((holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ).eq] at h2
  have hPle : P ≤ 1 := by
    rw [Matrix.le_iff]
    have hP := (holeSitesE ι V E).sectorProj_isHermitian false a Finset.univ
    have hPP := (holeSitesE ι V E).sectorProj_mul_self false a Finset.univ
    have heq : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hPP]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hMle : M ≤ (k : ℂ) • (1 : Matrix (HoleIdx ι V × E) (HoleIdx ι V × E) ℂ) := by
    have h1 := hPB.sectorProj_mul_centerOp_mul_sectorProj_le ι V E hX hXc
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one (n := E) (R := ℂ)))
    rw [Matrix.one_kronecker_one, Matrix.mul_one, SiteFamily.sectorProj_mul_self] at h1
    refine h1.trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hPle)).smul (by exact_mod_cast hk0)
  have hMh := hMp.isHermitian
  have hnorm : ‖M‖ = ‖(RCLike.ofReal ∘ hMh.eigenvalues : HoleIdx ι V × E → ℂ)‖ := by
    calc ‖M‖
        = ‖Unitary.conjStarAlgAut ℂ _ hMh.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues))‖ := by
          conv_lhs => rw [hMh.spectral_theorem]
      _ = ‖(hMh.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) *
          ((star hMh.eigenvectorUnitary : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)‖ := by
          rw [Unitary.conjStarAlgAut_apply]; rfl
      _ = ‖(hMh.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues)‖ :=
          CStarRing.norm_mul_coe_unitary _ _
      _ = ‖Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues)‖ :=
          CStarRing.norm_coe_unitary_mul _ _
      _ = ‖(RCLike.ofReal ∘ hMh.eigenvalues : HoleIdx ι V × E → ℂ)‖ :=
          Matrix.l2_opNorm_diagonal _
  rw [hnorm, pi_norm_le_iff_of_nonneg hk0]
  intro i
  simp only [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hMp.eigenvalues_nonneg i)]
  set U : Matrix (HoleIdx ι V × E) (HoleIdx ι V × E) ℂ :=
    (hMh.eigenvectorUnitary : Matrix (HoleIdx ι V × E) (HoleIdx ι V × E) ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hMh.eigenvectorUnitary.2
  have hconj := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hMle)).conjTranspose_mul_mul_same U
  have hsp := hMh.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  change M = U * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) * Uᴴ at hsp
  have heq : Uᴴ * ((k : ℂ) • (1 : Matrix _ _ ℂ) - M) * U =
      Matrix.diagonal fun j => ((k - hMh.eigenvalues j : ℝ) : ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hUM : Uᴴ * M * U = Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) := by
      calc Uᴴ * M * U
          = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) * (Uᴴ * U) := by
            conv_lhs => rw [hsp]
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rw [hUM]
    ext r s
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, Function.comp_apply]
    split_ifs <;> simp
  rw [heq] at hconj
  have hi := (Complex.nonneg_iff.mp (hconj.diag_nonneg (i := i))).1
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hi
  exact sub_nonneg.mp hi

end Norm

/-! ### The two legs: letters `A × B`, `N = |A| |B|` -/

section Legs

variable {a : ℕ} (ι A B E : Type) [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E]

/-- **`[L15]` on the first leg** (`R`; weighted Loewner form): for `0 ≤ X ≤ c` on `A` and
`0 ≤ F` on the spectator,
`P_a V† ((X ⊗ 1_B)_c ⊗ F) V P_a ⪯ (Tr X/|A| + a c/N) P_a (1 ⊗ F) P_a`. -/
theorem PortBoundAt.leg_fst_le (hPB : PortBoundAt a) {X : Matrix A A ℂ} (hX : 0 ≤ X) {c : ℝ}
    (hXc : X ≤ (c : ℂ) • (1 : Matrix A A ℂ)) {F : Matrix E E ℂ} (hF : 0 ≤ F) :
    (holeSitesE ι (A × B) E).sectorProj false a Finset.univ *
        ((insertVE ι (A × B) E)ᴴ * centerOp ι (A × B) E (X ⊗ₖ (1 : Matrix B B ℂ)) F *
          insertVE ι (A × B) E) *
        (holeSitesE ι (A × B) E).sectorProj false a Finset.univ ≤
      ((X.trace.re / Fintype.card A + a * c / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) •
        ((holeSitesE ι (A × B) E).sectorProj false a Finset.univ *
          ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F) *
          (holeSitesE ι (A × B) E).sectorProj false a Finset.univ) := by
  have h0 : 0 ≤ X ⊗ₖ (1 : Matrix B B ℂ) :=
    Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp hX).kronecker Matrix.PosSemidef.one)
  have hc : X ⊗ₖ (1 : Matrix B B ℂ) ≤ (c : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [Matrix.le_iff]
    have heq : (c : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - X ⊗ₖ (1 : Matrix B B ℂ) =
        ((c : ℂ) • (1 : Matrix A A ℂ) - X) ⊗ₖ (1 : Matrix B B ℂ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Prod.mk.injEq, smul_eq_mul]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    rw [heq]
    exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hXc)).kronecker Matrix.PosSemidef.one
  have h := hPB.sectorProj_mul_centerOp_mul_sectorProj_le ι (A × B) E h0 hc hF
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : ((X ⊗ₖ (1 : Matrix B B ℂ)).trace.re + a * c) / Fintype.card (A × B) =
      X.trace.re / Fintype.card A + a * c / (Fintype.card A * Fintype.card B) := by
    rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    field_simp [hA, hB]
  rwa [hconst] at h

/-- **`[L15]` on the second leg** (`I_s`; weighted Loewner form): for `0 ≤ X ≤ c` on `B` and
`0 ≤ F` on the spectator,
`P_a V† ((1_A ⊗ X)_c ⊗ F) V P_a ⪯ (Tr X/|B| + a c/N) P_a (1 ⊗ F) P_a`. -/
theorem PortBoundAt.leg_snd_le (hPB : PortBoundAt a) {X : Matrix B B ℂ} (hX : 0 ≤ X) {c : ℝ}
    (hXc : X ≤ (c : ℂ) • (1 : Matrix B B ℂ)) {F : Matrix E E ℂ} (hF : 0 ≤ F) :
    (holeSitesE ι (A × B) E).sectorProj false a Finset.univ *
        ((insertVE ι (A × B) E)ᴴ * centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X) F *
          insertVE ι (A × B) E) *
        (holeSitesE ι (A × B) E).sectorProj false a Finset.univ ≤
      ((X.trace.re / Fintype.card B + a * c / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) •
        ((holeSitesE ι (A × B) E).sectorProj false a Finset.univ *
          ((1 : Matrix (HoleIdx ι (A × B)) (HoleIdx ι (A × B)) ℂ) ⊗ₖ F) *
          (holeSitesE ι (A × B) E).sectorProj false a Finset.univ) := by
  have h0 : 0 ≤ (1 : Matrix A A ℂ) ⊗ₖ X :=
    Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.one.kronecker (Matrix.nonneg_iff_posSemidef.mp hX))
  have hc : (1 : Matrix A A ℂ) ⊗ₖ X ≤ (c : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [Matrix.le_iff]
    have heq : (c : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - (1 : Matrix A A ℂ) ⊗ₖ X =
        (1 : Matrix A A ℂ) ⊗ₖ ((c : ℂ) • (1 : Matrix B B ℂ) - X) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Prod.mk.injEq, smul_eq_mul]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    rw [heq]
    exact Matrix.PosSemidef.one.kronecker (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hXc))
  have h := hPB.sectorProj_mul_centerOp_mul_sectorProj_le ι (A × B) E h0 hc hF
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : (((1 : Matrix A A ℂ) ⊗ₖ X).trace.re + a * c) / Fintype.card (A × B) =
      X.trace.re / Fintype.card B + a * c / (Fintype.card A * Fintype.card B) := by
    rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    field_simp [hA, hB]
  rwa [hconst] at h

open scoped Matrix.Norms.L2Operator

/-- **`[L15]`, `eq:leg`** (the plan's `leg_bound`, leg `R`): for positive `X` on the first leg,
on the one-hole sector of first row at most `a`,
`P_a V† (X ⊗ 1_B)_c V P_a ⪯ (av X + a ‖X‖/N) P_a`, `av X = Tr X/|A|`. -/
theorem leg_bound (hPB : PortBound) (a : ℕ) {X : Matrix A A ℂ} (hX : 0 ≤ X) :
    (holeSitesE ι (A × B) E).sectorProj false a Finset.univ *
        ((insertVE ι (A × B) E)ᴴ *
          centerOp ι (A × B) E (X ⊗ₖ (1 : Matrix B B ℂ)) (1 : Matrix E E ℂ) *
          insertVE ι (A × B) E) *
        (holeSitesE ι (A × B) E).sectorProj false a Finset.univ ≤
      ((X.trace.re / Fintype.card A + a * ‖X‖ / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) •
        (holeSitesE ι (A × B) E).sectorProj false a Finset.univ := by
  have h := (hPB a).leg_fst_le ι A B E hX
    (LAppLegAux.isHermitian_le_norm_smul_one (Matrix.nonneg_iff_posSemidef.mp hX).isHermitian)
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one (n := E) (R := ℂ)))
  rwa [Matrix.one_kronecker_one, Matrix.mul_one, SiteFamily.sectorProj_mul_self] at h

/-- **`[L15]`, `eq:leg` on the second leg** (`I_s`): for positive `X` on the second leg,
`P_a V† (1_A ⊗ X)_c V P_a ⪯ (av X + a ‖X‖/N) P_a`, `av X = Tr X/|B|`. -/
theorem leg_bound_snd (hPB : PortBound) (a : ℕ) {X : Matrix B B ℂ} (hX : 0 ≤ X) :
    (holeSitesE ι (A × B) E).sectorProj false a Finset.univ *
        ((insertVE ι (A × B) E)ᴴ *
          centerOp ι (A × B) E ((1 : Matrix A A ℂ) ⊗ₖ X) (1 : Matrix E E ℂ) *
          insertVE ι (A × B) E) *
        (holeSitesE ι (A × B) E).sectorProj false a Finset.univ ≤
      ((X.trace.re / Fintype.card B + a * ‖X‖ / (Fintype.card A * Fintype.card B) : ℝ) : ℂ) •
        (holeSitesE ι (A × B) E).sectorProj false a Finset.univ := by
  have h := (hPB a).leg_snd_le ι A B E hX
    (LAppLegAux.isHermitian_le_norm_smul_one (Matrix.nonneg_iff_posSemidef.mp hX).isHermitian)
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one (n := E) (R := ℂ)))
  rwa [Matrix.one_kronecker_one, Matrix.mul_one, SiteFamily.sectorProj_mul_self] at h

end Legs

end

end Indefinite.LApp
