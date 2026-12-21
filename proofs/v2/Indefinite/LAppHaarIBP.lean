import Indefinite.LAppHaarIBPA
import Indefinite.LCHaar
import Indefinite.TCHaarBlocks

/-!
# Haar integration by parts through an unused hidden row (`LAppHaarIBP`)

Tier C module `LAppHaarIBP`.  The first part (`LAppHaarIBPA`: entry variables, Haar charts
`HaarChart`, the infinitesimal translations `HaarChart.derivAlong`, the hypotheses
`HaarChart.AvoidsRow`, `HaarChart.RowOnlyLeading`, the chart `HaarChart.self` of `U(ι)`) is
imported and re-exported; consumers import only this file.

**Paper.** Appendix C (`app:locations`, `sections/locations.tex`), subsection "From a matrix
entry to a pair of calls" (`app:extract`), eq. `(eq:haaribp)`.  Let `M̂` be the full hidden Haar
unitary of size `n + r` of one of the matrices `M ∈ {X, Y, Z}` (Def B.1, `sec:both`), with
visible block `M`.  For a polynomial `g` in the entries of `M̂` and their conjugates and a still
unused hidden row `k`,

  `𝔼 conj(M_{aj}) g = ∑_{l ≤ n} 𝔼 conj(M̂_{kj}) M̂_{kl} ∂_{M_{al}} g`,

where `∂` is the holomorphic partial derivative (conjugates are independent variables).  The
paper's proof: the infinitesimal left translations along the anti-Hermitian `E_{ak} - E_{ka}`
and `i (E_{ak} + E_{ka})` integrate to zero by Haar invariance; their complex combination acts
by `E_{ak}` on entries and by `-E_{ka}` on conjugates; apply it to `conj(M̂_{kj}) g`; the only
conjugate it changes is the displayed one.  "We average `(eq:haaribp)` over unused rows at each
step": this gives the factors `1/(r - j)`, and with no row used yet the factor
`(1/r) (D_M)_{jl}`, `D_M = H_Mᴴ H_M`.  That the hidden rows used must be distinct is
`app:sequences`; it is handled by `LAppRowWeights`.

**Plan.** lower-bound appendix outline §5.1 `LAppHaarIBP` (`haar_ibp_antiHermitian`,
`haar_ibp_hidden_row`, `haar_ibp_avg_rows`) and claim [L3] (statement §1.B, proof sketch §2.B:
row averages give `(1/(r_h - j)) (D_M)_{jl}`-type factors); [L10](3) for the distinct rows.
Tier C outline Part 5.6 (row `LAppHaarIBP`, Wave 2, imports `LCHaar` and
`TCHaarBlocks` only), R14, Part 6 X12 (Haar calculus on `U(n)`).
Consumer: `LAppExtract` (`ibp_X`), and through it `LAppSequences`.

## Main statements

All statements are for a Haar chart `C : HaarChart Θ μ ι σ` (see `LAppHaarIBPA`) on a compact
Borel space `Θ` with a finite measure `μ`; `C.mat θ` is the unitary `M̂`, `C.eval g θ` the value
of the polynomial `g`.
* `haar_ibp_antiHermitian` : `∫ derivAlong G F = 0` for `Gᴴ = -G` (Haar invariance along the
  flow); `haar_ibp_antiHermitian_unitary` : the plan's literal form on `U(ι)`;
* `haar_ibp_complex` : the same for every complex `G` (complexification);
* `haar_ibp_row` : `(eq:haaribp)` for arbitrary rows `a, k` of `M̂` (`g` free of conjugates of
  row `k`; the sum runs over all columns);
* `haar_ibp_hidden_row` : [L3], `(eq:haaribp)` for `M̂` indexed by `ι ⊕ κ` (visible `ι`, hidden
  `κ`), a visible row `a`, an unused hidden row `k`; the sum runs over the visible columns `l`;
* `haar_ibp_sum_rows`, `haar_ibp_avg_rows` : summed, resp. averaged, over a set `K` of unused
  hidden rows, with the partial defect `rowDefect K M̂`
  (`(rowDefect K M̂)_{jl} = ∑_{k ∈ K} conj(M̂_{kj}) M̂_{kl}`): the factor is
  `|K|⁻¹ (rowDefect K M̂)_{jl}`, `|K| = r - #used`;
* `haar_ibp_defect` : all hidden rows unused: the factor is `(1/r) (D_M)_{jl}` (`TC.defect`).

## Proof routes

* `haar_ibp_antiHermitian` : obtain `γ` from `LAppHaarIBPAux.exists_unitary_curve hG`; apply
  `LC.integral_deriv_flow_eq_zero` with `φ z = C.act (γ z)` (`C.mp_act`), `F = C.eval F`
  (`C.integrable_eval`), `F' z θ = C.derivAlong G F (C.act (γ z) θ)` (`C.hasDerivAt_eval_act`;
  joint continuity from `C.continuous_derivAlong` and `C.continuous_act`); then `γ 0 = 1` and
  `LC.integral_comp_flow (C.mp_act 1)`.
* `haar_ibp_complex` : `G = A + I • B` with `A = (1/2 : ℂ) • (G - Gᴴ)` and
  `B = (-I/2) • (G + Gᴴ)` anti-Hermitian; `derivAlong_add_left`, `derivAlong_smul_left`,
  `integral_add`, `integral_const_mul` (integrability from `continuous_derivAlong`).
* `haar_ibp_row` : `haar_ibp_complex` for `G = Matrix.single a k 1` and
  `F = X (C.cnj k j) * g`; `derivAlong_single`, `MvPolynomial.pderiv_mul`,
  `MvPolynomial.pderiv_X`, `ent_ne_cnj`, `cnj_inj`, `hg`; then `integral_sub`,
  `integral_finset_sum` (integrability from `continuous_mat`, `continuous_eval`).
* `haar_ibp_hidden_row` : `haar_ibp_row` with the rows `inl a`, `inr k` and the column `inl j`;
  split the column sum (`Fintype.sum_sum_type`); the hidden columns vanish by `hg₂`.
* `haar_ibp_sum_rows` : sum `haar_ibp_hidden_row` over `k ∈ K` and exchange the finite sums with
  the integrals (`integral_finset_sum`, `Finset.sum_comm`, `Finset.sum_mul`).
  `haar_ibp_avg_rows`, `haar_ibp_defect` and `haar_ibp_antiHermitian_unitary` are proved below.
-/

open MeasureTheory
open scoped Matrix

namespace Indefinite.LApp

noncomputable section

/-! ### Partial defects -/

section RowDefect

variable {ι κ : Type}

/-- The partial defect of a set `K` of hidden rows:
`(rowDefect K M̂)_{jl} = ∑_{k ∈ K} conj(M̂_{kj}) M̂_{kl}` (visible columns `j, l`).  For
`K = univ` it is the defect `D_M = H_Mᴴ H_M` (`rowDefect_univ`). -/
def rowDefect (K : Finset κ) (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j l => ∑ k ∈ K, star (M (Sum.inr k) (Sum.inl j)) * M (Sum.inr k) (Sum.inl l)

@[simp]
theorem rowDefect_apply (K : Finset κ) (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (j l : ι) :
    rowDefect K M j l = ∑ k ∈ K, star (M (Sum.inr k) (Sum.inl j)) * M (Sum.inr k) (Sum.inl l) :=
  rfl

theorem rowDefect_univ [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : LC.U (ι ⊕ κ)) :
    rowDefect Finset.univ (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) = TC.defect M := by
  ext j l
  rw [rowDefect_apply, TC.defect_apply]

end RowDefect

/-! ### Haar integration by parts -/

section IBP

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [CompactSpace Θ]
  [OpensMeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ] {σ : Type*}

/-- **Haar integration by parts** (`app:extract`; LApp [L3](1)): the infinitesimal left
translation along an anti-Hermitian `G` integrates to zero, `𝔼 D_G F = 0`. -/
theorem haar_ibp_antiHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : HaarChart Θ μ ι σ) {G : Matrix ι ι ℂ} (hG : Gᴴ = -G) (F : MvPolynomial σ ℂ) :
    ∫ θ, C.derivAlong G F θ ∂μ = 0 := by
  obtain ⟨γ, hγ0, hγc, hγd⟩ := LAppHaarIBPAux.exists_unitary_curve hG
  have hcontF' : Continuous fun p : ℝ × Θ => C.derivAlong G F (C.act (γ p.1) p.2) :=
    (C.continuous_derivAlong G F).comp
      (C.continuous_act.comp ((hγc.comp continuous_fst).prodMk continuous_snd))
  have h : ∫ θ, C.derivAlong G F (C.act (γ 0) θ) ∂μ = 0 :=
    LC.integral_deriv_flow_eq_zero μ (fun z => C.act (γ z)) (fun z => C.mp_act (γ z))
      (C.eval F) (C.integrable_eval F) (fun z θ => C.derivAlong G F (C.act (γ z) θ))
      (fun z _ θ => C.hasDerivAt_eval_act F hG (hγd z) θ) hcontF'.continuousOn
  rw [hγ0] at h
  rw [← h]
  exact (LC.integral_comp_flow (C.mp_act 1)
    (C.continuous_derivAlong G F).aestronglyMeasurable).symm

/-- The complexification: `𝔼 D_G F = 0` for every complex `G` (`D_G` is complex linear in `G`
and `G = A + i B` with `A, B` anti-Hermitian). -/
theorem haar_ibp_complex {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : HaarChart Θ μ ι σ) (G : Matrix ι ι ℂ) (F : MvPolynomial σ ℂ) :
    ∫ θ, C.derivAlong G F θ ∂μ = 0 := by
  have h₁ : (G - Gᴴ)ᴴ = -(G - Gᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
  have h₂ : (Complex.I • (G + Gᴴ))ᴴ = -(Complex.I • (G + Gᴴ)) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I, neg_smul, add_comm]
  have hG : (2 : ℂ) • G = (G - Gᴴ) + (-Complex.I) • (Complex.I • (G + Gᴴ)) := by
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, two_smul ℂ]
    abel
  have hpt : ∀ θ, (2 : ℂ) * C.derivAlong G F θ =
      C.derivAlong (G - Gᴴ) F θ + (-Complex.I) * C.derivAlong (Complex.I • (G + Gᴴ)) F θ := by
    intro θ
    rw [← C.derivAlong_smul_left, hG, C.derivAlong_add_left, C.derivAlong_smul_left]
  have hi : ∀ G' : Matrix ι ι ℂ, Integrable (C.derivAlong G' F) μ := fun G' =>
    LC.integrable_compact_of_continuous μ (C.continuous_derivAlong G' F)
  have h2 : (2 : ℂ) * ∫ θ, C.derivAlong G F θ ∂μ = 0 := by
    rw [← integral_const_mul]
    simp_rw [hpt]
    rw [integral_add (hi _) ((hi _).const_mul _), integral_const_mul,
      haar_ibp_antiHermitian C h₁ F, haar_ibp_antiHermitian C h₂ F, mul_zero, add_zero]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `(eq:haaribp)` for arbitrary rows: if `g` contains no conjugate entry of row `k`, then
`𝔼 conj(M̂_{aj}) g = ∑_y 𝔼 conj(M̂_{kj}) M̂_{ky} ∂_{M̂_{ay}} g` (apply `D_{E_{ak}}` to
`conj(M̂_{kj}) g`).  The rows `a = k` are allowed. -/
theorem haar_ibp_row {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : HaarChart Θ μ ι σ) (a j k : ι) (g : MvPolynomial σ ℂ) (hg : C.AvoidsRow k g) :
    ∫ θ, star (C.mat θ a j) * C.eval g θ ∂μ =
      ∑ y, ∫ θ, star (C.mat θ k j) * C.mat θ k y *
        C.eval (MvPolynomial.pderiv (C.ent a y) g) θ ∂μ := by
  have h0 := haar_ibp_complex C (Matrix.single a k 1) (MvPolynomial.X (C.cnj k j) * g)
  have h1 : ∀ y, MvPolynomial.pderiv (C.ent a y) (MvPolynomial.X (C.cnj k j) * g) =
      MvPolynomial.X (C.cnj k j) * MvPolynomial.pderiv (C.ent a y) g := by
    intro y
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (C.ent_ne_cnj a y k j).symm,
      zero_mul, zero_add]
  have h2 : ∀ y, MvPolynomial.pderiv (C.cnj k y) (MvPolynomial.X (C.cnj k j) * g) =
      MvPolynomial.pderiv (C.cnj k y) (MvPolynomial.X (C.cnj k j)) * g := by
    intro y
    rw [MvPolynomial.pderiv_mul, hg y, mul_zero, add_zero]
  have hpt : ∀ θ, C.derivAlong (Matrix.single a k 1) (MvPolynomial.X (C.cnj k j) * g) θ =
      ∑ y, star (C.mat θ k j) * C.mat θ k y * C.eval (MvPolynomial.pderiv (C.ent a y) g) θ -
        star (C.mat θ a j) * C.eval g θ := by
    intro θ
    rw [C.derivAlong_single, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [h1, C.eval_mul, C.eval_X, C.val_cnj]
      ring
    · rw [Fintype.sum_eq_single j]
      · rw [h2, MvPolynomial.pderiv_X_self, one_mul]
      · intro y hy
        rw [h2, MvPolynomial.pderiv_X_of_ne (fun h => hy (C.cnj_inj.mp h).2.symm), zero_mul]
        simp only [HaarChart.eval, map_zero, mul_zero]
  have hfi : ∀ y, Integrable (fun θ => star (C.mat θ k j) * C.mat θ k y *
      C.eval (MvPolynomial.pderiv (C.ent a y) g) θ) μ := fun y =>
    LC.integrable_compact_of_continuous μ
      ((((C.continuous_mat.matrix_elem k j).star).mul (C.continuous_mat.matrix_elem k y)).mul
        (C.continuous_eval _))
  have hgi : Integrable (fun θ => star (C.mat θ a j) * C.eval g θ) μ :=
    LC.integrable_compact_of_continuous μ
      (((C.continuous_mat.matrix_elem a j).star).mul (C.continuous_eval _))
  simp_rw [hpt] at h0
  rw [integral_sub (integrable_finsetSum Finset.univ fun y _ => hfi y) hgi,
    integral_finsetSum Finset.univ fun y _ => hfi y, sub_eq_zero] at h0
  exact h0.symm

section Hidden

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **[L3]**, eq. `(eq:haaribp)`: for a visible row `a`, a visible column `j`, an unused hidden
row `k` and a polynomial `g` without conjugates of row `k` that meets row `a` only in visible
columns,
`𝔼 conj(M_{aj}) g = ∑_{l ≤ n} 𝔼 conj(M̂_{kj}) M̂_{kl} ∂_{M_{al}} g`. -/
theorem haar_ibp_hidden_row (C : HaarChart Θ μ (ι ⊕ κ) σ) (a j : ι) (k : κ)
    (g : MvPolynomial σ ℂ) (hg₁ : C.AvoidsRow (Sum.inr k) g) (hg₂ : C.RowOnlyLeading a g) :
    ∫ θ, star (C.mat θ (Sum.inl a) (Sum.inl j)) * C.eval g θ ∂μ =
      ∑ l : ι, ∫ θ, star (C.mat θ (Sum.inr k) (Sum.inl j)) * C.mat θ (Sum.inr k) (Sum.inl l) *
        C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ ∂μ := by
  rw [haar_ibp_row C (Sum.inl a) (Sum.inl j) (Sum.inr k) g hg₁, Fintype.sum_sum_type]
  have h0 : ∀ c : κ, ∫ θ, star (C.mat θ (Sum.inr k) (Sum.inl j)) *
      C.mat θ (Sum.inr k) (Sum.inr c) *
        C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inr c)) g) θ ∂μ = 0 := by
    intro c
    rw [hg₂ c]
    simp only [HaarChart.eval, map_zero, mul_zero, integral_zero]
  simp only [h0, Finset.sum_const_zero, add_zero]

/-- `(eq:haaribp)` summed over a set `K` of unused hidden rows:
`|K| 𝔼 conj(M_{aj}) g = ∑_l 𝔼 (rowDefect K M̂)_{jl} ∂_{M_{al}} g`. -/
theorem haar_ibp_sum_rows (C : HaarChart Θ μ (ι ⊕ κ) σ) (a j : ι) (K : Finset κ)
    (g : MvPolynomial σ ℂ) (hg₁ : ∀ k ∈ K, C.AvoidsRow (Sum.inr k) g)
    (hg₂ : C.RowOnlyLeading a g) :
    (K.card : ℂ) * ∫ θ, star (C.mat θ (Sum.inl a) (Sum.inl j)) * C.eval g θ ∂μ =
      ∑ l : ι, ∫ θ, rowDefect K (C.mat θ) j l *
        C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ ∂μ := by
  have hi : ∀ (k : κ) (l : ι), Integrable (fun θ => star (C.mat θ (Sum.inr k) (Sum.inl j)) *
      C.mat θ (Sum.inr k) (Sum.inl l) *
        C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ) μ := fun k l =>
    LC.integrable_compact_of_continuous μ
      ((((C.continuous_mat.matrix_elem _ _).star).mul (C.continuous_mat.matrix_elem _ _)).mul
        (C.continuous_eval _))
  calc (K.card : ℂ) * ∫ θ, star (C.mat θ (Sum.inl a) (Sum.inl j)) * C.eval g θ ∂μ
      = ∑ k ∈ K, ∫ θ, star (C.mat θ (Sum.inl a) (Sum.inl j)) * C.eval g θ ∂μ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ k ∈ K, ∑ l : ι, ∫ θ, star (C.mat θ (Sum.inr k) (Sum.inl j)) *
          C.mat θ (Sum.inr k) (Sum.inl l) *
            C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ ∂μ :=
        Finset.sum_congr rfl fun k hk => haar_ibp_hidden_row C a j k g (hg₁ k hk) hg₂
    _ = ∑ l : ι, ∑ k ∈ K, ∫ θ, star (C.mat θ (Sum.inr k) (Sum.inl j)) *
          C.mat θ (Sum.inr k) (Sum.inl l) *
            C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ ∂μ :=
        Finset.sum_comm
    _ = ∑ l : ι, ∫ θ, rowDefect K (C.mat θ) j l *
          C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ ∂μ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← integral_finsetSum _ fun k _ => hi k l]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        simp only [rowDefect_apply, Finset.sum_mul]

/-- "We average `(eq:haaribp)` over unused rows": for a nonempty set `K` of unused hidden rows
(`|K| = r - #used`),
`𝔼 conj(M_{aj}) g = |K|⁻¹ ∑_l 𝔼 (rowDefect K M̂)_{jl} ∂_{M_{al}} g`. -/
theorem haar_ibp_avg_rows (C : HaarChart Θ μ (ι ⊕ κ) σ) (a j : ι) (K : Finset κ)
    (hK : K.Nonempty) (g : MvPolynomial σ ℂ) (hg₁ : ∀ k ∈ K, C.AvoidsRow (Sum.inr k) g)
    (hg₂ : C.RowOnlyLeading a g) :
    ∫ θ, star (C.mat θ (Sum.inl a) (Sum.inl j)) * C.eval g θ ∂μ =
      (K.card : ℂ)⁻¹ * ∑ l : ι, ∫ θ, rowDefect K (C.mat θ) j l *
        C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ ∂μ := by
  rw [← haar_ibp_sum_rows C a j K g hg₁ hg₂, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr hK.card_ne_zero

/-- With all `r` hidden rows unused, the average produces the defect:
`𝔼 conj(M_{aj}) g = (1/r) ∑_l 𝔼 (D_M)_{jl} ∂_{M_{al}} g`. -/
theorem haar_ibp_defect [Nonempty κ] (C : HaarChart Θ μ (ι ⊕ κ) σ) (a j : ι)
    (g : MvPolynomial σ ℂ) (hg₁ : ∀ k : κ, C.AvoidsRow (Sum.inr k) g)
    (hg₂ : C.RowOnlyLeading a g) :
    ∫ θ, star (C.mat θ (Sum.inl a) (Sum.inl j)) * C.eval g θ ∂μ =
      (Fintype.card κ : ℂ)⁻¹ * ∑ l : ι, ∫ θ, TC.defect (C.coord θ) j l *
        C.eval (MvPolynomial.pderiv (C.ent (Sum.inl a) (Sum.inl l)) g) θ ∂μ := by
  rw [haar_ibp_avg_rows C a j Finset.univ Finset.univ_nonempty g (fun k _ => hg₁ k) hg₂,
    Finset.card_univ]
  simp only [HaarChart.mat, rowDefect_univ]

end Hidden

end IBP

/-- The plan's literal form of `haar_ibp_antiHermitian` on `U(ι)` with its Haar measure:
`∫ U, derivAlong G F U = 0` for `F : MvPolynomial (Idx ⊕ Idx) ℂ`. -/
theorem haar_ibp_antiHermitian_unitary {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {G : Matrix ι ι ℂ} (hG : Gᴴ = -G) (F : MvPolynomial (EntryIdx ι) ℂ) :
    ∫ U, (HaarChart.self ι).derivAlong G F U ∂(LC.haar ι) = 0 :=
  haar_ibp_antiHermitian (HaarChart.self ι) hG F

end

end Indefinite.LApp
