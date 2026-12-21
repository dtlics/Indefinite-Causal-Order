import Indefinite.V2Interface
import Indefinite.V2ActiveBoxes
import Indefinite.TCTreeOps

/-!
# Channel-level 1-call reductions for the v2 mixed-unitary families (`V2Reduction`)

Constructs and proves the three 1-call adaptive-tree reductions of the v2 alignment:

1. **General diamond-distance & mixed-unitary closure helpers**:
   `convexClosure_mixedUnitary` (`ConvexClosureTarget`), `diamond_precompose_le`,
   `diamond_sandwich_le_any`, and `adaptiveChannel_diamond_le_of_eq_on_other` (comparing two
   adaptive channels that agree on all instrument outcomes except one).
2. **Exact `6n` High-family 1-call reduction (`high_full_reduction`)**:
   at any dimension `D` with `S : TC.Sectors k D` (in particular `D = 6 · 2^k`), reduces a
   simulator `T` accurate on the mixed-unitary high boxes (`RealizesActive S (highPolicy p hp)`)
   to a simulator `T'` with `boxCalls b T' ≤ boxCalls b T` accurate on the original high boxes
   `boxA2`, `boxB2` — and, via the `p`-independent `highReduceTreeAdapt`, simultaneously on
   `mixA2 = (A + p A') / (1 + p)` for every `p ∈ (0, 1]`, `τ ∈ [-1, 1]`, `H, Y, θ`.
3. **Exact `6n` Low-family path-0 reduction (`low_path_reduction`)**:
   proves `PathReductionTarget` at any `S : TC.Sectors k D` using a coherent 1-call wrapper
   that preserves idle activation `r ∈ [0, 1]` without knowing `r`, and resets flag data at the
   end.
4. **`8n` Low-family full reduction (`low_full_reduction`)**:
   proves `FullReductionTarget` from `d = D + 2 · 2^k` (any `d ≥ 8 · 2^k`) to `D ≥ 6 · 2^k`
   by storing the second flag sector `F₁` via a unitary swap `F₀ ↔ F₁` and dephased extension.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2

noncomputable section

attribute [local simp] conjTranspose_liveProj liveProj_mul_self
  liveProj_mul_bot bot_mul_liveProj liveProj_mul_unused unused_mul_liveProj
  liveProj_mul_pathProj_zero pathProj_zero_mul_liveProj
  liveProj_mul_pathProj_one pathProj_one_mul_liveProj

/-! ## Section 1: Convex closure, general diamond-distance bounds, and tensor-gadget glue -/

section GeneralTools

/-- Convex mixture of two boxes with weights `r` and `1 - r`. -/
def mixTwoBoxes {d : ℕ} (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (A B : Box d) : Box d :=
  let K : (Fin d × Fin d) ⊕ (Fin d × Fin d) → CMatrix (Fin d) :=
    Sum.elim (fun k => ((Real.sqrt r : ℝ) : ℂ) • A.kraus k)
      (fun k => ((Real.sqrt (1 - r) : ℝ) : ℂ) • B.kraus k)
  have hK : ∑ k, (K k)ᴴ * K k = 1 := by
    rw [Fintype.sum_sum_type]
    have hA : ∑ k, (((Real.sqrt r : ℝ) : ℂ) • A.kraus k)ᴴ *
        (((Real.sqrt r : ℝ) : ℂ) • A.kraus k) = (r : ℂ) • (1 : CMatrix (Fin d)) := by
      have hterm : ∀ k, (((Real.sqrt r : ℝ) : ℂ) • A.kraus k)ᴴ *
          (((Real.sqrt r : ℝ) : ℂ) • A.kraus k) = (r : ℂ) • ((A.kraus k)ᴴ * A.kraus k) := by
        intro k
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.1]
      simp_rw [hterm, ← Finset.smul_sum, TC.kraus_complete_of_channel A]
    have hB : ∑ k, (((Real.sqrt (1 - r) : ℝ) : ℂ) • B.kraus k)ᴴ *
        (((Real.sqrt (1 - r) : ℝ) : ℂ) • B.kraus k) =
        ((1 - r : ℝ) : ℂ) • (1 : CMatrix (Fin d)) := by
      have hterm : ∀ k, (((Real.sqrt (1 - r) : ℝ) : ℂ) • B.kraus k)ᴴ *
          (((Real.sqrt (1 - r) : ℝ) : ℂ) • B.kraus k) =
          ((1 - r : ℝ) : ℂ) • ((B.kraus k)ᴴ * B.kraus k) := by
        intro k
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (sub_nonneg.mpr hr.2)]
      simp_rw [hterm, ← Finset.smul_sum, TC.kraus_complete_of_channel B]
    simp only [K, Sum.elim_inl, Sum.elim_inr]
    rw [hA, hB, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
  krausChannel K hK

theorem mixTwoBoxes_map {d : ℕ} (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (A B : Box d) :
    (mixTwoBoxes r hr A B).map = (r : ℂ) • A.map + ((1 - r : ℝ) : ℂ) • B.map := by
  refine LinearMap.ext fun X => ?_
  change (MatrixMap.ofKraus _ X) = _
  rw [TC.ofKraus_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply, LinearMap.smul_apply]
  have hA : ∑ k, (((Real.sqrt r : ℝ) : ℂ) • A.kraus k) * X *
      (((Real.sqrt r : ℝ) : ℂ) • A.kraus k)ᴴ = (r : ℂ) • A.map X := by
    rw [A.map_eq_ofKraus, TC.ofKraus_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.1]
  have hB : ∑ k, (((Real.sqrt (1 - r) : ℝ) : ℂ) • B.kraus k) * X *
      (((Real.sqrt (1 - r) : ℝ) : ℂ) • B.kraus k)ᴴ = ((1 - r : ℝ) : ℂ) • B.map X := by
    rw [B.map_eq_ofKraus, TC.ofKraus_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hr.2)]
  rw [hA, hB]

theorem mixTwoBoxes_isMixedUnitary {d : ℕ} (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) {A B : Box d}
    (hA : TD.IsMixedUnitary A.map) (hB : TD.IsMixedUnitary B.map) :
    TD.IsMixedUnitary (mixTwoBoxes r hr A B).map := by
  rw [mixTwoBoxes_map]
  have h := convexClosure_mixedUnitary (d := d) (ι := Fin 2) ![r, 1 - r] ![A, B]
    (fun i => by fin_cases i; exact hr.1; exact sub_nonneg.mpr hr.2)
    (by simp [Fin.sum_univ_two])
    (fun i => by fin_cases i; exact hA; exact hB)
  simpa [Fin.sum_univ_two] using h

theorem isMixedUnitary_idChannel (d : ℕ) :
    TD.IsMixedUnitary (Channel.idChannel (Fin d)).map := by
  have h : (Channel.idChannel (Fin d)).map = TD.unitaryConj ((1 : Matrix.unitaryGroup (Fin d) ℂ) :
      CMatrix (Fin d)) := by
    refine LinearMap.ext fun X => ?_
    rw [TC.idChannel_map_apply, TD.unitaryConj_apply]
    simp
  rw [h]
  exact TD.isMixedUnitary_unitaryConj 1

/-- **Unrestricted pre-processing** cannot increase the diamond distance:
`◇(X ∘ P, Y ∘ P) ≤ ◇(X, Y)` for arbitrary nonempty finite input/middle spaces `a, b`,
without requiring an embedding `a ↪ b`. -/
theorem diamond_precompose_le {a b c : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Nonempty b] [Fintype c] [DecidableEq c]
    (X Y : Channel b c) (P : Channel a b) :
    (X.comp P).diamondTraceDistance (Y.comp P) ≤ X.diamondTraceDistance Y := by
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  rw [TC.prod_comp_id, TC.prod_comp_id, Channel.applyState_comp, Channel.applyState_comp]
  exact (diamond_iff_all_references X Y (X.diamondTraceDistance Y)).mp le_rfl a
    ((P.prod (Channel.idChannel a)).applyState ω)

/-- Unrestricted sandwich bound: `◇(Dec ∘ X ∘ Enc, Dec ∘ Y ∘ Enc) ≤ ◇(X, Y)`. -/
theorem diamond_sandwich_le_any {a b c d : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Nonempty b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (X Y : Channel b c) (Enc : Channel a b) (Dec : Channel c d) :
    (Dec.comp (X.comp Enc)).diamondTraceDistance (Dec.comp (Y.comp Enc)) ≤
      X.diamondTraceDistance Y :=
  (TC.diamond_postcompose_le (X.comp Enc) (Y.comp Enc) Dec).trans
    (diamond_precompose_le X Y Enc)

private theorem kron_apply_kron {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a b) (Ψ : MatrixMap c d) (X : CMatrix a) (Y : CMatrix c) :
    MatrixMap.kron Φ Ψ (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y :=
  MatrixMap.kron_apply_kronecker Φ Ψ X Y

/-- If two adaptive channels sharing an instrument `I` agree on every outcome `k ≠ k₀`, their
diamond distance is bounded by the diamond distance of the branches at `k₀`. -/
theorem adaptiveChannel_diamond_le_of_eq_on_other {a b c K : Type}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Nonempty b]
    [Fintype c] [DecidableEq c]
    [Fintype K] [DecidableEq K]
    (I : ICO.InstrumentCompression.Instrument a b K) (k₀ : K)
    (f g : K → Channel b c) (hother : ∀ k, k ≠ k₀ → f k = g k) :
    (ICO.InstrumentCompression.adaptiveChannel I f).diamondTraceDistance
      (ICO.InstrumentCompression.adaptiveChannel I g) ≤
      (f k₀).diamondTraceDistance (g k₀) := by
  let b₀ : b := Classical.arbitrary b
  haveI : Nonempty (K × b) := ⟨(k₀, b₀)⟩
  haveI : Nonempty (b × (K × b)) := ⟨(b₀, (k₀, b₀))⟩
  let E : K → Matrix (b × (K × b)) a ℂ := fun k =>
    if k = k₀ then
      Matrix.of fun p z => if p.2 = (k₀, b₀) then I.op k₀ p.1 z else 0
    else
      Matrix.of fun p z => if p.1 = b₀ ∧ p.2.1 = k then I.op k p.2.2 z else 0
  have hE : ∑ k, (E k)ᴴ * E k = 1 := by
    have hterm : ∀ k, (E k)ᴴ * E k = (I.op k)ᴴ * I.op k := by
      intro k
      ext z₁ z₂
      by_cases hk : k = k₀
      · rcases hk.symm with rfl
        simp only [E, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single b₀]
          · simp
          · intro y _ hy; simp [hy]
          · intro h; exact (h (Finset.mem_univ b₀)).elim
        · intro l _ hl
          exact Finset.sum_eq_zero fun y _ => by simp [hl]
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      · simp only [E, if_neg hk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b₀]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl
            exact Finset.sum_eq_zero fun y _ => by simp [hl]
          · intro h; exact (h (Finset.mem_univ k)).elim
        · intro x _ hx
          exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun y _ => by simp [hx]
        · intro h; exact (h (Finset.mem_univ b₀)).elim
    simp_rw [hterm]
    exact I.complete
  let Enc : Channel a (b × (K × b)) := krausChannel E hE
  let D : b ⊕ (K × c × (b × c)) → Matrix c (c × (K × b)) ℂ :=
    Sum.elim
      (fun y₀ => Matrix.of fun x' p => if p.2.1 = k₀ ∧ p.2.2 = y₀ ∧ x' = p.1 then 1 else 0)
      (fun t => Matrix.of fun x' p =>
        if t.1 ≠ k₀ ∧ p.2.1 = t.1 ∧ p.1 = t.2.1 then (g t.1).kraus t.2.2 x' p.2.2 else 0)
  have hD : ∑ idx, (D idx)ᴴ * D idx = 1 := by
    ext ⟨x₁, l₁, y₁⟩ ⟨x₂, l₂, y₂⟩
    rw [Matrix.sum_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hL : ∑ y₀ : b, ((D (Sum.inl y₀))ᴴ * D (Sum.inl y₀)) (x₁, l₁, y₁) (x₂, l₂, y₂) =
        if l₁ = k₀ ∧ (x₁, l₁, y₁) = (x₂, l₂, y₂) then 1 else 0 := by
      simp only [D, Sum.elim_inl, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hl : l₁ = k₀
      · rcases hl.symm with rfl
        rw [Finset.sum_eq_single y₁]
        · rw [Finset.sum_eq_single x₁]
          · by_cases h2 : l₂ = k₀ ∧ y₂ = y₁ ∧ x₁ = x₂
            · rcases h2 with ⟨rfl, rfl, rfl⟩; simp
            · have hne : (x₁, k₀, y₁) ≠ (x₂, l₂, y₂) := by
                intro heq
                cases heq
                exact h2 ⟨rfl, rfl, rfl⟩
              rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg h2, if_neg (by simp [hne])]
              simp
          · intro x' _ hx'; simp [hx']
          · intro h; exact (h (Finset.mem_univ x₁)).elim
        · intro y₀ _ hy₀
          exact Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hy₀]
        · intro h; exact (h (Finset.mem_univ y₁)).elim
      · simp only [hl, false_and, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero]
    have hR : ∑ t : K × c × (b × c),
        ((D (Sum.inr t))ᴴ * D (Sum.inr t)) (x₁, l₁, y₁) (x₂, l₂, y₂) =
        if l₁ ≠ k₀ ∧ (x₁, l₁, y₁) = (x₂, l₂, y₂) then 1 else 0 := by
      simp only [D, Sum.elim_inr, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (α₁ := c) (α₂ := b × c)]
      by_cases hl : l₁ = k₀
      · rcases hl.symm with rfl
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x₀ _ =>
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x' _ => ?_
        by_cases hk : k = k₀
        · simp [hk]
        · simp [hk, Ne.symm hk]
      · rw [Finset.sum_eq_single l₁]
        · rw [Finset.sum_eq_single x₁]
          · by_cases h2 : l₂ = l₁ ∧ x₂ = x₁
            · rcases h2 with ⟨h2l, h2x⟩
              subst h2l; subst h2x
              simp only [hl, ne_eq, not_false_eq_true, true_and, ↓reduceIte, Prod.mk.injEq,
                and_true]
              have hcomp := congrFun (congrFun (TC.kraus_complete_of_channel (g l₂)) y₁) y₂
              simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.one_apply] at hcomp
              exact hcomp
            · have hne : (x₁, l₁, y₁) ≠ (x₂, l₂, y₂) := by
                intro heq; cases heq; exact h2 ⟨rfl, rfl⟩
              simp only [hl, ne_eq, not_false_eq_true, hne, and_false, ↓reduceIte]
              refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x' _ => ?_
              simp only [true_and, if_neg h2, mul_zero]
          · intro x₀ _ hx₀
            exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x' _ => by
              simp [Ne.symm hx₀]
          · intro h; exact (h (Finset.mem_univ x₁)).elim
        · intro k _ hk
          exact Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun j _ =>
            Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ l₁)).elim
    rw [hL, hR]
    by_cases hl : l₁ = k₀ <;> by_cases heq : (x₁, l₁, y₁) = (x₂, l₂, y₂) <;> simp [hl, heq]
  let Dec : Channel (c × (K × b)) c := krausChannel D hD
  have hfact : ∀ (Φ : Channel b c),
      Dec.comp ((Φ.prod (Channel.idChannel (K × b))).comp Enc) =
        ICO.InstrumentCompression.adaptiveChannel I (fun k => if k = k₀ then Φ else g k) := by
    intro Φ
    refine TC.channel_ext (LinearMap.ext fun X => ?_)
    change Dec.map ((Φ.prod (Channel.idChannel (K × b))).map (Enc.map X)) =
      ICO.InstrumentCompression.adaptiveMap I (fun k => if k = k₀ then Φ else g k) X
    rw [ICO.InstrumentCompression.adaptiveMap_apply]
    have hEnc : Enc.map X =
        ∑ k : K, if k = k₀ then
          (I.op k₀ * X * (I.op k₀)ᴴ) ⊗ₖ Matrix.single (k₀, b₀) (k₀, b₀) (1 : ℂ)
        else
          Matrix.single b₀ b₀ (1 : ℂ) ⊗ₖ
            (Matrix.single k k (1 : ℂ) ⊗ₖ (I.op k * X * (I.op k)ᴴ)) := by
      change MatrixMap.ofKraus E X = _
      rw [TC.ofKraus_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = k₀
      · rcases hk.symm with rfl
        ext ⟨x₁, l₁, y₁⟩ ⟨x₂, l₂, y₂⟩
        simp only [↓reduceIte, E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.kroneckerMap_apply, Matrix.single_apply]
        by_cases h1 : (l₁, y₁) = (k₀, b₀) <;> by_cases h2 : (l₂, y₂) = (k₀, b₀)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          simp
        · simp only [h1, h2, Ne.symm h2, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero,
            and_false]
        · simp only [h1, Ne.symm h1, ↓reduceIte, zero_mul, Finset.sum_const_zero, false_and,
            mul_zero]
        · simp only [h1, Ne.symm h1, ↓reduceIte, zero_mul, Finset.sum_const_zero, false_and,
            mul_zero]
      · ext ⟨x₁, l₁, y₁⟩ ⟨x₂, l₂, y₂⟩
        simp only [if_neg hk, E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.kroneckerMap_apply, Matrix.single_apply]
        by_cases h1 : x₁ = b₀ ∧ l₁ = k <;> by_cases h2 : x₂ = b₀ ∧ l₂ = k
        · rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨rfl, rfl⟩
          simp
        · have h2' : ¬ (b₀ = x₂ ∧ k = l₂) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
          simp only [h1, h2, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
          by_cases hx2 : b₀ = x₂
          · have hl2 : k ≠ l₂ := fun h => h2' ⟨hx2, h⟩
            simp [hx2, hl2]
          · simp [hx2]
        · have h1' : ¬ (b₀ = x₁ ∧ k = l₁) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
          simp only [h1, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          by_cases hx1 : b₀ = x₁
          · have hl1 : k ≠ l₁ := fun h => h1' ⟨hx1, h⟩
            simp [hx1, hl1]
          · simp [hx1]
        · have h1' : ¬ (b₀ = x₁ ∧ k = l₁) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
          simp only [h1, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          by_cases hx1 : b₀ = x₁
          · have hl1 : k ≠ l₁ := fun h => h1' ⟨hx1, h⟩
            simp [hx1, hl1]
          · simp [hx1]
    rw [hEnc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = k₀
    · rcases hk.symm with rfl
      simp only [↓reduceIte, TC.channel_prod_map, kron_apply_kron, TC.idChannel_map_apply]
      change MatrixMap.ofKraus D _ = _
      rw [TC.ofKraus_apply, Fintype.sum_sum_type]
      have hR0 : ∑ t : K × c × (b × c),
          D (Sum.inr t) * (Φ.map (I.op k₀ * X * (I.op k₀)ᴴ) ⊗ₖ
            Matrix.single (k₀, b₀) (k₀, b₀) (1 : ℂ)) * (D (Sum.inr t))ᴴ = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        ext x₁ x₂
        simp only [D, Sum.elim_inr, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.zero_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun l₂ _ =>
          Finset.sum_eq_zero fun b₂ _ => ?_
        by_cases hcond : t.1 ≠ k₀ ∧ l₂ = t.1 ∧ a₂ = t.2.1
        · have hne : k₀ ≠ l₂ := by rcases hcond with ⟨h1, h2, _⟩; exact (h2.symm ▸ h1).symm
          have hsum0 : ∑ a₁ : c, ∑ l₁ : K, ∑ b₁ : b,
              (if t.1 ≠ k₀ ∧ l₁ = t.1 ∧ a₁ = t.2.1 then (g t.1).kraus t.2.2 x₁ b₁ else 0) *
              (Φ.map (I.op k₀ * X * (I.op k₀)ᴴ) a₁ a₂ *
                if (k₀, b₀) = (l₁, b₁) ∧ (k₀, b₀) = (l₂, b₂) then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun l₁ _ =>
              Finset.sum_eq_zero fun b₁ _ => ?_
            have hnot : ¬ ((k₀, b₀) = (l₁, b₁) ∧ (k₀, b₀) = (l₂, b₂)) := fun h =>
              hne (congrArg Prod.fst h.2)
            rw [if_neg hnot, mul_zero, mul_zero]
          rw [hsum0, zero_mul]
        · rw [if_neg hcond, star_zero, mul_zero]
      rw [hR0, add_zero]
      ext x₁ x₂
      simp only [D, Sum.elim_inl, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single k₀]
          · rw [Finset.sum_eq_single b₀]
            · rw [Finset.sum_eq_single x₁]
              · rw [Finset.sum_eq_single k₀]
                · rw [Finset.sum_eq_single b₀]
                  · simp
                  · intro b₁ _ hb₁; simp [hb₁]
                  · intro h; exact (h (Finset.mem_univ b₀)).elim
                · intro l₁ _ hl₁
                  exact Finset.sum_eq_zero fun b₁ _ => by simp [hl₁]
                · intro h; exact (h (Finset.mem_univ k₀)).elim
              · intro a₁ _ ha₁
                exact Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun b₁ _ => by
                  simp [Ne.symm ha₁]
              · intro h; exact (h (Finset.mem_univ x₁)).elim
            · intro b₂ _ hb₂; simp [hb₂]
            · intro h; exact (h (Finset.mem_univ b₀)).elim
          · intro l₂ _ hl₂
            exact Finset.sum_eq_zero fun b₂ _ => by simp [hl₂]
          · intro h; exact (h (Finset.mem_univ k₀)).elim
        · intro a₂ _ ha₂
          exact Finset.sum_eq_zero fun l₂ _ => Finset.sum_eq_zero fun b₂ _ => by
            simp [Ne.symm ha₂]
        · intro h; exact (h (Finset.mem_univ x₂)).elim
      · intro y₀ _ hy₀
        refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun l₂ _ =>
          Finset.sum_eq_zero fun b₂ _ => ?_
        by_cases h2 : l₂ = k₀ ∧ b₂ = y₀ ∧ x₂ = a₂
        · rcases h2 with ⟨h2l, h2b, h2x⟩
          have hsum0 : ∑ a₁ : c, ∑ l₁ : K, ∑ b₁ : b,
              (if l₁ = k₀ ∧ b₁ = y₀ ∧ x₁ = a₁ then (1 : ℂ) else 0) *
              (Φ.map (I.op k₀ * X * (I.op k₀)ᴴ) a₁ a₂ *
                if (k₀, b₀) = (l₁, b₁) ∧ (k₀, b₀) = (l₂, b₂) then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun l₁ _ =>
              Finset.sum_eq_zero fun b₁ _ => ?_
            have hnot : ¬ ((k₀, b₀) = (l₁, b₁) ∧ (k₀, b₀) = (l₂, b₂)) := fun h =>
              hy₀ (h2b ▸ (congrArg Prod.snd h.2).symm)
            rw [if_neg hnot, mul_zero, mul_zero]
          rw [hsum0, zero_mul]
        · rw [if_neg h2, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ b₀)).elim
    · simp only [if_neg hk, TC.channel_prod_map, kron_apply_kron, TC.idChannel_map_apply]
      change MatrixMap.ofKraus D _ = _
      rw [TC.ofKraus_apply, Fintype.sum_sum_type]
      have hL0 : ∑ y₀ : b,
          D (Sum.inl y₀) * (Φ.map (Matrix.single b₀ b₀ 1) ⊗ₖ
            (Matrix.single k k 1 ⊗ₖ (I.op k * X * (I.op k)ᴴ))) * (D (Sum.inl y₀))ᴴ = 0 := by
        refine Finset.sum_eq_zero fun y₀ _ => ?_
        ext x₁ x₂
        simp only [D, Sum.elim_inl, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.zero_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun l₂ _ =>
          Finset.sum_eq_zero fun b₂ _ => ?_
        by_cases h2 : l₂ = k₀ ∧ b₂ = y₀ ∧ x₂ = a₂
        · rcases h2 with ⟨h2l, _, _⟩
          have hsum0 : ∑ a₁ : c, ∑ l₁ : K, ∑ b₁ : b,
              (if l₁ = k₀ ∧ b₁ = y₀ ∧ x₁ = a₁ then (1 : ℂ) else 0) *
              (Φ.map (Matrix.single b₀ b₀ 1) a₁ a₂ *
                ((if k = l₁ ∧ k = l₂ then (1 : ℂ) else 0) *
                  ∑ x, (∑ x_3, I.op k b₁ x_3 * X x_3 x) * star (I.op k b₂ x))) = 0 := by
            refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun l₁ _ =>
              Finset.sum_eq_zero fun b₁ _ => ?_
            have hnot : ¬ (k = l₁ ∧ k = l₂) := fun h => hk (h.2.trans h2l)
            rw [if_neg hnot, zero_mul, mul_zero, mul_zero]
          rw [hsum0, zero_mul]
        · rw [if_neg h2, star_zero, mul_zero]
      rw [hL0, zero_add]
      have htr : (Φ.map (Matrix.single b₀ b₀ 1)).trace = 1 := by
        rw [Φ.tracePreserving, Matrix.trace_single_eq_same]
      ext x₁ x₂
      rw [(g k).map_eq_ofKraus, TC.ofKraus_apply]
      simp only [D, Sum.elim_inr, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (α₁ := c) (α₂ := b × c)]
      simp_rw [Fintype.sum_prod_type (α₁ := c) (α₂ := K × b)]
      simp_rw [Fintype.sum_prod_type (α₁ := K) (α₂ := b)]
      rw [Finset.sum_eq_single k]
      · have hinner : ∀ (x₀ : c) (j : b × c),
            ∑ a₂ : c, ∑ l₂ : K, ∑ b₂ : b,
              (∑ a₁ : c, ∑ l₁ : K, ∑ b₁ : b,
                (if k ≠ k₀ ∧ l₁ = k ∧ a₁ = x₀ then (g k).kraus j x₁ b₁ else 0) *
                (Φ.map (Matrix.single b₀ b₀ 1) a₁ a₂ *
                  ((if k = l₁ ∧ k = l₂ then (1 : ℂ) else 0) *
                    ∑ x, (∑ x_3, I.op k b₁ x_3 * X x_3 x) * star (I.op k b₂ x)))) *
              star (if k ≠ k₀ ∧ l₂ = k ∧ a₂ = x₀ then (g k).kraus j x₂ b₂ else 0) =
            Φ.map (Matrix.single b₀ b₀ 1) x₀ x₀ *
              ∑ b₂ : b, (∑ b₁ : b, (g k).kraus j x₁ b₁ *
                (∑ x, (∑ x_3, I.op k b₁ x_3 * X x_3 x) * star (I.op k b₂ x))) *
                star ((g k).kraus j x₂ b₂) := by
          intro x₀ j
          rw [Finset.sum_eq_single x₀]
          · rw [Finset.sum_eq_single k]
            · simp only [hk, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b₂ _ => ?_
              rw [Finset.sum_eq_single x₀]
              · rw [Finset.sum_eq_single k]
                · simp only [and_self, ↓reduceIte, one_mul]
                  rw [← mul_assoc, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun b₁ _ => by ring
                · intro l₁ _ hl₁
                  exact Finset.sum_eq_zero fun b₁ _ => by simp [hl₁]
                · intro h; exact (h (Finset.mem_univ k)).elim
              · intro a₁ _ ha₁
                exact Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun b₁ _ => by
                  simp [ha₁]
              · intro h; exact (h (Finset.mem_univ x₀)).elim
            · intro l₂ _ hl₂
              exact Finset.sum_eq_zero fun b₂ _ => by simp [hl₂]
            · intro h; exact (h (Finset.mem_univ k)).elim
          · intro a₂ _ ha₂
            exact Finset.sum_eq_zero fun l₂ _ => Finset.sum_eq_zero fun b₂ _ => by simp [ha₂]
          · intro h; exact (h (Finset.mem_univ x₀)).elim
        simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
        have htr' : ∑ x₀ : c, Φ.map (Matrix.single b₀ b₀ 1) x₀ x₀ = 1 := htr
        rw [htr', one_mul]
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun l₂ _ =>
          Finset.sum_eq_zero fun b₂ _ => ?_
        by_cases h2 : k' ≠ k₀ ∧ l₂ = k' ∧ a₂ = x₀
        · rcases h2 with ⟨_, h2l, _⟩
          have hsum0 : ∑ a₁ : c, ∑ l₁ : K, ∑ b₁ : b,
              (if k' ≠ k₀ ∧ l₁ = k' ∧ a₁ = x₀ then (g k').kraus j x₁ b₁ else 0) *
              (Φ.map (Matrix.single b₀ b₀ 1) a₁ a₂ *
                ((if k = l₁ ∧ k = l₂ then (1 : ℂ) else 0) *
                  ∑ x, (∑ x_3, I.op k b₁ x_3 * X x_3 x) * star (I.op k b₂ x))) = 0 := by
            refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun l₁ _ =>
              Finset.sum_eq_zero fun b₁ _ => ?_
            have hnot : ¬ (k = l₁ ∧ k = l₂) := fun h => hk' (h2l.symm.trans h.2.symm)
            rw [if_neg hnot, zero_mul, mul_zero, mul_zero]
          rw [hsum0, zero_mul]
        · rw [if_neg h2, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ k)).elim
  have hf_eq : ICO.InstrumentCompression.adaptiveChannel I f =
      Dec.comp (((f k₀).prod (Channel.idChannel (K × b))).comp Enc) := by
    rw [hfact]
    congr 1
    funext k
    by_cases hk : k = k₀
    · rcases hk.symm with rfl; simp
    · simp [hk, hother k hk]
  have hg_eq : ICO.InstrumentCompression.adaptiveChannel I g =
      Dec.comp (((g k₀).prod (Channel.idChannel (K × b))).comp Enc) := by
    rw [hfact]
    congr 1
    funext k
    by_cases hk : k = k₀
    · rcases hk.symm with rfl; simp
    · simp [hk]
  rw [hf_eq, hg_eq]
  exact (diamond_sandwich_le_any _ _ Enc Dec).trans (TD.diamond_prod_id_le (f k₀) (g k₀))

/-- Transporting a single-box `(Enc_DT, Dec_DT)` gadget with extra ancilla `Tag` to a budget-1
tree on `Fin D × (Tag × M)` for any memory `M`. -/
def liftTagGadget {D d : ℕ} {Tag M : Type} [Fintype Tag] [DecidableEq Tag]
    [Fintype M] [DecidableEq M]
    (Enc : Channel (Fin d) (Fin D × Tag)) (Dec : Channel (Fin D × Tag) (Fin d)) (b : Bool) :
    QTree (Fin D × (Tag × M)) (Fin d × M) 1 (Fin d × M) :=
  let e : (Fin D × Tag) × M ≃ Fin D × (Tag × M) := Equiv.prodAssoc (Fin D) Tag M
  let U : Matrix (Fin D × (Tag × M)) ((Fin D × Tag) × M) ℂ :=
    Matrix.of fun p q => if p = e q then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext q₁ q₂
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e q₁)]
    · by_cases h : q₁ = q₂
      · subst h; simp
      · have hne : e q₁ ≠ e q₂ := fun he => h (e.injective he)
        simp [h, hne]
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by
    ext p₁ p₂
    simp only [U, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm p₁)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases h : p₁ = p₂
      · subst h; simp
      · have hne : p₂ ≠ p₁ := Ne.symm h
        simp [h, hne]
    · intro q _ hq
      have hne : p₁ ≠ e q := fun he => hq (e.symm_apply_eq.mpr he).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ICO.C6ChoiceCompiler.prepend ((TC.isoChannel U hU).comp (Enc.prod (Channel.idChannel M)))
    (.query b (.stop ((Dec.prod (Channel.idChannel M)).comp (TC.isoChannel Uᴴ hUh))))

theorem liftTagGadget_channel {D d : ℕ} {Tag M : Type} [Fintype Tag] [DecidableEq Tag]
    [Fintype M] [DecidableEq M]
    (Enc : Channel (Fin d) (Fin D × Tag)) (Dec : Channel (Fin D × Tag) (Fin d))
    (b : Bool) (A B : Box D) :
    (liftTagGadget (M := M) Enc Dec b).channel
      (A.prod (Channel.idChannel (Tag × M))) (B.prod (Channel.idChannel (Tag × M))) =
      (Dec.comp (((if b then B else A).prod (Channel.idChannel Tag)).comp Enc)).prod
        (Channel.idChannel M) := by
  let X : Box D := if b then B else A
  let e : (Fin D × Tag) × M ≃ Fin D × (Tag × M) := Equiv.prodAssoc (Fin D) Tag M
  let U : Matrix (Fin D × (Tag × M)) ((Fin D × Tag) × M) ℂ :=
    Matrix.of fun p q => if p = e q then 1 else 0
  have hconj : ∀ (K : CMatrix (Fin D)),
      Uᴴ * (K ⊗ₖ (1 : CMatrix (Tag × M))) * U = (K ⊗ₖ (1 : CMatrix Tag)) ⊗ₖ (1 : CMatrix M) := by
    intro K
    ext ⟨⟨x₁, t₁⟩, m₁⟩ ⟨⟨x₂, t₂⟩, m₂⟩
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single t₂]
      · rw [Finset.sum_eq_single m₂]
        · simp only [e, Equiv.prodAssoc_apply, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single x₁]
          · rw [Finset.sum_eq_single t₁]
            · rw [Finset.sum_eq_single m₁]
              · by_cases ht : t₁ = t₂ <;> by_cases hm : m₁ = m₂ <;> simp [ht, hm]
              · intro m' _ hm'; simp [hm']
              · intro h; exact (h (Finset.mem_univ m₁)).elim
            · intro t' _ ht'
              exact Finset.sum_eq_zero fun m' _ => by simp [ht']
            · intro h; exact (h (Finset.mem_univ t₁)).elim
          · intro x' _ hx'
            exact Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun m' _ => by
              simp [hx']
          · intro h; exact (h (Finset.mem_univ x₁)).elim
        · intro m' _ hm'; simp [e, hm']
        · intro h; exact (h (Finset.mem_univ m₂)).elim
      · intro t' _ ht'
        exact Finset.sum_eq_zero fun m' _ => by simp [e, ht']
      · intro h; exact (h (Finset.mem_univ t₂)).elim
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun m' _ => by simp [e, hx']
    · intro h; exact (h (Finset.mem_univ x₂)).elim
  rw [liftTagGadget, TC.tree_prepend_channel, TC.tree_query_channel, TC.tree_stop_channel]
  have hU : Uᴴ * U = 1 := by
    ext q₁ q₂
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e q₁)]
    · by_cases h : q₁ = q₂
      · subst h; simp
      · have hne : e q₁ ≠ e q₂ := fun he => h (e.injective he)
        simp [h, hne]
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU' : Uᴴᴴ * Uᴴ = 1 := by
    ext p₁ p₂
    simp only [U, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm p₁)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases h : p₁ = p₂
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro q _ hq
      have hne : p₁ ≠ e q := fun he => hq (e.symm_apply_eq.mpr he).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmid :
      ((TC.isoChannel Uᴴ hU').comp
        ((if b then B.prod (Channel.idChannel (Tag × M)) else
            A.prod (Channel.idChannel (Tag × M))).comp
          (TC.isoChannel U hU))) =
      (X.prod (Channel.idChannel Tag)).prod (Channel.idChannel M) := by
    have hif : (if b then B.prod (Channel.idChannel (Tag × M))
        else A.prod (Channel.idChannel (Tag × M))) = X.prod (Channel.idChannel (Tag × M)) := by
      cases b <;> rfl
    rw [hif]
    refine TC.channel_ext ?_
    have h1 : ((X.prod (Channel.idChannel (Tag × M))).comp (TC.isoChannel U hU)).map =
        MatrixMap.ofKraus (fun k => (X.kraus k ⊗ₖ (1 : CMatrix (Tag × M))) * U) :=
      TC.comp_isoChannel_map (TC.prod_id_map_ofKraus (Tag × M) X.map_eq_ofKraus) U hU
    have h2 : ((TC.isoChannel Uᴴ hU').comp
        ((X.prod (Channel.idChannel (Tag × M))).comp (TC.isoChannel U hU))).map =
        MatrixMap.ofKraus (fun k => Uᴴ * ((X.kraus k ⊗ₖ (1 : CMatrix (Tag × M))) * U)) :=
      TC.isoChannel_comp_map h1 Uᴴ hU'
    rw [h2, TC.prod_id_map_ofKraus M (TC.prod_id_map_ofKraus Tag X.map_eq_ofKraus)]
    congr 1
    funext k
    rw [← Matrix.mul_assoc, hconj (X.kraus k)]
  rw [TC.prod_comp_id, TC.prod_comp_id, ← hmid]
  rfl

theorem boxCalls_liftTagGadget_le {D d : ℕ} {Tag M : Type} [Fintype Tag] [DecidableEq Tag]
    [Fintype M] [DecidableEq M]
    (Enc : Channel (Fin d) (Fin D × Tag)) (Dec : Channel (Fin D × Tag) (Fin d))
    (b b' : Bool) :
    TC.boxCalls b' (liftTagGadget (M := M) Enc Dec b) ≤ if b = b' then 1 else 0 := by
  unfold liftTagGadget
  refine (TC.boxCalls_prepend_le b' _ _).trans ?_
  rw [TC.boxCalls_query, TC.boxCalls_stop, Nat.add_zero]

end GeneralTools

/-! ## Section 2: Sector projections, explicit `incoming` Kraus family, and switch splitting -/

section SectorsAndSwitch

variable {k D : ℕ}

@[simp] theorem liveProj_mul_pathProj_bot (S : TC.Sectors k D) :
    liveProj S * S.pathProj .bot = 0 := liveProj_mul_bot S

@[simp] theorem pathProj_bot_mul_liveProj (S : TC.Sectors k D) :
    S.pathProj .bot * liveProj S = 0 := bot_mul_liveProj S

@[simp] theorem liveProj_mul_unusedProj (S : TC.Sectors k D) :
    liveProj S * S.unusedProj = 0 := liveProj_mul_unused S

@[simp] theorem unusedProj_mul_liveProj (S : TC.Sectors k D) :
    S.unusedProj * liveProj S = 0 := unused_mul_liveProj S

theorem liveProj_apply (S : TC.Sectors k D) (i j : Fin D) :
    liveProj S i j = if i = j ∧ (S.path i = some .zero ∨ S.path i = some .one) then 1 else 0 := by
  simp only [liveProj, Matrix.add_apply, S.pathProj_apply]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩
  · by_cases hij : S.lvl x h u = j
    · subst hij; cases x <;> simp
    · cases x <;> simp [hij]
  · simp

/-- `S.pathProj x` written as a sum of diagonal `Matrix.single`s over `(h, u)`. -/
theorem pathProj_eq_sum_single (S : TC.Sectors k D) (x : TC.Path) :
    S.pathProj x = ∑ h : Fin 2, ∑ u : TC.Dat k,
      Matrix.single (S.lvl x h u) (S.lvl x h u) (1 : ℂ) := by
  ext i j
  rw [S.pathProj_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rcases S.lvl_or_unusedLvl i with ⟨y, h, u, rfl⟩ | ⟨a, rfl⟩
  · by_cases hy : y = x
    · subst hy
      rw [Finset.sum_eq_single h]
      · rw [Finset.sum_eq_single u]
        · by_cases hij : S.lvl y h u = j
          · subst hij; simp
          · simp [hij]
        · intro u' _ hu'; simp [hu']
        · intro hh; exact (hh (Finset.mem_univ u)).elim
      · intro h' _ hh'
        exact Finset.sum_eq_zero fun u' _ => by simp [hh']
      · intro hh; exact (hh (Finset.mem_univ h)).elim
    · simp only [TC.Sectors.path_lvl, Option.some.injEq, hy, and_false, ↓reduceIte]
      exact (Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun u' _ => by
        simp [Ne.symm hy]).symm
  · simp

/-- `S.unusedProj` written as a sum of diagonal `Matrix.single`s over unused levels. -/
theorem unusedProj_eq_sum_single (S : TC.Sectors k D) :
    S.unusedProj = ∑ j : Fin (D - 6 * 2 ^ k),
      Matrix.single (S.unusedLvl j) (S.unusedLvl j) (1 : ℂ) := by
  ext i i'
  rw [S.unusedProj_apply, Matrix.sum_apply]
  simp only [Matrix.single_apply]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩
  · simp
  · rw [Finset.sum_eq_single a]
    · by_cases hi : S.unusedLvl a = i'
      · subst hi; simp
      · simp [hi]
    · intro b _ hb; simp [hb]
    · intro hh; exact (hh (Finset.mem_univ a)).elim

/-- Trace of `Π_⊥ X Π_⊥` equals the sum of diagonal entries on path `⊥`. -/
theorem trace_bot_conj (S : TC.Sectors k D) (X : CMatrix (Fin D)) :
    (S.pathProj .bot * X * S.pathProj .bot).trace =
      ∑ h : Fin 2, ∑ u : TC.Dat k, X (S.lvl .bot h u) (S.lvl .bot h u) := by
  rw [Matrix.trace, S.sum_eq]
  have hcore : ∀ (x : TC.Path) (h : Fin 2) (u : TC.Dat k),
      (S.pathProj .bot * X * S.pathProj .bot) (S.lvl x h u) (S.lvl x h u) =
        if x = .bot then X (S.lvl .bot h u) (S.lvl .bot h u) else 0 := by
    intro x h u
    rw [Matrix.mul_apply, Finset.sum_eq_single (S.lvl x h u)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (S.lvl x h u)]
      · cases x <;> simp [S.pathProj_apply]
      · intro y _ hy; simp [S.pathProj_apply, Ne.symm hy]
      · intro hh; exact (hh (Finset.mem_univ _)).elim
    · intro y _ hy; simp [S.pathProj_apply, hy]
    · intro hh; exact (hh (Finset.mem_univ _)).elim
  have hun : ∀ j, (S.pathProj .bot * X * S.pathProj .bot) (S.unusedLvl j) (S.unusedLvl j) = 0 := by
    intro j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [S.pathProj_apply]
    split_ifs with h
    · rcases h with ⟨rfl, hbot⟩
      simp at hbot
    · rw [mul_zero]
  simp_rw [Matrix.diag_apply, hcore, hun, Finset.sum_const_zero, add_zero, TC.Path.sum_univ]
  simp

/-- Index type for an explicit Kraus decomposition of `incoming S π`. -/
abbrev IncomingIdx (k : ℕ) :=
  Option (Bool × (Fin 2 × TC.Dat k) × (Fin 2 × TC.Dat k))

/-- Explicit Kraus operators for `incoming S π`, all right-supported on `Π_⊥`. -/
def incomingKraus (S : TC.Sectors k D) (π : FlagPolicy) :
    IncomingIdx k → CMatrix (Fin D)
  | none => match π with
    | .pass => S.pathProj .bot
    | .fromZero _ _ => 0
    | .fromOne _ _ => 0
  | some (isBot, (h, u), (h', u')) => match π with
    | .pass => 0
    | .fromZero a _ =>
      let dest : TC.Path := if isBot then .bot else .one
      let c : ℂ := ((Real.sqrt (if isBot then 1 - a else a) : ℝ) : ℂ) * LC.amp2 k
      c • Matrix.single (S.lvl dest h u) (S.lvl .bot h' u') (1 : ℂ)
    | .fromOne a _ =>
      let dest : TC.Path := if isBot then .bot else .zero
      let c : ℂ := ((Real.sqrt (if isBot then 1 - a else a) : ℝ) : ℂ) * LC.amp2 k
      c • Matrix.single (S.lvl dest h u) (S.lvl .bot h' u') (1 : ℂ)

private theorem amp2_mul_star (k : ℕ) : LC.amp2 k * star (LC.amp2 k) = (2 * (2 : ℂ) ^ k)⁻¹ := by
  have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
  rw [LC.amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast
  rfl

private theorem star_amp2_mul (k : ℕ) : star (LC.amp2 k) * LC.amp2 k = (2 * (2 : ℂ) ^ k)⁻¹ := by
  rw [mul_comm, amp2_mul_star]

theorem incomingKraus_mul_pathProj_bot (S : TC.Sectors k D) (π : FlagPolicy)
    (m : IncomingIdx k) :
    incomingKraus S π m * S.pathProj .bot = incomingKraus S π m := by
  have hsing : ∀ (y : Fin D) (h' : Fin 2) (u' : TC.Dat k),
      Matrix.single y (S.lvl .bot h' u') (1 : ℂ) * S.pathProj .bot =
        Matrix.single y (S.lvl .bot h' u') (1 : ℂ) := by
    intro y h' u'
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (S.lvl .bot h' u')]
    · simp only [Matrix.single_apply, S.pathProj_apply, TC.Sectors.path_lvl, and_true]
      by_cases h1 : y = i <;> by_cases h2 : S.lvl .bot h' u' = j <;> simp [h1, h2]
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  cases m with
  | none => cases π <;> simp [incomingKraus]
  | some p =>
    rcases p with ⟨isBot, ⟨h, u⟩, ⟨h', u'⟩⟩
    cases π <;> simp only [incomingKraus, Matrix.zero_mul, Matrix.smul_mul, hsing]

theorem incomingKraus_mul_liveProj (S : TC.Sectors k D) (π : FlagPolicy) (m : IncomingIdx k) :
    incomingKraus S π m * liveProj S = 0 := by
  rw [← incomingKraus_mul_pathProj_bot S π m, Matrix.mul_assoc, pathProj_bot_mul_liveProj,
    Matrix.mul_zero]

theorem incomingKraus_mul_unusedProj (S : TC.Sectors k D) (π : FlagPolicy) (m : IncomingIdx k) :
    incomingKraus S π m * S.unusedProj = 0 := by
  rw [← incomingKraus_mul_pathProj_bot S π m, Matrix.mul_assoc, S.pathProj_mul_unusedProj,
    Matrix.mul_zero]

theorem sum_incomingKraus_adj_mul (S : TC.Sectors k D) (π : FlagPolicy) :
    ∑ m, (incomingKraus S π m)ᴴ * incomingKraus S π m = S.pathProj .bot := by
  rw [Fintype.sum_option]
  have haux : ∀ (dest : TC.Path) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1),
      ∑ p : Bool × (Fin 2 × TC.Dat k) × (Fin 2 × TC.Dat k),
        ((((Real.sqrt (if p.1 then 1 - a else a) : ℝ) : ℂ) * LC.amp2 k) •
          Matrix.single (S.lvl (if p.1 then .bot else dest) p.2.1.1 p.2.1.2)
            (S.lvl .bot p.2.2.1 p.2.2.2) (1 : ℂ))ᴴ *
        ((((Real.sqrt (if p.1 then 1 - a else a) : ℝ) : ℂ) * LC.amp2 k) •
          Matrix.single (S.lvl (if p.1 then .bot else dest) p.2.1.1 p.2.1.2)
            (S.lvl .bot p.2.2.1 p.2.2.2) (1 : ℂ)) = S.pathProj .bot := by
    intro dest a ha
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hbranch : ∀ (q : ℝ) (hq : 0 ≤ q) (d' : TC.Path),
        ∑ p : (Fin 2 × TC.Dat k) × (Fin 2 × TC.Dat k),
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ))ᴴ *
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ)) =
          (q : ℂ) • S.pathProj .bot := by
      intro q hq d'
      have hterm : ∀ (p : (Fin 2 × TC.Dat k) × (Fin 2 × TC.Dat k)),
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ))ᴴ *
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ)) =
          ((q : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) •
            Matrix.single (S.lvl .bot p.2.1 p.2.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ) := by
        intro p
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.single_mul_single_same, mul_one]
        congr 1
        have hsr : star ((Real.sqrt q : ℝ) : ℂ) = (Real.sqrt q : ℂ) := Complex.conj_ofReal _
        rw [star_mul', hsr]
        calc (Real.sqrt q : ℂ) * star (LC.amp2 k) * ((Real.sqrt q : ℂ) * LC.amp2 k)
            = ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) * (star (LC.amp2 k) * LC.amp2 k) := by ring
          _ = (q : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹ := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq, star_amp2_mul]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.smul_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, TC.card_dat,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have h2ne : (2 * (2 : ℂ) ^ k) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero k two_ne_zero)
      have hc : ((q : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹) * ((2 * 2 ^ k : ℕ) : ℂ) = (q : ℂ) := by
        push_cast
        field_simp [h2ne]
      rw [hc, Fintype.sum_prod_type, ← pathProj_eq_sum_single]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hbranch (1 - a) (sub_nonneg.mpr ha.2) .bot, hbranch a ha.1 dest, ← add_smul,
      ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
  cases π with
  | pass => simp [incomingKraus]
  | fromZero a ha =>
    simp only [incomingKraus, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add]
    exact haux .one a ha
  | fromOne a ha =>
    simp only [incomingKraus, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add]
    exact haux .zero a ha

theorem ofKraus_incomingKraus (S : TC.Sectors k D) (π : FlagPolicy) (X : CMatrix (Fin D)) :
    MatrixMap.ofKraus (incomingKraus S π) X = incoming S π X := by
  rw [TC.ofKraus_apply, Fintype.sum_option]
  have haux : ∀ (dest : TC.Path) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1),
      ∑ p : Bool × (Fin 2 × TC.Dat k) × (Fin 2 × TC.Dat k),
        ((((Real.sqrt (if p.1 then 1 - a else a) : ℝ) : ℂ) * LC.amp2 k) •
          Matrix.single (S.lvl (if p.1 then .bot else dest) p.2.1.1 p.2.1.2)
            (S.lvl .bot p.2.2.1 p.2.2.2) (1 : ℂ)) * X *
        ((((Real.sqrt (if p.1 then 1 - a else a) : ℝ) : ℂ) * LC.amp2 k) •
          Matrix.single (S.lvl (if p.1 then .bot else dest) p.2.1.1 p.2.1.2)
            (S.lvl .bot p.2.2.1 p.2.2.2) (1 : ℂ))ᴴ =
      ((S.pathProj .bot * X * S.pathProj .bot).trace / (2 * (2 : ℂ) ^ k)) •
        ((a : ℂ) • S.pathProj dest + ((1 - a : ℝ) : ℂ) • S.pathProj .bot) := by
    intro dest a ha
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hbranch : ∀ (q : ℝ) (hq : 0 ≤ q) (d' : TC.Path),
        ∑ p : (Fin 2 × TC.Dat k) × (Fin 2 × TC.Dat k),
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ)) * X *
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ))ᴴ =
          (((S.pathProj .bot * X * S.pathProj .bot).trace / (2 * (2 : ℂ) ^ k)) * (q : ℂ)) •
            S.pathProj d' := by
      intro q hq d'
      have hterm : ∀ (p : (Fin 2 × TC.Dat k) × (Fin 2 × TC.Dat k)),
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ)) * X *
          ((((Real.sqrt q : ℝ) : ℂ) * LC.amp2 k) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ))ᴴ =
          ((q : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹ * X (S.lvl .bot p.2.1 p.2.2) (S.lvl .bot p.2.1 p.2.2)) •
            Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl d' p.1.1 p.1.2) (1 : ℂ) := by
        intro p
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hmat : Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl .bot p.2.1 p.2.2) (1 : ℂ) * X *
            Matrix.single (S.lvl .bot p.2.1 p.2.2) (S.lvl d' p.1.1 p.1.2) (1 : ℂ) =
            X (S.lvl .bot p.2.1 p.2.2) (S.lvl .bot p.2.1 p.2.2) •
              Matrix.single (S.lvl d' p.1.1 p.1.2) (S.lvl d' p.1.1 p.1.2) (1 : ℂ) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single (S.lvl .bot p.2.1 p.2.2)]
          · rw [Finset.sum_eq_single (S.lvl .bot p.2.1 p.2.2)]
            · by_cases hi : S.lvl d' p.1.1 p.1.2 = i <;> by_cases hj : S.lvl d' p.1.1 p.1.2 = j <;>
                simp [hi, hj]
            · intro y _ hy; simp [Ne.symm hy]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hmat, smul_smul]
        congr 1
        have hsr : star ((Real.sqrt q : ℝ) : ℂ) = (Real.sqrt q : ℂ) := Complex.conj_ofReal _
        rw [star_mul', hsr]
        calc (Real.sqrt q : ℂ) * LC.amp2 k * ((Real.sqrt q : ℂ) * star (LC.amp2 k)) *
              X (S.lvl .bot p.2.1 p.2.2) (S.lvl .bot p.2.1 p.2.2)
            = ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) * (LC.amp2 k * star (LC.amp2 k)) *
              X (S.lvl .bot p.2.1 p.2.2) (S.lvl .bot p.2.1 p.2.2) := by ring
          _ = (q : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹ *
              X (S.lvl .bot p.2.1 p.2.2) (S.lvl .bot p.2.1 p.2.2) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq, amp2_mul_star]
      simp_rw [hterm, Fintype.sum_prod_type]
      simp_rw [← Finset.sum_smul, ← Finset.mul_sum, ← trace_bot_conj S X, ← Finset.smul_sum,
        ← pathProj_eq_sum_single S d']
      congr 1
      ring
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hbranch (1 - a) (sub_nonneg.mpr ha.2) .bot, hbranch a ha.1 dest, smul_add, smul_smul,
      smul_smul, add_comm]
  cases π with
  | pass => simp [incomingKraus, incoming]
  | fromZero a ha =>
    simp only [incomingKraus, Matrix.zero_mul, zero_add, incoming]
    exact haux .one a ha
  | fromOne a ha =>
    simp only [incomingKraus, Matrix.zero_mul, zero_add, incoming]
    exact haux .zero a ha

/-- The 3 sector projectors on `Fin D`: `0 = live`, `1 = bot`, `2 = unused`. -/
def sectorProj (S : TC.Sectors k D) : Fin 3 → CMatrix (Fin D)
  | 0 => liveProj S
  | 1 => S.pathProj .bot
  | 2 => S.unusedProj

/-- The 3-outcome projective instrument on `ControlTarget D = Fin 2 × Fin D` splitting
`live`, `bot`, and `unused`. -/
def sectorSplitInstr (S : TC.Sectors k D) :
    ICO.InstrumentCompression.Instrument (ControlTarget D) (ControlTarget D) (Fin 3) where
  op i := (1 : CMatrix (Fin 2)) ⊗ₖ sectorProj S i
  complete := by
    rw [Fin.sum_univ_three]
    simp only [sectorProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      conjTranspose_liveProj, TC.Sectors.conjTranspose_pathProj,
      TC.Sectors.conjTranspose_unusedProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      liveProj_mul_self, TC.Sectors.pathProj_mul_pathProj_self,
      TC.Sectors.unusedProj_mul_unusedProj]
    rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, liveProj_add_bot_add_unused,
      Matrix.one_kronecker_one]

/-- Block-diagonal switch splitting lemma for the high family (and any boxes with sector-aligned
`B` and orthogonal `bot`/`unused` labels on `oldA`). -/
theorem channelSwitch_high_split (S : TC.Sectors k D)
    {IA IB : Type} [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]
    (oldA newA B : Box D) (KA : IA → CMatrix (Fin D)) (KB : IB → CMatrix (Fin D))
    (hKA : oldA.map = MatrixMap.ofKraus KA) (hKB : B.map = MatrixMap.ofKraus KB)
    (π : FlagPolicy)
    (hnew : ∀ X, newA.map X = oldA.map (liveProj S * X * liveProj S) + incoming S π X +
      S.unusedProj * X * S.unusedProj)
    (cBot cUn : IA → ℂ) (dBot dUn : IB → ℂ)
    (hAcBot : ∀ i, KA i * S.pathProj .bot = cBot i • S.pathProj .bot)
    (hAcUn : ∀ i, KA i * S.unusedProj = cUn i • S.unusedProj)
    (hAsumBot : ∑ i, cBot i * star (cBot i) = 1)
    (hAsumUn : ∑ i, cUn i * star (cUn i) = 1)
    (hAbotLive : ∀ i, cBot i ≠ 0 → KA i * liveProj S = 0 ∧ S.pathProj .bot * KA i = KA i)
    (hAunLive : ∀ i, cUn i ≠ 0 → KA i * liveProj S = 0 ∧ S.unusedProj * KA i = KA i)
    (hBdBot : ∀ j, KB j * S.pathProj .bot = dBot j • S.pathProj .bot)
    (hBdUn : ∀ j, KB j * S.unusedProj = dUn j • S.unusedProj)
    (hBsumBot : ∑ j, dBot j * star (dBot j) = 1)
    (hBsumUn : ∑ j, dUn j * star (dUn j) = 1)
    (hBdisj : ∀ j, dBot j * star (dUn j) = 0)
    (hBcommLive : ∀ j, KB j * liveProj S = liveProj S * KB j)
    (hBbotLive : ∀ j, dBot j ≠ 0 → KB j * liveProj S = 0)
    (hBunLive : ∀ j, dUn j ≠ 0 → KB j * liveProj S = 0) :
    channelSwitch oldA B =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![channelSwitch newA B, Channel.idChannel _, Channel.idChannel _] := by
  classical
  let KA_new : IA ⊕ (IncomingIdx k ⊕ Unit) → CMatrix (Fin D) :=
    Sum.elim (fun i => KA i * liveProj S)
      (Sum.elim (incomingKraus S π) (fun _ => S.unusedProj))
  have hKA_new : newA.map = MatrixMap.ofKraus KA_new := by
    refine LinearMap.ext fun X => ?_
    rw [hnew X, hKA, TC.ofKraus_apply, TC.ofKraus_apply, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [KA_new, Sum.elim_inl, Sum.elim_inr, ← ofKraus_incomingKraus S π X,
      TC.ofKraus_apply, TC.Sectors.conjTranspose_unusedProj]
    rw [← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_mul, conjTranspose_liveProj]
    simp only [Matrix.mul_assoc]
  let P0 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ liveProj S
  let P1 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot
  let P2 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj
  have hPsum : P0 + P1 + P2 = 1 := by
    simp only [P0, P1, P2, ← Matrix.kronecker_add, liveProj_add_bot_add_unused,
      Matrix.one_kronecker_one]
  have hsw_mul : ∀ (A M : CMatrix (Fin D)) (Q : CMatrix (Fin D)),
      switchKrausFull A M * ((1 : CMatrix (Fin 2)) ⊗ₖ Q) =
        switchKrausFull (A) (M) * ((1 : CMatrix (Fin 2)) ⊗ₖ Q) := fun _ _ _ => rfl
  have hsw_kron : ∀ (A M Q : CMatrix (Fin D)),
      switchKrausFull A M * ((1 : CMatrix (Fin 2)) ⊗ₖ Q) =
        Matrix.of fun p q =>
          if p.1 = q.1 then
            if p.1 = 0 then (M * A * Q) p.2 q.2 else (A * M * Q) p.2 q.2
          else 0 := by
    intro A M Q
    ext ⟨c, x⟩ ⟨c', y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases c <;> fin_cases c' <;>
      simp [switchKrausFull, Matrix.kroneckerMap_apply, Matrix.mul_apply]
  have hsw_P1 : ∀ i j,
      switchKrausFull (KA i) (KB j) * P1 = (cBot i * dBot j) • P1 := by
    intro i j
    rw [hsw_kron]
    ext ⟨c, x⟩ ⟨c', y⟩
    have h1 : KB j * KA i * S.pathProj .bot = (cBot i * dBot j) • S.pathProj .bot := by
      rw [Matrix.mul_assoc, hAcBot i, Matrix.mul_smul, hBdBot j, smul_smul, mul_comm]
    have h2 : KA i * KB j * S.pathProj .bot = (cBot i * dBot j) • S.pathProj .bot := by
      rw [Matrix.mul_assoc, hBdBot j, Matrix.mul_smul, hAcBot i, smul_smul, mul_comm]
    rw [h1, h2]
    fin_cases c <;> fin_cases c' <;> simp [P1, Matrix.kroneckerMap_apply]
  have hsw_P2 : ∀ i j,
      switchKrausFull (KA i) (KB j) * P2 = (cUn i * dUn j) • P2 := by
    intro i j
    rw [hsw_kron]
    ext ⟨c, x⟩ ⟨c', y⟩
    have h1 : KB j * KA i * S.unusedProj = (cUn i * dUn j) • S.unusedProj := by
      rw [Matrix.mul_assoc, hAcUn i, Matrix.mul_smul, hBdUn j, smul_smul, mul_comm]
    have h2 : KA i * KB j * S.unusedProj = (cUn i * dUn j) • S.unusedProj := by
      rw [Matrix.mul_assoc, hBdUn j, Matrix.mul_smul, hAcUn i, smul_smul, mul_comm]
    rw [h1, h2]
    fin_cases c <;> fin_cases c' <;> simp [P2, Matrix.kroneckerMap_apply]
  have hsw_P0_bot_zero : ∀ i j, cBot i ≠ 0 → dBot j ≠ 0 →
      switchKrausFull (KA i) (KB j) * P0 = 0 := by
    intro i j hci hdj
    rw [hsw_kron]
    have h1 : KB j * KA i * liveProj S = 0 := by
      rw [Matrix.mul_assoc, (hAbotLive i hci).1, Matrix.mul_zero]
    have h2 : KA i * KB j * liveProj S = 0 := by
      rw [Matrix.mul_assoc, hBbotLive j hdj, Matrix.mul_zero]
    ext ⟨c, x⟩ ⟨c', y⟩
    rw [h1, h2]
    fin_cases c <;> fin_cases c' <;> simp
  have hsw_P0_un_zero : ∀ i j, cUn i ≠ 0 → dUn j ≠ 0 →
      switchKrausFull (KA i) (KB j) * P0 = 0 := by
    intro i j hci hdj
    rw [hsw_kron]
    have h1 : KB j * KA i * liveProj S = 0 := by
      rw [Matrix.mul_assoc, (hAunLive i hci).1, Matrix.mul_zero]
    have h2 : KA i * KB j * liveProj S = 0 := by
      rw [Matrix.mul_assoc, hBunLive j hdj, Matrix.mul_zero]
    ext ⟨c, x⟩ ⟨c', y⟩
    rw [h1, h2]
    fin_cases c <;> fin_cases c' <;> simp
  -- Compare `SW[newA, B]` and `SW[oldA, B]` on `P0 X P0`.
  have hlive_eq : ∀ X : CMatrix (ControlTarget D),
      (channelSwitch newA B).map (P0 * X * P0) =
        (channelSwitch oldA B).map (P0 * X * P0) := by
    intro X
    rw [switch_eq_of_representatives newA B KA_new KB hKA_new hKB,
      switch_eq_of_representatives oldA B KA KB hKA hKB,
      LC.fullSwitchChannel_map, LC.fullSwitchChannel_map, TC.ofKraus_apply, TC.ofKraus_apply,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit)]
    have hP0h : P0ᴴ = P0 := by simp [P0, Matrix.conjTranspose_kronecker]
    have hreg : ∀ (A M : CMatrix (Fin D)),
        switchKrausFull A M * (P0 * X * P0) * (switchKrausFull A M)ᴴ =
          (switchKrausFull A M * P0) * X * (switchKrausFull A M * P0)ᴴ := by
      intro A M
      rw [Matrix.conjTranspose_mul, hP0h]
      simp only [Matrix.mul_assoc]
    have hinl : ∀ (i : IA) (j : IB),
        switchKrausFull (KA_new (Sum.inl i)) (KB j) * P0 = switchKrausFull (KA i) (KB j) * P0 := by
      intro i j
      rw [hsw_kron, hsw_kron]
      have h1 : KB j * (KA i * liveProj S) * liveProj S = KB j * KA i * liveProj S := by
        simp only [Matrix.mul_assoc, liveProj_mul_self]
      have h2 : KA i * liveProj S * KB j * liveProj S = KA i * KB j * liveProj S := by
        rw [Matrix.mul_assoc (KA i), ← hBcommLive j, Matrix.mul_assoc, Matrix.mul_assoc,
          liveProj_mul_self, ← Matrix.mul_assoc]
      ext ⟨c, x⟩ ⟨c', y⟩
      simp only [KA_new, Sum.elim_inl, h1, h2]
    have hinc0 : ∀ (m : IncomingIdx k) (j : IB),
        switchKrausFull (incomingKraus S π m) (KB j) * P0 = 0 := by
      intro m j
      rw [hsw_kron]
      have h1 : KB j * incomingKraus S π m * liveProj S = 0 := by
        rw [Matrix.mul_assoc, incomingKraus_mul_liveProj, Matrix.mul_zero]
      have h2 : incomingKraus S π m * KB j * liveProj S = 0 := by
        rw [Matrix.mul_assoc, hBcommLive j, ← Matrix.mul_assoc, incomingKraus_mul_liveProj,
          Matrix.zero_mul]
      ext ⟨c, x⟩ ⟨c', y⟩
      rw [h1, h2]
      fin_cases c <;> fin_cases c' <;> simp
    have hun0 : ∀ j : IB, switchKrausFull S.unusedProj (KB j) * P0 = 0 := by
      intro j
      rw [hsw_kron]
      have h1 : KB j * S.unusedProj * liveProj S = 0 := by
        rw [Matrix.mul_assoc, unusedProj_mul_liveProj, Matrix.mul_zero]
      have h2 : S.unusedProj * KB j * liveProj S = 0 := by
        rw [Matrix.mul_assoc, hBcommLive j, ← Matrix.mul_assoc, unusedProj_mul_liveProj,
          Matrix.zero_mul]
      ext ⟨c, x⟩ ⟨c', y⟩
      rw [h1, h2]
      fin_cases c <;> fin_cases c' <;> simp
    simp_rw [hreg]
    have hz1 : ∑ m : IncomingIdx k, ∑ j : IB,
        (switchKrausFull (KA_new (Sum.inr (Sum.inl m))) (KB j) * P0) * X *
          (switchKrausFull (KA_new (Sum.inr (Sum.inl m))) (KB j) * P0)ᴴ = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => by
        simp [KA_new, hinc0 m j]
    have hz2 : ∑ j : IB,
        (switchKrausFull (KA_new (Sum.inr (Sum.inr ()))) (KB j) * P0) * X *
          (switchKrausFull (KA_new (Sum.inr (Sum.inr ()))) (KB j) * P0)ᴴ = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [KA_new, hun0 j]
    rw [hz1, hz2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hinl i j]
  -- Assemble the full channel equality.
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  change (channelSwitch oldA B).map X =
    ICO.InstrumentCompression.adaptiveMap (sectorSplitInstr S)
      ![channelSwitch newA B, Channel.idChannel _, Channel.idChannel _] X
  rw [ICO.InstrumentCompression.adaptiveMap_apply, Fin.sum_univ_three]
  simp only [sectorSplitInstr, sectorProj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, TC.idChannel_map_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, conjTranspose_liveProj,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj]
  change (channelSwitch oldA B).map X =
    (channelSwitch newA B).map (P0 * X * P0) + P1 * X * P1 + P2 * X * P2
  rw [hlive_eq X, switch_eq_of_representatives oldA B KA KB hKA hKB, LC.fullSwitchChannel_map,
    TC.ofKraus_apply, TC.ofKraus_apply]
  have hXsplit : X = (P0 + P1 + P2) * X * (P0 + P1 + P2) := by
    rw [hPsum, Matrix.one_mul, Matrix.mul_one]
  conv_lhs =>
    arg 2; ext ij
    rw [hXsplit]
  have hP0h : P0ᴴ = P0 := by simp [P0, Matrix.conjTranspose_kronecker]
  have hP1h : P1ᴴ = P1 := by simp [P1, Matrix.conjTranspose_kronecker]
  have hP2h : P2ᴴ = P2 := by simp [P2, Matrix.conjTranspose_kronecker]
  have hterm : ∀ ij : IA × IB,
      switchKrausFull (KA ij.1) (KB ij.2) * ((P0 + P1 + P2) * X * (P0 + P1 + P2)) *
        (switchKrausFull (KA ij.1) (KB ij.2))ᴴ =
      switchKrausFull (KA ij.1) (KB ij.2) * (P0 * X * P0) *
        (switchKrausFull (KA ij.1) (KB ij.2))ᴴ +
      ((cBot ij.1 * star (cBot ij.1)) * (dBot ij.2 * star (dBot ij.2))) • (P1 * X * P1) +
      ((cUn ij.1 * star (cUn ij.1)) * (dUn ij.2 * star (dUn ij.2))) • (P2 * X * P2) := by
    intro ⟨i, j⟩
    let K := switchKrausFull (KA i) (KB j)
    have hfact : K * ((P0 + P1 + P2) * X * (P0 + P1 + P2)) * Kᴴ =
        (K * P0 + K * P1 + K * P2) * X * (K * P0 + K * P1 + K * P2)ᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        hP0h, hP1h, hP2h, Matrix.mul_assoc]
    rw [hfact]
    have hK0 : K * P0 * X * (K * P0)ᴴ = K * (P0 * X * P0) * Kᴴ := by
      rw [Matrix.conjTranspose_mul, hP0h]; simp only [Matrix.mul_assoc]
    have hK1 : K * P1 = (cBot i * dBot j) • P1 := hsw_P1 i j
    have hK2 : K * P2 = (cUn i * dUn j) • P2 := hsw_P2 i j
    have h01 : (K * P0) * X * (K * P1)ᴴ = 0 := by
      by_cases h : cBot i ≠ 0 ∧ dBot j ≠ 0
      · rw [hsw_P0_bot_zero i j h.1 h.2, Matrix.zero_mul, Matrix.zero_mul]
      · rw [hK1]
        have h0 : cBot i * dBot j = 0 := by
          by_cases hc : cBot i = 0
          · simp [hc]
          · have hd : dBot j = 0 := by tauto
            simp [hd]
        simp [h0]
    have h10 : (K * P1) * X * (K * P0)ᴴ = 0 := by
      by_cases h : cBot i ≠ 0 ∧ dBot j ≠ 0
      · rw [hsw_P0_bot_zero i j h.1 h.2, Matrix.conjTranspose_zero, Matrix.mul_zero]
      · rw [hK1]
        have h0 : cBot i * dBot j = 0 := by
          by_cases hc : cBot i = 0
          · simp [hc]
          · have hd : dBot j = 0 := by tauto
            simp [hd]
        simp [h0]
    have h02 : (K * P0) * X * (K * P2)ᴴ = 0 := by
      by_cases h : cUn i ≠ 0 ∧ dUn j ≠ 0
      · rw [hsw_P0_un_zero i j h.1 h.2, Matrix.zero_mul, Matrix.zero_mul]
      · rw [hK2]
        have h0 : cUn i * dUn j = 0 := by
          by_cases hc : cUn i = 0
          · simp [hc]
          · have hd : dUn j = 0 := by tauto
            simp [hd]
        simp [h0]
    have h20 : (K * P2) * X * (K * P0)ᴴ = 0 := by
      by_cases h : cUn i ≠ 0 ∧ dUn j ≠ 0
      · rw [hsw_P0_un_zero i j h.1 h.2, Matrix.conjTranspose_zero, Matrix.mul_zero]
      · rw [hK2]
        have h0 : cUn i * dUn j = 0 := by
          by_cases hc : cUn i = 0
          · simp [hc]
          · have hd : dUn j = 0 := by tauto
            simp [hd]
        simp [h0]
    have h12 : (K * P1) * X * (K * P2)ᴴ = 0 := by
      rw [hK1, hK2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, star_mul']
      have h0 : cBot i * dBot j * (star (cUn i) * star (dUn j)) = 0 := by
        calc cBot i * dBot j * (star (cUn i) * star (dUn j))
            = (cBot i * star (cUn i)) * (dBot j * star (dUn j)) := by ring
          _ = 0 := by rw [hBdisj j, mul_zero]
      rw [h0, zero_smul]
    have h21 : (K * P2) * X * (K * P1)ᴴ = 0 := by
      rw [hK1, hK2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, star_mul']
      have hdisj' : dUn j * star (dBot j) = 0 := by
        have := congrArg star (hBdisj j)
        simpa [star_mul', mul_comm] using this
      have h0 : cUn i * dUn j * (star (cBot i) * star (dBot j)) = 0 := by
        calc cUn i * dUn j * (star (cBot i) * star (dBot j))
            = (cUn i * star (cBot i)) * (dUn j * star (dBot j)) := by ring
          _ = 0 := by rw [hdisj', mul_zero]
      rw [h0, zero_smul]
    have h11 : (K * P1) * X * (K * P1)ᴴ =
        ((cBot i * star (cBot i)) * (dBot j * star (dBot j))) • (P1 * X * P1) := by
      rw [hK1, Matrix.conjTranspose_smul, hP1h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, star_mul']
      congr 1; ring
    have h22 : (K * P2) * X * (K * P2)ᴴ =
        ((cUn i * star (cUn i)) * (dUn j * star (dUn j))) • (P2 * X * P2) := by
      rw [hK2, Matrix.conjTranspose_smul, hP2h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, star_mul']
      congr 1; ring
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, h01, h10, h02, h20, h12,
      h21, hK0, h11, h22, add_zero, zero_add]
    rfl
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hs1 : ∑ ij : IA × IB, (cBot ij.1 * star (cBot ij.1)) * (dBot ij.2 * star (dBot ij.2)) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hBsumBot, mul_one]
    exact hAsumBot
  have hs2 : ∑ ij : IA × IB, (cUn ij.1 * star (cUn ij.1)) * (dUn ij.2 * star (dUn ij.2)) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hBsumUn, mul_one]
    exact hAsumUn
  rw [hs1, hs2, one_smul, one_smul]

end SectorsAndSwitch

/-! ## Section 3: Exact `6n` High-family 1-call reduction (`high_full_reduction`) -/

section HighReduction

variable {k D : ℕ}

/-- The old high box `A` as a `Box D`. -/
def oldHighA (S : TC.Sectors k D) {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : Box D :=
  krausChannel (TC.krausOf (LC.boxA2 S p τ H Y θ)) (LC.boxA2_complete S hp hτ H Y θ)

/-- The old high box `B` as a `Box D`. -/
def oldHighB (S : TC.Sectors k D) (θ : LC.Theta2 k) : Box D :=
  krausChannel (TC.krausOf (LC.boxB2 S θ)) (LC.boxB2_complete S θ)

/-- The old high mixture `(A + p A') / (1 + p)` as a `Box D`. -/
def oldMixHighA (S : TC.Sectors k D) {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : Box D :=
  krausChannel (TC.krausOf (LC.mixA2 S p τ H Y θ))
    (TC.krausOf_complete (LC.mixA2_iso S hp hτ H Y θ))

/-- Pullback of `Π_⊥` through `boxA2`: `Tr(Π_⊥ A(|0,0,0⟩⟨0,0,0|)) = p`. -/
theorem trace_bot_oldHighA_single (S : TC.Sectors k D) {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    (S.pathProj .bot *
      (oldHighA S hp hτ H Y θ).map (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1)).trace =
      (p : ℂ) := by
  have hmul_bot : ∀ l : LC.Lab2 k,
      S.pathProj .bot * TC.krausOf (LC.boxA2 S p τ H Y θ) l =
        if l.isMark = true then TC.krausOf (LC.boxA2 S p τ H Y θ) l
        else if l = .bot then S.pathProj .bot else 0 := by
    have hbranch : ∀ b : LC.Lab2 k,
        S.pathProj .bot * LC.branchA2 S p θ b =
          match b with
          | .mark _ _ _ => LC.branchA2 S p θ b
          | .bot => S.pathProj .bot
          | _ => 0 := by
      have hfw : ∀ (x y : TC.Path) (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k),
          S.pathProj .bot * LC.flipWire S x y f R G a b =
            if y = .bot then LC.flipWire S x y f R G a b else 0 := by
        intro x y f R G a b
        rw [TC.Sectors.pathProj, LC.flipWire, Finset.mul_sum]
        split_ifs with hy
        · subst hy
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, one_mul, Matrix.one_mul,
            Matrix.one_mul]
        · refine Finset.sum_eq_zero fun h _ => ?_
          rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hy),
            TC.Sectors.coreOp_zero_left]
      intro b
      cases b with
      | ord f u v =>
        simp [LC.branchA2, Matrix.mul_add, hfw]
      | mark f u v =>
        simp [LC.branchA2, hfw]
      | bot => simp [LC.branchA2]
      | unused => simp [LC.branchA2]
    intro l
    cases l with
    | mark f u v =>
      simp only [LC.Lab2.isMark, ↓reduceIte]
      rw [LC.krausOf_boxA2_mark, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Matrix.mul_smul, hbranch]
    | ord f u v =>
      rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, hbranch]
      simp [LC.Lab2.isMark]
    | bot =>
      rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, hbranch]
      simp [LC.Lab2.isMark]
    | unused =>
      rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, hbranch]
      simp [LC.Lab2.isMark]
  let d₀ := S.lvl .zero 0 0
  have hsum : ∑ l : LC.Lab2 k,
      (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * S.pathProj .bot *
        TC.krausOf (LC.boxA2 S p τ H Y θ) l =
      (p : ℂ) • S.pathProj .zero + S.pathProj .bot := by
    have hmark := LC.boxA2_markProj S hp.1 hτ H Y θ
    have h1 : (LC.boxA2 S p τ H Y θ)ᴴ * ((1 : CMatrix (Fin D)) ⊗ₖ LC.markProj k) *
        LC.boxA2 S p τ H Y θ =
        ∑ l : LC.Lab2 k, if l.isMark = true then
          (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * TC.krausOf (LC.boxA2 S p τ H Y θ) l
        else 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hinner : ∀ l : LC.Lab2 k,
          ∑ x : Fin D,
            (∑ x' : Fin D, ∑ l' : LC.Lab2 k,
              star (LC.boxA2 S p τ H Y θ (x', l') i) *
                ((1 : CMatrix (Fin D)) ⊗ₖ LC.markProj k) (x', l') (x, l)) *
            LC.boxA2 S p τ H Y θ (x, l) j =
          if l.isMark = true then
            ∑ x : Fin D, star (TC.krausOf (LC.boxA2 S p τ H Y θ) l x i) *
              TC.krausOf (LC.boxA2 S p τ H Y θ) l x j
          else 0 := by
        intro l
        have hstep : ∀ x : Fin D,
            ∑ x' : Fin D, ∑ l' : LC.Lab2 k,
              star (LC.boxA2 S p τ H Y θ (x', l') i) *
                ((1 : CMatrix (Fin D)) ⊗ₖ LC.markProj k) (x', l') (x, l) =
            if l.isMark = true then star (LC.boxA2 S p τ H Y θ (x, l) i) else 0 := by
          intro x
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single l]
            · simp [Matrix.kroneckerMap_apply, LC.markProj]
            · intro l' _ hl'; simp [Matrix.kroneckerMap_apply, LC.markProj, hl']
            · intro h; exact (h (Finset.mem_univ l)).elim
          · intro x' _ hx'
            exact Finset.sum_eq_zero fun l' _ => by
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx']
          · intro h; exact (h (Finset.mem_univ x)).elim
        simp_rw [hstep]
        by_cases hl : l.isMark = true <;> simp [hl]
      simp_rw [hinner]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp [Matrix.mul_apply]
    rw [← hmark, h1]
    have hsplit : ∀ l : LC.Lab2 k,
        (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * S.pathProj .bot *
          TC.krausOf (LC.boxA2 S p τ H Y θ) l =
        (if l.isMark = true then
          (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * TC.krausOf (LC.boxA2 S p τ H Y θ) l
        else 0) +
        (if l = .bot then S.pathProj .bot else 0) := by
      intro l
      rw [Matrix.mul_assoc, hmul_bot l]
      cases l with
      | mark f u v => simp [LC.Lab2.isMark]
      | ord f u v => simp [LC.Lab2.isMark]
      | bot =>
        simp only [LC.Lab2.isMark, Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl]
        simp [LC.branchA2]
      | unused => simp [LC.Lab2.isMark]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  change (S.pathProj .bot * MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))
    (Matrix.single d₀ d₀ 1)).trace = (p : ℂ)
  rw [TC.ofKraus_apply, Matrix.mul_sum, Matrix.trace_sum]
  have hcyc : ∀ l : LC.Lab2 k,
      (S.pathProj .bot * (TC.krausOf (LC.boxA2 S p τ H Y θ) l * Matrix.single d₀ d₀ 1 *
        (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ)).trace =
      ((TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * S.pathProj .bot *
        TC.krausOf (LC.boxA2 S p τ H Y θ) l) d₀ d₀ := by
    intro l
    calc (S.pathProj .bot * (TC.krausOf (LC.boxA2 S p τ H Y θ) l * Matrix.single d₀ d₀ 1 *
            (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ)).trace
        = ((TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * (S.pathProj .bot *
            (TC.krausOf (LC.boxA2 S p τ H Y θ) l * Matrix.single d₀ d₀ 1))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ]
      _ = (((TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * S.pathProj .bot *
            TC.krausOf (LC.boxA2 S p τ H Y θ) l) * Matrix.single d₀ d₀ 1).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * S.pathProj .bot *
            TC.krausOf (LC.boxA2 S p τ H Y θ) l) d₀ d₀ := by
          rw [Matrix.trace]
          rw [Finset.sum_eq_single d₀]
          · simp [Matrix.mul_apply, Matrix.single_apply]
          · intro x _ hx; simp [Matrix.mul_apply, Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ d₀)).elim
  simp_rw [hcyc, ← Matrix.sum_apply, hsum]
  simp [d₀, S.pathProj_apply]

/-- Measure whether the output of the dummy `|0,0,0⟩` query landed on path `⊥`:
if on `⊥`, prepare `Π_1 / (2·2^k)`; otherwise prepare `Π_⊥ / (2·2^k)`. -/
def highFlagDecodeKraus (S : TC.Sectors k D) :
    (Fin 2 × TC.Dat k) × Fin D → CMatrix (Fin D)
  | ((h, u), x) =>
    if S.path x = some .bot then
      LC.amp2 k • Matrix.single (S.lvl .one h u) x (1 : ℂ)
    else
      LC.amp2 k • Matrix.single (S.lvl .bot h u) x (1 : ℂ)

theorem highFlagDecodeKraus_complete (S : TC.Sectors k D) :
    ∑ p, (highFlagDecodeKraus S p)ᴴ * highFlagDecodeKraus S p = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ x : Fin D,
      ∑ hu : Fin 2 × TC.Dat k,
        (highFlagDecodeKraus S (hu, x))ᴴ * highFlagDecodeKraus S (hu, x) =
      Matrix.single x x (1 : ℂ) := by
    intro x
    have hterm : ∀ hu : Fin 2 × TC.Dat k,
        (highFlagDecodeKraus S (hu, x))ᴴ * highFlagDecodeKraus S (hu, x) =
        (2 * (2 : ℂ) ^ k)⁻¹ • Matrix.single x x (1 : ℂ) := by
      intro ⟨h, u⟩
      by_cases hx : S.path x = some .bot
      · simp only [highFlagDecodeKraus, hx, ↓reduceIte, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_single, star_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.single_mul_single_same, mul_one, amp2_mul_star]
      · simp only [highFlagDecodeKraus, hx, ↓reduceIte, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_single, star_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.single_mul_single_same, mul_one, amp2_mul_star]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, TC.card_dat,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h2ne : (2 * (2 : ℂ) ^ k) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero k two_ne_zero)
    have hc : ((2 * 2 ^ k : ℕ) : ℂ) * (2 * (2 : ℂ) ^ k)⁻¹ = 1 := by
      push_cast
      exact mul_inv_cancel₀ h2ne
    rw [hc, one_smul]
  simp_rw [hinner]
  exact Matrix.sum_single_one

def highFlagDecode (S : TC.Sectors k D) : Box D :=
  krausChannel (highFlagDecodeKraus S) (highFlagDecodeKraus_complete S)

theorem highFlagDecode_map_apply (S : TC.Sectors k D) (Y : CMatrix (Fin D)) :
    (highFlagDecode S).map Y =
      ((2 * (2 : ℂ) ^ k)⁻¹) •
        ((S.pathProj .bot * Y).trace • S.pathProj .one +
          (Y.trace - (S.pathProj .bot * Y).trace) • S.pathProj .bot) := by
  change MatrixMap.ofKraus (highFlagDecodeKraus S) Y = _
  rw [TC.ofKraus_apply, Fintype.sum_prod_type]
  have hsing : ∀ (y x : Fin D),
      Matrix.single y x (1 : ℂ) * Y * (Matrix.single y x (1 : ℂ))ᴴ =
        Y x x • Matrix.single y y (1 : ℂ) := by
    intro y x
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_single, star_one, Matrix.single_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · by_cases hi : y = i <;> by_cases hj : y = j <;> simp [hi, hj]
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact (h (Finset.mem_univ x)).elim
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have htr_bot : (S.pathProj .bot * Y).trace =
      ∑ x : Fin D, if S.path x = some .bot then Y x x else 0 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [S.pathProj_apply]
    · intro y _ hy; simp [S.pathProj_apply, Ne.symm hy]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have htr_not : Y.trace - (S.pathProj .bot * Y).trace =
      ∑ x : Fin D, if S.path x = some .bot then 0 else Y x x := by
    rw [htr_bot, Matrix.trace, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : S.path x = some .bot <;> simp [hx]
  have hterm : ∀ (hu : Fin 2 × TC.Dat k) (x : Fin D),
      highFlagDecodeKraus S (hu, x) * Y * (highFlagDecodeKraus S (hu, x))ᴴ =
      (2 * (2 : ℂ) ^ k)⁻¹ •
        ((if S.path x = some .bot then Y x x else 0) •
            Matrix.single (S.lvl .one hu.1 hu.2) (S.lvl .one hu.1 hu.2) (1 : ℂ) +
         (if S.path x = some .bot then 0 else Y x x) •
            Matrix.single (S.lvl .bot hu.1 hu.2) (S.lvl .bot hu.1 hu.2) (1 : ℂ)) := by
    intro ⟨h, u⟩ x
    by_cases hx : S.path x = some .bot
    · simp only [highFlagDecodeKraus, hx, ↓reduceIte, zero_smul, add_zero, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsing, ← mul_assoc, star_amp2_mul]
    · simp only [highFlagDecodeKraus, hx, ↓reduceIte, zero_smul, zero_add, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsing, ← mul_assoc, star_amp2_mul]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [← htr_bot, ← htr_not, ← Finset.smul_sum, ← Finset.smul_sum]
  simp only [Fintype.sum_prod_type, ← pathProj_eq_sum_single]

/-- The `p`-independent 1-call instrument for the high family on `Fin D × M`:
splits `live`, `unused`, and each flag basis state `|⊥, h, u⟩` (mapped to dummy `|0, 0, 0⟩`). -/
def highAInstr (S : TC.Sectors k D) (M : Type) [Fintype M] [DecidableEq M] :
    ICO.InstrumentCompression.Instrument (Fin D × M) (Fin D × M)
      (Fin 2 ⊕ (Fin 2 × TC.Dat k)) where
  op
    | Sum.inl 0 => liveProj S ⊗ₖ (1 : CMatrix M)
    | Sum.inl 1 => S.unusedProj ⊗ₖ (1 : CMatrix M)
    | Sum.inr (h, u) =>
        Matrix.single (S.lvl .zero 0 0) (S.lvl .bot h u) (1 : ℂ) ⊗ₖ (1 : CMatrix M)
  complete := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, conjTranspose_liveProj,
      TC.Sectors.conjTranspose_unusedProj, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_kronecker_mul, liveProj_mul_self,
      TC.Sectors.unusedProj_mul_unusedProj, Matrix.single_mul_single_same, mul_one]
    have hsum_bot : ∑ p : Fin 2 × TC.Dat k,
        Matrix.single (S.lvl .bot p.1 p.2) (S.lvl .bot p.1 p.2) (1 : ℂ) ⊗ₖ (1 : CMatrix M) =
        S.pathProj .bot ⊗ₖ (1 : CMatrix M) := by
      rw [pathProj_eq_sum_single S .bot]
      ext ⟨x, m⟩ ⟨y, m'⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [hsum_bot, ← Matrix.add_kronecker, ← Matrix.add_kronecker]
    have h1 : liveProj S + S.unusedProj + S.pathProj .bot = 1 := by
      rw [← liveProj_add_bot_add_unused S]; abel
    rw [h1, Matrix.one_kronecker_one]

/-- The `p`-independent 1-call gadget for `A` in the high family (zero extra memory). -/
def highGadgetA_adapt (S : TC.Sectors k D) (M : Type) [Fintype M] [DecidableEq M] :
    QTree (Fin D × M) (Fin D × M) 1 (Fin D × M) :=
  .node (highAInstr S M) fun
    | Sum.inl 0 => .query false (.stop (Channel.idChannel (Fin D × M)))
    | Sum.inl 1 => .stop (Channel.idChannel (Fin D × M))
    | Sum.inr _ => .query false (.stop ((highFlagDecode S).prod (Channel.idChannel M)))

/-- The identity 1-call gadget for `B`. -/
def idGadgetB (D : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    QTree (Fin D × M) (Fin D × M) 1 (Fin D × M) :=
  .query true (.stop (Channel.idChannel (Fin D × M)))

theorem boxCalls_highGadgetA_adapt_le (S : TC.Sectors k D) (M : Type) [Fintype M] [DecidableEq M]
    (b : Bool) :
    TC.boxCalls b (highGadgetA_adapt S M) ≤ if b = false then 1 else 0 := by
  unfold highGadgetA_adapt
  rw [TC.boxCalls_node]
  refine Finset.sup_le fun o _ => ?_
  rcases o with i | ⟨h, u⟩
  · fin_cases i
    · cases b <;> simp [TC.boxCalls_query, TC.boxCalls_stop]
    · simp [TC.boxCalls_stop]
  · cases b <;> simp [TC.boxCalls_query, TC.boxCalls_stop]

theorem boxCalls_idGadgetB (D : ℕ) (M : Type) [Fintype M] [DecidableEq M] (b : Bool) :
    TC.boxCalls b (idGadgetB D M) = if b = true then 1 else 0 := by
  cases b <;> simp [idGadgetB, TC.boxCalls_query, TC.boxCalls_stop]

/-- Core gadget identity: for ANY box `A : Box D` whose dummy-query mark probability is `q ∈ [0,1]`,
`highGadgetA_adapt` produces the channel `X ↦ A(L X L) + incoming S (.fromZero q hq) X + U X U`
tensored with `id_M`! -/
theorem highGadgetA_adapt_channel (S : TC.Sectors k D) (M : Type) [Fintype M] [DecidableEq M]
    (A B : Box D) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hprob : (S.pathProj .bot *
      A.map (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1)).trace = (q : ℂ))
    (E : Box D)
    (hE : ∀ X, E.map X = A.map (liveProj S * X * liveProj S) +
      incoming S (.fromZero q hq) X + S.unusedProj * X * S.unusedProj) :
    (highGadgetA_adapt S M).channel (A.prod (Channel.idChannel M)) (B.prod (Channel.idChannel M)) =
      E.prod (Channel.idChannel M) := by
  let d₀ := S.lvl .zero 0 0
  have htr1 : (A.map (Matrix.single d₀ d₀ 1)).trace = 1 := by
    rw [A.tracePreserving, Matrix.trace_single_eq_same]
  have hdec : (highFlagDecode S).map (A.map (Matrix.single d₀ d₀ 1)) =
      ((2 * (2 : ℂ) ^ k)⁻¹) •
        ((q : ℂ) • S.pathProj .one + ((1 - q : ℝ) : ℂ) • S.pathProj .bot) := by
    rw [highFlagDecode_map_apply, hprob, htr1, Complex.ofReal_sub, Complex.ofReal_one]
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  -- Verify equality on the Kronecker basis `X ⊗ Y_M` via `MatrixMap.map_eq_sum_single`.
  have hbasis : ∀ (X : CMatrix (Fin D)) (YM : CMatrix M),
      ((highGadgetA_adapt S M).channel (A.prod (Channel.idChannel M))
        (B.prod (Channel.idChannel M))).map (X ⊗ₖ YM) =
      (E.prod (Channel.idChannel M)).map (X ⊗ₖ YM) := by
    intro X YM
    rw [TC.channel_prod_map, kron_apply_kron, TC.idChannel_map_apply, hE X]
    change ICO.InstrumentCompression.adaptiveMap (highAInstr S M) _ (X ⊗ₖ YM) = _
    rw [ICO.InstrumentCompression.adaptiveMap_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [highAInstr, Bool.false_eq_true, ↓reduceIte, TC.channel_comp_map,
      LinearMap.comp_apply, TC.idChannel_map_apply, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, conjTranspose_liveProj, TC.Sectors.conjTranspose_unusedProj,
      Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, TC.channel_prod_map, kron_apply_kron]
    have hbot_term : ∀ (p : Fin 2 × TC.Dat k),
        Matrix.single d₀ (S.lvl .bot p.1 p.2) (1 : ℂ) * X *
          Matrix.single (S.lvl .bot p.1 p.2) d₀ (1 : ℂ) =
        X (S.lvl .bot p.1 p.2) (S.lvl .bot p.1 p.2) • Matrix.single d₀ d₀ (1 : ℂ) := by
      intro ⟨h, u⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (S.lvl .bot h u)]
      · rw [Finset.sum_eq_single (S.lvl .bot h u)]
        · by_cases hi : d₀ = i <;> by_cases hj : d₀ = j <;> simp [hi, hj]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hh; exact (hh (Finset.mem_univ _)).elim
      · intro y _ hy; simp [Ne.symm hy]
      · intro hh; exact (hh (Finset.mem_univ _)).elim
    have hbot_sum :
        ∑ p : Fin 2 × TC.Dat k,
          (highFlagDecode S).map (A.map
            (Matrix.single d₀ (S.lvl .bot p.1 p.2) 1 * X *
              Matrix.single (S.lvl .bot p.1 p.2) d₀ 1)) ⊗ₖ YM =
        incoming S (.fromZero q hq) X ⊗ₖ YM := by
      simp_rw [hbot_term, map_smul, hdec, Matrix.smul_kronecker, ← Finset.sum_smul]
      rw [Fintype.sum_prod_type, ← trace_bot_conj S X, smul_smul, ← Matrix.smul_kronecker]
      rfl
    rw [hbot_sum, Matrix.add_kronecker, Matrix.add_kronecker]
    abel
  rw [MatrixMap.map_eq_sum_single _ ρ, MatrixMap.map_eq_sum_single _ ρ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [QIT.single_prod_eq_kronecker_single i.1 j.1 i.2 j.2]
  exact hbasis _ _

/-- The `p`-independent outer bypass tree for the high family (`p > 0`):
measures `{live, bot, unused}` on the target; bypasses `bot` and `unused`, and runs
`subst (highGadgetA_adapt S M) (idGadgetB D M) T` on `live`. -/
def highReduceTreeAdapt (S : TC.Sectors k D) {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (T : Simulator D q M) : Simulator D q M :=
  .node (sectorSplitInstr S)
    ![TC.subst (highGadgetA_adapt S M) (idGadgetB D M) T,
      .stop (Channel.idChannel (ControlTarget D)),
      .stop (Channel.idChannel (ControlTarget D))]

/-- Budget-preserving high-family reduced tree for any `p ∈ [0, 1]`:
identity tree at `p = 0`, and `highReduceTreeAdapt S T` for `p ≠ 0`. -/
def highReduceTree (S : TC.Sectors k D) (p : ℝ) {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (T : Simulator D q M) : Simulator D q M :=
  if p = 0 then T else highReduceTreeAdapt S T

theorem boxCalls_highReduceTreeAdapt_le (S : TC.Sectors k D) {q : ℕ} {M : Type} [Fintype M]
    [DecidableEq M] (T : Simulator D q M) (b : Bool) :
    TC.boxCalls b (highReduceTreeAdapt S T) ≤ TC.boxCalls b T := by
  unfold highReduceTreeAdapt
  rw [TC.boxCalls_node]
  refine Finset.sup_le fun i _ => ?_
  fin_cases i
  · calc TC.boxCalls b (TC.subst (highGadgetA_adapt S M) (idGadgetB D M) T)
        ≤ TC.boxCalls false T * TC.boxCalls b (highGadgetA_adapt S M) +
            TC.boxCalls true T * TC.boxCalls b (idGadgetB D M) :=
          TC.boxCalls_subst_le b _ _ T
      _ ≤ TC.boxCalls false T * (if b = false then 1 else 0) +
            TC.boxCalls true T * (if b = true then 1 else 0) :=
          Nat.add_le_add (Nat.mul_le_mul le_rfl (boxCalls_highGadgetA_adapt_le S M b))
            (le_of_eq (by rw [boxCalls_idGadgetB]))
      _ = TC.boxCalls b T := by cases b <;> simp
  · simp [TC.boxCalls_stop]
  · simp [TC.boxCalls_stop]

theorem boxCalls_highReduceTree_le (S : TC.Sectors k D) (p : ℝ) {q : ℕ} {M : Type} [Fintype M]
    [DecidableEq M] (T : Simulator D q M) (b : Bool) :
    TC.boxCalls b (highReduceTree S p T) ≤ TC.boxCalls b T := by
  unfold highReduceTree
  split_ifs
  · exact le_rfl
  · exact boxCalls_highReduceTreeAdapt_le S T b

private theorem flipWire_mul_pathProj_of_ne (S : TC.Sectors k D) {x y z : TC.Path} (hxz : x ≠ z)
    (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    LC.flipWire S x y f R G a b * S.pathProj z = 0 := by
  rw [LC.flipWire, TC.Sectors.pathProj, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hxz,
    TC.Sectors.coreOp_zero_left]

private theorem pathProj_mul_flipWire_of_ne' (S : TC.Sectors k D) {z x y : TC.Path} (hzy : z ≠ y)
    (f : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.pathProj z * LC.flipWire S x y f R G a b = 0 := by
  rw [LC.flipWire, TC.Sectors.pathProj, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hzy,
    TC.Sectors.coreOp_zero_left]

private theorem flipWire_mul_unusedProj (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    LC.flipWire S x y f R G a b * S.unusedProj = 0 := by
  rw [LC.flipWire, Finset.sum_mul]
  refine Finset.sum_eq_zero fun h _ => by simp

private theorem unusedProj_mul_flipWire (S : TC.Sectors k D) (x y : TC.Path) (f : Fin 2)
    (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k) :
    S.unusedProj * LC.flipWire S x y f R G a b = 0 := by
  rw [LC.flipWire, Finset.mul_sum]
  refine Finset.sum_eq_zero fun h _ => by simp

private theorem branchA2_mul_pathProj_bot (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (b : LC.Lab2 k) :
    LC.branchA2 S p θ b * S.pathProj .bot = if b = .bot then S.pathProj .bot else 0 := by
  cases b with
  | ord f u v =>
    simp [LC.branchA2, Matrix.add_mul,
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.zero ≠ .bot),
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.one ≠ .bot)]
  | mark f u v =>
    simp [LC.branchA2, flipWire_mul_pathProj_of_ne S (by decide : TC.Path.zero ≠ .bot)]
  | bot => simp [LC.branchA2]
  | unused => simp [LC.branchA2]

private theorem branchA2_mul_unusedProj (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (b : LC.Lab2 k) :
    LC.branchA2 S p θ b * S.unusedProj = if b = .unused then S.unusedProj else 0 := by
  cases b with
  | ord f u v =>
    simp [LC.branchA2, Matrix.add_mul, flipWire_mul_unusedProj]
  | mark f u v =>
    simp [LC.branchA2, flipWire_mul_unusedProj]
  | bot => simp [LC.branchA2]
  | unused => simp [LC.branchA2]

private theorem krausOf_boxA2_mul_pathProj_bot (S : TC.Sectors k D) (p τ : ℝ) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.pathProj .bot =
      (if l = .bot then (1 : ℂ) else 0) • S.pathProj .bot := by
  cases l with
  | mark f u v =>
    rw [LC.krausOf_boxA2_mark, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Matrix.smul_mul, branchA2_mul_pathProj_bot]
    simp
  | ord f u v =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_pathProj_bot]
    simp
  | bot =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_pathProj_bot]
    simp
  | unused =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_pathProj_bot]
    simp

private theorem krausOf_boxA2_mul_unusedProj (S : TC.Sectors k D) (p τ : ℝ) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (l : LC.Lab2 k) :
    TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj =
      (if l = .unused then (1 : ℂ) else 0) • S.unusedProj := by
  cases l with
  | mark f u v =>
    rw [LC.krausOf_boxA2_mark, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Matrix.smul_mul, branchA2_mul_unusedProj]
    simp
  | ord f u v =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_unusedProj]
    simp
  | bot =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_unusedProj]
    simp
  | unused =>
    rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl, branchA2_mul_unusedProj]
    simp

private theorem krausOf_boxB2_mul_pathProj_bot (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (l : LC.Lab2 k) :
    TC.krausOf (LC.boxB2 S θ) l * S.pathProj .bot =
      (if l = .bot then (1 : ℂ) else 0) • S.pathProj .bot := by
  rw [LC.krausOf_boxB2]
  cases l with
  | ord f u v =>
    simp [LC.branchB2, Matrix.add_mul,
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.zero ≠ .bot),
      flipWire_mul_pathProj_of_ne S (by decide : TC.Path.one ≠ .bot)]
  | mark _ _ _ => simp [LC.branchB2]
  | bot => simp [LC.branchB2]
  | unused => simp [LC.branchB2]

private theorem krausOf_boxB2_mul_unusedProj (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (l : LC.Lab2 k) :
    TC.krausOf (LC.boxB2 S θ) l * S.unusedProj =
      (if l = .unused then (1 : ℂ) else 0) • S.unusedProj := by
  rw [LC.krausOf_boxB2]
  cases l with
  | ord f u v =>
    simp [LC.branchB2, Matrix.add_mul, flipWire_mul_unusedProj]
  | mark _ _ _ => simp [LC.branchB2]
  | bot => simp [LC.branchB2]
  | unused => simp [LC.branchB2]

private theorem krausOf_boxB2_comm_liveProj (S : TC.Sectors k D) (θ : LC.Theta2 k)
    (l : LC.Lab2 k) :
    TC.krausOf (LC.boxB2 S θ) l * liveProj S = liveProj S * TC.krausOf (LC.boxB2 S θ) l := by
  rw [LC.krausOf_boxB2]
  cases l with
  | ord f u v =>
    have hL : liveProj S = 1 - S.pathProj .bot - S.unusedProj := by
      have h := liveProj_add_bot_add_unused S
      calc liveProj S = liveProj S + S.pathProj .bot + S.unusedProj - S.pathProj .bot -
              S.unusedProj := by abel
        _ = 1 - S.pathProj .bot - S.unusedProj := by rw [h]
    rw [hL, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul]
    have h1 : LC.branchB2 S θ (.ord f u v) * S.pathProj .bot = 0 := by
      simpa [LC.krausOf_boxB2] using krausOf_boxB2_mul_pathProj_bot S θ (.ord f u v)
    have h2 : LC.branchB2 S θ (.ord f u v) * S.unusedProj = 0 := by
      simpa [LC.krausOf_boxB2] using krausOf_boxB2_mul_unusedProj S θ (.ord f u v)
    have h3 : S.pathProj .bot * LC.branchB2 S θ (.ord f u v) = 0 := by
      simp [LC.branchB2, Matrix.mul_add,
        pathProj_mul_flipWire_of_ne' S (by decide : TC.Path.bot ≠ .one),
        pathProj_mul_flipWire_of_ne' S (by decide : TC.Path.bot ≠ .zero)]
    have h4 : S.unusedProj * LC.branchB2 S θ (.ord f u v) = 0 := by
      simp [LC.branchB2, Matrix.mul_add, unusedProj_mul_flipWire]
    rw [h1, h2, h3, h4]
  | mark _ _ _ => simp [LC.branchB2]
  | bot => simp [LC.branchB2]
  | unused => simp [LC.branchB2]

/-- Core `highReduceTreeAdapt` error bound for `boxA2` (`p > 0`). -/
theorem channelError_highReduceTreeAdapt_boxA2_le [NeZero D] (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (E : Box D) (hE : RealizesActive S (highPolicy p hp)
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) ρ) E)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M) :
    channelError (highReduceTreeAdapt S T) (oldHighA S hp hτ H Y θ) (oldHighB S θ) ≤
      channelError T E (oldHighB S θ) := by
  have hpol : highPolicy p hp = .fromZero p hp := if_neg hp0
  have hE_eq : ∀ X, E.map X = (oldHighA S hp hτ H Y θ).map (liveProj S * X * liveProj S) +
      incoming S (.fromZero p hp) X + S.unusedProj * X * S.unusedProj := by
    intro X
    have := hE.2 X
    rwa [hpol] at this
  have hgA := highGadgetA_adapt_channel S M (oldHighA S hp hτ H Y θ) (oldHighB S θ) hp
    (trace_bot_oldHighA_single S hp hτ H Y θ) E hE_eq
  have hgB : (idGadgetB D M).channel
      ((oldHighA S hp hτ H Y θ).prod (Channel.idChannel M))
      ((oldHighB S θ).prod (Channel.idChannel M)) =
      (oldHighB S θ).prod (Channel.idChannel M) := by
    rw [idGadgetB, TC.tree_query_channel, TC.tree_stop_channel, TC.idChannel_comp]
    rfl
  have htree : (highReduceTreeAdapt S T).channel
      ((oldHighA S hp hτ H Y θ).prod (Channel.idChannel M))
      ((oldHighB S θ).prod (Channel.idChannel M)) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![T.channel (E.prod (Channel.idChannel M)) ((oldHighB S θ).prod (Channel.idChannel M)),
          Channel.idChannel _, Channel.idChannel _] := by
    rw [highReduceTreeAdapt, TC.tree_node_channel]
    congr 1
    funext i
    fin_cases i
    · change (TC.subst (highGadgetA_adapt S M) (idGadgetB D M) T).channel _ _ = _
      rw [TC.subst_map, hgA, hgB]
      rfl
    · rfl
    · rfl
  have hsw : channelSwitch (oldHighA S hp hτ H Y θ) (oldHighB S θ) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![channelSwitch E (oldHighB S θ), Channel.idChannel _, Channel.idChannel _] := by
    refine channelSwitch_high_split S (oldHighA S hp hτ H Y θ) E (oldHighB S θ)
      (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      rfl rfl (.fromZero p hp) hE_eq
      (fun l => if l = .bot then 1 else 0) (fun l => if l = .unused then 1 else 0)
      (fun l => if l = .bot then 1 else 0) (fun l => if l = .unused then 1 else 0)
      (krausOf_boxA2_mul_pathProj_bot S p τ H Y θ)
      (krausOf_boxA2_mul_unusedProj S p τ H Y θ)
      (by simp) (by simp)
      (fun l hl => by
        have hlb : l = .bot := by by_contra h; exact hl (if_neg h)
        subst hlb
        rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl]
        simp [LC.branchA2])
      (fun l hl => by
        have hlu : l = .unused := by by_contra h; exact hl (if_neg h)
        subst hlu
        rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl]
        simp [LC.branchA2])
      (krausOf_boxB2_mul_pathProj_bot S θ)
      (krausOf_boxB2_mul_unusedProj S θ)
      (by simp) (by simp)
      (fun l => by cases l <;> simp)
      (krausOf_boxB2_comm_liveProj S θ)
      (fun l hl => by
        have hlb : l = .bot := by by_contra h; exact hl (if_neg h)
        subst hlb; rw [LC.krausOf_boxB2]; simp [LC.branchB2])
      (fun l hl => by
        have hlu : l = .unused := by by_contra h; exact hl (if_neg h)
        subst hlu; rw [LC.krausOf_boxB2]; simp [LC.branchB2])
  unfold channelError
  rw [htree, hsw]
  refine adaptiveChannel_diamond_le_of_eq_on_other (sectorSplitInstr S) 0 _ _ ?_
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl

/-- Core `highReduceTreeAdapt` error bound simultaneously covering the mixture box
`mixA2 = (A + p A') / (1 + p)` (`p > 0`), with the EXACT SAME tree `highReduceTreeAdapt S T`! -/
theorem channelError_highReduceTreeAdapt_mixA2_le [NeZero D] (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (Ep E1 : Box D)
    (hEp : RealizesActive S (highPolicy p hp)
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) ρ) Ep)
    (hE1 : RealizesActive S (highPolicy 1 ⟨zero_le_one, le_rfl⟩)
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 1 τ H Y θ)) ρ) E1)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M) :
    have hw : 1 / (1 + p) ∈ Set.Icc (0 : ℝ) 1 := by
      have h1p : 0 < 1 + p := by linarith [hp.1]
      exact ⟨div_nonneg zero_le_one h1p.le, (div_le_one h1p).mpr (by linarith [hp.1])⟩
    channelError (highReduceTreeAdapt S T) (oldMixHighA S hp hτ H Y θ) (oldHighB S θ) ≤
      channelError T (mixTwoBoxes (1 / (1 + p)) hw Ep E1) (oldHighB S θ) := by
  intro hw
  have h1p : (0 : ℝ) < 1 + p := by linarith [hp.1]
  have hw_sub : 1 - 1 / (1 + p) = p / (1 + p) := by field_simp [h1p.ne']; ring
  let qm : ℝ := 2 * p / (1 + p)
  have hqm : qm ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hp.1]) h1p.le, ?_⟩
    rw [div_le_one h1p]
    linarith [hp.2]
  let Emix : Box D := mixTwoBoxes (1 / (1 + p)) hw Ep E1
  have hEmix_eq : ∀ X, Emix.map X = (oldMixHighA S hp hτ H Y θ).map (liveProj S * X * liveProj S) +
      incoming S (.fromZero qm hqm) X + S.unusedProj * X * S.unusedProj := by
    intro X
    have hpol_p : highPolicy p hp = .fromZero p hp := if_neg hp0
    have hpol_1 : highPolicy 1 ⟨zero_le_one, le_rfl⟩ = .fromZero 1 ⟨zero_le_one, le_rfl⟩ :=
      if_neg one_ne_zero
    have h1 := hEp.2 X
    have h2 := hE1.2 X
    rw [hpol_p] at h1
    rw [hpol_1] at h2
    have hmix_old : (oldMixHighA S hp hτ H Y θ).map (liveProj S * X * liveProj S) =
        ((1 / (1 + p) : ℝ) : ℂ) •
          MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (liveProj S * X * liveProj S) +
        ((p / (1 + p) : ℝ) : ℂ) •
          MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 1 τ H Y θ)) (liveProj S * X * liveProj S) := by
      change MatrixMap.ofKraus (TC.krausOf (LC.mixA2 S p τ H Y θ)) _ = _
      rw [LC.channel_mixA2 S hp.1 τ H Y θ]
      rfl
    have hinc_mix :
        ((1 / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero p hp) X +
          ((p / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero 1 ⟨zero_le_one, le_rfl⟩) X =
        incoming S (.fromZero qm hqm) X := by
      simp only [incoming]
      rw [smul_comm ((1 / (1 + p) : ℝ) : ℂ), smul_comm ((p / (1 + p) : ℝ) : ℂ), ← smul_add]
      congr 1
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have h1c : ((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ) + ((p / (1 + p) : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
          (qm : ℂ) := by
        exact_mod_cast (show (1 / (1 + p)) * p + (p / (1 + p)) * 1 = qm by
          simp only [qm]; field_simp [h1p.ne']; ring)
      have h2c : ((1 / (1 + p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) +
          ((p / (1 + p) : ℝ) : ℂ) * ((1 - 1 : ℝ) : ℂ) = ((1 - qm : ℝ) : ℂ) := by
        exact_mod_cast (show (1 / (1 + p)) * (1 - p) + (p / (1 + p)) * (1 - 1) = 1 - qm by
          simp only [qm]; field_simp [h1p.ne']; ring)
      rw [show (((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ)) • S.pathProj .one +
          (((1 / (1 + p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ)) • S.pathProj .bot +
          ((((p / (1 + p) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) • S.pathProj .one +
            (((p / (1 + p) : ℝ) : ℂ) * ((1 - 1 : ℝ) : ℂ)) • S.pathProj .bot) =
          (((1 / (1 + p) : ℝ) : ℂ) * (p : ℂ) + ((p / (1 + p) : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) •
            S.pathProj .one +
          (((1 / (1 + p) : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) +
            ((p / (1 + p) : ℝ) : ℂ) * ((1 - 1 : ℝ) : ℂ)) • S.pathProj .bot by
            rw [add_smul, add_smul]; abel]
      rw [h1c, h2c]
    have hun_mix :
        ((1 / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj) +
          ((p / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj) =
        S.unusedProj * X * S.unusedProj := by
      rw [← add_smul, ← Complex.ofReal_add]
      have hs : 1 / (1 + p) + p / (1 + p) = 1 := by rw [← add_div, div_self h1p.ne']
      rw [hs, Complex.ofReal_one, one_smul]
    change (mixTwoBoxes (1 / (1 + p)) hw Ep E1).map X = _
    rw [mixTwoBoxes_map, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hw_sub, h1, h2, hmix_old, smul_add, smul_add, smul_add, smul_add]
    calc ((1 / (1 + p) : ℝ) : ℂ) •
            MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (liveProj S * X * liveProj S) +
          ((1 / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero p hp) X +
          ((1 / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj) +
          (((p / (1 + p) : ℝ) : ℂ) •
            MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 1 τ H Y θ)) (liveProj S * X * liveProj S) +
           ((p / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero 1 ⟨zero_le_one, le_rfl⟩) X +
           ((p / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj))
        = (((1 / (1 + p) : ℝ) : ℂ) •
            MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (liveProj S * X * liveProj S) +
           ((p / (1 + p) : ℝ) : ℂ) •
            MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 1 τ H Y θ)) (liveProj S * X * liveProj S)) +
          (((1 / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero p hp) X +
           ((p / (1 + p) : ℝ) : ℂ) • incoming S (.fromZero 1 ⟨zero_le_one, le_rfl⟩) X) +
          (((1 / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj) +
           ((p / (1 + p) : ℝ) : ℂ) • (S.unusedProj * X * S.unusedProj)) := by abel
      _ = _ := by rw [hinc_mix, hun_mix]
  have hprob : (S.pathProj .bot *
      (oldMixHighA S hp hτ H Y θ).map
        (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1)).trace = (qm : ℂ) := by
    have hmix_map : (oldMixHighA S hp hτ H Y θ).map
        (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1) =
        ((1 / (1 + p) : ℝ) : ℂ) •
          (oldHighA S hp hτ H Y θ).map (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1) +
        ((p / (1 + p) : ℝ) : ℂ) •
          (oldHighA S ⟨zero_le_one, le_rfl⟩ hτ H Y θ).map
            (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1) := by
      change MatrixMap.ofKraus (TC.krausOf (LC.mixA2 S p τ H Y θ)) _ = _
      rw [LC.channel_mixA2 S hp.1 τ H Y θ]
      rfl
    rw [hmix_map, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_bot_oldHighA_single S hp hτ H Y θ,
      trace_bot_oldHighA_single S ⟨zero_le_one, le_rfl⟩ hτ H Y θ]
    norm_cast
    simp only [qm]
    field_simp [h1p.ne']
    ring
  have hgA := highGadgetA_adapt_channel S M (oldMixHighA S hp hτ H Y θ) (oldHighB S θ) hqm
    hprob Emix hEmix_eq
  have hgB : (idGadgetB D M).channel
      ((oldMixHighA S hp hτ H Y θ).prod (Channel.idChannel M))
      ((oldHighB S θ).prod (Channel.idChannel M)) =
      (oldHighB S θ).prod (Channel.idChannel M) := by
    rw [idGadgetB, TC.tree_query_channel, TC.tree_stop_channel, TC.idChannel_comp]
    rfl
  have htree : (highReduceTreeAdapt S T).channel
      ((oldMixHighA S hp hτ H Y θ).prod (Channel.idChannel M))
      ((oldHighB S θ).prod (Channel.idChannel M)) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![T.channel (Emix.prod (Channel.idChannel M)) ((oldHighB S θ).prod (Channel.idChannel M)),
          Channel.idChannel _, Channel.idChannel _] := by
    rw [highReduceTreeAdapt, TC.tree_node_channel]
    congr 1
    funext i
    fin_cases i
    · change (TC.subst (highGadgetA_adapt S M) (idGadgetB D M) T).channel _ _ = _
      rw [TC.subst_map, hgA, hgB]
      rfl
    · rfl
    · rfl
  let cBotMix : LC.Lab2 k ⊕ LC.Lab2 k → ℂ :=
    Sum.elim (fun l => if l = .bot then (Real.sqrt (1 / (1 + p)) : ℂ) else 0)
      (fun l => if l = .bot then (Real.sqrt (p / (1 + p)) : ℂ) else 0)
  let cUnMix : LC.Lab2 k ⊕ LC.Lab2 k → ℂ :=
    Sum.elim (fun l => if l = .unused then (Real.sqrt (1 / (1 + p)) : ℂ) else 0)
      (fun l => if l = .unused then (Real.sqrt (p / (1 + p)) : ℂ) else 0)
  have hkraus_mix : ∀ i : LC.Lab2 k ⊕ LC.Lab2 k,
      TC.krausOf (LC.mixA2 S p τ H Y θ) i =
        match i with
        | Sum.inl l => (Real.sqrt (1 / (1 + p)) : ℂ) • TC.krausOf (LC.boxA2 S p τ H Y θ) l
        | Sum.inr l => (Real.sqrt (p / (1 + p)) : ℂ) • TC.krausOf (LC.boxA2 S 1 τ H Y θ) l := by
    intro i
    change (LC.mixBoxA S p τ H Y θ).kraus i = _
    cases i with
    | inl l => exact TC.EnvBox.kraus_mix_inl _ _ _ _ l
    | inr l => exact TC.EnvBox.kraus_mix_inr _ _ _ _ l
  have hsw : channelSwitch (oldMixHighA S hp hτ H Y θ) (oldHighB S θ) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![channelSwitch Emix (oldHighB S θ), Channel.idChannel _, Channel.idChannel _] := by
    refine channelSwitch_high_split S (oldMixHighA S hp hτ H Y θ) Emix (oldHighB S θ)
      (TC.krausOf (LC.mixA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
      rfl rfl (.fromZero qm hqm) hEmix_eq cBotMix cUnMix
      (fun l => if l = .bot then 1 else 0) (fun l => if l = .unused then 1 else 0)
      (fun i => by
        rw [hkraus_mix i]
        cases i with
        | inl l =>
          simp only [Matrix.smul_mul, krausOf_boxA2_mul_pathProj_bot, cBotMix, Sum.elim_inl]
          by_cases h : l = .bot <;> simp [h]
        | inr l =>
          simp only [Matrix.smul_mul, krausOf_boxA2_mul_pathProj_bot, cBotMix, Sum.elim_inr]
          by_cases h : l = .bot <;> simp [h])
      (fun i => by
        rw [hkraus_mix i]
        cases i with
        | inl l =>
          simp only [Matrix.smul_mul, krausOf_boxA2_mul_unusedProj, cUnMix, Sum.elim_inl]
          by_cases h : l = .unused <;> simp [h]
        | inr l =>
          simp only [Matrix.smul_mul, krausOf_boxA2_mul_unusedProj, cUnMix, Sum.elim_inr]
          by_cases h : l = .unused <;> simp [h])
      (by
        rw [Fintype.sum_sum_type]
        simp only [cBotMix, Sum.elim_inl, Sum.elim_inr, apply_ite star, star_zero, mul_ite,
          ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (div_nonneg zero_le_one h1p.le),
          Real.mul_self_sqrt (div_nonneg hp.1 h1p.le), ← Complex.ofReal_add]
        norm_cast
        rw [← add_div, div_self h1p.ne'])
      (by
        rw [Fintype.sum_sum_type]
        simp only [cUnMix, Sum.elim_inl, Sum.elim_inr, apply_ite star, star_zero, mul_ite,
          ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (div_nonneg zero_le_one h1p.le),
          Real.mul_self_sqrt (div_nonneg hp.1 h1p.le), ← Complex.ofReal_add]
        norm_cast
        rw [← add_div, div_self h1p.ne'])
      (fun i hi => by
        rw [hkraus_mix i]
        cases i with
        | inl l =>
          have hlb : l = .bot := by
            by_contra h; exact hi (by simp [cBotMix, h])
          subst hlb
          dsimp only
          rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl]
          simp [LC.branchA2]
        | inr l =>
          have hlb : l = .bot := by
            by_contra h; exact hi (by simp [cBotMix, h])
          subst hlb
          dsimp only
          rw [LC.krausOf_boxA2_of_isMark_eq_false S 1 τ H Y θ rfl]
          simp [LC.branchA2])
      (fun i hi => by
        rw [hkraus_mix i]
        cases i with
        | inl l =>
          have hlu : l = .unused := by
            by_contra h; exact hi (by simp [cUnMix, h])
          subst hlu
          dsimp only
          rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ rfl]
          simp [LC.branchA2]
        | inr l =>
          have hlu : l = .unused := by
            by_contra h; exact hi (by simp [cUnMix, h])
          subst hlu
          dsimp only
          rw [LC.krausOf_boxA2_of_isMark_eq_false S 1 τ H Y θ rfl]
          simp [LC.branchA2])
      (krausOf_boxB2_mul_pathProj_bot S θ)
      (krausOf_boxB2_mul_unusedProj S θ)
      (by simp) (by simp)
      (fun l => by cases l <;> simp)
      (krausOf_boxB2_comm_liveProj S θ)
      (fun l hl => by
        have hlb : l = .bot := by by_contra h; exact hl (if_neg h)
        subst hlb; rw [LC.krausOf_boxB2]; simp [LC.branchB2])
      (fun l hl => by
        have hlu : l = .unused := by by_contra h; exact hl (if_neg h)
        subst hlu; rw [LC.krausOf_boxB2]; simp [LC.branchB2])
  unfold channelError
  rw [htree, hsw]
  refine adaptiveChannel_diamond_le_of_eq_on_other (sectorSplitInstr S) 0 _ _ ?_
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl

/-- At `p = 0`, any realization of `highPolicy 0 hp = .pass` equals `oldHighA S hp hτ H Y θ`
identically (no wrapper needed). -/
theorem eq_oldHighA_of_realizes_zero (S : TC.Sectors k D)
    {hp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1} {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (E : Box D) (hE : RealizesActive S (highPolicy 0 hp)
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 0 τ H Y θ)) ρ) E) :
    E = oldHighA S hp hτ H Y θ := by
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  have hpol : highPolicy 0 hp = .pass := if_pos rfl
  have h1 := hE.2 X
  rw [hpol] at h1
  rw [h1]
  simp only [incoming]
  change MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 0 τ H Y θ)) (liveProj S * X * liveProj S) +
      S.pathProj .bot * X * S.pathProj .bot + S.unusedProj * X * S.unusedProj =
    MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 0 τ H Y θ)) X
  have hX : X = (liveProj S + S.pathProj .bot + S.unusedProj) * X *
      (liveProj S + S.pathProj .bot + S.unusedProj) := by
    rw [liveProj_add_bot_add_unused S, Matrix.one_mul, Matrix.mul_one]
  conv_rhs => rw [hX]
  rw [TC.ofKraus_apply, TC.ofKraus_apply]
  have hterm : ∀ l : LC.Lab2 k,
      TC.krausOf (LC.boxA2 S 0 τ H Y θ) l *
        ((liveProj S + S.pathProj .bot + S.unusedProj) * X *
          (liveProj S + S.pathProj .bot + S.unusedProj)) *
        (TC.krausOf (LC.boxA2 S 0 τ H Y θ) l)ᴴ =
      TC.krausOf (LC.boxA2 S 0 τ H Y θ) l * (liveProj S * X * liveProj S) *
        (TC.krausOf (LC.boxA2 S 0 τ H Y θ) l)ᴴ +
      (if l = .bot then S.pathProj .bot * X * S.pathProj .bot else 0) +
      (if l = .unused then S.unusedProj * X * S.unusedProj else 0) := by
    intro l
    let K := TC.krausOf (LC.boxA2 S 0 τ H Y θ) l
    have hKb : K * S.pathProj .bot = (if l = .bot then (1 : ℂ) else 0) • S.pathProj .bot :=
      krausOf_boxA2_mul_pathProj_bot S 0 τ H Y θ l
    have hKu : K * S.unusedProj = (if l = .unused then (1 : ℂ) else 0) • S.unusedProj :=
      krausOf_boxA2_mul_unusedProj S 0 τ H Y θ l
    cases l with
    | bot =>
      have hK : K = S.pathProj .bot := by
        rw [show K = TC.krausOf (LC.boxA2 S 0 τ H Y θ) .bot from rfl,
          LC.krausOf_boxA2_of_isMark_eq_false S 0 τ H Y θ rfl]
        rfl
      rw [show TC.krausOf (LC.boxA2 S 0 τ H Y θ) .bot = S.pathProj .bot from hK]
      simp only [reduceCtorEq, ↓reduceIte, TC.Sectors.conjTranspose_pathProj,
        Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
        pathProj_bot_mul_liveProj, TC.Sectors.pathProj_mul_pathProj_self,
        TC.Sectors.pathProj_mul_unusedProj, Matrix.zero_mul, add_zero, zero_add]
      simp only [Matrix.mul_assoc, liveProj_mul_pathProj_bot,
        TC.Sectors.pathProj_mul_pathProj_self, TC.Sectors.unusedProj_mul_pathProj,
        Matrix.mul_zero, add_zero, zero_add]
    | unused =>
      have hK : K = S.unusedProj := by
        rw [show K = TC.krausOf (LC.boxA2 S 0 τ H Y θ) .unused from rfl,
          LC.krausOf_boxA2_of_isMark_eq_false S 0 τ H Y θ rfl]
        rfl
      rw [show TC.krausOf (LC.boxA2 S 0 τ H Y θ) .unused = S.unusedProj from hK]
      simp only [reduceCtorEq, ↓reduceIte, TC.Sectors.conjTranspose_unusedProj,
        Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
        unusedProj_mul_liveProj, TC.Sectors.unusedProj_mul_pathProj,
        TC.Sectors.unusedProj_mul_unusedProj, Matrix.zero_mul, add_zero, zero_add]
      simp only [Matrix.mul_assoc, liveProj_mul_unusedProj,
        TC.Sectors.pathProj_mul_unusedProj, TC.Sectors.unusedProj_mul_unusedProj,
        Matrix.mul_zero, add_zero, zero_add]
    | ord f u v =>
      have hKb0 : K * S.pathProj .bot = 0 := by simpa using hKb
      have hKu0 : K * S.unusedProj = 0 := by simpa using hKu
      have hfact : K * ((liveProj S + S.pathProj .bot + S.unusedProj) * X *
          (liveProj S + S.pathProj .bot + S.unusedProj)) * Kᴴ =
          (K * liveProj S + K * S.pathProj .bot + K * S.unusedProj) * X *
          (K * liveProj S + K * S.pathProj .bot + K * S.unusedProj)ᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_mul, conjTranspose_liveProj, TC.Sectors.conjTranspose_pathProj,
          TC.Sectors.conjTranspose_unusedProj, Matrix.mul_assoc]
      rw [show TC.krausOf (LC.boxA2 S 0 τ H Y θ) (.ord f u v) = K from rfl, hfact, hKb0, hKu0]
      simp only [add_zero, Matrix.conjTranspose_mul, conjTranspose_liveProj, Matrix.mul_assoc,
        reduceCtorEq, ↓reduceIte]
    | mark f u v =>
      have hKb0 : K * S.pathProj .bot = 0 := by simpa using hKb
      have hKu0 : K * S.unusedProj = 0 := by simpa using hKu
      have hfact : K * ((liveProj S + S.pathProj .bot + S.unusedProj) * X *
          (liveProj S + S.pathProj .bot + S.unusedProj)) * Kᴴ =
          (K * liveProj S + K * S.pathProj .bot + K * S.unusedProj) * X *
          (K * liveProj S + K * S.pathProj .bot + K * S.unusedProj)ᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_mul, conjTranspose_liveProj, TC.Sectors.conjTranspose_pathProj,
          TC.Sectors.conjTranspose_unusedProj, Matrix.mul_assoc]
      rw [show TC.krausOf (LC.boxA2 S 0 τ H Y θ) (.mark f u v) = K from rfl, hfact, hKb0, hKu0]
      simp only [add_zero, Matrix.conjTranspose_mul, conjTranspose_liveProj, Matrix.mul_assoc,
        reduceCtorEq, ↓reduceIte]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

/-- **Exact `6n` High-family `FullReductionTarget`** (given realizations of `newA` and mixed
unitarity of `oldHighB`). Works at any `D` with `S : TC.Sectors k D` (in particular `D = 6 · 2^k`). -/
theorem high_full_reduction_of_realizes [NeZero D] (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k)
    (newA : LC.Theta2 k → Box D)
    (hA : ∀ θ, RealizesActive S (highPolicy p hp)
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) ρ) (newA θ))
    (hB : ∀ θ, TD.IsMixedUnitary (oldHighB S θ).map) :
    FullReductionTarget (oldHighA S hp hτ H Y) (oldHighB S) newA (oldHighB S) := by
  refine ⟨fun θ => ⟨(hA θ).1, hB θ⟩, ?_⟩
  intro q M _ _ T
  refine ⟨M, inferInstance, inferInstance, highReduceTree S p T,
    fun b => boxCalls_highReduceTree_le S p T b, fun θ => ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    simp only [highReduceTree, ↓reduceIte]
    rw [eq_oldHighA_of_realizes_zero S hτ H Y θ (newA θ) (hA θ)]
  · simp only [highReduceTree, if_neg hp0]
    exact channelError_highReduceTreeAdapt_boxA2_le S hp hp0 hτ H Y θ (newA θ) (hA θ) T

/-- Exact `6n` High-family `FullReductionTarget` parameterized by `HighActiveTarget`. -/
theorem high_full_reduction [NeZero D] (hHigh : HighActiveTarget) (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) :
    ∃ newA : LC.Theta2 k → Box D,
      (∀ θ, RealizesActive S (highPolicy p hp)
        (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) ρ) (newA θ)) ∧
      FullReductionTarget (oldHighA S hp hτ H Y) (oldHighB S) newA (oldHighB S) := by
  choose newA hA using fun θ => (hHigh S p hp τ hτ H Y θ).1
  have hB : ∀ θ, TD.IsMixedUnitary (oldHighB S θ).map := fun θ => (hHigh S p hp τ hτ H Y θ).2
  exact ⟨newA, hA, high_full_reduction_of_realizes S hp hτ H Y newA hA hB⟩

end HighReduction

/-! ## Section 4: Exact `6n` Low-family path-0 reduction (`PathReductionTarget`) -/

section LowPathReduction

local instance instDecidableEqDat (k : ℕ) : DecidableEq (TC.Dat k) :=
  Fintype.decidablePiFintype

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Generic original regime-1 box as a channel (`Box D`). -/
def oldLowBox (S : TC.Sectors k D) {p η r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) : Box D :=
  krausChannel (TC.krausOf (LC.box1 S p η r X Z T).iso)
    (TC.krausOf_complete (LC.box1_iso S hp hη hr X Z T))

/-- Original regime-1 box `A` (`r = 1`). -/
def oldLowA (S : TC.Sectors k D) {pA ηA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) : Box D :=
  krausChannel (TC.krausOf (LC.boxA1 S pA ηA θ).iso)
    (TC.krausOf_complete (LC.boxA1_iso S hpA hηA θ))

/-- Original regime-1 box `B` (activation probability `r`). -/
def oldLowB (S : TC.Sectors k D) {pB ηB r : ℝ} (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) : Box D :=
  krausChannel (TC.krausOf (LC.boxB1 S pB ηB r θ).iso)
    (TC.krausOf_complete (LC.boxB1_iso S hpB hηB hr θ))

/-- Boolean indicator for the live subspace `Π_0 + Π_1` of `S`. -/
def isLive (S : TC.Sectors k D) (x : Fin D) : Bool :=
  (S.path x == some .zero) || (S.path x == some .one)

@[simp] theorem isLive_lvl_zero (S : TC.Sectors k D) (h : Fin 2) (u : TC.Dat k) :
    isLive S (S.lvl .zero h u) = true := by simp [isLive]

@[simp] theorem isLive_lvl_one (S : TC.Sectors k D) (h : Fin 2) (u : TC.Dat k) :
    isLive S (S.lvl .one h u) = true := by simp [isLive]

@[simp] theorem isLive_lvl_bot (S : TC.Sectors k D) (h : Fin 2) (u : TC.Dat k) :
    isLive S (S.lvl .bot h u) = false := by simp [isLive]

@[simp] theorem isLive_unusedLvl (S : TC.Sectors k D) (j : Fin (D - 6 * 2 ^ k)) :
    isLive S (S.unusedLvl j) = false := by simp [isLive]

theorem liveProj_apply_eq_isLive (S : TC.Sectors k D) (i j : Fin D) :
    liveProj S i j = if i = j ∧ isLive S i = true then 1 else 0 := by
  rw [liveProj_apply]
  rcases S.lvl_or_unusedLvl i with ⟨x, h, u, rfl⟩ | ⟨a, rfl⟩
  · cases x <;> simp
  · simp

theorem bot_add_unused_apply_eq_isLive (S : TC.Sectors k D) (i j : Fin D) :
    (S.pathProj .bot + S.unusedProj) i j = if i = j ∧ isLive S i = false then 1 else 0 := by
  have h1 := congrFun (congrFun (liveProj_add_bot_add_unused S) i) j
  simp only [Matrix.add_apply, Matrix.one_apply, liveProj_apply_eq_isLive] at h1
  rw [add_assoc] at h1
  have h2 : (S.pathProj .bot + S.unusedProj) i j =
      (if i = j then (1 : ℂ) else 0) - (if i = j ∧ isLive S i = true then 1 else 0) := by
    rw [Matrix.add_apply]
    linear_combination h1
  rw [h2]
  by_cases hij : i = j <;> cases hl : isLive S i <;> simp [hij]

theorem liveProj_mul_apply_eq (S : TC.Sectors k D) (M : CMatrix (Fin D)) (i j : Fin D) :
    (liveProj S * M) i j = if isLive S i = true then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [liveProj_apply_eq_isLive]; cases isLive S i <;> simp
  · intro w _ hw; rw [liveProj_apply_eq_isLive]; simp [Ne.symm hw]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_liveProj_apply_eq (S : TC.Sectors k D) (M : CMatrix (Fin D)) (i j : Fin D) :
    (M * liveProj S) i j = if isLive S j = true then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [liveProj_apply_eq_isLive]; cases isLive S j <;> simp
  · intro w _ hw; rw [liveProj_apply_eq_isLive]; simp [hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Activation split for `box1`: `Φ^(r) = r • Φ^(1) + (1 - r) • id`. -/
theorem ofKraus_box1_split (S : TC.Sectors k D) {p η r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (ρ : CMatrix (Fin D)) :
    MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η r X Z T).iso) ρ =
      (r : ℂ) • MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 X Z T).iso) ρ +
      ((1 - r : ℝ) : ℂ) • ρ := by
  rw [TC.EnvBox.krausOf_iso, TC.EnvBox.krausOf_iso, TC.ofKraus_apply, TC.ofKraus_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (LC.Lab1.idle : LC.Lab1 k κ)),
    ← Finset.add_sum_erase Finset.univ
      (fun l : LC.Lab1 k κ => (LC.box1 S p η 1 X Z T).kraus l * ρ *
        ((LC.box1 S p η 1 X Z T).kraus l)ᴴ) (Finset.mem_univ LC.Lab1.idle)]
  have hidle_r : (LC.box1 S p η r X Z T).kraus .idle * ρ *
      ((LC.box1 S p η r X Z T).kraus .idle)ᴴ = ((1 - r : ℝ) : ℂ) • ρ := by
    rw [LC.kraus_box1_idle, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hr.2)]
  have hidle_1 : (LC.box1 S p η 1 X Z T).kraus .idle * ρ *
      ((LC.box1 S p η 1 X Z T).kraus .idle)ᴴ = 0 := by
    rw [LC.kraus_box1_idle]; simp
  have hrest : ∑ l ∈ Finset.univ.erase (LC.Lab1.idle : LC.Lab1 k κ),
      (LC.box1 S p η r X Z T).kraus l * ρ * ((LC.box1 S p η r X Z T).kraus l)ᴴ =
      (r : ℂ) • ∑ l ∈ Finset.univ.erase (LC.Lab1.idle : LC.Lab1 k κ),
        (LC.box1 S p η 1 X Z T).kraus l * ρ * ((LC.box1 S p η 1 X Z T).kraus l)ᴴ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [LC.kraus_box1_of_ne_idle S p η r X Z T (Finset.ne_of_mem_erase hl),
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.1]
  rw [hidle_r, hidle_1, zero_add, hrest, add_comm]

theorem kraus_box1_one_idle (S : TC.Sectors k D) (p η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ))
    (T : LC.Pair (TC.Dat k)) :
    (LC.box1 S p η 1 X Z T).kraus .idle = 0 := by
  rw [LC.kraus_box1_idle]; simp

theorem pathProj_one_mul_kraus_box1_one_mul_pathProj_zero (S : TC.Sectors k D) (p η : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (l : LC.Lab1 k κ) :
    S.pathProj .one * ((LC.box1 S p η 1 X Z T).kraus l * S.pathProj .zero) =
      (LC.box1 S p η 1 X Z T).kraus l * S.pathProj .zero := by
  have hB_out : ∀ j v, S.pathProj .one * ((LC.box1 S p η 1 X Z T).B (.out j v) * S.pathProj .zero) =
      (LC.box1 S p η 1 X Z T).B (.out j v) * S.pathProj .zero := by
    intro j v
    simp only [LC.box1, Matrix.smul_mul, Matrix.mul_smul, TC.Sectors.pathProj,
      TC.Sectors.coreOp_mul_coreOp]
    simp
  have hB_ret : ∀ u a, (LC.box1 S p η 1 X Z T).B (.ret u a) * S.pathProj .zero = 0 := by
    intro u a
    simp only [LC.box1, Matrix.smul_mul, Finset.sum_mul, TC.Sectors.pathProj,
      TC.Sectors.coreOp_mul_coreOp]
    simp
  have hB_fail : ∀ u, (LC.box1 S p η 1 X Z T).B (.fail u) * S.pathProj .zero = 0 := by
    intro u
    simp only [LC.box1, Matrix.smul_mul, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp]
    simp
  cases l with
  | tagP j v =>
    rw [LC.kraus_box1_tagP, Matrix.smul_mul, Matrix.mul_smul, hB_out]
  | tagC u a =>
    rw [LC.kraus_box1_tagC, Matrix.smul_mul, hB_ret, smul_zero, Matrix.mul_zero]
  | core x y =>
    rw [LC.kraus_box1_core, Matrix.smul_mul, Matrix.add_mul, Finset.sum_mul, Finset.sum_mul]
    have h2 : ∑ u : TC.Dat k, (∑ a : TC.Dat k,
        ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl a) x *
          star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl u) y)) •
          (LC.box1 S p η 1 X Z T).B (.ret u a)) * S.pathProj .zero = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun a _ => by rw [Matrix.smul_mul, hB_ret, smul_zero]
    rw [h2, add_zero, Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hB_out]
  | fail u =>
    rw [LC.kraus_box1_fail, hB_fail, Matrix.mul_zero]
  | idle =>
    rw [kraus_box1_one_idle, Matrix.zero_mul, Matrix.mul_zero]
  | bot =>
    rw [LC.kraus_box1_bot, Matrix.smul_mul, TC.Sectors.pathProj_mul_pathProj_of_ne S (by decide),
      smul_zero, Matrix.mul_zero]
  | unused =>
    rw [LC.kraus_box1_unused, Matrix.smul_mul, TC.Sectors.unusedProj_mul_pathProj,
      smul_zero, Matrix.mul_zero]

theorem kraus_box1_one_apply_d0_eq_zero (S : TC.Sectors k D) (p η : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (l : LC.Lab1 k κ) :
    (LC.box1 S p η 1 X Z T).kraus l (S.lvl .zero 0 0) (S.lvl .zero 0 0) = 0 := by
  have h := congrFun (congrFun (pathProj_one_mul_kraus_box1_one_mul_pathProj_zero S p η X Z T l)
    (S.lvl .zero 0 0)) (S.lvl .zero 0 0)
  rw [pathProj_mul_apply, mul_pathProj_apply] at h
  simp at h
  exact h.symm

theorem sum_kraus_box1_one_sq_ne_d0 (S : TC.Sectors k D) {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    ∑ l : LC.Lab1 k κ, ∑ y : Fin D,
      (if y ≠ S.lvl .zero 0 0 then
        (LC.box1 S p η 1 X Z T).kraus l y (S.lvl .zero 0 0) *
          star ((LC.box1 S p η 1 X Z T).kraus l y (S.lvl .zero 0 0))
       else 0) = 1 := by
  have hcomp := congrFun (congrFun (TC.krausOf_complete
    (LC.box1_iso S hp hη ⟨zero_le_one, le_rfl⟩ X Z T)) (S.lvl .zero 0 0)) (S.lvl .zero 0 0)
  rw [TC.EnvBox.krausOf_iso] at hcomp
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    ↓reduceIte] at hcomp
  rw [← hcomp]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = S.lvl .zero 0 0
  · subst hy; simp [kraus_box1_one_apply_d0_eq_zero]
  · simp [hy, mul_comm]

theorem unusedProj_mul_kraus_box1_one_mul_liveProj (S : TC.Sectors k D) (p η : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (l : LC.Lab1 k κ) :
    S.unusedProj * ((LC.box1 S p η 1 X Z T).kraus l * liveProj S) = 0 := by
  have hB_out : ∀ j v, S.unusedProj * (LC.box1 S p η 1 X Z T).B (.out j v) = 0 := by
    intro j v; simp [LC.box1]
  have hB_ret : ∀ u a, S.unusedProj * (LC.box1 S p η 1 X Z T).B (.ret u a) = 0 := by
    intro u a
    simp only [LC.box1, Matrix.mul_smul, Matrix.mul_sum]
    simp
  have hB_fail : ∀ u, S.unusedProj * (LC.box1 S p η 1 X Z T).B (.fail u) = 0 := by
    intro u; simp [LC.box1]
  cases l with
  | tagP j v =>
    rw [LC.kraus_box1_tagP, ← Matrix.mul_assoc, Matrix.mul_smul, hB_out, smul_zero, Matrix.zero_mul]
  | tagC u a =>
    rw [LC.kraus_box1_tagC, ← Matrix.mul_assoc, Matrix.mul_smul, hB_ret, smul_zero, Matrix.zero_mul]
  | core x y =>
    rw [LC.kraus_box1_core, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sum,
      Matrix.mul_sum]
    have h1 : ∑ j : TC.Dat k, S.unusedProj * ∑ v : TC.Dat k,
        (if x = .inl j ∧ y = .inl v then (1 : ℂ) else 0) • (LC.box1 S p η 1 X Z T).B (.out j v) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [Matrix.mul_sum]
        exact Finset.sum_eq_zero fun v _ => by rw [Matrix.mul_smul, hB_out, smul_zero]
    have h2 : ∑ u : TC.Dat k, S.unusedProj * ∑ a : TC.Dat k,
        ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl a) x *
          star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl u) y)) •
          (LC.box1 S p η 1 X Z T).B (.ret u a) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        rw [Matrix.mul_sum]
        exact Finset.sum_eq_zero fun a _ => by rw [Matrix.mul_smul, hB_ret, smul_zero]
    rw [h1, h2, add_zero, smul_zero, Matrix.zero_mul]
  | fail u =>
    rw [LC.kraus_box1_fail, ← Matrix.mul_assoc, hB_fail, Matrix.zero_mul]
  | idle =>
    rw [kraus_box1_one_idle, Matrix.zero_mul, Matrix.mul_zero]
  | bot =>
    rw [LC.kraus_box1_bot, Matrix.smul_mul, pathProj_bot_mul_liveProj, smul_zero, Matrix.mul_zero]
  | unused =>
    rw [LC.kraus_box1_unused, Matrix.smul_mul, unusedProj_mul_liveProj, smul_zero, Matrix.mul_zero]

theorem liveProj_mul_kraus_box1_one_mul_liveProj_of_fail (S : TC.Sectors k D) (p η : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (u : TC.Dat k) :
    liveProj S * (LC.box1 S p η 1 X Z T).kraus (.fail u) * liveProj S = 0 := by
  rw [LC.kraus_box1_fail]
  simp only [LC.box1, liveProj, Matrix.add_mul, Matrix.mul_smul, TC.Sectors.pathProj,
    TC.Sectors.coreOp_mul_coreOp]
  simp

theorem pathProj_bot_mul_kraus_box1_one_mul_liveProj (S : TC.Sectors k D) (p η : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (l : LC.Lab1 k κ) :
    S.pathProj .bot * (LC.box1 S p η 1 X Z T).kraus l * liveProj S =
      match l with
      | .fail u => (LC.box1 S p η 1 X Z T).kraus (.fail u)
      | _ => 0 := by
  have hB_out : ∀ j v, S.pathProj .bot * (LC.box1 S p η 1 X Z T).B (.out j v) = 0 := by
    intro j v; simp [LC.box1, TC.Sectors.pathProj]
  have hB_ret : ∀ u a, S.pathProj .bot * (LC.box1 S p η 1 X Z T).B (.ret u a) = 0 := by
    intro u a
    simp only [LC.box1, Matrix.mul_smul, Matrix.mul_sum, TC.Sectors.pathProj,
      TC.Sectors.coreOp_mul_coreOp]
    simp
  cases l with
  | tagP j v =>
    rw [LC.kraus_box1_tagP, Matrix.mul_smul, hB_out, smul_zero, Matrix.zero_mul]
  | tagC u a =>
    rw [LC.kraus_box1_tagC, Matrix.mul_smul, hB_ret, smul_zero, Matrix.zero_mul]
  | core x y =>
    rw [LC.kraus_box1_core, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_sum]
    have h1 : ∑ j : TC.Dat k, S.pathProj .bot * ∑ v : TC.Dat k,
        (if x = .inl j ∧ y = .inl v then (1 : ℂ) else 0) • (LC.box1 S p η 1 X Z T).B (.out j v) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [Matrix.mul_sum]
        exact Finset.sum_eq_zero fun v _ => by rw [Matrix.mul_smul, hB_out, smul_zero]
    have h2 : ∑ u : TC.Dat k, S.pathProj .bot * ∑ a : TC.Dat k,
        ((X : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl a) x *
          star ((Z : Matrix (TC.Dat k ⊕ κ) (TC.Dat k ⊕ κ) ℂ) (.inl u) y)) •
          (LC.box1 S p η 1 X Z T).B (.ret u a) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        rw [Matrix.mul_sum]
        exact Finset.sum_eq_zero fun a _ => by rw [Matrix.mul_smul, hB_ret, smul_zero]
    rw [h1, h2, add_zero, smul_zero, Matrix.zero_mul]
  | fail u =>
    dsimp only
    rw [LC.kraus_box1_fail]
    simp only [LC.box1, liveProj, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp, Real.sqrt_one, Complex.ofReal_one, one_mul]
    simp
  | idle =>
    rw [kraus_box1_one_idle, Matrix.mul_zero, Matrix.zero_mul]
  | bot =>
    rw [LC.kraus_box1_bot, Matrix.mul_assoc, Matrix.smul_mul, pathProj_bot_mul_liveProj,
      smul_zero, Matrix.mul_zero]
  | unused =>
    rw [LC.kraus_box1_unused, Matrix.mul_assoc, Matrix.smul_mul, unusedProj_mul_liveProj,
      smul_zero, Matrix.mul_zero]

theorem liveProj_mul_kraus_box1_one_mul_liveProj_eq (S : TC.Sectors k D) (p η : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (l : LC.Lab1 k κ) :
    liveProj S * (LC.box1 S p η 1 X Z T).kraus l * liveProj S =
      match l with
      | .tagP j v => (LC.box1 S p η 1 X Z T).kraus (.tagP j v)
      | .tagC u a => (LC.box1 S p η 1 X Z T).kraus (.tagC u a)
      | .core x y => (LC.box1 S p η 1 X Z T).kraus (.core x y)
      | _ => 0 := by
  have hB_out : ∀ j v, liveProj S * (LC.box1 S p η 1 X Z T).B (.out j v) * liveProj S =
      (LC.box1 S p η 1 X Z T).B (.out j v) := by
    intro j v
    simp only [LC.box1, liveProj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp]
    simp
  have hB_ret : ∀ u a, liveProj S * (LC.box1 S p η 1 X Z T).B (.ret u a) * liveProj S =
      (LC.box1 S p η 1 X Z T).B (.ret u a) := by
    intro u a
    simp only [LC.box1, liveProj, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.add_mul, Matrix.mul_add, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp]
    simp
  cases l with
  | tagP j v =>
    dsimp only
    rw [LC.kraus_box1_tagP, Matrix.mul_smul, Matrix.smul_mul, hB_out]
  | tagC u a =>
    dsimp only
    rw [LC.kraus_box1_tagC, Matrix.mul_smul, Matrix.smul_mul, hB_ret]
  | core x y =>
    dsimp only
    rw [LC.kraus_box1_core, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul,
      Matrix.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hB_out]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hB_ret]
  | fail u => exact liveProj_mul_kraus_box1_one_mul_liveProj_of_fail S p η X Z T u
  | idle => rw [kraus_box1_one_idle, Matrix.mul_zero, Matrix.zero_mul]
  | bot => rw [LC.kraus_box1_bot, Matrix.mul_assoc, Matrix.smul_mul, pathProj_bot_mul_liveProj,
      smul_zero, Matrix.mul_zero]
  | unused => rw [LC.kraus_box1_unused, Matrix.mul_assoc, Matrix.smul_mul, unusedProj_mul_liveProj,
      smul_zero, Matrix.mul_zero]

/-- Kraus operators implementing the flag-data-erasure block of `eraseFlagData S`. -/
def eraseBotKraus (S : TC.Sectors k D) (v u : TC.Dat k) : CMatrix (Fin D) :=
  (Real.sqrt (2 ^ k) : ℂ)⁻¹ • S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single v u 1)

theorem sum_eraseBotKraus_adj_mul (S : TC.Sectors k D) :
    ∑ p : TC.Dat k × TC.Dat k, (eraseBotKraus S p.1 p.2)ᴴ * eraseBotKraus S p.1 p.2 =
      S.pathProj .bot := by
  have h2ne : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k two_ne_zero
  have hsq : (Real.sqrt (2 ^ k) : ℂ)⁻¹ * star (Real.sqrt (2 ^ k) : ℂ)⁻¹ = ((2 : ℂ) ^ k)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (pow_nonneg zero_le_two k), Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ v u : TC.Dat k,
      (eraseBotKraus S v u)ᴴ * eraseBotKraus S v u =
        ((2 : ℂ) ^ k)⁻¹ • S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single u u 1) := by
    intro v u
    simp only [eraseBotKraus, Matrix.conjTranspose_smul, TC.Sectors.conjTranspose_coreOp,
      Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      mul_one, hsq]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, TC.card_dat, ← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.smul_sum, smul_smul, mul_inv_cancel₀ h2ne, one_smul]
  ext i j
  rcases S.lvl_or_unusedLvl i with ⟨x₁, h₁, u₁, rfl⟩ | ⟨a, rfl⟩
  · rcases S.lvl_or_unusedLvl j with ⟨x₂, h₂, u₂, rfl⟩ | ⟨b, rfl⟩
    · simp only [Matrix.sum_apply, TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.pathProj,
        Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single u₁]
      · by_cases hx1 : (TC.Path.bot : TC.Path) = x₁ <;>
          by_cases hx2 : (TC.Path.bot : TC.Path) = x₂ <;>
          by_cases hh : h₁ = h₂ <;> by_cases hu : u₁ = u₂ <;> simp [hx1, hx2, hh, hu]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Matrix.sum_apply, TC.Sectors.pathProj]
  · simp [Matrix.sum_apply, TC.Sectors.pathProj]

theorem ofKraus_eraseBotKraus (S : TC.Sectors k D) (M : CMatrix (Fin D)) :
    ∑ p : TC.Dat k × TC.Dat k, eraseBotKraus S p.1 p.2 * M * (eraseBotKraus S p.1 p.2)ᴴ =
      ((2 : ℂ) ^ k)⁻¹ • S.coreOp (Matrix.single .bot .bot 1)
        (Matrix.of fun h g => ∑ u : TC.Dat k, M (S.lvl .bot h u) (S.lvl .bot g u)) 1 := by
  have hsq : star (Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (2 ^ k) : ℂ)⁻¹ = ((2 : ℂ) ^ k)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (pow_nonneg zero_le_two k), Complex.ofReal_pow, Complex.ofReal_ofNat]
  ext i j
  rcases S.lvl_or_unusedLvl i with ⟨x₁, h₁, u₁, rfl⟩ | ⟨a, rfl⟩
  · rcases S.lvl_or_unusedLvl j with ⟨x₂, h₂, u₂, rfl⟩ | ⟨b, rfl⟩
    · rw [Matrix.sum_apply, Fintype.sum_prod_type]
      have hterm : ∀ v u : TC.Dat k,
          (eraseBotKraus S v u * M * (eraseBotKraus S v u)ᴴ) (S.lvl x₁ h₁ u₁) (S.lvl x₂ h₂ u₂) =
          ((2 : ℂ) ^ k)⁻¹ *
            (if x₁ = .bot ∧ x₂ = .bot ∧ v = u₁ ∧ v = u₂ then
              M (S.lvl .bot h₁ u) (S.lvl .bot h₂ u) else 0) := by
        intro v u
        have h1 : (eraseBotKraus S v u * M * (eraseBotKraus S v u)ᴴ)
            (S.lvl x₁ h₁ u₁) (S.lvl x₂ h₂ u₂) =
            ((2 : ℂ) ^ k)⁻¹ *
              ((S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single v u 1) * M *
                S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single u v 1))
                (S.lvl x₁ h₁ u₁) (S.lvl x₂ h₂ u₂)) := by
          simp only [eraseBotKraus, Matrix.conjTranspose_smul, TC.Sectors.conjTranspose_coreOp,
            Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          rw [← mul_assoc, hsq]
        rw [h1]
        congr 1
        by_cases hc : x₁ = .bot ∧ x₂ = .bot ∧ v = u₁ ∧ v = u₂
        · rcases hc with ⟨rfl, rfl, rfl, h12⟩
          subst h12
          rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
          rw [Matrix.mul_apply, Finset.sum_eq_single (S.lvl .bot h₂ u)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (S.lvl .bot h₁ u)]
            · simp
            · intro y _ hy
              rcases S.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨cy, rfl⟩
              · cases py
                · simp
                · simp
                · by_cases hh : h₁ = hy' <;> by_cases hu : u = uy
                  · subst hh; subst hu; exact absurd rfl hy
                  · simp [TC.Sectors.coreOp_apply_lvl_lvl, hu]
                  · simp [TC.Sectors.coreOp_apply_lvl_lvl, hh]
                  · simp [TC.Sectors.coreOp_apply_lvl_lvl, hh]
              · simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            rcases S.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨cy, rfl⟩
            · cases py
              · simp
              · simp
              · by_cases hh : hy' = h₂ <;> by_cases hu : uy = u
                · subst hh; subst hu; exact absurd rfl hy
                · simp [TC.Sectors.coreOp_apply_lvl_lvl, Ne.symm hu]
                · simp [TC.Sectors.coreOp_apply_lvl_lvl, hh]
                · simp [TC.Sectors.coreOp_apply_lvl_lvl, hh]
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hc]
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [Matrix.mul_apply]
          rcases S.lvl_or_unusedLvl y with ⟨py, hy', uy, rfl⟩ | ⟨cy, rfl⟩
          · by_cases h2 : x₂ = .bot ∧ v = u₂
            · have h1 : ¬ (x₁ = .bot ∧ v = u₁) := fun h => hc ⟨h.1, h2.1, h.2, h2.2⟩
              have hL0 : ∑ z, S.coreOp (Matrix.single .bot .bot (1 : ℂ)) 1
                  (Matrix.single v u 1) (S.lvl x₁ h₁ u₁) z * M z (S.lvl py hy' uy) = 0 :=
                Finset.sum_eq_zero fun z _ => by
                  rcases S.lvl_or_unusedLvl z with ⟨pz, hz', uz, rfl⟩ | ⟨cz, rfl⟩
                  · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
                      Matrix.one_apply]
                    by_cases hx1 : x₁ = .bot
                    · have hv1 : v ≠ u₁ := fun hv => h1 ⟨hx1, hv⟩
                      simp [hx1, hv1]
                    · simp [Ne.symm hx1]
                  · simp
              rw [hL0, zero_mul]
            · simp only [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.one_apply]
              by_cases hx2 : x₂ = .bot
              · have hv2 : v ≠ u₂ := fun hv => h2 ⟨hx2, hv⟩
                simp [hx2, hv2]
              · simp [Ne.symm hx2]
          · simp
      simp_rw [hterm, ← Finset.mul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, TC.Sectors.coreOp_apply_lvl_lvl,
        Matrix.of_apply, Matrix.single_apply, Matrix.one_apply]
      congr 1
      by_cases hx1 : x₁ = .bot <;> by_cases hx2 : x₂ = .bot
      · subst hx1; subst hx2
        rw [Finset.sum_eq_single u₁]
        · by_cases hu : u₁ = u₂
          · subst hu; simp
          · simp [hu]
        · intro v _ hv; exact Finset.sum_eq_zero fun u _ => by simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hx1, hx2, eq_comm]
      · simp [hx1, hx2, eq_comm]
      · simp [hx1, hx2, eq_comm]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        TC.Sectors.coreOp_apply_unusedLvl_right, mul_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [eraseBotKraus, Matrix.smul_mul, Matrix.conjTranspose_smul,
        TC.Sectors.conjTranspose_coreOp, Matrix.smul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_zero fun y _ => by simp]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      TC.Sectors.coreOp_apply_unusedLvl_left, mul_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [eraseBotKraus, Matrix.smul_mul, Matrix.conjTranspose_smul,
      TC.Sectors.conjTranspose_coreOp, Matrix.smul_apply, Matrix.mul_apply]
    simp

theorem eraseFlagData_eq_live_add_eraseBot (S : TC.Sectors k D) (M : CMatrix (Fin D)) :
    eraseFlagData S M =
      liveProj S * M * liveProj S +
      ∑ p : TC.Dat k × TC.Dat k, eraseBotKraus S p.1 p.2 * M * (eraseBotKraus S p.1 p.2)ᴴ := by
  unfold eraseFlagData
  rw [ofKraus_eraseBotKraus, liveProj]

/-- Explicit data-erased fail Kraus operators `|⊥, h, v⟩⟨1, h, u|` scaled by `√(1-p) / √n`. -/
def failErasedKraus (S : TC.Sectors k D) (p : ℝ) (v u : TC.Dat k) : CMatrix (Fin D) :=
  ((Real.sqrt (2 ^ k) : ℂ)⁻¹ * (Real.sqrt (1 - p) : ℂ)) •
    S.coreOp (Matrix.single .bot .one 1) 1 (Matrix.single v u 1)

/-- Explicit Kraus family for `lowLive S p η X Z T (liveProj S * · * liveProj S)`. -/
def lowLiveKraus (S : TC.Sectors k D) (p η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ))
    (T : LC.Pair (TC.Dat k)) : LC.Lab1 k κ ⊕ (TC.Dat k × TC.Dat k) → CMatrix (Fin D) :=
  Sum.elim (fun l => liveProj S * (LC.box1 S p η 1 X Z T).kraus l * liveProj S)
    (fun q => failErasedKraus S p q.1 q.2)

theorem lowLive_eq_ofKraus (S : TC.Sectors k D) (p η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ))
    (T : LC.Pair (TC.Dat k)) (ρ : CMatrix (Fin D)) :
    lowLive S p η X Z T (liveProj S * ρ * liveProj S) =
      MatrixMap.ofKraus (lowLiveKraus S p η X Z T) ρ := by
  unfold lowLive
  rw [eraseFlagData_eq_live_add_eraseBot, TC.EnvBox.krausOf_iso, TC.ofKraus_apply,
    TC.ofKraus_apply, Fintype.sum_sum_type]
  congr 1
  · rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [lowLiveKraus, Sum.elim_inl, Matrix.conjTranspose_mul, conjTranspose_liveProj,
      Matrix.mul_assoc]
  · simp only [lowLiveKraus, Sum.elim_inr]
    have hprod : ∀ (v w : TC.Dat k) (l : LC.Lab1 k κ),
        eraseBotKraus S v w * ((LC.box1 S p η 1 X Z T).kraus l * liveProj S) =
          match l with
          | .fail u => if w = 0 then failErasedKraus S p v u else 0
          | _ => 0 := by
      intro v w l
      have hfactor : eraseBotKraus S v w = eraseBotKraus S v w * S.pathProj .bot := by
        simp only [eraseBotKraus, Matrix.smul_mul, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp]
        simp
      rw [hfactor, Matrix.mul_assoc, ← Matrix.mul_assoc (S.pathProj .bot),
        pathProj_bot_mul_kraus_box1_one_mul_liveProj]
      cases l with
      | fail u =>
        dsimp only
        rw [LC.kraus_box1_fail]
        simp only [eraseBotKraus, failErasedKraus, LC.box1, Real.sqrt_one, Complex.ofReal_one,
          one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, TC.Sectors.coreOp_mul_coreOp]
        by_cases hw : w = 0
        · subst hw; simp [mul_comm]
        · simp [hw, Matrix.single_mul_single_of_ne (1 : ℂ) v w 0 hw 1]
      | tagP _ _ => simp
      | tagC _ _ => simp
      | core _ _ => simp
      | idle => simp
      | bot => simp
      | unused => simp
    have hrewrite : ∀ p' : TC.Dat k × TC.Dat k,
        eraseBotKraus S p'.1 p'.2 *
          (∑ l : LC.Lab1 k κ, (LC.box1 S p η 1 X Z T).kraus l * (liveProj S * ρ * liveProj S) *
            ((LC.box1 S p η 1 X Z T).kraus l)ᴴ) * (eraseBotKraus S p'.1 p'.2)ᴴ =
        if p'.2 = 0 then
          ∑ u : TC.Dat k, failErasedKraus S p p'.1 u * ρ * (failErasedKraus S p p'.1 u)ᴴ
        else 0 := by
      intro ⟨v, w⟩
      rw [Matrix.mul_sum, Finset.sum_mul]
      have hterm : ∀ l : LC.Lab1 k κ,
          eraseBotKraus S v w *
            ((LC.box1 S p η 1 X Z T).kraus l * (liveProj S * ρ * liveProj S) *
              ((LC.box1 S p η 1 X Z T).kraus l)ᴴ) * (eraseBotKraus S v w)ᴴ =
          (eraseBotKraus S v w * ((LC.box1 S p η 1 X Z T).kraus l * liveProj S)) * ρ *
            (eraseBotKraus S v w * ((LC.box1 S p η 1 X Z T).kraus l * liveProj S))ᴴ := by
        intro l
        simp only [Matrix.conjTranspose_mul, conjTranspose_liveProj, Matrix.mul_assoc]
      simp_rw [hterm, hprod]
      rw [LC.Lab1.sum_univ]
      by_cases hw : w = 0
      · subst hw; simp
      · simp [hw]
    simp_rw [hrewrite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq']
    simp

/-! ### Coherent 1-call wrapper for `LowPathReduction` (`Tag6`, `enc6`, `dec6`) -/

/-- Ancilla tag `Option (Fin D)` for the exact `6n` low-family 1-call wrapper. -/
abbrev Tag6 (D : ℕ) := Option (Fin D)

/-- Isometry map sending live states `x ∈ L` to `(x, none)` and `x ∈ ⊥ ∪ U` to `(d₀, some x)`. -/
def encMap6 (S : TC.Sectors k D) (x : Fin D) : Fin D × Tag6 D :=
  if isLive S x then (x, none) else (S.lvl .zero 0 0, some x)

theorem encMap6_injective (S : TC.Sectors k D) : Function.Injective (encMap6 S) := by
  intro x y hxy
  unfold encMap6 at hxy
  cases hx : isLive S x <;> cases hy : isLive S y <;> simp [hx, hy] at hxy
  · exact hxy
  · exact hxy

/-- Isometric encoding matrix `Fin D → Fin D × Tag6 D`. -/
def enc6Iso (S : TC.Sectors k D) : Matrix (Fin D × Tag6 D) (Fin D) ℂ :=
  Matrix.of fun p x => if p = encMap6 S x then 1 else 0

theorem enc6Iso_isometry (S : TC.Sectors k D) : (enc6Iso S)ᴴ * enc6Iso S = 1 := by
  ext x y
  simp only [enc6Iso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (encMap6 S x)]
  · by_cases h : x = y
    · subst h; simp
    · have hne : encMap6 S x ≠ encMap6 S y := fun he => h (encMap6_injective S he)
      simp [h, hne]
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Encoding channel `Fin D → Fin D × Tag6 D` for the exact `6n` low-family wrapper. -/
def enc6 (S : TC.Sectors k D) : Channel (Fin D) (Fin D × Tag6 D) :=
  TC.isoChannel (enc6Iso S) (enc6Iso_isometry S)

/-- Index type for the 6 orthogonal Kraus blocks of `dec6`. -/
abbrev Dec6Idx (k D : ℕ) :=
  Unit ⊕ (TC.Dat k × TC.Dat k) ⊕ Unit ⊕ (Fin D × IncomingIdx k) ⊕ Fin D ⊕ Fin D

/-- The 6 orthogonal Kraus blocks of the `6n` low-family decoder `dec6`. -/
def dec6Kraus (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Dec6Idx k D → Matrix (Fin D) (Fin D × Tag6 D) ℂ
  | Sum.inl () => (enc6Iso S)ᴴ
  | Sum.inr (Sum.inl (v, u)) =>
      Matrix.of fun x q => if q.2 = none then eraseBotKraus S v u x q.1 else 0
  | Sum.inr (Sum.inr (Sum.inl ())) =>
      Matrix.of fun x q => if q.2 = none then S.unusedProj x q.1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))) =>
      Matrix.of fun x q =>
        if y ≠ S.lvl .zero 0 0 ∧ q.1 = y then
          match q.2 with
          | some z => incomingKraus S (lowPolicy p hp) m x z
          | none => 0
        else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) =>
      Matrix.of fun x q =>
        if y ≠ S.lvl .zero 0 0 ∧ q.1 = y then
          match q.2 with
          | some z => S.unusedProj x z
          | none => 0
        else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))) =>
      Matrix.of fun x q =>
        if q.1 = y then
          match q.2 with
          | some z => liveProj S x z
          | none => 0
        else 0

theorem dec6Kraus_complete (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Dec6Idx k D, (dec6Kraus S p hp i)ᴴ * dec6Kraus S p hp i = 1 := by
  ext ⟨y₁, t₁⟩ ⟨y₂, t₂⟩
  rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    Fintype.sum_unique (ι := Unit)]
  have hB1 : ((dec6Kraus S p hp (Sum.inl ()))ᴴ * dec6Kraus S p hp (Sum.inl ()))
      (y₁, t₁) (y₂, t₂) =
      match t₁, t₂ with
      | none, none => liveProj S y₁ y₂
      | some z₁, some z₂ =>
          if y₁ = S.lvl .zero 0 0 ∧ y₂ = S.lvl .zero 0 0 then
            (S.pathProj .bot + S.unusedProj) z₁ z₂
          else 0
      | _, _ => 0 := by
    simp only [dec6Kraus, Matrix.conjTranspose_conjTranspose, enc6Iso, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    cases t₁ with
    | none =>
      cases t₂ with
      | none =>
        dsimp only
        rw [liveProj_apply_eq_isLive, Finset.sum_eq_single y₁]
        · by_cases hy : y₁ = y₂
          · subst hy; cases hl : isLive S y₁ <;> simp [encMap6, hl]
          · cases hl : isLive S y₁ <;> simp [encMap6, hl, hy, Ne.symm hy]
        · intro x _ hx
          cases hl : isLive S x <;> simp [encMap6, hl, Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      | some z₂ =>
        refine Finset.sum_eq_zero fun x _ => ?_
        cases hl : isLive S x <;> simp [encMap6, hl]
    | some z₁ =>
      cases t₂ with
      | none =>
        refine Finset.sum_eq_zero fun x _ => ?_
        cases hl : isLive S x <;> simp [encMap6, hl]
      | some z₂ =>
        dsimp only
        rw [bot_add_unused_apply_eq_isLive, Finset.sum_eq_single z₁]
        · by_cases hz : z₁ = z₂
          · subst hz
            cases hl : isLive S z₁ <;>
              by_cases h1 : y₁ = S.lvl .zero 0 0 <;> by_cases h2 : y₂ = S.lvl .zero 0 0 <;>
              simp [encMap6, hl, h1, h2]
          · cases hl : isLive S z₁ <;>
              by_cases h1 : y₁ = S.lvl .zero 0 0 <;> by_cases h2 : y₂ = S.lvl .zero 0 0 <;>
              simp [encMap6, hl, hz, Ne.symm hz, h1, h2]
        · intro x _ hx
          cases hl : isLive S x <;> simp [encMap6, hl, Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hB2 : ∑ q : TC.Dat k × TC.Dat k,
      ((dec6Kraus S p hp (Sum.inr (Sum.inl q)))ᴴ * dec6Kraus S p hp (Sum.inr (Sum.inl q)))
        (y₁, t₁) (y₂, t₂) =
      if t₁ = none ∧ t₂ = none then S.pathProj .bot y₁ y₂ else 0 := by
    by_cases ht : t₁ = none ∧ t₂ = none
    · rcases ht with ⟨rfl, rfl⟩
      have hsum := congrFun (congrFun (sum_eraseBotKraus_adj_mul S) y₁) y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hsum
      simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        ↓reduceIte, and_self]
      exact hsum
    · simp only [if_neg ht]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : t₁ = none
      · have h2 : t₂ ≠ none := fun h => ht ⟨h1, h⟩; simp [h1, h2]
      · simp [h1]
  have hB3 : ((dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ()))))ᴴ *
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ())))) (y₁, t₁) (y₂, t₂) =
      if t₁ = none ∧ t₂ = none then S.unusedProj y₁ y₂ else 0 := by
    by_cases ht : t₁ = none ∧ t₂ = none
    · rcases ht with ⟨rfl, rfl⟩
      have hu : S.unusedProjᴴ * S.unusedProj = S.unusedProj := by
        rw [TC.Sectors.conjTranspose_unusedProj, TC.Sectors.unusedProj_mul_unusedProj]
      have h := congrFun (congrFun hu y₁) y₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
      simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        ↓reduceIte, and_self]
      exact h
    · simp only [if_neg ht, dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : t₁ = none
      · have h2 : t₂ ≠ none := fun h => ht ⟨h1, h⟩; simp [h1, h2]
      · simp [h1]
  have hB4 : ∑ ym : Fin D × IncomingIdx k,
      ((dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym)))))ᴴ *
        dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym))))) (y₁, t₁) (y₂, t₂) =
      if y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂ then
        match t₁, t₂ with
        | some z₁, some z₂ => S.pathProj .bot z₁ z₂
        | _, _ => 0
      else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hy : y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂
    · rcases hy with ⟨hy0, rfl⟩
      rw [Finset.sum_eq_single y₁]
      · simp only [hy0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        cases t₁ with
        | none => refine Finset.sum_eq_zero fun m _ => by simp [dec6Kraus, Matrix.mul_apply]
        | some z₁ =>
          cases t₂ with
          | none => refine Finset.sum_eq_zero fun m _ => by simp [dec6Kraus, Matrix.mul_apply]
          | some z₂ =>
            have hinc := congrFun (congrFun (sum_incomingKraus_adj_mul S (lowPolicy p hp)) z₁) z₂
            simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hinc
            simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
              hy0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            exact hinc
      · intro y _ hy'
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [if_neg hy]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => ?_
      simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : y ≠ S.lvl .zero 0 0 ∧ y₁ = y
      · have h2 : ¬ (y ≠ S.lvl .zero 0 0 ∧ y₂ = y) := fun h =>
          hy ⟨h1.2 ▸ h1.1, h1.2.trans h.2.symm⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
  have hB5 : ∑ y : Fin D,
      ((dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))))ᴴ *
        dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) (y₁, t₁) (y₂, t₂) =
      if y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂ then
        match t₁, t₂ with
        | some z₁, some z₂ => S.unusedProj z₁ z₂
        | _, _ => 0
      else 0 := by
    by_cases hy : y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂
    · rcases hy with ⟨hy0, rfl⟩
      rw [Finset.sum_eq_single y₁]
      · simp only [hy0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, dec6Kraus,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        cases t₁ with
        | none => simp
        | some z₁ =>
          cases t₂ with
          | none => simp
          | some z₂ =>
            have hu : S.unusedProjᴴ * S.unusedProj = S.unusedProj := by
              rw [TC.Sectors.conjTranspose_unusedProj, TC.Sectors.unusedProj_mul_unusedProj]
            have h := congrFun (congrFun hu z₁) z₂
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
            exact h
      · intro y _ hy'
        simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [if_neg hy]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : y ≠ S.lvl .zero 0 0 ∧ y₁ = y
      · have h2 : ¬ (y ≠ S.lvl .zero 0 0 ∧ y₂ = y) := fun h =>
          hy ⟨h1.2 ▸ h1.1, h1.2.trans h.2.symm⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
  have hB6 : ∑ y : Fin D,
      ((dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))))ᴴ *
        dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))) (y₁, t₁) (y₂, t₂) =
      if y₁ = y₂ then
        match t₁, t₂ with
        | some z₁, some z₂ => liveProj S z₁ z₂
        | _, _ => 0
      else 0 := by
    by_cases hy : y₁ = y₂
    · subst hy
      rw [Finset.sum_eq_single y₁]
      · simp only [↓reduceIte, dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply]
        cases t₁ with
        | none => simp
        | some z₁ =>
          cases t₂ with
          | none => simp
          | some z₂ =>
            have hl : (liveProj S)ᴴ * liveProj S = liveProj S := by simp
            have h := congrFun (congrFun hl z₁) z₂
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
            exact h
      · intro y _ hy'
        simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [if_neg hy]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [dec6Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : y₁ = y
      · have h2 : y₂ ≠ y := fun h => hy (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  rw [hB1, hB2, hB3, hB4, hB5, hB6, Matrix.one_apply]
  have hres : ∀ a b : Fin D,
      liveProj S a b + S.pathProj .bot a b + S.unusedProj a b = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun (liveProj_add_bot_add_unused S) a) b
    simpa [Matrix.add_apply, Matrix.one_apply] using h
  cases t₁ with
  | none =>
    cases t₂ with
    | none =>
      simp only [and_self, ↓reduceIte, ite_self, add_zero, Prod.mk.injEq, and_true, ← add_assoc]
      exact hres y₁ y₂
    | some z₂ => simp
  | some z₁ =>
    cases t₂ with
    | none => simp
    | some z₂ =>
      by_cases hy : y₁ = y₂
      · subst hy
        by_cases h0 : y₁ = S.lvl .zero 0 0
        · subst h0
          simp only [and_self, ↓reduceIte, reduceCtorEq, ne_eq, not_true_eq_false, false_and,
            zero_add, Prod.mk.injEq, true_and, Option.some.injEq, Matrix.add_apply]
          have h := hres z₁ z₂
          linear_combination h
        · simp only [h0, and_self, ↓reduceIte, reduceCtorEq, ne_eq, not_false_eq_true, zero_add,
            Prod.mk.injEq, true_and, Option.some.injEq]
          have h := hres z₁ z₂
          linear_combination h
      · have hnot0 : ¬ (y₁ = S.lvl .zero 0 0 ∧ y₂ = S.lvl .zero 0 0) :=
          fun h => hy (h.1.trans h.2.symm)
        simp [hy, hnot0]

/-- Decoding channel `Fin D × Tag6 D → Fin D` for the exact `6n` low-family wrapper. -/
def dec6 (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Channel (Fin D × Tag6 D) (Fin D) :=
  krausChannel (dec6Kraus S p hp) (dec6Kraus_complete S p hp)

theorem idChannel_prod_idChannel_map (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] :
    ((Channel.idChannel a).prod (Channel.idChannel b)).map =
      (LinearMap.id : MatrixMap (a × b) (a × b)) := by
  have hid : (Channel.idChannel a).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix a)) := by
    refine LinearMap.ext fun X => ?_
    rw [TC.ofKraus_apply, Fintype.sum_unique (ι := Unit)]
    simp [TC.idChannel_map_apply]
  rw [TC.prod_id_map_ofKraus b hid]
  refine LinearMap.ext fun W => ?_
  rw [TC.ofKraus_apply, Fintype.sum_unique (ι := Unit)]
  simp

theorem dec6_comp_id_comp_enc6 (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (dec6 S p hp).comp (((Channel.idChannel (Fin D)).prod (Channel.idChannel (Tag6 D))).comp
      (enc6 S)) = Channel.idChannel (Fin D) := by
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  have hid := idChannel_prod_idChannel_map (Fin D) (Tag6 D)
  have henc : (enc6 S).map ρ = enc6Iso S * ρ * (enc6Iso S)ᴴ := by
    rw [enc6, TC.isoChannel_map, TC.ofKraus_apply, Fintype.sum_unique (ι := Unit)]
  change (dec6 S p hp).map (((Channel.idChannel (Fin D)).prod
    (Channel.idChannel (Tag6 D))).map ((enc6 S).map ρ)) = (Channel.idChannel (Fin D)).map ρ
  rw [hid, LinearMap.id_apply, TC.idChannel_map_apply, henc]
  change MatrixMap.ofKraus (dec6Kraus S p hp) (enc6Iso S * ρ * (enc6Iso S)ᴴ) = ρ
  rw [TC.ofKraus_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    Fintype.sum_unique (ι := Unit)]
  have h1 : dec6Kraus S p hp (Sum.inl ()) * (enc6Iso S * ρ * (enc6Iso S)ᴴ) *
      (dec6Kraus S p hp (Sum.inl ()))ᴴ = ρ := by
    simp only [dec6Kraus, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
    rw [enc6Iso_isometry S, Matrix.one_mul, Matrix.mul_assoc, enc6Iso_isometry S, Matrix.mul_one]
  have h2 : ∀ q : TC.Dat k × TC.Dat k,
      dec6Kraus S p hp (Sum.inr (Sum.inl q)) * enc6Iso S = 0 := by
    intro ⟨v, u⟩
    ext x z
    simp only [dec6Kraus, enc6Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · rcases S.lvl_or_unusedLvl z with ⟨pz, hz, uz, rfl⟩ | ⟨jz, rfl⟩
      · rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩ <;>
          cases pz <;> simp [encMap6, eraseBotKraus]
      · simp [encMap6]
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ()))) * enc6Iso S = 0 := by
    ext x z
    simp only [dec6Kraus, enc6Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · rcases S.lvl_or_unusedLvl z with ⟨pz, hz, uz, rfl⟩ | ⟨jz, rfl⟩
      · rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩ <;>
          cases pz <;> simp [encMap6, TC.Sectors.unusedProj_apply]
      · simp [encMap6]
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : ∀ ym : Fin D × IncomingIdx k,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym)))) * enc6Iso S = 0 := by
    intro ⟨y, m⟩
    ext x z
    simp only [dec6Kraus, enc6Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · cases hl : isLive S z <;> simp [encMap6, hl]
      intro hy0 hy1; exact absurd hy1.symm hy0
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h5 : ∀ y : Fin D,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) * enc6Iso S = 0 := by
    intro y
    ext x z
    simp only [dec6Kraus, enc6Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · cases hl : isLive S z <;> simp [encMap6, hl]
      intro hy0 hy1; exact absurd hy1.symm hy0
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h6 : ∀ y : Fin D,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))) * enc6Iso S = 0 := by
    intro y
    ext x z
    simp only [dec6Kraus, enc6Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · cases hl : isLive S z
      · simp only [encMap6, hl, Bool.false_eq_true, ↓reduceIte, mul_one, liveProj_apply_eq_isLive]
        by_cases hxz : x = z
        · subst hxz; simp [hl]
        · simp [hxz]
      · simp [encMap6, hl]
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hz2 : ∑ q : TC.Dat k × TC.Dat k,
      dec6Kraus S p hp (Sum.inr (Sum.inl q)) * (enc6Iso S * ρ * (enc6Iso S)ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inl q)))ᴴ = 0 :=
    Finset.sum_eq_zero fun q _ => by simp only [← Matrix.mul_assoc, h2 q, Matrix.zero_mul]
  have hz3 : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ()))) * (enc6Iso S * ρ * (enc6Iso S)ᴴ) *
      (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ()))))ᴴ = 0 := by
    simp only [← Matrix.mul_assoc, h3, Matrix.zero_mul]
  have hz4 : ∑ ym : Fin D × IncomingIdx k,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym)))) *
        (enc6Iso S * ρ * (enc6Iso S)ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym)))))ᴴ = 0 :=
    Finset.sum_eq_zero fun ym _ => by simp only [← Matrix.mul_assoc, h4 ym, Matrix.zero_mul]
  have hz5 : ∑ y : Fin D,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) *
        (enc6Iso S * ρ * (enc6Iso S)ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))))ᴴ = 0 :=
    Finset.sum_eq_zero fun y _ => by simp only [← Matrix.mul_assoc, h5 y, Matrix.zero_mul]
  have hz6 : ∑ y : Fin D,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))) *
        (enc6Iso S * ρ * (enc6Iso S)ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))))ᴴ = 0 :=
    Finset.sum_eq_zero fun y _ => by simp only [← Matrix.mul_assoc, h6 y, Matrix.zero_mul]
  rw [hz2, hz3, hz4, hz5, hz6]
  simp

theorem dec6_comp_oldLowBox_one_comp_enc6 (S : TC.Sectors k D) {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (E : Box D) (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    (dec6 S p hp).comp (((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
      (Channel.idChannel (Tag6 D))).comp (enc6 S)) = E := by
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  let K : LC.Lab1 k κ → CMatrix (Fin D) := (LC.box1 S p η 1 X Z T).kraus
  have hprod_map : ((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
      (Channel.idChannel (Tag6 D))).map =
      MatrixMap.ofKraus (fun l : LC.Lab1 k κ => K l ⊗ₖ (1 : CMatrix (Tag6 D))) := by
    have hK : (oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).map = MatrixMap.ofKraus K := by
      change MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 X Z T).iso) = _
      rw [TC.EnvBox.krausOf_iso]
    exact TC.prod_id_map_ofKraus (Tag6 D) hK
  have henc : (enc6 S).map ρ = enc6Iso S * ρ * (enc6Iso S)ᴴ := by
    rw [enc6, TC.isoChannel_map, TC.ofKraus_apply, Fintype.sum_unique (ι := Unit)]
  change (dec6 S p hp).map (((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
    (Channel.idChannel (Tag6 D))).map ((enc6 S).map ρ)) = E.map ρ
  rw [henc, hprod_map, TC.ofKraus_apply]
  change MatrixMap.ofKraus (dec6Kraus S p hp)
    (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
      (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) = E.map ρ
  rw [TC.ofKraus_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    Fintype.sum_unique (ι := Unit)]
  have hprod_none : ∀ (M : CMatrix (Fin D)) (l : LC.Lab1 k κ),
      (Matrix.of fun (x : Fin D) (q : Fin D × Tag6 D) => if q.2 = none then M x q.1 else 0) *
        (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S = M * K l * liveProj S := by
    intro M l
    ext x z
    rw [mul_liveProj_apply_eq]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      enc6Iso]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · simp only [↓reduceIte, mul_one, Fintype.sum_prod_type]
      cases hl : isLive S z
      · simp only [encMap6, hl, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t _ => by cases t <;> simp
      · simp only [encMap6, hl, ↓reduceIte]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (none : Tag6 D)]
        · simp
        · intro t _ ht; simp [ht]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprod_some : ∀ (M : CMatrix (Fin D)) (y : Fin D) (l : LC.Lab1 k κ),
      (Matrix.of fun (x : Fin D) (q : Fin D × Tag6 D) =>
        if q.1 = y then match q.2 with | some z => M x z | none => 0 else 0) *
        (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S =
      K l y (S.lvl .zero 0 0) • (M * (S.pathProj .bot + S.unusedProj)) := by
    intro M y l
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      enc6Iso, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · simp only [↓reduceIte, mul_one, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · cases hl : isLive S z
        · simp only [encMap6, hl, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single (some z : Tag6 D)]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single z]
            · rw [bot_add_unused_apply_eq_isLive]; simp [hl, mul_comm]
            · intro w _ hw; rw [bot_add_unused_apply_eq_isLive]; simp [hw]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht; simp [ht]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [encMap6, hl, ↓reduceIte]
          have hL0 : ∑ t : Tag6 D, (match t with | some w => M x w | none => 0) *
              (K l y z * if t = none then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun t _ => by cases t <;> simp
          have hR0 : ∑ w : Fin D, M x w * (S.pathProj .bot + S.unusedProj) w z = 0 :=
            Finset.sum_eq_zero fun w _ => by
              rw [bot_add_unused_apply_eq_isLive]
              by_cases hw : w = z
              · subst hw; simp [hl]
              · simp [hw]
          rw [hL0, hR0, mul_zero]
      · intro y' _ hy'; exact Finset.sum_eq_zero fun t _ => by simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 1: `enc6Isoᴴ * (K l ⊗ 1) * enc6Iso = liveProj S * K l * liveProj S` (15 lines!)
  have hK1 : ∀ l : LC.Lab1 k κ,
      dec6Kraus S p hp (Sum.inl ()) * (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S =
        liveProj S * K l * liveProj S := by
    intro l
    ext x z
    rw [mul_liveProj_apply_eq, liveProj_mul_apply_eq]
    simp only [dec6Kraus, enc6Iso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (encMap6 S z)]
    · rw [Finset.sum_eq_single (encMap6 S x)]
      · simp only [↓reduceIte, star_one, one_mul, mul_one]
        cases hx : isLive S x <;> cases hz : isLive S z <;>
          simp [encMap6, hx, hz, K, kraus_box1_one_apply_d0_eq_zero]
      · intro p' _ hp'; simp [hp']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 4, 5, 6 via `hprod_some`:
  have hK4 : ∀ (y : Fin D) (m : IncomingIdx k) (l : LC.Lab1 k κ),
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m))))) *
        (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S =
      (if y ≠ S.lvl .zero 0 0 then K l y (S.lvl .zero 0 0) else 0) •
        incomingKraus S (lowPolicy p hp) m := by
    intro y m l
    by_cases hy : y ≠ S.lvl .zero 0 0
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmat : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m))))) =
          Matrix.of fun (x : Fin D) (q : Fin D × Tag6 D) =>
            if q.1 = y then match q.2 with
              | some z => incomingKraus S (lowPolicy p hp) m x z | none => 0 else 0 := by
        ext x q; simp [dec6Kraus, hy]
      rw [hmat, hprod_some (incomingKraus S (lowPolicy p hp) m) y l, Matrix.mul_add,
        incomingKraus_mul_pathProj_bot, incomingKraus_mul_unusedProj, add_zero]
    · simp only [hy, ↓reduceIte, zero_smul]
      have hmat : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m))))) = 0 := by
        ext x q; simp [dec6Kraus, hy]
      rw [hmat, Matrix.zero_mul, Matrix.zero_mul]
  have hK5 : ∀ (y : Fin D) (l : LC.Lab1 k κ),
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) *
        (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S =
      (if y ≠ S.lvl .zero 0 0 then K l y (S.lvl .zero 0 0) else 0) • S.unusedProj := by
    intro y l
    by_cases hy : y ≠ S.lvl .zero 0 0
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmat : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) =
          Matrix.of fun (x : Fin D) (q : Fin D × Tag6 D) =>
            if q.1 = y then match q.2 with | some z => S.unusedProj x z | none => 0 else 0 := by
        ext x q; simp [dec6Kraus, hy]
      rw [hmat, hprod_some S.unusedProj y l, Matrix.mul_add, TC.Sectors.unusedProj_mul_pathProj,
        TC.Sectors.unusedProj_mul_unusedProj, zero_add]
    · simp only [hy, ↓reduceIte, zero_smul]
      have hmat : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) = 0 := by
        ext x q; simp [dec6Kraus, hy]
      rw [hmat, Matrix.zero_mul, Matrix.zero_mul]
  have hK6 : ∀ (y : Fin D) (l : LC.Lab1 k κ),
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))) *
        (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S = 0 := by
    intro y l
    have hmat : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))) =
        Matrix.of fun (x : Fin D) (q : Fin D × Tag6 D) =>
          if q.1 = y then match q.2 with | some z => liveProj S x z | none => 0 else 0 := rfl
    rw [hmat, hprod_some (liveProj S) y l, Matrix.mul_add, liveProj_mul_pathProj_bot,
      liveProj_mul_unusedProj, add_zero, smul_zero]
  -- Helper for sandwiching `∑ l, (K l ⊗ 1) * (enc6Iso * ρ * enc6Isoᴴ) * (K l ⊗ 1)ᴴ`
  have hsand : ∀ (A : Matrix (Fin D) (Fin D × Tag6 D) ℂ),
      A * (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
        (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) * Aᴴ =
      ∑ l : LC.Lab1 k κ,
        (A * (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S) * ρ *
        (A * (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S)ᴴ := by
    intro A
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hS1 : dec6Kraus S p hp (Sum.inl ()) *
      (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
        (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
      (dec6Kraus S p hp (Sum.inl ()))ᴴ =
      liveProj S * MatrixMap.ofKraus K (liveProj S * ρ * liveProj S) * liveProj S := by
    rw [hsand, TC.ofKraus_apply, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hK1 l]
    simp only [Matrix.conjTranspose_mul, conjTranspose_liveProj, Matrix.mul_assoc]
  have hS2 : ∑ q : TC.Dat k × TC.Dat k,
      dec6Kraus S p hp (Sum.inr (Sum.inl q)) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
          (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inl q)))ᴴ =
      ∑ q : TC.Dat k × TC.Dat k,
        eraseBotKraus S q.1 q.2 * MatrixMap.ofKraus K (liveProj S * ρ * liveProj S) *
          (eraseBotKraus S q.1 q.2)ᴴ := by
    refine Finset.sum_congr rfl fun ⟨v, u⟩ _ => ?_
    rw [hsand, TC.ofKraus_apply, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show dec6Kraus S p hp (Sum.inr (Sum.inl (v, u))) * (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
      enc6Iso S = eraseBotKraus S v u * K l * liveProj S from hprod_none (eraseBotKraus S v u) l]
    simp only [Matrix.conjTranspose_mul, conjTranspose_liveProj, Matrix.mul_assoc]
  have hS3 : dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ()))) *
      (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
        (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
      (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ()))))ᴴ = 0 := by
    rw [hsand]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inl ()))) *
      (K l ⊗ₖ (1 : CMatrix (Tag6 D))) * enc6Iso S = S.unusedProj * K l * liveProj S from
      hprod_none S.unusedProj l, Matrix.mul_assoc S.unusedProj (K l) (liveProj S),
      unusedProj_mul_kraus_box1_one_mul_liveProj S p η X Z T l, Matrix.zero_mul, Matrix.zero_mul]
  have hcoeff : ∑ y : Fin D, ∑ l : LC.Lab1 k κ,
      (if y ≠ S.lvl .zero 0 0 then K l y (S.lvl .zero 0 0) * star (K l y (S.lvl .zero 0 0))
       else 0) = 1 := by
    rw [Finset.sum_comm]
    exact sum_kraus_box1_one_sq_ne_d0 S hp hη X Z T
  have hS4 : ∑ ym : Fin D × IncomingIdx k,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym)))) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
          (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym)))))ᴴ =
      incoming S (lowPolicy p hp) ρ := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (y : Fin D) (m : IncomingIdx k),
        dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m))))) *
          (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
            (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
          (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m))))))ᴴ =
        (∑ l : LC.Lab1 k κ, if y ≠ S.lvl .zero 0 0 then
            K l y (S.lvl .zero 0 0) * star (K l y (S.lvl .zero 0 0)) else 0) •
          (incomingKraus S (lowPolicy p hp) m * ρ * (incomingKraus S (lowPolicy p hp) m)ᴴ) := by
      intro y m
      rw [hsand, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hK4 y m l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      by_cases hy : y ≠ S.lvl .zero 0 0 <;> simp [hy]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hcoeff, one_smul]
    exact ofKraus_incomingKraus S (lowPolicy p hp) ρ
  have hS5 : ∑ y : Fin D,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
          (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))))ᴴ =
      S.unusedProj * ρ * S.unusedProj := by
    have hterm : ∀ y : Fin D,
        dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) *
          (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
            (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
          (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))))ᴴ =
        (∑ l : LC.Lab1 k κ, if y ≠ S.lvl .zero 0 0 then
            K l y (S.lvl .zero 0 0) * star (K l y (S.lvl .zero 0 0)) else 0) •
          (S.unusedProj * ρ * S.unusedProj) := by
      intro y
      rw [hsand, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hK5 y l, Matrix.conjTranspose_smul, TC.Sectors.conjTranspose_unusedProj,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      by_cases hy : y ≠ S.lvl .zero 0 0 <;> simp [hy]
    simp_rw [hterm, ← Finset.sum_smul, hcoeff, one_smul]
  have hS6 : ∑ y : Fin D,
      dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag6 D))) *
          (enc6Iso S * ρ * (enc6Iso S)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag6 D)))ᴴ) *
        (dec6Kraus S p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))))ᴴ = 0 :=
    Finset.sum_eq_zero fun y _ => by
      rw [hsand]
      exact Finset.sum_eq_zero fun l _ => by rw [hK6 y l, Matrix.zero_mul, Matrix.zero_mul]
  rw [hS1, hS2, hS3, hS4, hS5, hS6, add_zero, zero_add, ← add_assoc, ← add_assoc,
    ← eraseFlagData_eq_live_add_eraseBot]
  have hlow : eraseFlagData S (MatrixMap.ofKraus K (liveProj S * ρ * liveProj S)) =
      lowLive S p η X Z T (liveProj S * ρ * liveProj S) := by
    unfold lowLive
    rw [TC.EnvBox.krausOf_iso]
  rw [hlow]
  exact (hE.2 ρ).symm

/-- Master single-box identity for the exact `6n` coherent wrapper: works for ANY `r ∈ [0, 1]`
without the wrapper depending on `r`. -/
theorem dec6_comp_oldLowBox_comp_enc6 (S : TC.Sectors k D) {p η r : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (E : Box D) (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    (dec6 S p hp).comp (((oldLowBox S hp hη hr X Z T).prod
      (Channel.idChannel (Tag6 D))).comp (enc6 S)) =
      mixTwoBoxes r hr E (Channel.idChannel (Fin D)) := by
  have hact := dec6_comp_oldLowBox_one_comp_enc6 S hp hη X Z T E hE
  have hid := dec6_comp_id_comp_enc6 S p hp
  have hlin : ((oldLowBox S hp hη hr X Z T).prod (Channel.idChannel (Tag6 D))).map =
      (r : ℂ) • ((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
        (Channel.idChannel (Tag6 D))).map +
      ((1 - r : ℝ) : ℂ) • ((Channel.idChannel (Fin D)).prod
        (Channel.idChannel (Tag6 D))).map := by
    have hmap : (oldLowBox S hp hη hr X Z T).map =
        (r : ℂ) • (oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).map +
        ((1 - r : ℝ) : ℂ) • (Channel.idChannel (Fin D)).map := by
      refine LinearMap.ext fun ρ => ?_
      change MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η r X Z T).iso) ρ =
        (r : ℂ) • MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 X Z T).iso) ρ +
        ((1 - r : ℝ) : ℂ) • (Channel.idChannel (Fin D)).map ρ
      rw [TC.idChannel_map_apply]
      exact ofKraus_box1_split S hr X Z T ρ
    have hid_tag : (Channel.idChannel (Tag6 D)).map =
        (LinearMap.id : MatrixMap (Tag6 D) (Tag6 D)) :=
      LinearMap.ext TC.idChannel_map_apply
    have hprod_eq : ∀ Φ : Box D,
        (Φ.prod (Channel.idChannel (Tag6 D))).map =
          Φ.map.kron (LinearMap.id : MatrixMap (Tag6 D) (Tag6 D)) := by
      intro Φ
      change Φ.map.kron (Channel.idChannel (Tag6 D)).map = _
      rw [hid_tag]
    rw [hprod_eq, hprod_eq, hprod_eq, hmap]
    refine LinearMap.ext fun W => ?_
    have hW : W = ∑ t₁ : Tag6 D, ∑ t₂ : Tag6 D,
        (Matrix.of fun x y => W (x, t₁) (y, t₂)) ⊗ₖ Matrix.single t₁ t₂ (1 : ℂ) := by
      ext ⟨x, t₁⟩ ⟨y, t₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single t₁]
      · rw [Finset.sum_eq_single t₂]
        · simp
        · intro s₂ _ hs2; simp [hs2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s₁ _ hs1; exact Finset.sum_eq_zero fun s₂ _ => by simp [hs1]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hW]
    conv_rhs => rw [hW]
    simp only [map_sum, LinearMap.add_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [kron_apply_kron, kron_apply_kron, kron_apply_kron]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.add_kronecker, Matrix.smul_kronecker]
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  change (dec6 S p hp).map (((oldLowBox S hp hη hr X Z T).prod
    (Channel.idChannel (Tag6 D))).map ((enc6 S).map ρ)) =
    (mixTwoBoxes r hr E (Channel.idChannel (Fin D))).map ρ
  rw [hlin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_add, map_smul, map_smul, mixTwoBoxes_map, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply]
  have ha := congrArg (fun C : Box D => C.map ρ) hact
  have hi := congrArg (fun C : Box D => C.map ρ) hid
  exact congrArg₂ (· + ·) (congrArg ((r : ℂ) • ·) ha) (congrArg (((1 - r : ℝ) : ℂ) • ·) hi)

/-! ### End-of-circuit flag-data reset (`recover`, `recoverCh`) and path-0 switch identity -/

/-- Kraus operators resetting flag data `|⊥, h, v⟩ ↦ |⊥, h, 0⟩` while fixing `L ∪ U`. -/
def recoverKraus (S : TC.Sectors k D) : Option (TC.Dat k) → CMatrix (Fin D)
  | none => liveProj S + S.unusedProj
  | some v => S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1)

theorem recoverKraus_complete (S : TC.Sectors k D) :
    ∑ a : Option (TC.Dat k), (recoverKraus S a)ᴴ * recoverKraus S a = 1 := by
  rw [Fintype.sum_option]
  have hnone : (recoverKraus S none)ᴴ * recoverKraus S none = liveProj S + S.unusedProj := by
    simp only [recoverKraus, Matrix.conjTranspose_add, conjTranspose_liveProj,
      TC.Sectors.conjTranspose_unusedProj, Matrix.add_mul, Matrix.mul_add, liveProj_mul_self,
      liveProj_mul_unusedProj, unusedProj_mul_liveProj, TC.Sectors.unusedProj_mul_unusedProj,
      add_zero, zero_add]
  have hsome : ∑ v : TC.Dat k, (recoverKraus S (some v))ᴴ * recoverKraus S (some v) =
      S.pathProj .bot := by
    have hterm : ∀ v : TC.Dat k,
        (recoverKraus S (some v))ᴴ * recoverKraus S (some v) =
          S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single v v 1) := by
      intro v
      simp only [recoverKraus, TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_one,
        Matrix.conjTranspose_single, star_one, TC.Sectors.coreOp_mul_coreOp,
        Matrix.single_mul_single_same, mul_one]
    simp_rw [hterm]
    ext i j
    rcases S.lvl_or_unusedLvl i with ⟨x₁, h₁, u₁, rfl⟩ | ⟨a, rfl⟩
    · rcases S.lvl_or_unusedLvl j with ⟨x₂, h₂, u₂, rfl⟩ | ⟨b, rfl⟩
      · simp only [Matrix.sum_apply, TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.pathProj,
          Matrix.single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single u₁]
        · by_cases hx1 : (TC.Path.bot : TC.Path) = x₁ <;>
            by_cases hx2 : (TC.Path.bot : TC.Path) = x₂ <;>
            by_cases hh : h₁ = h₂ <;> by_cases hu : u₁ = u₂ <;> simp [hx1, hx2, hh, hu]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [Matrix.sum_apply, TC.Sectors.pathProj]
    · simp [Matrix.sum_apply, TC.Sectors.pathProj]
  rw [hnone, hsome]
  calc liveProj S + S.unusedProj + S.pathProj .bot
      = liveProj S + S.pathProj .bot + S.unusedProj := by abel
    _ = 1 := liveProj_add_bot_add_unused S

/-- Flag-data reset channel on `Fin D`. -/
def recover (S : TC.Sectors k D) : Box D :=
  krausChannel (recoverKraus S) (recoverKraus_complete S)

/-- Flag-data reset channel on `ControlTarget D = Fin 2 × Fin D` (identity on the control qubit). -/
def recoverCh (S : TC.Sectors k D) : Channel (ControlTarget D) (ControlTarget D) :=
  (Channel.idChannel (Fin 2)).prod (recover S)

/-- Lifting an equality on a projected subspace `P · P` to `Φ ⊗ id_R = Ψ ⊗ id_R`. -/
theorem kron_id_eq_of_proj_eq {a b R : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype R] [DecidableEq R] (Φ Ψ : MatrixMap a b) (P : CMatrix a)
    (heq : ∀ X : CMatrix a, Φ (P * X * P) = Ψ (P * X * P))
    (W : CMatrix (a × R)) (hW : (P ⊗ₖ (1 : CMatrix R)) * W * (P ⊗ₖ (1 : CMatrix R)) = W) :
    Φ.kron (LinearMap.id : MatrixMap R R) W = Ψ.kron (LinearMap.id : MatrixMap R R) W := by
  let block : R → R → CMatrix a := fun r₁ r₂ => Matrix.of fun i j => W (i, r₁) (j, r₂)
  have hdec : W = ∑ r₁ : R, ∑ r₂ : R, block r₁ r₂ ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ) := by
    ext ⟨i, r₁⟩ ⟨j, r₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, block, Matrix.of_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single r₂]
      · simp
      · intro s₂ _ hs2; simp [hs2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s₁ _ hs1; exact Finset.sum_eq_zero fun s₂ _ => by simp [hs1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hblock : ∀ r₁ r₂ : R, P * block r₁ r₂ * P = block r₁ r₂ := by
    intro r₁ r₂
    ext i j
    have h := congrFun (congrFun hW (i, r₁)) (j, r₂)
    change (P * block r₁ r₂ * P) i j = W (i, r₁) (j, r₂)
    rw [← h]
    simp only [block, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_comm, Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun j' _ => ?_
      congr 1
      rw [Finset.sum_comm, Finset.sum_eq_single r₁]
      · simp
      · intro s₁ _ hs1; exact Finset.sum_eq_zero fun i' _ => by simp [Ne.symm hs1]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro s₂ _ hs2; exact Finset.sum_eq_zero fun j' _ => by simp [hs2]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  rw [kron_apply_kron, kron_apply_kron, LinearMap.id_apply, ← hblock r₁ r₂, heq]

/-- Explicit Kraus family for an active low box `E` satisfying `RealizesActive`. -/
def activeLowNewKraus (S : TC.Sectors k D) (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    (LC.Lab1 k κ ⊕ (TC.Dat k × TC.Dat k)) ⊕ (IncomingIdx k ⊕ Unit) → CMatrix (Fin D) :=
  Sum.elim (lowLiveKraus S p η X Z T)
    (Sum.elim (incomingKraus S (lowPolicy p hp)) (fun _ => S.unusedProj))

theorem activeLowNewKraus_map (S : TC.Sectors k D) {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (E : Box D) (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    E.map = MatrixMap.ofKraus (activeLowNewKraus S p η hp X Z T) := by
  refine LinearMap.ext fun ρ => ?_
  have hEρ : E.map ρ = lowLive S p η X Z T (liveProj S * ρ * liveProj S) +
      incoming S (lowPolicy p hp) ρ + S.unusedProj * ρ * S.unusedProj := hE.2 ρ
  rw [hEρ, lowLive_eq_ofKraus]
  conv_rhs =>
    rw [TC.ofKraus_apply, Fintype.sum_sum_type,
      Fintype.sum_sum_type (α₁ := IncomingIdx k) (α₂ := Unit), Fintype.sum_unique (ι := Unit)]
  simp only [activeLowNewKraus, Sum.elim_inl, Sum.elim_inr,
    ← ofKraus_incomingKraus S (lowPolicy p hp) ρ, TC.ofKraus_apply,
    TC.Sectors.conjTranspose_unusedProj]
  rw [← add_assoc]

/-- Explicit Kraus family for `mixTwoBoxes r hr EB_act (idChannel (Fin D))`. -/
def mixedLowNewKraus (S : TC.Sectors k D) (p η r : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    ((LC.Lab1 k κ ⊕ (TC.Dat k × TC.Dat k)) ⊕ (IncomingIdx k ⊕ Unit)) ⊕ Unit → CMatrix (Fin D) :=
  Sum.elim (fun i => (Real.sqrt r : ℂ) • activeLowNewKraus S p η hp X Z T i)
    (fun _ => (Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin D)))

theorem mixedLowNewKraus_map (S : TC.Sectors k D) {p η r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (E : Box D) (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    (mixTwoBoxes r hr E (Channel.idChannel (Fin D))).map =
      MatrixMap.ofKraus (mixedLowNewKraus S p η r hp X Z T) := by
  refine LinearMap.ext fun ρ => ?_
  rw [mixTwoBoxes_map, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    TC.idChannel_map_apply, activeLowNewKraus_map S hp X Z T E hE]
  conv_rhs => rw [TC.ofKraus_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  rw [TC.ofKraus_apply]
  simp only [mixedLowNewKraus, Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr.1, Real.mul_self_sqrt (sub_nonneg.mpr hr.2), Finset.smul_sum]

theorem recoverKraus_mul_failErasedKraus (S : TC.Sectors k D) (p η : ℝ)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (v' v u : TC.Dat k) :
    recoverKraus S (some v') * failErasedKraus S p v u =
      if v' = v then (Real.sqrt (2 ^ k) : ℂ)⁻¹ • (LC.box1 S p η 1 X Z T).kraus (.fail u) else 0 := by
  rw [LC.kraus_box1_fail]
  simp only [recoverKraus, failErasedKraus, LC.box1, Real.sqrt_one, Complex.ofReal_one, one_mul,
    Matrix.mul_smul, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
    smul_smul]
  by_cases h : v' = v
  · subst h; simp
  · simp [h]

theorem recoverKraus_none_mul_liveProj (S : TC.Sectors k D) :
    recoverKraus S none * liveProj S = liveProj S := by
  simp only [recoverKraus, Matrix.add_mul, liveProj_mul_self, unusedProj_mul_liveProj, add_zero]

theorem recoverKraus_none_mul_pathProj_bot (S : TC.Sectors k D) :
    recoverKraus S none * S.pathProj .bot = 0 := by
  simp only [recoverKraus, Matrix.add_mul, liveProj_mul_pathProj_bot,
    TC.Sectors.unusedProj_mul_pathProj, add_zero]

theorem recoverKraus_some_mul_liveProj (S : TC.Sectors k D) (v : TC.Dat k) :
    recoverKraus S (some v) * liveProj S = 0 := by
  simp only [recoverKraus, liveProj, Matrix.mul_add, TC.Sectors.pathProj,
    TC.Sectors.coreOp_mul_coreOp]
  simp

theorem failErasedKraus_mul_pathProj_zero (S : TC.Sectors k D) (p : ℝ) (v u : TC.Dat k) :
    failErasedKraus S p v u * S.pathProj .zero = 0 := by
  simp only [failErasedKraus, Matrix.smul_mul, TC.Sectors.pathProj, TC.Sectors.coreOp_mul_coreOp]
  simp

/-- Helper: `switchKrausFull` acts block-diagonally on `Fin 2`. -/
theorem switchKrausFull_mul_kron_proj (A B Q : CMatrix (Fin D)) :
    switchKrausFull A B * ((1 : CMatrix (Fin 2)) ⊗ₖ Q) =
      Matrix.of fun p q =>
        if p.1 = q.1 then
          if p.1 = 0 then (B * A * Q) p.2 q.2 else (A * B * Q) p.2 q.2
        else 0 := by
  ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
  simp only [Matrix.mul_apply, switchKrausFull, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c₂]
  · by_cases hc : c₁ = c₂
    · subst hc
      fin_cases c₁
      · simp
      · simp
    · simp [hc]
  · intro c _ hc; exact Finset.sum_eq_zero fun y _ => by simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem kron_one_mul_switchKrausFull (R A B Q : CMatrix (Fin D)) :
    ((1 : CMatrix (Fin 2)) ⊗ₖ R) * (switchKrausFull A B * ((1 : CMatrix (Fin 2)) ⊗ₖ Q)) =
      Matrix.of fun p q =>
        if p.1 = q.1 then
          if p.1 = 0 then (R * B * A * Q) p.2 q.2 else (R * A * B * Q) p.2 q.2
        else 0 := by
  rw [switchKrausFull_mul_kron_proj]
  ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c₁]
  · by_cases hc : c₁ = c₂
    · subst hc
      fin_cases c₁
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_mul]
        have h : (R * (B * A * Q)) x₁ x₂ = (R * B * A * Q) x₁ x₂ := by
          simp only [Matrix.mul_assoc]
        simpa [Matrix.mul_apply] using h
      · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_mul, Fin.one_eq_zero_iff]
        have h : (R * (A * B * Q)) x₁ x₂ = (R * A * B * Q) x₁ x₂ := by
          simp only [Matrix.mul_assoc]
        simpa [Matrix.mul_apply] using h
    · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro c _ hc; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On path-0 inputs, applying `recoverCh S` after `channelSwitch newA newB` reproduces
`channelSwitch oldA oldB` identically. -/
theorem recoverCh_comp_channelSwitch_pathZero (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) (EA EB_act : Box D)
    (hEA : RealizesActive S (lowPolicy pA hpA) (lowLive S pA ηA θ.Xh θ.Zh θ.UA) EA)
    (hEB : RealizesActive S (lowPolicy pB hpB)
      (lowLive S pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) EB_act)
    (X : CMatrix (ControlTarget D)) :
    let P0 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero
    ((recoverCh S).comp (channelSwitch EA (mixTwoBoxes r hr EB_act (Channel.idChannel (Fin D))))).map
      (P0 * X * P0) =
    (channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).map (P0 * X * P0) := by
  intro P0
  classical
  let KA : LC.Lab1 k κ → CMatrix (Fin D) := (LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus
  let KB1 : LC.Lab1 k κ → CMatrix (Fin D) :=
    (LC.box1 S pB ηB 1 θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus
  let KB : LC.Lab1 k κ → CMatrix (Fin D) :=
    (LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus
  let KA' := activeLowNewKraus S pA ηA hpA θ.Xh θ.Zh θ.UA
  let KB' := mixedLowNewKraus S pB ηB r hpB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
  have hKA_map : (oldLowA S hpA hηA θ).map = MatrixMap.ofKraus KA := by
    change MatrixMap.ofKraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso) = _
    rw [TC.EnvBox.krausOf_iso]; rfl
  have hKB_map : (oldLowB S hpB hηB hr θ).map = MatrixMap.ofKraus KB := by
    change MatrixMap.ofKraus (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) = _
    rw [TC.EnvBox.krausOf_iso]; rfl
  have hKA'_map : EA.map = MatrixMap.ofKraus KA' :=
    activeLowNewKraus_map S hpA θ.Xh θ.Zh θ.UA EA hEA
  have hKB'_map : (mixTwoBoxes r hr EB_act (Channel.idChannel (Fin D))).map =
      MatrixMap.ofKraus KB' :=
    mixedLowNewKraus_map S hpB hr θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB EB_act hEB
  have hsw_old := switch_eq_of_representatives (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)
    KA KB hKA_map hKB_map
  have hsw_new := switch_eq_of_representatives EA
    (mixTwoBoxes r hr EB_act (Channel.idChannel (Fin D))) KA' KB' hKA'_map hKB'_map
  have hrec_map : (recoverCh S).map =
      MatrixMap.ofKraus (fun a : Option (TC.Dat k) => (1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a) := by
    refine LinearMap.ext fun W => ?_
    have hid2 : (Channel.idChannel (Fin 2)).map =
        (LinearMap.id : MatrixMap (Fin 2) (Fin 2)) :=
      LinearMap.ext TC.idChannel_map_apply
    have hprod2 : (recoverCh S).map =
        MatrixMap.kron (LinearMap.id : MatrixMap (Fin 2) (Fin 2)) (recover S).map := by
      change MatrixMap.kron (Channel.idChannel (Fin 2)).map (recover S).map = _
      rw [hid2]
    rw [hprod2]
    have hrec : (recover S).map = MatrixMap.ofKraus (recoverKraus S) := rfl
    have hW : W = ∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
        Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ (Matrix.of fun x y => W (c₁, x) (c₂, y)) := by
      ext ⟨c₁, x⟩ ⟨c₂, y⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single c₁]
      · rw [Finset.sum_eq_single c₂]
        · simp
        · intro d₂ _ hd2; simp [hd2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro d₁ _ hd1; exact Finset.sum_eq_zero fun d₂ _ => by simp [hd1]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hW]
    conv_rhs => rw [hW]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    rw [kron_apply_kron, LinearMap.id_apply, hrec, TC.ofKraus_apply, TC.ofKraus_apply]
    have hksum : Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ
        (∑ a : Option (TC.Dat k), recoverKraus S a * (Matrix.of fun x y => W (c₁, x) (c₂, y)) *
          (recoverKraus S a)ᴴ) =
        ∑ a : Option (TC.Dat k), Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ
          (recoverKraus S a * (Matrix.of fun x y => W (c₁, x) (c₂, y)) * (recoverKraus S a)ᴴ) := by
      ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [hksum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hP0_conj : P0ᴴ = P0 := by
    simp [P0, Matrix.conjTranspose_kronecker, TC.Sectors.conjTranspose_pathProj]
  have hP0_le_L : S.pathProj .zero = liveProj S * S.pathProj .zero :=
    (liveProj_mul_pathProj_zero S).symm
  have hL_KA_P0 : ∀ l, liveProj S * (KA l * S.pathProj .zero) = KA l * S.pathProj .zero := by
    intro l
    rw [← pathProj_one_mul_kraus_box1_one_mul_pathProj_zero S pA ηA θ.Xh θ.Zh θ.UA l,
      ← Matrix.mul_assoc, liveProj_mul_pathProj_one]
  have hL_KB1_P0 : ∀ l, liveProj S * (KB1 l * S.pathProj .zero) = KB1 l * S.pathProj .zero := by
    intro l
    rw [← pathProj_one_mul_kraus_box1_one_mul_pathProj_zero S pB ηB θ.Yh
      (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB l,
      ← Matrix.mul_assoc, liveProj_mul_pathProj_one]
  have hL_KB_P0 : ∀ l, liveProj S * (KB l * S.pathProj .zero) = KB l * S.pathProj .zero := by
    intro l
    by_cases hl : l = .idle
    · subst hl
      rw [show KB .idle = (Real.sqrt (1 - r) : ℂ) • 1 from LC.kraus_box1_idle S pB ηB r _ _ _,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← hP0_le_L]
    · rw [show KB l = (Real.sqrt r : ℂ) • KB1 l from
        LC.kraus_box1_of_ne_idle S pB ηB r _ _ _ hl, Matrix.smul_mul, Matrix.mul_smul, hL_KB1_P0]
  have hKA_live_P0 : ∀ l, (liveProj S * KA l * liveProj S) * S.pathProj .zero =
      KA l * S.pathProj .zero := by
    intro l
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hP0_le_L, hL_KA_P0]
  have hKB1_live_P0 : ∀ l, (liveProj S * KB1 l * liveProj S) * S.pathProj .zero =
      KB1 l * S.pathProj .zero := by
    intro l
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hP0_le_L, hL_KB1_P0]
  have hKA_fail_P0 : ∀ u, KA (.fail u) * S.pathProj .zero = 0 := by
    intro u
    rw [show KA (.fail u) = (LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus (.fail u) from rfl,
      LC.kraus_box1_fail]
    simp [LC.box1, TC.Sectors.pathProj]
  have hKB1_fail_P0 : ∀ u, KB1 (.fail u) * S.pathProj .zero = 0 := by
    intro u
    rw [show KB1 (.fail u) = (LC.box1 S pB ηB 1 θ.Yh
      (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus (.fail u) from rfl, LC.kraus_box1_fail]
    simp [LC.box1, TC.Sectors.pathProj]
  have hKB_fail_P0 : ∀ u, KB (.fail u) * S.pathProj .zero = 0 := by
    intro u
    rw [show KB (.fail u) = (Real.sqrt r : ℂ) • KB1 (.fail u) from
      LC.kraus_box1_of_ne_idle S pB ηB r _ _ _ (by simp), Matrix.smul_mul, hKB1_fail_P0, smul_zero]
  have hKB_of_ne_idle : ∀ l, l ≠ .idle → KB l = (Real.sqrt r : ℂ) • KB1 l :=
    fun l hl => LC.kraus_box1_of_ne_idle S pB ηB r _ _ _ hl
  have hKB_idle : KB .idle = (Real.sqrt (1 - r) : ℂ) • 1 :=
    LC.kraus_box1_idle S pB ηB r _ _ _
  have hinc_L : ∀ π (m : IncomingIdx k), incomingKraus S π m * liveProj S = 0 :=
    fun π m => incomingKraus_mul_liveProj S π m
  have hinc_P0 : ∀ π (m : IncomingIdx k), incomingKraus S π m * S.pathProj .zero = 0 := by
    intro π m; rw [hP0_le_L, ← Matrix.mul_assoc, hinc_L, Matrix.zero_mul]
  have hun_P0 : S.unusedProj * S.pathProj .zero = 0 := TC.Sectors.unusedProj_mul_pathProj S .zero
  have hKB'_P0_L : ∀ jB, liveProj S * (KB' jB * S.pathProj .zero) = KB' jB * S.pathProj .zero := by
    intro jB
    rcases jB with ((lB | ⟨v', u'⟩) | (mB | ⟨⟩)) | ⟨⟩
    · change liveProj S * (((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) *
        S.pathProj .zero) =
        ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) * S.pathProj .zero
      rw [Matrix.smul_mul, Matrix.mul_smul, hKB1_live_P0, hL_KB1_P0]
    · simp [KB', mixedLowNewKraus, activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
        failErasedKraus_mul_pathProj_zero]
    · simp [KB', mixedLowNewKraus, activeLowNewKraus, hinc_P0]
    · simp [KB', mixedLowNewKraus, activeLowNewKraus, hun_P0]
    · simp [KB', mixedLowNewKraus, ← hP0_le_L]
  let sw (A B : CMatrix (Fin D)) : CMatrix (ControlTarget D) :=
    (switchKrausFull A B * P0) * X * (switchKrausFull A B * P0)ᴴ
  let swR (R A B : CMatrix (Fin D)) : CMatrix (ControlTarget D) :=
    (((1 : CMatrix (Fin 2)) ⊗ₖ R) * (switchKrausFull A B * P0)) * X *
      (((1 : CMatrix (Fin 2)) ⊗ₖ R) * (switchKrausFull A B * P0))ᴴ
  change (recoverCh S).map
    ((channelSwitch EA (mixTwoBoxes r hr EB_act (Channel.idChannel (Fin D)))).map (P0 * X * P0)) =
    (channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).map (P0 * X * P0)
  rw [hsw_old, hsw_new, hrec_map, TC.ofKraus_apply]
  change ∑ a : Option (TC.Dat k),
      ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a) *
        (MatrixMap.ofKraus (fun p : _ × _ => switchKrausFull (KA' p.1) (KB' p.2)) (P0 * X * P0)) *
        ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a)ᴴ =
      MatrixMap.ofKraus (fun p : LC.Lab1 k κ × LC.Lab1 k κ =>
        switchKrausFull (KA p.1) (KB p.2)) (P0 * X * P0)
  rw [TC.ofKraus_apply, TC.ofKraus_apply]
  have hLHS : ∑ a : Option (TC.Dat k),
      ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a) *
        (∑ p : _ × _, switchKrausFull (KA' p.1) (KB' p.2) * (P0 * X * P0) *
          (switchKrausFull (KA' p.1) (KB' p.2))ᴴ) *
        ((1 : CMatrix (Fin 2)) ⊗ₖ recoverKraus S a)ᴴ =
      ∑ a : Option (TC.Dat k), ∑ i, ∑ j, swR (recoverKraus S a) (KA' i) (KB' j) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [swR, Matrix.conjTranspose_mul, hP0_conj, Matrix.mul_assoc]
  have hRHS : ∑ p : LC.Lab1 k κ × LC.Lab1 k κ,
      switchKrausFull (KA p.1) (KB p.2) * (P0 * X * P0) *
        (switchKrausFull (KA p.1) (KB p.2))ᴴ =
      ∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ, sw (KA lA) (KB lB) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun lA _ => Finset.sum_congr rfl fun lB _ => ?_
    simp only [sw, Matrix.conjTranspose_mul, hP0_conj, Matrix.mul_assoc]
  rw [hLHS, hRHS, Fintype.sum_option]
  have hswR_zero : ∀ R A B, R * B * A * S.pathProj .zero = 0 →
      R * A * B * S.pathProj .zero = 0 → swR R A B = 0 := by
    intro R A B h0 h1
    have hM : ((1 : CMatrix (Fin 2)) ⊗ₖ R) * (switchKrausFull A B * P0) = 0 := by
      rw [kron_one_mul_switchKrausFull]; ext p q; simp [h0, h1]
    unfold swR; rw [hM]; simp
  have hsw_zero : ∀ A B, B * A * S.pathProj .zero = 0 →
      A * B * S.pathProj .zero = 0 → sw A B = 0 := by
    intro A B h0 h1
    have hM : switchKrausFull A B * P0 = 0 := by
      rw [switchKrausFull_mul_kron_proj]; ext p q; simp [h0, h1]
    unfold sw; rw [hM]; simp
  have hswR_eq_sw : ∀ R A B A' B',
      R * B * A * S.pathProj .zero = B' * A' * S.pathProj .zero →
      R * A * B * S.pathProj .zero = A' * B' * S.pathProj .zero →
      swR R A B = sw A' B' := by
    intro R A B A' B' h0 h1
    have hM : ((1 : CMatrix (Fin 2)) ⊗ₖ R) * (switchKrausFull A B * P0) =
        switchKrausFull A' B' * P0 := by
      rw [kron_one_mul_switchKrausFull, switchKrausFull_mul_kron_proj]; ext p q; simp [h0, h1]
    unfold swR sw; rw [hM]
  have hswR_smul_sw : ∀ (c : ℂ) R A B A' B',
      R * B * A * S.pathProj .zero = c • (B' * A' * S.pathProj .zero) →
      R * A * B * S.pathProj .zero = c • (A' * B' * S.pathProj .zero) →
      swR R A B = (c * star c) • sw A' B' := by
    intro c R A B A' B' h0 h1
    have hM : ((1 : CMatrix (Fin 2)) ⊗ₖ R) * (switchKrausFull A B * P0) =
        c • (switchKrausFull A' B' * P0) := by
      rw [kron_one_mul_switchKrausFull, switchKrausFull_mul_kron_proj]
      ext p q; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h0, h1]
      split_ifs <;> simp
    unfold swR sw
    rw [hM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  -- Evaluate `a = none` part of LHS:
  have hLHS_none : ∑ i, ∑ j, swR (recoverKraus S none) (KA' i) (KB' j) =
      (∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ,
        sw (liveProj S * KA lA * liveProj S) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
      (∑ lA : LC.Lab1 k κ, sw (liveProj S * KA lA * liveProj S) (KB .idle)) := by
    simp_rw [Fintype.sum_sum_type]
    have hR_fail : ∀ p v u, recoverKraus S none * failErasedKraus S p v u = 0 := by
      intro p v u
      have hf : failErasedKraus S p v u = S.pathProj .bot * failErasedKraus S p v u := by
        simp [failErasedKraus, TC.Sectors.pathProj]
      rw [hf, ← Matrix.mul_assoc, recoverKraus_none_mul_pathProj_bot, Matrix.zero_mul]
    have hkill_fail_L : ∀ (v u : TC.Dat k) jB,
        swR (recoverKraus S none) (KA' (Sum.inl (Sum.inr (v, u)))) (KB' jB) = 0 := by
      intro v u jB
      refine hswR_zero _ _ _ ?_ ?_
      · simp [KA', activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
          failErasedKraus_mul_pathProj_zero]
      · simp [KA', activeLowNewKraus, lowLiveKraus, hR_fail]
    have hkill_incA : ∀ m jB,
        swR (recoverKraus S none) (KA' (Sum.inr (Sum.inl m))) (KB' jB) = 0 := by
      intro m jB
      refine hswR_zero _ _ _ ?_ ?_
      · simp [KA', activeLowNewKraus, Matrix.mul_assoc, hinc_P0]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hKB'_P0_L jB, ← Matrix.mul_assoc (KA' _),
          show KA' (Sum.inr (Sum.inl m)) = incomingKraus S (lowPolicy pA hpA) m from rfl,
          hinc_L, Matrix.zero_mul, Matrix.mul_zero]
    have hkill_unA : ∀ jB,
        swR (recoverKraus S none) (KA' (Sum.inr (Sum.inr ()))) (KB' jB) = 0 := by
      intro jB
      refine hswR_zero _ _ _ ?_ ?_
      · simp [KA', activeLowNewKraus, Matrix.mul_assoc, hun_P0]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hKB'_P0_L jB, ← Matrix.mul_assoc (KA' _),
          show KA' (Sum.inr (Sum.inr ())) = S.unusedProj from rfl,
          unusedProj_mul_liveProj, Matrix.zero_mul, Matrix.mul_zero]
    have hfailA0 : ∑ q : TC.Dat k × TC.Dat k,
        (((∑ lB, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inr q)))
            (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
          ∑ qB, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inr q)))
            (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
          (∑ mB, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inr q)))
            (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inr q)))
            (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inr q))) (KB' (Sum.inr uB))) = 0 :=
      Finset.sum_eq_zero fun ⟨v, u⟩ _ => by simp [hkill_fail_L v u]
    have hincA0 : ∑ m : IncomingIdx k,
        (((∑ lB, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inl m)))
            (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
          ∑ qB, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inl m)))
            (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
          (∑ mB, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inl m)))
            (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inl m)))
            (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inl m))) (KB' (Sum.inr uB))) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [hkill_incA m]
    have hunA0 : ∑ uA : Unit,
        (((∑ lB, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inr uA)))
            (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
          ∑ qB, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inr uA)))
            (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
          (∑ mB, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inr uA)))
            (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inr uA)))
            (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inr (Sum.inr uA))) (KB' (Sum.inr uB))) = 0 :=
      Finset.sum_eq_zero fun ⟨⟩ _ => by simp [hkill_unA]
    rw [hfailA0, hincA0, hunA0, add_zero, add_zero, add_zero]
    have hliveA : ∀ lA : LC.Lab1 k κ,
        (((∑ lB, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
          ∑ qB, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
          (∑ mB, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
          ∑ uB : Unit, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA))) (KB' (Sum.inr uB))) =
        (∑ lB, sw (liveProj S * KA lA * liveProj S)
          ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
        sw (liveProj S * KA lA * liveProj S) (KB .idle) := by
      intro lA
      have h1 : ∀ lB, swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
          (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) =
          sw (liveProj S * KA lA * liveProj S)
            ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) := by
        intro lB
        refine hswR_eq_sw _ _ _ _ _ ?_ ?_
        · change recoverKraus S none * ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) *
            (liveProj S * KA lA * liveProj S) * S.pathProj .zero = _
          simp only [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          simp only [← Matrix.mul_assoc, recoverKraus_none_mul_liveProj]
        · change recoverKraus S none * (liveProj S * KA lA * liveProj S) *
            ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) * S.pathProj .zero = _
          simp only [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          simp only [← Matrix.mul_assoc, recoverKraus_none_mul_liveProj]
      have h2 : ∀ qB : TC.Dat k × TC.Dat k,
          swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inl (Sum.inr qB)))) = 0 := by
        rintro ⟨v, u⟩
        refine hswR_zero _ _ _ ?_ ?_
        · simp [KB', mixedLowNewKraus, activeLowNewKraus, lowLiveKraus, hR_fail]
        · simp [KB', mixedLowNewKraus, activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
            failErasedKraus_mul_pathProj_zero]
      have h3 : ∀ mB : IncomingIdx k,
          swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) = 0 := by
        intro mB
        refine hswR_zero _ _ _ ?_ ?_
        · change recoverKraus S none * ((Real.sqrt r : ℂ) • incomingKraus S (lowPolicy pB hpB) mB) *
            (liveProj S * KA lA * liveProj S) * S.pathProj .zero = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.mul_assoc, hKA_live_P0, ← hL_KA_P0, ← Matrix.mul_assoc (incomingKraus _ _ _),
            hinc_L, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
        · simp [KB', mixedLowNewKraus, activeLowNewKraus, Matrix.mul_assoc, hinc_P0]
      have h4 : ∀ uB : Unit,
          swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inr (Sum.inr uB)))) = 0 := by
        intro ⟨⟩
        refine hswR_zero _ _ _ ?_ ?_
        · change recoverKraus S none * ((Real.sqrt r : ℂ) • S.unusedProj) *
            (liveProj S * KA lA * liveProj S) * S.pathProj .zero = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.mul_assoc, hKA_live_P0, ← hL_KA_P0, ← Matrix.mul_assoc S.unusedProj,
            unusedProj_mul_liveProj, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
        · simp [KB', mixedLowNewKraus, activeLowNewKraus, Matrix.mul_assoc, hun_P0]
      have h5 : swR (recoverKraus S none) (KA' (Sum.inl (Sum.inl lA))) (KB' (Sum.inr ())) =
          sw (liveProj S * KA lA * liveProj S) (KB .idle) := by
        refine hswR_eq_sw _ _ _ _ _ ?_ ?_
        · change recoverKraus S none * ((Real.sqrt (1 - r) : ℂ) • 1) *
            (liveProj S * KA lA * liveProj S) * S.pathProj .zero = _
          rw [hKB_idle]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
          congr 1
          simp only [← Matrix.mul_assoc, recoverKraus_none_mul_liveProj]
        · change recoverKraus S none * (liveProj S * KA lA * liveProj S) *
            ((Real.sqrt (1 - r) : ℂ) • 1) * S.pathProj .zero = _
          rw [hKB_idle]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          congr 1
          simp only [← Matrix.mul_assoc, recoverKraus_none_mul_liveProj]
      simp_rw [h1, h2, h3, h4, Fintype.sum_unique (ι := Unit), h5, Finset.sum_const_zero, add_zero]
    simp_rw [hliveA, Finset.sum_add_distrib]
  -- Evaluate `a = some v` part of LHS:
  have hLHS_some : ∑ v : TC.Dat k, ∑ i, ∑ j, swR (recoverKraus S (some v)) (KA' i) (KB' j) =
      (∑ lA : LC.Lab1 k κ, ∑ u : TC.Dat k, sw (liveProj S * KA lA * liveProj S) (KB (.fail u))) +
      (∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
        sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) := by
    have hR_live : ∀ v, recoverKraus S (some v) * liveProj S = 0 := recoverKraus_some_mul_liveProj S
    have hR_un : ∀ v, recoverKraus S (some v) * S.unusedProj = 0 := by
      intro v; simp [recoverKraus]
    have hper_v : ∀ v : TC.Dat k,
        ∑ i, ∑ j, swR (recoverKraus S (some v)) (KA' i) (KB' j) =
          ((2 : ℂ) ^ k)⁻¹ •
            ((∑ lA : LC.Lab1 k κ, ∑ u : TC.Dat k,
                sw (liveProj S * KA lA * liveProj S) (KB (.fail u))) +
             (∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
                sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)))) := by
      intro v
      have hsq : (Real.sqrt (2 ^ k) : ℂ)⁻¹ * star (Real.sqrt (2 ^ k) : ℂ)⁻¹ = ((2 : ℂ) ^ k)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (pow_nonneg zero_le_two k), Complex.ofReal_pow, Complex.ofReal_ofNat]
      simp_rw [Fintype.sum_sum_type]
      have hkill_incA : ∀ m jB,
          swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inl m))) (KB' jB) = 0 := by
        intro m jB
        refine hswR_zero _ _ _ ?_ ?_
        · simp [KA', activeLowNewKraus, Matrix.mul_assoc, hinc_P0]
        · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hKB'_P0_L jB, ← Matrix.mul_assoc (KA' _),
            show KA' (Sum.inr (Sum.inl m)) = incomingKraus S (lowPolicy pA hpA) m from rfl,
            hinc_L, Matrix.zero_mul, Matrix.mul_zero]
      have hkill_unA : ∀ jB,
          swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inr ()))) (KB' jB) = 0 := by
        intro jB
        refine hswR_zero _ _ _ ?_ ?_
        · simp [KA', activeLowNewKraus, Matrix.mul_assoc, hun_P0]
        · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hKB'_P0_L jB, ← Matrix.mul_assoc (KA' _),
            show KA' (Sum.inr (Sum.inr ())) = S.unusedProj from rfl,
            unusedProj_mul_liveProj, Matrix.zero_mul, Matrix.mul_zero]
      have hincA0 : ∑ m : IncomingIdx k,
          (((∑ lB, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inl m)))
              (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
            ∑ qB, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inl m)))
              (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
            (∑ mB, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inl m)))
              (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inl m)))
              (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inl m)))
              (KB' (Sum.inr uB))) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [hkill_incA m]
      have hunA0 : ∑ uA : Unit,
          (((∑ lB, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inr uA)))
              (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
            ∑ qB, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inr uA)))
              (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
            (∑ mB, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inr uA)))
              (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inr uA)))
              (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inr (Sum.inr uA)))
              (KB' (Sum.inr uB))) = 0 :=
        Finset.sum_eq_zero fun ⟨⟩ _ => by simp [hkill_unA]
      rw [hincA0, hunA0, add_zero, add_zero]
      have hpart1 : ∀ lA : LC.Lab1 k κ,
          (((∑ lB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
              (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
            ∑ qB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
              (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
            (∑ mB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
              (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
              (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
              (KB' (Sum.inr uB))) =
          ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k,
            sw (liveProj S * KA lA * liveProj S) (KB (.fail u)) := by
        intro lA
        have h1 : ∀ lB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) = 0 := by
          intro lB
          refine hswR_zero _ _ _ ?_ ?_
          · simp [KB', mixedLowNewKraus, activeLowNewKraus, lowLiveKraus, ← Matrix.mul_assoc,
              hR_live]
          · simp [KA', activeLowNewKraus, lowLiveKraus, ← Matrix.mul_assoc, hR_live]
        have h3 : ∀ mB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) = 0 := by
          intro mB
          refine hswR_zero _ _ _ ?_ ?_
          · change recoverKraus S (some v) * ((Real.sqrt r : ℂ) • incomingKraus S (lowPolicy pB hpB) mB) *
              (liveProj S * KA lA * liveProj S) * S.pathProj .zero = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
              Matrix.mul_assoc, hKA_live_P0, ← hL_KA_P0, ← Matrix.mul_assoc (incomingKraus _ _ _),
              hinc_L, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
          · simp [KB', mixedLowNewKraus, activeLowNewKraus, Matrix.mul_assoc, hinc_P0]
        have h4 : ∀ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inl (Sum.inr (Sum.inr uB)))) = 0 := by
          intro ⟨⟩
          refine hswR_zero _ _ _ ?_ ?_
          · simp [KB', mixedLowNewKraus, activeLowNewKraus, hR_un]
          · simp [KB', mixedLowNewKraus, activeLowNewKraus, Matrix.mul_assoc, hun_P0]
        have h5 : ∀ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
            (KB' (Sum.inr uB)) = 0 := by
          intro ⟨⟩
          refine hswR_zero _ _ _ ?_ ?_
          · simp [KA', KB', activeLowNewKraus, mixedLowNewKraus, lowLiveKraus, ← Matrix.mul_assoc,
              hR_live]
          · simp [KA', KB', activeLowNewKraus, mixedLowNewKraus, lowLiveKraus,
              ← Matrix.mul_assoc, hR_live]
        have h2 : ∑ qB : TC.Dat k × TC.Dat k,
            swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inl lA)))
              (KB' (Sum.inl (Sum.inl (Sum.inr qB)))) =
            ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k,
              sw (liveProj S * KA lA * liveProj S) (KB (.fail u)) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← hsq]
            refine hswR_smul_sw (Real.sqrt (2 ^ k) : ℂ)⁻¹ _ _ _ _ _ ?_ ?_
            · change recoverKraus S (some v) * ((Real.sqrt r : ℂ) • failErasedKraus S pB v u) *
                (liveProj S * KA lA * liveProj S) * S.pathProj .zero = _
              rw [Matrix.mul_smul, recoverKraus_mul_failErasedKraus S pB ηB θ.Yh
                (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB v v u, if_pos rfl,
                hKB_of_ne_idle (.fail u) (by simp)]
              simp only [Matrix.smul_mul, smul_smul, mul_comm (Real.sqrt r : ℂ)]
              rfl
            · change recoverKraus S (some v) * (liveProj S * KA lA * liveProj S) *
                ((Real.sqrt r : ℂ) • failErasedKraus S pB v u) * S.pathProj .zero = _
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul,
                failErasedKraus_mul_pathProj_zero, smul_zero, Matrix.mul_zero, Matrix.mul_zero,
                Matrix.mul_assoc, hKB_fail_P0, Matrix.mul_zero, smul_zero]
          · intro v' _ hv'
            refine Finset.sum_eq_zero fun u _ => hswR_zero _ _ _ ?_ ?_
            · change recoverKraus S (some v) * ((Real.sqrt r : ℂ) • failErasedKraus S pB v' u) *
                (liveProj S * KA lA * liveProj S) * S.pathProj .zero = 0
              rw [Matrix.mul_smul, recoverKraus_mul_failErasedKraus S pB ηB θ.Yh
                (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB v v' u, if_neg (Ne.symm hv')]
              simp
            · change recoverKraus S (some v) * (liveProj S * KA lA * liveProj S) *
                ((Real.sqrt r : ℂ) • failErasedKraus S pB v' u) * S.pathProj .zero = 0
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul,
                failErasedKraus_mul_pathProj_zero, smul_zero, Matrix.mul_zero, Matrix.mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1, h3, h4, h5, Finset.sum_const_zero, zero_add, add_zero, h2]
      have hpart2 : ∑ qA : TC.Dat k × TC.Dat k,
          (((∑ lB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr qA)))
              (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) +
            ∑ qB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr qA)))
              (KB' (Sum.inl (Sum.inl (Sum.inr qB))))) +
            (∑ mB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr qA)))
              (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr qA)))
              (KB' (Sum.inl (Sum.inr (Sum.inr uB)))))) +
            ∑ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr qA)))
              (KB' (Sum.inr uB))) =
          ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
            sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have h2 : ∀ qB : TC.Dat k × TC.Dat k,
              swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr (v, u))))
                (KB' (Sum.inl (Sum.inl (Sum.inr qB)))) = 0 := by
            rintro ⟨v', u'⟩
            refine hswR_zero _ _ _ ?_ ?_
            · simp [KA', activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero]
            · simp [KB', mixedLowNewKraus, activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero]
          have h3 : ∀ mB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr (v, u))))
              (KB' (Sum.inl (Sum.inr (Sum.inl mB)))) = 0 := by
            intro mB
            refine hswR_zero _ _ _ ?_ ?_
            · simp [KA', activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero]
            · simp [KB', mixedLowNewKraus, activeLowNewKraus, Matrix.mul_assoc, hinc_P0]
          have h4 : ∀ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr (v, u))))
              (KB' (Sum.inl (Sum.inr (Sum.inr uB)))) = 0 := by
            intro ⟨⟩
            refine hswR_zero _ _ _ ?_ ?_
            · simp [KA', activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero]
            · simp [KB', mixedLowNewKraus, activeLowNewKraus, Matrix.mul_assoc, hun_P0]
          have h5 : ∀ uB : Unit, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr (v, u))))
              (KB' (Sum.inr uB)) = 0 := by
            intro ⟨⟩
            refine hswR_zero _ _ _ ?_ ?_
            · simp [KA', activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero]
            · simp [KA', KB', activeLowNewKraus, mixedLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero]
          have h1 : ∀ lB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr (v, u))))
              (KB' (Sum.inl (Sum.inl (Sum.inl lB)))) =
              ((2 : ℂ) ^ k)⁻¹ • sw (KA (.fail u))
                ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) := by
            intro lB
            rw [← hsq]
            refine hswR_smul_sw (Real.sqrt (2 ^ k) : ℂ)⁻¹ _ _ _ _ _ ?_ ?_
            · simp [KA', activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero, hKA_fail_P0]
            · change recoverKraus S (some v) * failErasedKraus S pA v u *
                ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) * S.pathProj .zero = _
              rw [recoverKraus_mul_failErasedKraus S pA ηA θ.Xh θ.Zh θ.UA v v u, if_pos rfl]
              simp only [Matrix.smul_mul]
              rfl
          simp_rw [h1, h2, h3, h4, h5, Finset.sum_const_zero, add_zero, ← Finset.smul_sum]
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun u _ => ?_
          have hkill : ∀ jB, swR (recoverKraus S (some v)) (KA' (Sum.inl (Sum.inr (v', u))))
              (KB' jB) = 0 := by
            intro jB
            refine hswR_zero _ _ _ ?_ ?_
            · simp [KA', activeLowNewKraus, lowLiveKraus, Matrix.mul_assoc,
                failErasedKraus_mul_pathProj_zero]
            · change recoverKraus S (some v) * failErasedKraus S pA v' u * KB' jB * S.pathProj .zero = 0
              rw [recoverKraus_mul_failErasedKraus S pA ηA θ.Xh θ.Zh θ.UA v v' u,
                if_neg (Ne.symm hv')]
              simp
          simp [hkill]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpart1, ← Finset.smul_sum, hpart2, ← smul_add]
    simp_rw [hper_v, Finset.sum_const, Finset.card_univ, TC.card_dat,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul]
  rw [hLHS_none, hLHS_some]
  have hRHS_split : ∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ, sw (KA lA) (KB lB) =
      (∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ,
        sw (liveProj S * KA lA * liveProj S) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
      (∑ lA : LC.Lab1 k κ, sw (liveProj S * KA lA * liveProj S) (KB .idle)) +
      ((∑ lA : LC.Lab1 k κ, ∑ u : TC.Dat k, sw (liveProj S * KA lA * liveProj S) (KB (.fail u))) +
       (∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
          sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)))) := by
    have hKA_bot_P0 : KA .bot * S.pathProj .zero = 0 := by
      rw [show KA .bot = (Real.sqrt 1 : ℂ) • S.pathProj .bot from LC.kraus_box1_bot S pA ηA 1 _ _ _,
        Matrix.smul_mul, TC.Sectors.pathProj_mul_pathProj_of_ne S (by decide), smul_zero]
    have hKA_bot_L : KA .bot * liveProj S = 0 := by
      rw [show KA .bot = (Real.sqrt 1 : ℂ) • S.pathProj .bot from LC.kraus_box1_bot S pA ηA 1 _ _ _,
        Matrix.smul_mul, pathProj_bot_mul_liveProj, smul_zero]
    have hKA_un_L : KA .unused * liveProj S = 0 := by
      rw [show KA .unused = (Real.sqrt 1 : ℂ) • S.unusedProj from LC.kraus_box1_unused S pA ηA 1 _ _ _,
        Matrix.smul_mul, unusedProj_mul_liveProj, smul_zero]
    have hKB_bot_L : KB .bot * liveProj S = 0 := by
      rw [show KB .bot = (Real.sqrt r : ℂ) • S.pathProj .bot from LC.kraus_box1_bot S pB ηB r _ _ _,
        Matrix.smul_mul, pathProj_bot_mul_liveProj, smul_zero]
    have hKB_un_L : KB .unused * liveProj S = 0 := by
      rw [show KB .unused = (Real.sqrt r : ℂ) • S.unusedProj from LC.kraus_box1_unused S pB ηB r _ _ _,
        Matrix.smul_mul, unusedProj_mul_liveProj, smul_zero]
    have hKA_idle0 : KA .idle = 0 := kraus_box1_one_idle S pA ηA θ.Xh θ.Zh θ.UA
    have hsw_KA_idle : ∀ lB, sw (KA .idle) (KB lB) = 0 := fun lB =>
      hsw_zero _ _ (by rw [hKA_idle0, Matrix.mul_zero, Matrix.zero_mul])
        (by rw [hKA_idle0, Matrix.zero_mul, Matrix.zero_mul])
    have hsw_KA_bot : ∀ lB, sw (KA .bot) (KB lB) = 0 := fun lB =>
      hsw_zero _ _ (by rw [Matrix.mul_assoc, hKA_bot_P0, Matrix.mul_zero])
        (by rw [Matrix.mul_assoc, ← hL_KB_P0, ← Matrix.mul_assoc, hKA_bot_L, Matrix.zero_mul])
    have hsw_KA_un : ∀ lB, sw (KA .unused) (KB lB) = 0 := fun lB =>
      hsw_zero _ _ (by rw [Matrix.mul_assoc, hP0_le_L, ← Matrix.mul_assoc (KA _), hKA_un_L,
          Matrix.zero_mul, Matrix.mul_zero])
        (by rw [Matrix.mul_assoc, ← hL_KB_P0, ← Matrix.mul_assoc, hKA_un_L, Matrix.zero_mul])
    have hsw_KB_bot : ∀ lA, sw (KA lA) (KB .bot) = 0 := fun lA =>
      hsw_zero _ _ (by rw [Matrix.mul_assoc, ← hL_KA_P0, ← Matrix.mul_assoc, hKB_bot_L,
          Matrix.zero_mul])
        (by rw [Matrix.mul_assoc, hP0_le_L, ← Matrix.mul_assoc (KB _), hKB_bot_L,
          Matrix.zero_mul, Matrix.mul_zero])
    have hsw_KB_un : ∀ lA, sw (KA lA) (KB .unused) = 0 := fun lA =>
      hsw_zero _ _ (by rw [Matrix.mul_assoc, ← hL_KA_P0, ← Matrix.mul_assoc, hKB_un_L,
          Matrix.zero_mul])
        (by rw [Matrix.mul_assoc, hP0_le_L, ← Matrix.mul_assoc (KB _), hKB_un_L,
          Matrix.zero_mul, Matrix.mul_zero])
    have hsw_fail_fail : ∀ u u', sw (KA (.fail u)) (KB (.fail u')) = 0 := fun u u' =>
      hsw_zero _ _ (by rw [Matrix.mul_assoc, hKA_fail_P0, Matrix.mul_zero])
        (by rw [Matrix.mul_assoc, hKB_fail_P0, Matrix.mul_zero])
    have hsw_fail_idle : ∀ u, sw (KA (.fail u)) (KB .idle) = 0 := fun u =>
      hsw_zero _ _ (by rw [Matrix.mul_assoc, hKA_fail_P0, Matrix.mul_zero])
        (by rw [Matrix.mul_assoc, hKB_idle, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
          hKA_fail_P0, smul_zero])
    have hsw_zeroL : ∀ B, sw (0 : CMatrix (Fin D)) B = 0 := fun B =>
      hsw_zero _ _ (by simp) (by simp)
    have hsw_zeroR : ∀ A, sw A (0 : CMatrix (Fin D)) = 0 := fun A =>
      hsw_zero _ _ (by simp) (by simp)
    have hsum_live_A : ∀ (f : CMatrix (Fin D) → CMatrix (ControlTarget D)), f 0 = 0 →
        ∑ lA : LC.Lab1 k κ, f (liveProj S * KA lA * liveProj S) =
          (∑ j, ∑ v, f (KA (.tagP j v))) + (∑ u, ∑ a, f (KA (.tagC u a))) +
          (∑ x, ∑ y, f (KA (.core x y))) := by
      intro f hf0
      rw [LC.Lab1.sum_univ]
      simp [liveProj_mul_kraus_box1_one_mul_liveProj_eq, KA, hf0]
    have hsum_live_B : ∀ (A : CMatrix (Fin D)),
        ∑ lB : LC.Lab1 k κ, sw A ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) =
          (∑ j, ∑ v, sw A (KB (.tagP j v))) + (∑ u, ∑ a, sw A (KB (.tagC u a))) +
          (∑ x, ∑ y, sw A (KB (.core x y))) := by
      intro A
      rw [LC.Lab1.sum_univ]
      simp only [liveProj_mul_kraus_box1_one_mul_liveProj_eq, KB1, smul_zero, hsw_zeroR,
        Finset.sum_const_zero, add_zero]
      have h1 : ∀ j v, (Real.sqrt r : ℂ) • KB1 (.tagP j v) = KB (.tagP j v) :=
        fun j v => (hKB_of_ne_idle (.tagP j v) (by simp)).symm
      have h2 : ∀ u a, (Real.sqrt r : ℂ) • KB1 (.tagC u a) = KB (.tagC u a) :=
        fun u a => (hKB_of_ne_idle (.tagC u a) (by simp)).symm
      have h3 : ∀ x y, (Real.sqrt r : ℂ) • KB1 (.core x y) = KB (.core x y) :=
        fun x y => (hKB_of_ne_idle (.core x y) (by simp)).symm
      simp_rw [show ∀ j v, (Real.sqrt r : ℂ) • (LC.box1 S pB ηB 1 θ.Yh
          (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus (.tagP j v) = KB (.tagP j v) from h1,
        show ∀ u a, (Real.sqrt r : ℂ) • (LC.box1 S pB ηB 1 θ.Yh
          (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus (.tagC u a) = KB (.tagC u a) from h2,
        show ∀ x y, (Real.sqrt r : ℂ) • (LC.box1 S pB ηB 1 θ.Yh
          (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus (.core x y) = KB (.core x y) from h3]
    have hInner_RHS : ∀ lA : LC.Lab1 k κ,
        ∑ lB : LC.Lab1 k κ, sw (KA lA) (KB lB) =
          (∑ j, ∑ v, sw (KA lA) (KB (.tagP j v))) + (∑ u, ∑ a, sw (KA lA) (KB (.tagC u a))) +
          (∑ x, ∑ y, sw (KA lA) (KB (.core x y))) +
          (∑ u, sw (KA lA) (KB (.fail u))) + sw (KA lA) (KB .idle) := by
      intro lA
      rw [LC.Lab1.sum_univ, hsw_KB_bot, hsw_KB_un, add_zero, add_zero]
    rw [LC.Lab1.sum_univ]
    simp only [hsw_KA_idle, hsw_KA_bot, hsw_KA_un, Finset.sum_const_zero, add_zero]
    simp_rw [hInner_RHS]
    have hfail_row : ∑ u : TC.Dat k,
        ((∑ j, ∑ v, sw (KA (.fail u)) (KB (.tagP j v))) +
         (∑ u', ∑ a, sw (KA (.fail u)) (KB (.tagC u' a))) +
         (∑ x, ∑ y, sw (KA (.fail u)) (KB (.core x y))) +
         (∑ u', sw (KA (.fail u)) (KB (.fail u'))) +
         sw (KA (.fail u)) (KB .idle)) =
        ∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
          sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hsw_fail_fail, hsw_fail_idle, Finset.sum_const_zero, add_zero]
      exact (hsum_live_B (KA (.fail u))).symm
    rw [hfail_row]
    rw [hsum_live_A (fun A => ∑ lB : LC.Lab1 k κ,
      sw A ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)))
      (by simp [hsw_zeroL])]
    rw [hsum_live_A (fun A => sw A (KB .idle)) (hsw_zeroL _)]
    rw [hsum_live_A (fun A => ∑ u : TC.Dat k, sw A (KB (.fail u))) (by simp [hsw_zeroL])]
    simp_rw [hsum_live_B]
    simp only [Finset.sum_add_distrib]
    abel
  exact hRHS_split.symm

/-! ### Exact `6n` low-family path-0 reduction tree and main theorem (`PathReductionTarget`) -/

/-- The exact `6n` path-0 reduction tree: substitutes the 1-call coherent wrapper for both boxes
and appends the end-of-circuit flag-data reset `recoverCh S`. -/
def lowPathReduceTree (S : TC.Sectors k D)
    (pA : ℝ) (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (pB : ℝ) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M) :
    Simulator D q (Tag6 D × M) :=
  TC.mapOut (recoverCh S)
    (TC.subst (liftTagGadget (M := M) (enc6 S) (dec6 S pA hpA) false)
              (liftTagGadget (M := M) (enc6 S) (dec6 S pB hpB) true) T)

theorem boxCalls_lowPathReduceTree_le (S : TC.Sectors k D)
    (pA : ℝ) (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (pB : ℝ) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M) (b : Bool) :
    TC.boxCalls b (lowPathReduceTree S pA hpA pB hpB T) ≤ TC.boxCalls b T := by
  unfold lowPathReduceTree
  rw [TC.boxCalls_mapOut]
  have hsub := TC.boxCalls_subst_le b
    (liftTagGadget (M := M) (enc6 S) (dec6 S pA hpA) false)
    (liftTagGadget (M := M) (enc6 S) (dec6 S pB hpB) true) T
  have hgA := boxCalls_liftTagGadget_le (M := M) (enc6 S) (dec6 S pA hpA) false b
  have hgB := boxCalls_liftTagGadget_le (M := M) (enc6 S) (dec6 S pB hpB) true b
  cases b
  · simp only [↓reduceIte, Bool.true_eq_false] at hgA hgB
    calc TC.boxCalls false (TC.subst _ _ T)
        ≤ TC.boxCalls false T * TC.boxCalls false (liftTagGadget (M := M) (enc6 S) (dec6 S pA hpA) false) +
          TC.boxCalls true T * TC.boxCalls false (liftTagGadget (M := M) (enc6 S) (dec6 S pB hpB) true) := hsub
      _ ≤ TC.boxCalls false T * 1 + TC.boxCalls true T * 0 := by gcongr
      _ = TC.boxCalls false T := by ring
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgA hgB
    calc TC.boxCalls true (TC.subst _ _ T)
        ≤ TC.boxCalls false T * TC.boxCalls true (liftTagGadget (M := M) (enc6 S) (dec6 S pA hpA) false) +
          TC.boxCalls true T * TC.boxCalls true (liftTagGadget (M := M) (enc6 S) (dec6 S pB hpB) true) := hsub
      _ ≤ TC.boxCalls false T * 0 + TC.boxCalls true T * 1 := by gcongr
      _ = TC.boxCalls true T := by ring

theorem pathZeroAccurate_lowPathReduceTree [NeZero D] (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) (EA EB_act : Box D)
    (hEA : RealizesActive S (lowPolicy pA hpA) (lowLive S pA ηA θ.Xh θ.Zh θ.UA) EA)
    (hEB : RealizesActive S (lowPolicy pB hpB)
      (lowLive S pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) EB_act)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M) :
    PathZeroAccurate S (lowPathReduceTree S pA hpA pB hpB T)
      (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)
      (channelError T EA (mixTwoBoxes r hr EB_act (Channel.idChannel (Fin D)))) := by
  let newB : Box D := mixTwoBoxes r hr EB_act (Channel.idChannel (Fin D))
  have hgA : (liftTagGadget (M := M) (enc6 S) (dec6 S pA hpA) false).channel
      ((oldLowA S hpA hηA θ).prod (Channel.idChannel (Tag6 D × M)))
      ((oldLowB S hpB hηB hr θ).prod (Channel.idChannel (Tag6 D × M))) =
      EA.prod (Channel.idChannel M) := by
    rw [liftTagGadget_channel]
    change (((dec6 S pA hpA).comp (((oldLowBox S hpA hηA ⟨zero_le_one, le_rfl⟩
      θ.Xh θ.Zh θ.UA).prod (Channel.idChannel (Tag6 D))).comp (enc6 S))).prod
      (Channel.idChannel M)) = EA.prod (Channel.idChannel M)
    rw [dec6_comp_oldLowBox_one_comp_enc6 S hpA hηA θ.Xh θ.Zh θ.UA EA hEA]
  have hgB : (liftTagGadget (M := M) (enc6 S) (dec6 S pB hpB) true).channel
      ((oldLowA S hpA hηA θ).prod (Channel.idChannel (Tag6 D × M)))
      ((oldLowB S hpB hηB hr θ).prod (Channel.idChannel (Tag6 D × M))) =
      newB.prod (Channel.idChannel M) := by
    rw [liftTagGadget_channel]
    change (((dec6 S pB hpB).comp (((oldLowBox S hpB hηB hr
      θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).prod
      (Channel.idChannel (Tag6 D))).comp (enc6 S))).prod (Channel.idChannel M)) =
      newB.prod (Channel.idChannel M)
    rw [dec6_comp_oldLowBox_comp_enc6 S hpB hηB hr θ.Yh
      (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB EB_act hEB]
  have htree : (lowPathReduceTree S pA hpA pB hpB T).channel
      ((oldLowA S hpA hηA θ).prod (Channel.idChannel (Tag6 D × M)))
      ((oldLowB S hpB hηB hr θ).prod (Channel.idChannel (Tag6 D × M))) =
      (recoverCh S).comp (T.channel (EA.prod (Channel.idChannel M))
        (newB.prod (Channel.idChannel M))) := by
    rw [lowPathReduceTree, TC.mapOut_map, TC.subst_map, hgA, hgB]
  intro R _ _ ω hω
  let P0 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero
  have hω_proj : (P0 ⊗ₖ (1 : CMatrix R)) * ω.matrix * (P0 ⊗ₖ (1 : CMatrix R)) = ω.matrix := by
    ext ⟨⟨c₁, x₁⟩, r₁⟩ ⟨⟨c₂, x₂⟩, r₂⟩
    have hP0_apply : ∀ (p q : ControlTarget D × R),
        (P0 ⊗ₖ (1 : CMatrix R)) p q =
          if p = q ∧ S.path p.1.2 = some .zero then 1 else 0 := by
      rintro ⟨⟨a₁, y₁⟩, s₁⟩ ⟨⟨a₂, y₂⟩, s₂⟩
      simp only [P0, Matrix.kroneckerMap_apply, Matrix.one_apply, S.pathProj_apply]
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : y₁ = y₂ <;> by_cases h3 : s₁ = s₂ <;>
        by_cases h4 : S.path y₁ = some .zero <;> simp [h1, h2, h3, h4]
    simp only [Matrix.mul_apply, hP0_apply]
    rw [Finset.sum_eq_single ((c₂, x₂), r₂)]
    · rw [Finset.sum_eq_single ((c₁, x₁), r₁)]
      · by_cases h1 : S.path x₁ = some .zero <;> by_cases h2 : S.path x₂ = some .zero
        · simp [h1, h2]
        · have hn : ¬ ∃ h u, x₂ = S.lvl .zero h u := fun hex => h2 ((S.path_eq_some_iff).mpr hex)
          simp [h2, hω ((c₁, x₁), r₁) ((c₂, x₂), r₂) (Or.inr hn)]
        · have hn : ¬ ∃ h u, x₁ = S.lvl .zero h u := fun hex => h1 ((S.path_eq_some_iff).mpr hex)
          simp [h1, hω ((c₁, x₁), r₁) ((c₂, x₂), r₂) (Or.inl hn)]
        · have hn : ¬ ∃ h u, x₁ = S.lvl .zero h u := fun hex => h1 ((S.path_eq_some_iff).mpr hex)
          simp [h1, hω ((c₁, x₁), r₁) ((c₂, x₂), r₂) (Or.inl hn)]
      · intro p _ hp; simp [Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsw_apply : ((recoverCh S).prod (Channel.idChannel R)).applyState
      (((channelSwitch EA newB).prod (Channel.idChannel R)).applyState ω) =
      ((channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).prod
        (Channel.idChannel R)).applyState ω := by
    apply State.ext
    have hcomp : (((recoverCh S).prod (Channel.idChannel R)).comp
        ((channelSwitch EA newB).prod (Channel.idChannel R))) =
        ((recoverCh S).comp (channelSwitch EA newB)).prod (Channel.idChannel R) :=
      (TC.prod_comp_id R (recoverCh S) (channelSwitch EA newB)).symm
    have h1 : (((recoverCh S).prod (Channel.idChannel R)).applyState
        (((channelSwitch EA newB).prod (Channel.idChannel R)).applyState ω)).matrix =
        (((recoverCh S).comp (channelSwitch EA newB)).prod (Channel.idChannel R)).map ω.matrix := by
      rw [← hcomp]; rfl
    have hidR : (Channel.idChannel R).map = (LinearMap.id : MatrixMap R R) :=
      LinearMap.ext TC.idChannel_map_apply
    rw [h1]
    change MatrixMap.kron ((recoverCh S).comp (channelSwitch EA newB)).map
      (Channel.idChannel R).map ω.matrix =
      MatrixMap.kron (channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).map
        (Channel.idChannel R).map ω.matrix
    rw [hidR]
    exact kron_id_eq_of_proj_eq ((recoverCh S).comp (channelSwitch EA newB)).map
      (channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).map P0
      (fun X => recoverCh_comp_channelSwitch_pathZero S hpA hηA hpB hηB hr θ EA EB_act hEA hEB X)
      ω.matrix hω_proj
  have htree_apply : (((lowPathReduceTree S pA hpA pB hpB T).channel
        ((oldLowA S hpA hηA θ).prod (Channel.idChannel (Tag6 D × M)))
        ((oldLowB S hpB hηB hr θ).prod (Channel.idChannel (Tag6 D × M)))).prod
        (Channel.idChannel R)).applyState ω =
      ((recoverCh S).prod (Channel.idChannel R)).applyState
        (((T.channel (EA.prod (Channel.idChannel M)) (newB.prod (Channel.idChannel M))).prod
          (Channel.idChannel R)).applyState ω) := by
    apply State.ext
    rw [htree, TC.prod_comp_id R]
    rfl
  rw [htree_apply, ← hsw_apply]
  refine (Channel.normalizedTraceDistance_applyState_le
    ((recoverCh S).prod (Channel.idChannel R)) _ _).trans ?_
  exact (diamond_iff_all_references _ _ _).mp le_rfl R ω

/-- **Exact `6n` Low-family `PathReductionTarget`** (given active realizations of `EA` and `EB_act`). -/
theorem low_path_reduction_of_realizes [NeZero D] (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (newA EB_act : LC.Theta1 k κ → Box D)
    (hA : ∀ θ, RealizesActive S (lowPolicy pA hpA) (lowLive S pA ηA θ.Xh θ.Zh θ.UA) (newA θ))
    (hB : ∀ θ, RealizesActive S (lowPolicy pB hpB)
      (lowLive S pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) (EB_act θ)) :
    PathReductionTarget S (oldLowA S hpA hηA) (oldLowB S hpB hηB hr)
      newA (fun θ => mixTwoBoxes r hr (EB_act θ) (Channel.idChannel (Fin D))) := by
  refine ⟨fun θ => ⟨(hA θ).1,
    mixTwoBoxes_isMixedUnitary r hr (hB θ).1 (isMixedUnitary_idChannel D)⟩, ?_⟩
  intro q M _ _ T
  refine ⟨Tag6 D × M, inferInstance, inferInstance, lowPathReduceTree S pA hpA pB hpB T,
    fun b => boxCalls_lowPathReduceTree_le S pA hpA pB hpB T b, fun θ =>
      pathZeroAccurate_lowPathReduceTree S hpA hηA hpB hηB hr θ (newA θ) (EB_act θ)
        (hA θ) (hB θ) T⟩

/-- Exact `6n` Low-family `PathReductionTarget` parameterized by `LowActiveTarget`. -/
theorem low_path_reduction [NeZero D] (hLow : LowActiveTarget) (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ newA newB : LC.Theta1 k κ → Box D,
      PathReductionTarget S (oldLowA S hpA hηA) (oldLowB S hpB hηB hr) newA newB := by
  choose newA hA using fun θ : LC.Theta1 k κ =>
    hLow S pA hpA ηA hηA θ.Xh θ.Zh θ.UA
  choose EB_act hB using fun θ : LC.Theta1 k κ =>
    hLow S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
  exact ⟨newA, fun θ => mixTwoBoxes r hr (EB_act θ) (Channel.idChannel (Fin D)),
    low_path_reduction_of_realizes S hpA hηA hpB hηB hr newA EB_act hA hB⟩

end LowPathReduction

/-! ## Section 5: `8n` Low-family full reduction (`FullReductionTarget`) -/

section LowFullReduction8n

local instance instDecidableEqDat8 (k : ℕ) : DecidableEq (TC.Dat k) :=
  Fintype.decidablePiFintype

variable {k D d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Canonical equivalence `Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)` when `D + 2 · 2^k = d`. -/
def equiv8n {k D d : ℕ} (hd : D + 2 * 2 ^ k = d) : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k) :=
  (finCongr hd.symm).trans
    (finSumFinEquiv.symm.trans
      ((Equiv.refl (Fin D)).sumCongr
        (finProdFinEquiv.symm.trans ((Equiv.refl (Fin 2)).prodCongr finFunctionFinEquiv.symm))))

/-- Embedding of `Fin D` (`L ⊕ F₀ ⊕ U`) into `Fin d`. -/
def inD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (x : Fin D) : Fin d :=
  e8.symm (Sum.inl x)

/-- Embedding of the second flag sector `F₁` (`Fin 2 × TC.Dat k`) into `Fin d`. -/
def inF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (h : Fin 2) (u : TC.Dat k) : Fin d :=
  e8.symm (Sum.inr (h, u))

@[simp] theorem e8_inD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (x : Fin D) :
    e8 (inD e8 x) = Sum.inl x := e8.apply_symm_apply _

@[simp] theorem e8_inF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (h : Fin 2) (u : TC.Dat k) :
    e8 (inF1 e8 h u) = Sum.inr (h, u) := e8.apply_symm_apply _

@[simp] theorem inD_inj (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) {x y : Fin D} :
    inD e8 x = inD e8 y ↔ x = y := by simp [inD]

@[simp] theorem inF1_inj (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) {h₁ h₂ : Fin 2}
    {u₁ u₂ : TC.Dat k} :
    inF1 e8 h₁ u₁ = inF1 e8 h₂ u₂ ↔ h₁ = h₂ ∧ u₁ = u₂ := by simp [inF1]

@[simp] theorem inD_ne_inF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (x : Fin D)
    (h : Fin 2) (u : TC.Dat k) : inD e8 x ≠ inF1 e8 h u := by simp [inD, inF1]

@[simp] theorem inF1_ne_inD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (h : Fin 2)
    (u : TC.Dat k) (x : Fin D) : inF1 e8 h u ≠ inD e8 x := (inD_ne_inF1 e8 x h u).symm

theorem inD_or_inF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (i : Fin d) :
    (∃ x : Fin D, i = inD e8 x) ∨ (∃ h u, i = inF1 e8 h u) := by
  rcases hi : e8 i with x | ⟨h, u⟩
  · exact Or.inl ⟨x, (e8.symm_apply_eq.2 hi.symm).symm⟩
  · exact Or.inr ⟨h, u, (e8.symm_apply_eq.2 hi.symm).symm⟩

/-- Isometric embedding matrix `Fin D → Fin d`. -/
def isoD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) : Matrix (Fin d) (Fin D) ℂ :=
  Matrix.of fun i x => if i = inD e8 x then 1 else 0

theorem isoD_isometry (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (isoD e8)ᴴ * isoD e8 = 1 := by
  ext x y
  simp only [isoD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (inD e8 x)]
  · by_cases h : x = y <;> simp [h]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Projector onto the `Fin D` subspace inside `Fin d`. -/
def projD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) : CMatrix (Fin d) :=
  isoD e8 * (isoD e8)ᴴ

/-- Projector onto the second flag sector `F₁` inside `Fin d`. -/
def projF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) : CMatrix (Fin d) :=
  1 - projD e8

theorem projD_apply (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (i j : Fin d) :
    projD e8 i j = match e8 i with | Sum.inl _ => if i = j then 1 else 0 | Sum.inr _ => 0 := by
  rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
  · simp only [projD, isoD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, e8_inD]
    rw [Finset.sum_eq_single x]
    · by_cases h : inD e8 x = j <;> simp [h, Ne.symm]
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [projD, isoD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, e8_inF1]
    exact Finset.sum_eq_zero fun y _ => by simp

theorem projF1_apply (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (i j : Fin d) :
    projF1 e8 i j = match e8 i with | Sum.inl _ => 0 | Sum.inr _ => if i = j then 1 else 0 := by
  simp only [projF1, Matrix.sub_apply, Matrix.one_apply, projD_apply]
  cases e8 i <;> simp

@[simp] theorem projD_conjTranspose (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (projD e8)ᴴ = projD e8 := by
  simp [projD]

@[simp] theorem projF1_conjTranspose (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (projF1 e8)ᴴ = projF1 e8 := by
  simp [projF1]

@[simp] theorem projD_mul_projD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projD e8 * projD e8 = projD e8 := by
  unfold projD
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (isoD e8)ᴴ, isoD_isometry, Matrix.one_mul]

@[simp] theorem projD_mul_isoD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projD e8 * isoD e8 = isoD e8 := by
  unfold projD
  rw [Matrix.mul_assoc, isoD_isometry, Matrix.mul_one]

@[simp] theorem isoD_adj_mul_projD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (isoD e8)ᴴ * projD e8 = (isoD e8)ᴴ := by
  unfold projD
  rw [← Matrix.mul_assoc, isoD_isometry, Matrix.one_mul]

@[simp] theorem projF1_mul_isoD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projF1 e8 * isoD e8 = 0 := by
  simp [projF1, Matrix.sub_mul]

@[simp] theorem isoD_adj_mul_projF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (isoD e8)ᴴ * projF1 e8 = 0 := by
  simp [projF1, Matrix.mul_sub]

@[simp] theorem projD_mul_projF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projD e8 * projF1 e8 = 0 := by
  simp [projF1, Matrix.mul_sub]

@[simp] theorem projF1_mul_projD (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projF1 e8 * projD e8 = 0 := by
  simp [projF1, Matrix.sub_mul]

@[simp] theorem projF1_mul_projF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projF1 e8 * projF1 e8 = projF1 e8 := by
  simp [projF1, Matrix.sub_mul, Matrix.mul_sub]

theorem projD_add_projF1 (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projD e8 + projF1 e8 = 1 := by
  simp [projF1]

/-! ### Involutive flag-sector swap `F₀ ↔ F₁` (`swapFun`, `swapFlag`) -/

/-- Involutive permutation on `Fin d` swapping `inD (S.lvl .bot h u) ↔ inF1 h u` and fixing
`L ∪ U`. -/
def swapFun (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (i : Fin d) : Fin d :=
  match e8 i with
  | Sum.inr (h, u) => inD e8 (S.lvl .bot h u)
  | Sum.inl x =>
      match S.e x with
      | Sum.inl (.bot, h, u) => inF1 e8 h u
      | _ => i

@[simp] theorem swapFun_inF1 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (h : Fin 2) (u : TC.Dat k) :
    swapFun S e8 (inF1 e8 h u) = inD e8 (S.lvl .bot h u) := by
  simp [swapFun]

@[simp] theorem swapFun_inD_bot (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (h : Fin 2) (u : TC.Dat k) :
    swapFun S e8 (inD e8 (S.lvl .bot h u)) = inF1 e8 h u := by
  simp [swapFun]

@[simp] theorem swapFun_inD_zero (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (h : Fin 2) (u : TC.Dat k) :
    swapFun S e8 (inD e8 (S.lvl .zero h u)) = inD e8 (S.lvl .zero h u) := by
  simp [swapFun]

@[simp] theorem swapFun_inD_one (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (h : Fin 2) (u : TC.Dat k) :
    swapFun S e8 (inD e8 (S.lvl .one h u)) = inD e8 (S.lvl .one h u) := by
  simp [swapFun]

@[simp] theorem swapFun_inD_unused (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (j : Fin (D - 6 * 2 ^ k)) :
    swapFun S e8 (inD e8 (S.unusedLvl j)) = inD e8 (S.unusedLvl j) := by
  simp [swapFun]

@[simp] theorem swapFun_swapFun (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (i : Fin d) : swapFun S e8 (swapFun S e8 i) = i := by
  rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
  · rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩
    · cases px <;> simp
    · simp
  · simp

theorem swapFun_injective (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Function.Injective (swapFun S e8) :=
  Function.LeftInverse.injective (swapFun_swapFun S e8)

/-- Hermitian unitary permutation matrix swapping `F₀ ↔ F₁` on `Fin d`. -/
def swapFlag (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) : CMatrix (Fin d) :=
  Matrix.of fun i j => if i = swapFun S e8 j then 1 else 0

@[simp] theorem swapFlag_conjTranspose (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (swapFlag S e8)ᴴ = swapFlag S e8 := by
  ext i j
  simp only [swapFlag, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : j = swapFun S e8 i ↔ i = swapFun S e8 j := by
    constructor <;> intro h <;> rw [h, swapFun_swapFun]
  by_cases h : i = swapFun S e8 j
  · rw [if_pos h, if_pos (hiff.mpr h), star_one]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), star_zero]

@[simp] theorem swapFlag_mul_self (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    swapFlag S e8 * swapFlag S e8 = 1 := by
  ext i j
  simp only [swapFlag, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (swapFun S e8 j)]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapFlag_isometry (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (swapFlag S e8)ᴴ * swapFlag S e8 = 1 := by
  rw [swapFlag_conjTranspose, swapFlag_mul_self]

/-- `swapFlag S e8` bundled in `Matrix.unitaryGroup (Fin d) ℂ`. -/
def swapFlagU (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨swapFlag S e8, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact swapFlag_isometry S e8⟩

theorem swapFlag_mul_isoD_mul_liveProj (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    swapFlag S e8 * (isoD e8 * liveProj S) = isoD e8 * liveProj S := by
  ext i x
  simp only [swapFlag, isoD, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (swapFun S e8 i)]
  · rw [swapFun_swapFun]
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · rw [liveProj_apply_eq_isLive]
        rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩
        · cases px
          · have hiff : swapFun S e8 i = inD e8 (S.lvl .zero hx ux) ↔
                i = inD e8 (S.lvl .zero hx ux) := by
              constructor
              · intro h; rw [← swapFun_swapFun S e8 i, h, swapFun_inD_zero]
              · intro h; rw [h, swapFun_inD_zero]
            by_cases h : i = inD e8 (S.lvl .zero hx ux)
            · simp [h]
            · simp [h, mt hiff.mp h]
          · have hiff : swapFun S e8 i = inD e8 (S.lvl .one hx ux) ↔
                i = inD e8 (S.lvl .one hx ux) := by
              constructor
              · intro h; rw [← swapFun_swapFun S e8 i, h, swapFun_inD_one]
              · intro h; rw [h, swapFun_inD_one]
            by_cases h : i = inD e8 (S.lvl .one hx ux)
            · simp [h]
            · simp [h, mt hiff.mp h]
          · simp
        · simp
      · intro y _ hy; rw [liveProj_apply_eq_isLive]; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; rw [liveProj_apply_eq_isLive]; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    have hne : i ≠ swapFun S e8 m := fun h => hm (by rw [h, swapFun_swapFun])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapFlag_mul_isoD_mul_unusedProj (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    swapFlag S e8 * (isoD e8 * S.unusedProj) = isoD e8 * S.unusedProj := by
  ext i x
  simp only [swapFlag, isoD, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (swapFun S e8 i)]
  · rw [swapFun_swapFun]
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩
        · simp [TC.Sectors.unusedProj_apply]
        · have hiff : swapFun S e8 i = inD e8 (S.unusedLvl jx) ↔
              i = inD e8 (S.unusedLvl jx) := by
            constructor
            · intro h; rw [← swapFun_swapFun S e8 i, h, swapFun_inD_unused]
            · intro h; rw [h, swapFun_inD_unused]
          by_cases h : i = inD e8 (S.unusedLvl jx)
          · simp [h]
          · simp [h, mt hiff.mp h]
      · intro y _ hy; simp [TC.Sectors.unusedProj_apply, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; simp [TC.Sectors.unusedProj_apply, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    have hne : i ≠ swapFun S e8 m := fun h => hm (by rw [h, swapFun_swapFun])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapFlag_conj_F0_eq_projF1 (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    swapFlag S e8 * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) * swapFlag S e8 = projF1 e8 := by
  ext i j
  simp only [swapFlag, isoD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (swapFun S e8 j)]
  · rw [Finset.sum_eq_single (swapFun S e8 i)]
    · rw [swapFun_swapFun]
      simp only [↓reduceIte, one_mul, mul_one, projF1_apply]
      rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
      · simp only [e8_inD]
        rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩
        · cases px
          · exact Finset.sum_eq_zero fun y _ => by
              simp [S.pathProj_apply]; intro _
              exact Finset.sum_eq_zero fun z _ => by
                by_cases hz : S.lvl .zero hx ux = z
                · subst hz; simp
                · simp [hz]
          · exact Finset.sum_eq_zero fun y _ => by
              simp [S.pathProj_apply]; intro _
              exact Finset.sum_eq_zero fun z _ => by
                by_cases hz : S.lvl .one hx ux = z
                · subst hz; simp
                · simp [hz]
          · exact Finset.sum_eq_zero fun y _ => by simp
        · exact Finset.sum_eq_zero fun y _ => by
            simp [S.pathProj_apply]; intro _
            exact Finset.sum_eq_zero fun z _ => by
              by_cases hz : S.unusedLvl jx = z
              · subst hz; simp
              · simp [hz]
      · simp only [e8_inF1, swapFun_inF1]
        rw [Finset.sum_eq_single (S.lvl .bot h u)]
        · rw [Finset.sum_eq_single (S.lvl .bot h u)]
          · simp only [↓reduceIte, S.pathProj_apply, TC.Sectors.path_lvl, one_mul]
            have hiff : swapFun S e8 j = inD e8 (S.lvl .bot h u) ↔ inF1 e8 h u = j := by
              constructor
              · intro h'; rw [← swapFun_swapFun S e8 j, h', swapFun_inD_bot]
              · intro h'; rw [← h', swapFun_inF1]
            by_cases hj : inF1 e8 h u = j
            · simp [hj, hiff.mpr hj]
            · simp [hj, mt hiff.mp hj]
          · intro z _ hz; simp [Ne.symm hz]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro y _ hy
          have hL : ∑ z, (if inD e8 (S.lvl .bot h u) = inD e8 z then (1 : ℂ) else 0) *
              S.pathProj .bot z y = 0 := by
            rw [Finset.sum_eq_single (S.lvl .bot h u)]
            · simp [S.pathProj_apply, Ne.symm hy]
            · intro z _ hz; simp [Ne.symm hz]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [hL, zero_mul]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro m _ hm
      have hne : i ≠ swapFun S e8 m := fun h => hm (by rw [h, swapFun_swapFun])
      simp [hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro m _ hm; simp [hm]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem swapFlag_conj_projF1_eq_F0 (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    swapFlag S e8 * projF1 e8 * swapFlag S e8 = isoD e8 * S.pathProj .bot * (isoD e8)ᴴ := by
  rw [← swapFlag_conj_F0_eq_projF1 S e8]
  simp only [← Matrix.mul_assoc, swapFlag_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, swapFlag_mul_self, Matrix.mul_one]

theorem projF1_mul_swapFlag_adj_mul_self (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (projF1 e8 * swapFlag S e8)ᴴ * (projF1 e8 * swapFlag S e8) =
      isoD e8 * S.pathProj .bot * (isoD e8)ᴴ := by
  rw [Matrix.conjTranspose_mul, swapFlag_conjTranspose, projF1_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (projF1 e8), projF1_mul_projF1, ← Matrix.mul_assoc,
    swapFlag_conj_projF1_eq_F0]

theorem projF1_mul_swapFlag_eq_mul_F0 (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    projF1 e8 * swapFlag S e8 =
      projF1 e8 * swapFlag S e8 * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) := by
  calc projF1 e8 * swapFlag S e8
      = projF1 e8 * (projF1 e8 * swapFlag S e8) := by
          rw [← Matrix.mul_assoc, projF1_mul_projF1]
    _ = projF1 e8 * swapFlag S e8 * (swapFlag S e8 * projF1 e8 * swapFlag S e8) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (swapFlag S e8) (swapFlag S e8),
            swapFlag_mul_self, Matrix.one_mul]
    _ = projF1 e8 * swapFlag S e8 * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) := by
          rw [swapFlag_conj_projF1_eq_F0]

theorem pathProj_bot_mul_isoD_adj_mul_swapFlag (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    S.pathProj .bot * (isoD e8)ᴴ * swapFlag S e8 =
      S.pathProj .bot * (isoD e8)ᴴ * swapFlag S e8 * projF1 e8 := by
  have h1 : (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) * swapFlag S e8 =
      swapFlag S e8 * projF1 e8 := by
    rw [← swapFlag_conj_F0_eq_projF1 S e8]
    simp only [← Matrix.mul_assoc, swapFlag_mul_self, Matrix.one_mul]
  have h2 : (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) * swapFlag S e8 * projF1 e8 =
      (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) * swapFlag S e8 := by
    rw [h1, Matrix.mul_assoc, projF1_mul_projF1]
  have h3 := congrArg (fun M => (isoD e8)ᴴ * M) h2
  simp only [← Matrix.mul_assoc, isoD_isometry, Matrix.one_mul] at h3
  exact h3.symm

/-! ### Dephased extension (`dephaseExtend`) and active `8n` box (`extendActive`) -/

/-- Kraus operators for `dephaseExtend e8 E`: `E` on `Fin D` and `id` on `F₁`, dephased. -/
def dephaseExtendKraus (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (E : Box D) :
    Option (Fin D × Fin D) → CMatrix (Fin d)
  | none => projF1 e8
  | some idx => isoD e8 * E.kraus idx * (isoD e8)ᴴ

theorem dephaseExtendKraus_complete (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (E : Box D) :
    ∑ a : Option (Fin D × Fin D),
      (dephaseExtendKraus e8 E a)ᴴ * dephaseExtendKraus e8 E a = 1 := by
  rw [Fintype.sum_option]
  have hterm : ∀ idx : Fin D × Fin D,
      (dephaseExtendKraus e8 E (some idx))ᴴ * dephaseExtendKraus e8 E (some idx) =
        isoD e8 * ((E.kraus idx)ᴴ * E.kraus idx) * (isoD e8)ᴴ := by
    intro idx
    simp only [dephaseExtendKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = isoD e8 * (E.kraus idx)ᴴ * (((isoD e8)ᴴ * isoD e8) * E.kraus idx) * (isoD e8)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = isoD e8 * ((E.kraus idx)ᴴ * E.kraus idx) * (isoD e8)ᴴ := by
            rw [isoD_isometry, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, TC.kraus_complete_of_channel E, Matrix.mul_one]
  change (projF1 e8)ᴴ * projF1 e8 + projD e8 = 1
  rw [projF1_conjTranspose, projF1_mul_projF1, add_comm, projD_add_projF1]

/-- Dephased extension of `E : Box D` to `Box d`, acting as `E` on `Fin D` and `id` on `F₁`. -/
def dephaseExtend (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (E : Box D) : Box d :=
  krausChannel (dephaseExtendKraus e8 E) (dephaseExtendKraus_complete e8 E)

theorem dephaseExtend_map (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (E : Box D)
    (X : CMatrix (Fin d)) :
    (dephaseExtend e8 E).map X =
      isoD e8 * E.map ((isoD e8)ᴴ * X * isoD e8) * (isoD e8)ᴴ +
      projF1 e8 * X * projF1 e8 := by
  change MatrixMap.ofKraus (dephaseExtendKraus e8 E) X = _
  rw [TC.ofKraus_apply, Fintype.sum_option, E.map_eq_ofKraus, TC.ofKraus_apply, Matrix.mul_sum,
    Matrix.sum_mul, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [dephaseExtendKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  · simp [dephaseExtendKraus]

theorem dephaseExtend_isMixedUnitary (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {E : Box D} (hE : TD.IsMixedUnitary E.map) :
    TD.IsMixedUnitary (dephaseExtend e8 E).map := by
  let Z : CMatrix (Fin d) := projD e8 - projF1 e8
  have hZ : Z ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp [Z, Matrix.sub_mul, Matrix.mul_sub, projD_add_projF1]
  let ZU : Matrix.unitaryGroup (Fin d) ℂ := ⟨Z, hZ⟩
  let deph : MatrixMap (Fin d) (Fin d) :=
    ((1 / 2 : ℝ) : ℂ) • TD.unitaryConj (1 : CMatrix (Fin d)) +
    ((1 / 2 : ℝ) : ℂ) • TD.unitaryConj (ZU : CMatrix (Fin d))
  have hdeph_mu : TD.IsMixedUnitary deph := by
    refine ⟨Bool, inferInstance, fun _ => 1 / 2, fun b => if b then 1 else ZU,
      fun _ => by norm_num, by simp, ?_⟩
    simp [deph]
  have hdeph_apply : ∀ X : CMatrix (Fin d),
      deph X = projD e8 * X * projD e8 + projF1 e8 * X * projF1 e8 := by
    intro X
    have hZ_conj : Zᴴ = Z := by simp [Z]
    have h1 : (1 : CMatrix (Fin d)) * X * 1 =
        projD e8 * X * projD e8 + projD e8 * X * projF1 e8 +
        projF1 e8 * X * projD e8 + projF1 e8 * X * projF1 e8 := by
      rw [← projD_add_projF1 e8]
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    have h2 : Z * X * Z =
        projD e8 * X * projD e8 - projD e8 * X * projF1 e8 -
        projF1 e8 * X * projD e8 + projF1 e8 * X * projF1 e8 := by
      simp only [Z, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hhalf : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
    simp only [deph, LinearMap.add_apply, LinearMap.smul_apply, TD.unitaryConj_apply,
      Matrix.conjTranspose_one, ZU, hZ_conj, h1, h2]
    rw [← smul_add]
    have hsum : (projD e8 * X * projD e8 + projD e8 * X * projF1 e8 +
        projF1 e8 * X * projD e8 + projF1 e8 * X * projF1 e8) +
        (projD e8 * X * projD e8 - projD e8 * X * projF1 e8 -
        projF1 e8 * X * projD e8 + projF1 e8 * X * projF1 e8) =
        (projD e8 * X * projD e8 + projF1 e8 * X * projF1 e8) +
        (projD e8 * X * projD e8 + projF1 e8 * X * projF1 e8) := by abel
    rw [hsum, smul_add, ← add_smul, hhalf, one_smul]
  rcases hE with ⟨ι, _, w, U, hw0, hw1, hEmap⟩
  let liftU : ι → Matrix.unitaryGroup (Fin d) ℂ := fun i =>
    ⟨isoD e8 * (U i : CMatrix (Fin D)) * (isoD e8)ᴴ + projF1 e8, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      have hUi : (U i : CMatrix (Fin D))ᴴ * (U i : CMatrix (Fin D)) = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Unitary.star_mul_self_of_mem (U i).2
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        projF1_conjTranspose, Matrix.add_mul, Matrix.mul_add, projF1_mul_projF1]
      rw [← Matrix.mul_assoc (isoD e8) (U i : CMatrix (Fin D))ᴴ (isoD e8)ᴴ]
      have h1 : isoD e8 * (U i : CMatrix (Fin D))ᴴ * (isoD e8)ᴴ *
          (isoD e8 * (U i : CMatrix (Fin D)) * (isoD e8)ᴴ) = projD e8 := by
        calc _ = isoD e8 * (U i : CMatrix (Fin D))ᴴ *
              (((isoD e8)ᴴ * isoD e8) * (U i : CMatrix (Fin D))) * (isoD e8)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = isoD e8 * ((U i : CMatrix (Fin D))ᴴ * (U i : CMatrix (Fin D))) * (isoD e8)ᴴ := by
                rw [isoD_isometry, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = projD e8 := by rw [hUi, Matrix.mul_one]; rfl
      have h2 : isoD e8 * (U i : CMatrix (Fin D))ᴴ * (isoD e8)ᴴ * projF1 e8 = 0 := by
        simp only [Matrix.mul_assoc, isoD_adj_mul_projF1, Matrix.mul_zero]
      have h3 : projF1 e8 * (isoD e8 * (U i : CMatrix (Fin D)) * (isoD e8)ᴴ) = 0 := by
        simp only [← Matrix.mul_assoc, projF1_mul_isoD, Matrix.zero_mul]
      rw [h1, h2, h3, add_zero, zero_add, projD_add_projF1]⟩
  let blockU : MatrixMap (Fin d) (Fin d) :=
    ∑ i, (w i : ℂ) • TD.unitaryConj (liftU i : CMatrix (Fin d))
  have hblockU_mu : TD.IsMixedUnitary blockU :=
    ⟨ι, inferInstance, w, liftU, hw0, hw1, rfl⟩
  have hcomp : (dephaseExtend e8 E).map = blockU ∘ₗ deph := by
    refine LinearMap.ext fun X => ?_
    rw [dephaseExtend_map, LinearMap.comp_apply, hdeph_apply, LinearMap.sum_apply, hEmap,
      LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ i : ι,
        ((w i : ℂ) • TD.unitaryConj (liftU i : CMatrix (Fin d)))
          (projD e8 * X * projD e8 + projF1 e8 * X * projF1 e8) =
        (w i : ℂ) • (isoD e8 * ((U i : CMatrix (Fin D)) * ((isoD e8)ᴴ * X * isoD e8) *
          (U i : CMatrix (Fin D))ᴴ) * (isoD e8)ᴴ) +
        (w i : ℂ) • (projF1 e8 * X * projF1 e8) := by
      intro i
      rw [LinearMap.smul_apply, TD.unitaryConj_apply, ← smul_add]
      congr 1
      simp only [liftU, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, projF1_conjTranspose, Matrix.add_mul, Matrix.mul_add]
      rw [← Matrix.mul_assoc (isoD e8) (U i : CMatrix (Fin D))ᴴ (isoD e8)ᴴ]
      have hA : (isoD e8 * (U i : CMatrix (Fin D)) * (isoD e8)ᴴ) * (projD e8 * X * projD e8) *
          (isoD e8 * (U i : CMatrix (Fin D))ᴴ * (isoD e8)ᴴ) =
          isoD e8 * ((U i : CMatrix (Fin D)) * ((isoD e8)ᴴ * X * isoD e8) *
            (U i : CMatrix (Fin D))ᴴ) * (isoD e8)ᴴ := by
        calc _ = isoD e8 * (U i : CMatrix (Fin D)) * (((isoD e8)ᴴ * projD e8) * X *
              (projD e8 * isoD e8)) * (U i : CMatrix (Fin D))ᴴ * (isoD e8)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [isoD_adj_mul_projD, projD_mul_isoD]; simp only [Matrix.mul_assoc]
      have hB : projF1 e8 * (projF1 e8 * X * projF1 e8) * projF1 e8 =
          projF1 e8 * X * projF1 e8 := by
        rw [← Matrix.mul_assoc (projF1 e8), ← Matrix.mul_assoc (projF1 e8), projF1_mul_projF1,
          Matrix.mul_assoc, projF1_mul_projF1]
      have hz1 : (isoD e8 * (U i : CMatrix (Fin D)) * (isoD e8)ᴴ) * (projF1 e8 * X * projF1 e8) = 0 := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (isoD e8)ᴴ (projF1 e8),
          isoD_adj_mul_projF1, Matrix.zero_mul, Matrix.mul_zero]
      have hz2 : projF1 e8 * (projD e8 * X * projD e8) = 0 := by
        simp only [← Matrix.mul_assoc, projF1_mul_projD, Matrix.zero_mul]
      have hz3 : (projD e8 * X * projD e8) * projF1 e8 = 0 := by
        simp only [Matrix.mul_assoc, projD_mul_projF1, Matrix.mul_zero]
      have hz4 : (projF1 e8 * X * projF1 e8) * (isoD e8 * (U i : CMatrix (Fin D))ᴴ * (isoD e8)ᴴ) = 0 := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (projF1 e8) (isoD e8),
          projF1_mul_isoD, Matrix.zero_mul, Matrix.mul_zero]
      have hC1 : (isoD e8 * (U i : CMatrix (Fin D)) * (isoD e8)ᴴ) * (projD e8 * X * projD e8) *
          projF1 e8 = 0 := by
        rw [Matrix.mul_assoc, hz3, Matrix.mul_zero]
      have hC2 : projF1 e8 * (projF1 e8 * X * projF1 e8) *
          (isoD e8 * (U i : CMatrix (Fin D))ᴴ * (isoD e8)ᴴ) = 0 := by
        rw [Matrix.mul_assoc, hz4, Matrix.mul_zero]
      simp only [hz1, hz2, Matrix.zero_mul, add_zero, zero_add]
      rw [hC1, hC2, hA, hB, add_zero, zero_add]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, hw1,
      Complex.ofReal_one, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.smul_apply, TD.unitaryConj_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcomp]
  exact hblockU_mu.comp hdeph_mu

/-- The active `8n` box: swap `F₀ ↔ F₁` via `swapFlag`, then apply `dephaseExtend e8 E`. -/
def extendActive (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (E : Box D) :
    Box d :=
  (dephaseExtend e8 E).comp (TC.isoChannel (swapFlag S e8) (swapFlag_isometry S e8))

theorem extendActive_isMixedUnitary (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {E : Box D} (hE : TD.IsMixedUnitary E.map) :
    TD.IsMixedUnitary (extendActive S e8 E).map := by
  have hcomp : (extendActive S e8 E).map =
      (dephaseExtend e8 E).map ∘ₗ TD.unitaryConj (swapFlagU S e8 : CMatrix (Fin d)) := by
    refine LinearMap.ext fun X => ?_
    change (dephaseExtend e8 E).map ((TC.isoChannel (swapFlag S e8) _).map X) =
      (dephaseExtend e8 E).map (TD.unitaryConj (swapFlag S e8) X)
    rw [TC.isoChannel_map, TC.ofKraus_apply, Fintype.sum_unique (ι := Unit), TD.unitaryConj_apply]
  rw [hcomp]
  exact (dephaseExtend_isMixedUnitary e8 hE).comp (TD.isMixedUnitary_unitaryConj (swapFlagU S e8))

theorem extendActive_map (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (E : Box D) (X : CMatrix (Fin d)) :
    (extendActive S e8 E).map X =
      isoD e8 * E.map ((isoD e8)ᴴ * (swapFlag S e8 * X * swapFlag S e8) * isoD e8) * (isoD e8)ᴴ +
      projF1 e8 * (swapFlag S e8 * X * swapFlag S e8) * projF1 e8 := by
  change (dephaseExtend e8 E).map ((TC.isoChannel (swapFlag S e8) _).map X) = _
  rw [TC.isoChannel_map, TC.ofKraus_apply, Fintype.sum_unique (ι := Unit), swapFlag_conjTranspose,
    dephaseExtend_map]

theorem extendActive_map_of_realizes (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (T : LC.Pair (TC.Dat k)) (E : Box D)
    (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) (ρ : CMatrix (Fin d)) :
    (extendActive S e8 E).map ρ =
      isoD e8 * lowLive S p η X Z T (liveProj S * ((isoD e8)ᴴ * ρ * isoD e8) * liveProj S) *
        (isoD e8)ᴴ +
      projF1 e8 * (swapFlag S e8 * ρ * swapFlag S e8) * projF1 e8 +
      isoD e8 * incoming S (lowPolicy p hp)
        ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) * (isoD e8)ᴴ +
      isoD e8 * (S.unusedProj * ((isoD e8)ᴴ * ρ * isoD e8) * S.unusedProj) * (isoD e8)ᴴ := by
  rw [extendActive_map, hE.2]
  have hlive_fix : liveProj S * ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) *
      liveProj S = liveProj S * ((isoD e8)ᴴ * ρ * isoD e8) * liveProj S := by
    have hL : liveProj S * (isoD e8)ᴴ * swapFlag S e8 = liveProj S * (isoD e8)ᴴ := by
      have h := congrArg Matrix.conjTranspose (swapFlag_mul_isoD_mul_liveProj S e8)
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
    calc liveProj S * ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) * liveProj S
        = (liveProj S * (isoD e8)ᴴ * swapFlag S e8) * ρ *
          (swapFlag S e8 * (isoD e8 * liveProj S)) := by simp only [Matrix.mul_assoc]
      _ = (liveProj S * (isoD e8)ᴴ) * ρ * (isoD e8 * liveProj S) := by
            rw [hL, swapFlag_mul_isoD_mul_liveProj]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hun_fix : S.unusedProj * ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) *
      S.unusedProj = S.unusedProj * ((isoD e8)ᴴ * ρ * isoD e8) * S.unusedProj := by
    have hU : S.unusedProj * (isoD e8)ᴴ * swapFlag S e8 = S.unusedProj * (isoD e8)ᴴ := by
      have h := congrArg Matrix.conjTranspose (swapFlag_mul_isoD_mul_unusedProj S e8)
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
    calc S.unusedProj * ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) * S.unusedProj
        = (S.unusedProj * (isoD e8)ᴴ * swapFlag S e8) * ρ *
          (swapFlag S e8 * (isoD e8 * S.unusedProj)) := by simp only [Matrix.mul_assoc]
      _ = (S.unusedProj * (isoD e8)ᴴ) * ρ * (isoD e8 * S.unusedProj) := by
            rw [hU, swapFlag_mul_isoD_mul_unusedProj]
      _ = _ := by simp only [Matrix.mul_assoc]
  change isoD e8 * (lowLive S p η X Z T
      (liveProj S * ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) * liveProj S) +
      incoming S (lowPolicy p hp) ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) +
      S.unusedProj * ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) * S.unusedProj) *
      (isoD e8)ᴴ + projF1 e8 * (swapFlag S e8 * ρ * swapFlag S e8) * projF1 e8 = _
  rw [hlive_fix, hun_fix, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  abel

/-! ### 1-Call Coherent `8n` Wrapper (`Tag8`, `enc8`, `dec8`) -/

/-- Ancilla tag `Option (Fin d)` for the `8n` low-family 1-call wrapper. -/
abbrev Tag8 (d : ℕ) := Option (Fin d)

/-- Boolean indicator for the live subspace `L_d ⊆ Fin d`. -/
def isLive8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (i : Fin d) : Bool :=
  match e8 i with
  | Sum.inl x => isLive S x
  | Sum.inr _ => false

@[simp] theorem isLive8_inD (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (x : Fin D) : isLive8 S e8 (inD e8 x) = isLive S x := by simp [isLive8]

@[simp] theorem isLive8_inF1 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (h : Fin 2) (u : TC.Dat k) : isLive8 S e8 (inF1 e8 h u) = false := by simp [isLive8]

theorem liveD_apply_eq_isLive8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (i j : Fin d) :
    (isoD e8 * liveProj S * (isoD e8)ᴴ) i j = if i = j ∧ isLive8 S e8 i = true then 1 else 0 := by
  rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
  · rcases inD_or_inF1 e8 j with ⟨y, rfl⟩ | ⟨h', u', rfl⟩
    · simp only [isoD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, isLive8_inD,
        inD_inj]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · rw [liveProj_apply_eq_isLive]; simp
        · intro z _ hz; simp [Ne.symm hz]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro z _ hz; simp [Ne.symm hz]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [isoD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, inD_ne_inF1,
        false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ => by simp
  · simp only [isoD, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, isLive8_inF1,
      Bool.false_eq_true, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hL : ∑ z, (if inF1 e8 h u = inD e8 z then (1 : ℂ) else 0) * liveProj S z y = 0 :=
      Finset.sum_eq_zero fun z _ => by simp
    rw [hL, zero_mul]

theorem nonLive8_apply_eq_isLive8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (i j : Fin d) :
    (isoD e8 * (S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8) i j =
      if i = j ∧ isLive8 S e8 i = false then 1 else 0 := by
  have hres : isoD e8 * liveProj S * (isoD e8)ᴴ +
      (isoD e8 * (S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8) = 1 := by
    calc _ = isoD e8 * (liveProj S + S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8 := by
            simp only [Matrix.mul_add, Matrix.add_mul]; abel
      _ = projD e8 + projF1 e8 := by rw [liveProj_add_bot_add_unused, Matrix.mul_one]; rfl
      _ = 1 := projD_add_projF1 e8
  have h := congrFun (congrFun hres i) j
  simp only [Matrix.add_apply, Matrix.one_apply, liveD_apply_eq_isLive8] at h
  have h2 : (isoD e8 * (S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8) i j =
      (if i = j then (1 : ℂ) else 0) - (if i = j ∧ isLive8 S e8 i = true then 1 else 0) := by
    simp only [Matrix.add_apply] at h ⊢
    linear_combination h
  rw [h2]
  by_cases hij : i = j <;> cases hl : isLive8 S e8 i <;> simp [hij]

/-- Encoding map `Fin d → Fin D × Option (Fin d)` for the `8n` low-family wrapper. -/
def encMap8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (i : Fin d) :
    Fin D × Tag8 d :=
  match e8 i with
  | Sum.inl x => if isLive S x then (x, none) else (S.lvl .zero 0 0, some i)
  | Sum.inr _ => (S.lvl .zero 0 0, some i)

theorem encMap8_inD (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (x : Fin D) :
    encMap8 S e8 (inD e8 x) =
      if isLive S x then (x, none) else (S.lvl .zero 0 0, some (inD e8 x)) := by
  simp [encMap8]

theorem encMap8_inF1 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (h : Fin 2) (u : TC.Dat k) :
    encMap8 S e8 (inF1 e8 h u) = (S.lvl .zero 0 0, some (inF1 e8 h u)) := by
  simp [encMap8]

theorem encMap8_injective (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Function.Injective (encMap8 S e8) := by
  intro i j hij
  rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h₁, u₁, rfl⟩ <;>
  rcases inD_or_inF1 e8 j with ⟨y, rfl⟩ | ⟨h₂, u₂, rfl⟩
  · rw [encMap8_inD, encMap8_inD] at hij
    cases hx : isLive S x <;> cases hy : isLive S y <;> simp [hx, hy] at hij
    · exact congrArg (inD e8) hij
    · exact congrArg (inD e8) hij
  · rw [encMap8_inD, encMap8_inF1] at hij
    cases hx : isLive S x <;> simp [hx] at hij
  · rw [encMap8_inF1, encMap8_inD] at hij
    cases hy : isLive S y <;> simp [hy] at hij
  · rw [encMap8_inF1, encMap8_inF1] at hij
    simp at hij
    rw [hij.1, hij.2]

/-- Isometric encoding matrix `Fin d → Fin D × Tag8 d`. -/
def enc8Iso (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Matrix (Fin D × Tag8 d) (Fin d) ℂ :=
  Matrix.of fun p i => if p = encMap8 S e8 i then 1 else 0

theorem enc8Iso_isometry (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    (enc8Iso S e8)ᴴ * enc8Iso S e8 = 1 := by
  ext i j
  simp only [enc8Iso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (encMap8 S e8 i)]
  · by_cases h : i = j
    · subst h; simp
    · have hne : encMap8 S e8 i ≠ encMap8 S e8 j := fun he => h (encMap8_injective S e8 he)
      simp [h, hne]
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Encoding channel `Fin d → Fin D × Tag8 d`. -/
def enc8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Channel (Fin d) (Fin D × Tag8 d) :=
  TC.isoChannel (enc8Iso S e8) (enc8Iso_isometry S e8)

/-- Index type for the 7 orthogonal Kraus blocks of `dec8`. -/
abbrev Dec8Idx (k D : ℕ) :=
  Unit ⊕ (TC.Dat k × TC.Dat k) ⊕ Unit ⊕ Fin D ⊕ (Fin D × IncomingIdx k) ⊕ Fin D ⊕ Fin D

/-- The 7 orthogonal Kraus blocks of the `8n` low-family decoder `dec8`. -/
def dec8Kraus (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Dec8Idx k D → Matrix (Fin d) (Fin D × Tag8 d) ℂ
  | Sum.inl () => (enc8Iso S e8)ᴴ
  | Sum.inr (Sum.inl (v, u)) =>
      Matrix.of fun i q => if q.2 = none then (isoD e8 * eraseBotKraus S v u) i q.1 else 0
  | Sum.inr (Sum.inr (Sum.inl ())) =>
      Matrix.of fun i q => if q.2 = none then (isoD e8 * S.unusedProj) i q.1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl y))) =>
      Matrix.of fun i q =>
        if y ≠ S.lvl .zero 0 0 ∧ q.1 = y then
          match q.2 with | some j => (projF1 e8 * swapFlag S e8) i j | none => 0
        else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m))))) =>
      Matrix.of fun i q =>
        if y ≠ S.lvl .zero 0 0 ∧ q.1 = y then
          match q.2 with
          | some j => (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8) i j
          | none => 0
        else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) =>
      Matrix.of fun i q =>
        if y ≠ S.lvl .zero 0 0 ∧ q.1 = y then
          match q.2 with
          | some j => (isoD e8 * S.unusedProj * (isoD e8)ᴴ) i j
          | none => 0
        else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y))))) =>
      Matrix.of fun i q =>
        if q.1 = y then
          match q.2 with
          | some j => (isoD e8 * liveProj S * (isoD e8)ᴴ) i j
          | none => 0
        else 0

theorem sum_incoming8_adj_mul (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (π : FlagPolicy) :
    ∑ m : IncomingIdx k,
      (isoD e8 * incomingKraus S π m * (isoD e8)ᴴ * swapFlag S e8)ᴴ *
      (isoD e8 * incomingKraus S π m * (isoD e8)ᴴ * swapFlag S e8) = projF1 e8 := by
  have hterm : ∀ m : IncomingIdx k,
      (isoD e8 * incomingKraus S π m * (isoD e8)ᴴ * swapFlag S e8)ᴴ *
      (isoD e8 * incomingKraus S π m * (isoD e8)ᴴ * swapFlag S e8) =
      swapFlag S e8 * (isoD e8 * ((incomingKraus S π m)ᴴ * incomingKraus S π m) * (isoD e8)ᴴ) *
        swapFlag S e8 := by
    intro m
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, swapFlag_conjTranspose]
    calc _ = swapFlag S e8 * (isoD e8 * (incomingKraus S π m)ᴴ *
            (((isoD e8)ᴴ * isoD e8) * incomingKraus S π m) * (isoD e8)ᴴ) * swapFlag S e8 := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [isoD_isometry, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_incomingKraus_adj_mul, swapFlag_conj_F0_eq_projF1]

private def optMatch8 (A : CMatrix (Fin d)) : Tag8 d → Tag8 d → ℂ
  | some j₁, some j₂ => A j₁ j₂
  | _, _ => 0

private theorem sum_tag8_some_adj_mul {P : Fin D → Prop} [DecidablePred P] (A : CMatrix (Fin d))
    (y₁ y₂ : Fin D) (t₁ t₂ : Tag8 d) :
    ∑ y : Fin D,
      ((Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) =>
          if P y ∧ q.1 = y then match q.2 with | some j => A i j | none => 0 else 0)ᴴ *
        Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) =>
          if P y ∧ q.1 = y then match q.2 with | some j => A i j | none => 0 else 0)
        (y₁, t₁) (y₂, t₂) =
    if P y₁ ∧ y₁ = y₂ then optMatch8 (Aᴴ * A) t₁ t₂ else 0 := by
  by_cases hy : P y₁ ∧ y₁ = y₂
  · rcases hy with ⟨hyP, rfl⟩
    rw [Finset.sum_eq_single y₁]
    · simp only [hyP, and_self, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      cases t₁ with
      | none => simp [optMatch8]
      | some j₁ =>
        cases t₂ with
        | none => simp [optMatch8]
        | some j₂ => rfl
    · intro y _ hy'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [if_neg hy]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : P y ∧ y₁ = y
    · have h2 : ¬ (P y ∧ y₂ = y) := fun h => hy ⟨h1.2 ▸ h1.1, h1.2.trans h.2.symm⟩
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

private theorem dec8Kraus_inl_adj_mul (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (y₁ y₂ : Fin D) (t₁ t₂ : Tag8 d) :
    ((dec8Kraus S e8 p hp (Sum.inl ()))ᴴ * dec8Kraus S e8 p hp (Sum.inl ()))
      (y₁, t₁) (y₂, t₂) =
    match t₁, t₂ with
    | none, none => liveProj S y₁ y₂
    | some j₁, some j₂ =>
        if y₁ = S.lvl .zero 0 0 ∧ y₂ = S.lvl .zero 0 0 then
          (isoD e8 * (S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8) j₁ j₂
        else 0
    | _, _ => 0 := by
  simp only [dec8Kraus, Matrix.conjTranspose_conjTranspose, enc8Iso, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  cases t₁ with
  | none =>
    cases t₂ with
    | none =>
      dsimp only
      rw [liveProj_apply_eq_isLive, Finset.sum_eq_single (inD e8 y₁)]
      · by_cases hy : y₁ = y₂
        · subst hy; cases hl : isLive S y₁ <;> simp [encMap8_inD, hl]
        · cases hl : isLive S y₁ <;> simp [encMap8_inD, hl, hy, Ne.symm hy]
      · intro i _ hi
        rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
        · have hxy : x ≠ y₁ := fun h => hi (congrArg (inD e8) h)
          cases hl : isLive S x <;> simp [encMap8_inD, hl, Ne.symm hxy]
        · simp [encMap8_inF1]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some j₂ =>
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
      · cases hl : isLive S x <;> simp [encMap8_inD, hl]
      · simp [encMap8_inF1]
  | some j₁ =>
    cases t₂ with
    | none =>
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
      · cases hl : isLive S x <;> simp [encMap8_inD, hl]
      · simp [encMap8_inF1]
    | some j₂ =>
      dsimp only
      rw [nonLive8_apply_eq_isLive8, Finset.sum_eq_single j₁]
      · by_cases hj : j₁ = j₂
        · subst hj
          rcases inD_or_inF1 e8 j₁ with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
          · cases hl : isLive S x <;>
              by_cases h1 : y₁ = S.lvl .zero 0 0 <;> by_cases h2 : y₂ = S.lvl .zero 0 0 <;>
              simp [encMap8_inD, hl, h1, h2]
          · by_cases h1 : y₁ = S.lvl .zero 0 0 <;> by_cases h2 : y₂ = S.lvl .zero 0 0 <;>
              simp [encMap8_inF1, h1, h2]
        · rcases inD_or_inF1 e8 j₁ with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
          · cases hl : isLive S x <;>
              by_cases h1 : y₁ = S.lvl .zero 0 0 <;> by_cases h2 : y₂ = S.lvl .zero 0 0 <;>
              simp [encMap8_inD, hl, hj, Ne.symm hj, h1, h2]
          · by_cases h1 : y₁ = S.lvl .zero 0 0 <;> by_cases h2 : y₂ = S.lvl .zero 0 0 <;>
              simp [encMap8_inF1, hj, Ne.symm hj, h1, h2]
      · intro i _ hi
        rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h, u, rfl⟩
        · cases hl : isLive S x <;> simp [encMap8_inD, hl, Ne.symm hi]
        · simp [encMap8_inF1, Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem dec8Kraus_complete (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ a : Dec8Idx k D, (dec8Kraus S e8 p hp a)ᴴ * dec8Kraus S e8 p hp a = 1 := by
  ext ⟨y₁, t₁⟩ ⟨y₂, t₂⟩
  rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
  have hB1 := dec8Kraus_inl_adj_mul S e8 p hp y₁ y₂ t₁ t₂
  have hB2 : ∑ q : TC.Dat k × TC.Dat k,
      ((dec8Kraus S e8 p hp (Sum.inr (Sum.inl q)))ᴴ *
        dec8Kraus S e8 p hp (Sum.inr (Sum.inl q))) (y₁, t₁) (y₂, t₂) =
      if t₁ = none ∧ t₂ = none then S.pathProj .bot y₁ y₂ else 0 := by
    by_cases ht : t₁ = none ∧ t₂ = none
    · rcases ht with ⟨rfl, rfl⟩
      have hsum : ∑ q : TC.Dat k × TC.Dat k,
          (isoD e8 * eraseBotKraus S q.1 q.2)ᴴ * (isoD e8 * eraseBotKraus S q.1 q.2) =
          S.pathProj .bot := by
        have hterm : ∀ q : TC.Dat k × TC.Dat k,
            (isoD e8 * eraseBotKraus S q.1 q.2)ᴴ * (isoD e8 * eraseBotKraus S q.1 q.2) =
            (eraseBotKraus S q.1 q.2)ᴴ * eraseBotKraus S q.1 q.2 := by
          intro q
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (isoD e8)ᴴ,
            isoD_isometry, Matrix.one_mul]
        simp_rw [hterm]
        exact sum_eraseBotKraus_adj_mul S
      have h := congrFun (congrFun hsum y₁) y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
      simp only [dec8Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        ↓reduceIte, and_self]
      exact h
    · simp only [if_neg ht]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [dec8Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : t₁ = none
      · have h2 : t₂ ≠ none := fun h => ht ⟨h1, h⟩; simp [h1, h2]
      · simp [h1]
  have hB3 : ((dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ()))))ᴴ *
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ())))) (y₁, t₁) (y₂, t₂) =
      if t₁ = none ∧ t₂ = none then S.unusedProj y₁ y₂ else 0 := by
    by_cases ht : t₁ = none ∧ t₂ = none
    · rcases ht with ⟨rfl, rfl⟩
      have hu : (isoD e8 * S.unusedProj)ᴴ * (isoD e8 * S.unusedProj) = S.unusedProj := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (isoD e8)ᴴ,
          isoD_isometry, Matrix.one_mul, TC.Sectors.conjTranspose_unusedProj,
          TC.Sectors.unusedProj_mul_unusedProj]
      have h := congrFun (congrFun hu y₁) y₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
      simp only [dec8Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        ↓reduceIte, and_self]
      exact h
    · simp only [if_neg ht, dec8Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : t₁ = none
      · have h2 : t₂ ≠ none := fun h => ht ⟨h1, h⟩; simp [h1, h2]
      · simp [h1]
  have hB4 : ∑ y : Fin D,
      ((dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))ᴴ *
        dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) (y₁, t₁) (y₂, t₂) =
      if y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂ then
        optMatch8 (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) t₁ t₂
      else 0 := by
    have h := sum_tag8_some_adj_mul (P := fun y => y ≠ S.lvl .zero 0 0)
      (projF1 e8 * swapFlag S e8) y₁ y₂ t₁ t₂
    rw [projF1_mul_swapFlag_adj_mul_self] at h
    exact h
  have hB5 : ∑ ym : Fin D × IncomingIdx k,
      ((dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym))))))ᴴ *
        dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym)))))) (y₁, t₁) (y₂, t₂) =
      if y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂ then optMatch8 (projF1 e8) t₁ t₂ else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ m : IncomingIdx k,
        ∑ y : Fin D,
          ((dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))))))ᴴ *
            dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))))))
              (y₁, t₁) (y₂, t₂) =
        if y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂ then
          optMatch8 ((isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8)ᴴ *
            (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8)) t₁ t₂
        else 0 := fun m =>
      sum_tag8_some_adj_mul (P := fun y => y ≠ S.lvl .zero 0 0)
        (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8) y₁ y₂ t₁ t₂
    simp_rw [hterm]
    by_cases hy : y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂
    · simp only [if_pos hy]
      cases t₁ with
      | none => simp [optMatch8]
      | some j₁ =>
        cases t₂ with
        | none => simp [optMatch8]
        | some j₂ =>
          have h := congrFun (congrFun (sum_incoming8_adj_mul S e8 (lowPolicy p hp)) j₁) j₂
          simpa [optMatch8, Matrix.sum_apply] using h
    · simp only [if_neg hy, Finset.sum_const_zero]
  have hB6 : ∑ y : Fin D,
      ((dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))))ᴴ *
        dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))))
          (y₁, t₁) (y₂, t₂) =
      if y₁ ≠ S.lvl .zero 0 0 ∧ y₁ = y₂ then
        optMatch8 (isoD e8 * S.unusedProj * (isoD e8)ᴴ) t₁ t₂
      else 0 := by
    have hu : (isoD e8 * S.unusedProj * (isoD e8)ᴴ)ᴴ *
        (isoD e8 * S.unusedProj * (isoD e8)ᴴ) = isoD e8 * S.unusedProj * (isoD e8)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        TC.Sectors.conjTranspose_unusedProj]
      calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * S.unusedProj)) * (isoD e8)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [isoD_isometry, Matrix.one_mul, TC.Sectors.unusedProj_mul_unusedProj]
    have h := sum_tag8_some_adj_mul (P := fun y => y ≠ S.lvl .zero 0 0)
      (isoD e8 * S.unusedProj * (isoD e8)ᴴ) y₁ y₂ t₁ t₂
    rw [hu] at h
    exact h
  have hB7 : ∑ y : Fin D,
      ((dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))))ᴴ *
        dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))))
          (y₁, t₁) (y₂, t₂) =
      if y₁ = y₂ then optMatch8 (isoD e8 * liveProj S * (isoD e8)ᴴ) t₁ t₂ else 0 := by
    have hl : (isoD e8 * liveProj S * (isoD e8)ᴴ)ᴴ *
        (isoD e8 * liveProj S * (isoD e8)ᴴ) = isoD e8 * liveProj S * (isoD e8)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        conjTranspose_liveProj]
      calc _ = isoD e8 * (liveProj S * (((isoD e8)ᴴ * isoD e8) * liveProj S)) * (isoD e8)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [isoD_isometry, Matrix.one_mul, liveProj_mul_self]
    have h := sum_tag8_some_adj_mul (P := fun _ => True)
      (isoD e8 * liveProj S * (isoD e8)ᴴ) y₁ y₂ t₁ t₂
    simp only [true_and, hl] at h
    exact h
  rw [hB1, hB2, hB3, hB4, hB5, hB6, hB7, Matrix.one_apply]
  have hresD : ∀ a b : Fin D,
      liveProj S a b + S.pathProj .bot a b + S.unusedProj a b = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun (liveProj_add_bot_add_unused S) a) b
    simpa [Matrix.add_apply, Matrix.one_apply] using h
  have hresd : ∀ a b : Fin d,
      (isoD e8 * liveProj S * (isoD e8)ᴴ) a b +
      (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) a b +
      (isoD e8 * S.unusedProj * (isoD e8)ᴴ) a b +
      projF1 e8 a b = if a = b then 1 else 0 := by
    intro a b
    have hmat : isoD e8 * liveProj S * (isoD e8)ᴴ +
        isoD e8 * S.pathProj .bot * (isoD e8)ᴴ +
        isoD e8 * S.unusedProj * (isoD e8)ᴴ + projF1 e8 = 1 := by
      calc _ = isoD e8 * (liveProj S + S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8 := by
              simp only [Matrix.mul_add, Matrix.add_mul]
        _ = projD e8 + projF1 e8 := by rw [liveProj_add_bot_add_unused, Matrix.mul_one]; rfl
        _ = 1 := projD_add_projF1 e8
    have h := congrFun (congrFun hmat a) b
    simpa [Matrix.add_apply, Matrix.one_apply] using h
  cases t₁ with
  | none =>
    cases t₂ with
    | none =>
      simp only [optMatch8, and_self, ↓reduceIte, ite_self, add_zero, Prod.mk.injEq, and_true,
        ← add_assoc]
      exact hresD y₁ y₂
    | some j₂ => simp [optMatch8]
  | some j₁ =>
    cases t₂ with
    | none => simp [optMatch8]
    | some j₂ =>
      by_cases hy : y₁ = y₂
      · subst hy
        by_cases h0 : y₁ = S.lvl .zero 0 0
        · subst h0
          have hbot_un : (isoD e8 * (S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8) j₁ j₂ =
              (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) j₁ j₂ +
              (isoD e8 * S.unusedProj * (isoD e8)ᴴ) j₁ j₂ + projF1 e8 j₁ j₂ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
          simp only [optMatch8, and_self, ↓reduceIte, reduceCtorEq, ne_eq, not_true_eq_false,
            false_and, zero_add, Prod.mk.injEq, true_and, Option.some.injEq, hbot_un]
          have h := hresd j₁ j₂
          linear_combination h
        · simp only [optMatch8, h0, and_self, ↓reduceIte, reduceCtorEq, ne_eq, not_false_eq_true,
            zero_add, Prod.mk.injEq, true_and, Option.some.injEq]
          have h := hresd j₁ j₂
          linear_combination h
      · have hnot0 : ¬ (y₁ = S.lvl .zero 0 0 ∧ y₂ = S.lvl .zero 0 0) :=
          fun h => hy (h.1.trans h.2.symm)
        simp [hy, hnot0]

/-- Decoding channel `Fin D × Tag8 d → Fin d` for the `8n` low-family wrapper. -/
def dec8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Channel (Fin D × Tag8 d) (Fin d) :=
  krausChannel (dec8Kraus S e8 p hp) (dec8Kraus_complete S e8 p hp)

theorem dec8_comp_id_comp_enc8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (dec8 S e8 p hp).comp (((Channel.idChannel (Fin D)).prod (Channel.idChannel (Tag8 d))).comp
      (enc8 S e8)) = Channel.idChannel (Fin d) := by
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  have hid := idChannel_prod_idChannel_map (Fin D) (Tag8 d)
  have henc : (enc8 S e8).map ρ = enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ := by
    rw [enc8, TC.isoChannel_map, TC.ofKraus_apply, Fintype.sum_unique (ι := Unit)]
  change (dec8 S e8 p hp).map (((Channel.idChannel (Fin D)).prod
    (Channel.idChannel (Tag8 d))).map ((enc8 S e8).map ρ)) = (Channel.idChannel (Fin d)).map ρ
  rw [hid, LinearMap.id_apply, TC.idChannel_map_apply, henc]
  change MatrixMap.ofKraus (dec8Kraus S e8 p hp) (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) = ρ
  rw [TC.ofKraus_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
  have h1 : dec8Kraus S e8 p hp (Sum.inl ()) * (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) *
      (dec8Kraus S e8 p hp (Sum.inl ()))ᴴ = ρ := by
    simp only [dec8Kraus, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
    rw [enc8Iso_isometry S e8, Matrix.one_mul, Matrix.mul_assoc, enc8Iso_isometry S e8,
      Matrix.mul_one]
  have h2 : ∀ q : TC.Dat k × TC.Dat k,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inl q)) * enc8Iso S e8 = 0 := by
    intro ⟨v, u⟩
    ext i j
    simp only [dec8Kraus, enc8Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · rcases inD_or_inF1 e8 j with ⟨x, rfl⟩ | ⟨h, u', rfl⟩
      · rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩
        · cases px
          · simp only [encMap8_inD, isLive_lvl_zero, ↓reduceIte, mul_one]
            exact Finset.sum_eq_zero fun y _ => by
              rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨jy, rfl⟩ <;>
                simp [eraseBotKraus]
          · simp only [encMap8_inD, isLive_lvl_one, ↓reduceIte, mul_one]
            exact Finset.sum_eq_zero fun y _ => by
              rcases S.lvl_or_unusedLvl y with ⟨py, hy, uy, rfl⟩ | ⟨jy, rfl⟩ <;>
                simp [eraseBotKraus]
          · simp [encMap8_inD]
        · simp [encMap8_inD]
      · simp [encMap8_inF1]
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ()))) * enc8Iso S e8 = 0 := by
    ext i j
    simp only [dec8Kraus, enc8Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · rcases inD_or_inF1 e8 j with ⟨x, rfl⟩ | ⟨h, u', rfl⟩
      · rcases S.lvl_or_unusedLvl x with ⟨px, hx, ux, rfl⟩ | ⟨jx, rfl⟩
        · cases px
          · simp only [encMap8_inD, isLive_lvl_zero, ↓reduceIte, mul_one]
            exact Finset.sum_eq_zero fun y _ => by
              by_cases hy : y = S.lvl .zero hx ux <;> simp [hy, TC.Sectors.unusedProj_apply]
          · simp only [encMap8_inD, isLive_lvl_one, ↓reduceIte, mul_one]
            exact Finset.sum_eq_zero fun y _ => by
              by_cases hy : y = S.lvl .one hx ux <;> simp [hy, TC.Sectors.unusedProj_apply]
          · simp [encMap8_inD]
        · simp [encMap8_inD]
      · simp [encMap8_inF1]
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : ∀ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) * enc8Iso S e8 = 0 := by
    intro y
    ext i j
    simp only [dec8Kraus, enc8Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · rcases inD_or_inF1 e8 j with ⟨x, rfl⟩ | ⟨h, u', rfl⟩
      · cases hl : isLive S x <;> simp [encMap8_inD, hl]
        intro hy0 hy1; exact absurd hy1.symm hy0
      · simp only [encMap8_inF1]; split_ifs with hc
        · exact absurd hc.2.symm hc.1
        · simp
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h5 : ∀ ym : Fin D × IncomingIdx k,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym))))) * enc8Iso S e8 = 0 := by
    intro ⟨y, m⟩
    ext i j
    simp only [dec8Kraus, enc8Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · rcases inD_or_inF1 e8 j with ⟨x, rfl⟩ | ⟨h, u', rfl⟩
      · cases hl : isLive S x <;> simp [encMap8_inD, hl]
        intro hy0 hy1; exact absurd hy1.symm hy0
      · simp only [encMap8_inF1]; split_ifs with hc
        · exact absurd hc.2.symm hc.1
        · simp
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h6 : ∀ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) *
        enc8Iso S e8 = 0 := by
    intro y
    ext i j
    simp only [dec8Kraus, enc8Iso, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · rcases inD_or_inF1 e8 j with ⟨x, rfl⟩ | ⟨h, u', rfl⟩
      · cases hl : isLive S x <;> simp [encMap8_inD, hl]
        intro hy0 hy1; exact absurd hy1.symm hy0
      · simp only [encMap8_inF1]; split_ifs with hc
        · exact absurd hc.2.symm hc.1
        · simp
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h7 : ∀ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))) *
        enc8Iso S e8 = 0 := by
    intro y
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [dec8Kraus, enc8Iso, Matrix.of_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · simp only [↓reduceIte, mul_one]
      rcases inD_or_inF1 e8 j with ⟨x, rfl⟩ | ⟨h, u', rfl⟩
      · cases hl : isLive S x
        · simp only [encMap8_inD, hl, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · rw [liveD_apply_eq_isLive8]
            by_cases hij : i = inD e8 x
            · subst hij; simp [hl]
            · simp [hij]
          · rfl
        · simp [encMap8_inD, hl]
      · simp only [encMap8_inF1]
        split_ifs
        · rw [liveD_apply_eq_isLive8]
          by_cases hij : i = inF1 e8 h u'
          · subst hij; simp
          · simp [hij]
        · rfl
    · intro p' _ hp'; simp [hp']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hz2 : ∑ q : TC.Dat k × TC.Dat k,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inl q)) * (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inl q)))ᴴ = 0 :=
    Finset.sum_eq_zero fun q _ => by simp only [← Matrix.mul_assoc, h2 q, Matrix.zero_mul]
  have hz3 : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ()))) *
      (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) *
      (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ()))))ᴴ = 0 := by
    simp only [← Matrix.mul_assoc, h3, Matrix.zero_mul]
  have hz4 : ∑ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) *
        (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))ᴴ = 0 :=
    Finset.sum_eq_zero fun y _ => by simp only [← Matrix.mul_assoc, h4 y, Matrix.zero_mul]
  have hz5 : ∑ ym : Fin D × IncomingIdx k,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym))))) *
        (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym))))))ᴴ = 0 :=
    Finset.sum_eq_zero fun ym _ => by simp only [← Matrix.mul_assoc, h5 ym, Matrix.zero_mul]
  have hz6 : ∑ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) *
        (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))))ᴴ = 0 :=
    Finset.sum_eq_zero fun y _ => by simp only [← Matrix.mul_assoc, h6 y, Matrix.zero_mul]
  have hz7 : ∑ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))) *
        (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))))ᴴ = 0 :=
    Finset.sum_eq_zero fun y _ => by simp only [← Matrix.mul_assoc, h7 y, Matrix.zero_mul]
  rw [hz2, hz3, hz4, hz5, hz6, hz7]
  simp

theorem dec8_comp_oldLowBox_one_comp_enc8 (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (E : Box D) (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    (dec8 S e8 p hp).comp (((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
      (Channel.idChannel (Tag8 d))).comp (enc8 S e8)) = extendActive S e8 E := by
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  let K : LC.Lab1 k κ → CMatrix (Fin D) := (LC.box1 S p η 1 X Z T).kraus
  have hprod_map : ((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
      (Channel.idChannel (Tag8 d))).map =
      MatrixMap.ofKraus (fun l : LC.Lab1 k κ => K l ⊗ₖ (1 : CMatrix (Tag8 d))) := by
    have hK : (oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).map = MatrixMap.ofKraus K := by
      change MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 X Z T).iso) = _
      rw [TC.EnvBox.krausOf_iso]
    exact TC.prod_id_map_ofKraus (Tag8 d) hK
  have henc : (enc8 S e8).map ρ = enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ := by
    rw [enc8, TC.isoChannel_map, TC.ofKraus_apply, Fintype.sum_unique (ι := Unit)]
  change (dec8 S e8 p hp).map (((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
    (Channel.idChannel (Tag8 d))).map ((enc8 S e8).map ρ)) = (extendActive S e8 E).map ρ
  rw [henc, hprod_map, TC.ofKraus_apply]
  change MatrixMap.ofKraus (dec8Kraus S e8 p hp)
    (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
      (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) =
    (extendActive S e8 E).map ρ
  rw [TC.ofKraus_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
  have hprod_none : ∀ (M : Matrix (Fin d) (Fin D) ℂ) (l : LC.Lab1 k κ),
      (Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) => if q.2 = none then M i q.1 else 0) *
        (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 = M * K l * liveProj S * (isoD e8)ᴴ := by
    intro M l
    ext i j
    rw [Matrix.mul_apply (M := _ * _) (N := enc8Iso S e8),
        Matrix.mul_apply (M := M * K l * liveProj S) (N := (isoD e8)ᴴ)]
    simp only [enc8Iso, isoD, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · simp only [↓reduceIte, mul_one]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rcases inD_or_inF1 e8 j with ⟨z, rfl⟩ | ⟨h, u, rfl⟩
      · have hR : ∑ z' : Fin D, (M * K l * liveProj S) i z' *
            star (if inD e8 z = inD e8 z' then (1 : ℂ) else 0) = (M * K l * liveProj S) i z := by
          rw [Finset.sum_eq_single z]
          · simp
          · intro z' _ hz'; simp [Ne.symm hz']
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have hml : (M * K l * liveProj S) i z = if isLive S z = true then (M * K l) i z else 0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single z]
          · rw [liveProj_apply_eq_isLive]; simp
          · intro y _ hy; rw [liveProj_apply_eq_isLive]; simp [hy]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hR, hml]
        cases hl : isLive S z
        · simp only [encMap8_inD, hl, Bool.false_eq_true, ↓reduceIte]
          exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t _ => by cases t <;> simp
        · simp only [encMap8_inD, hl, ↓reduceIte, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (none : Tag8 d)]
          · simp
          · intro t _ ht; simp [ht]
          · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp only [encMap8_inF1]
        have hL0 : ∑ y : Fin D, ∑ t : Tag8 d,
            (if t = none then M i y else 0) *
              (K l y (S.lvl .zero 0 0) * if t = some (inF1 e8 h u) then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t _ => by cases t <;> simp
        have hR0 : ∑ z : Fin D, (M * K l * liveProj S) i z *
            star (if inF1 e8 h u = inD e8 z then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun z _ => by simp
        rw [hL0, hR0]
    · intro p' _ hp'; simp [hp']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  let Pnon : CMatrix (Fin d) :=
    isoD e8 * (S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8
  have hprod_some : ∀ (M : CMatrix (Fin d)) (y : Fin D) (l : LC.Lab1 k κ),
      (Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) =>
        if q.1 = y then match q.2 with | some j => M i j | none => 0 else 0) *
        (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 =
      K l y (S.lvl .zero 0 0) • (M * Pnon) := by
    intro M y l
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      enc8Iso, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · simp only [↓reduceIte, mul_one, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · cases hl : isLive8 S e8 j
        · have henc_j : encMap8 S e8 j = (S.lvl .zero 0 0, some j) := by
            rcases inD_or_inF1 e8 j with ⟨z, rfl⟩ | ⟨h, u, rfl⟩
            · simp only [isLive8_inD] at hl; simp [encMap8_inD, hl]
            · simp [encMap8_inF1]
          rw [henc_j]
          dsimp only
          rw [Finset.sum_eq_single (some j : Tag8 d)]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single j]
            · rw [show Pnon j j = if j = j ∧ isLive8 S e8 j = false then 1 else 0 from
                nonLive8_apply_eq_isLive8 S e8 j j]
              simp [hl, mul_comm]
            · intro w _ hw
              rw [show Pnon w j = if w = j ∧ isLive8 S e8 w = false then 1 else 0 from
                nonLive8_apply_eq_isLive8 S e8 w j]
              simp [hw]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro t _ ht; simp [ht]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rcases inD_or_inF1 e8 j with ⟨z, rfl⟩ | ⟨h, u, rfl⟩
          · simp only [isLive8_inD] at hl
            simp only [encMap8_inD, hl, ↓reduceIte]
            have hL0 : ∑ t : Tag8 d, (match t with | some w => M i w | none => 0) *
                (K l y z * if t = none then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun t _ => by cases t <;> simp
            have hR0 : ∑ w : Fin d, M i w * Pnon w (inD e8 z) = 0 :=
              Finset.sum_eq_zero fun w _ => by
                rw [show Pnon w (inD e8 z) = if w = inD e8 z ∧ isLive8 S e8 w = false then 1 else 0 from
                  nonLive8_apply_eq_isLive8 S e8 w (inD e8 z)]
                by_cases hw : w = inD e8 z
                · subst hw; simp [hl]
                · simp [hw]
            rw [hL0, hR0, mul_zero]
          · simp at hl
      · intro y' _ hy'; exact Finset.sum_eq_zero fun t _ => by simp [hy']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro p' _ hp'; simp [hp']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hK1 : ∀ l : LC.Lab1 k κ,
      dec8Kraus S e8 p hp (Sum.inl ()) * (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 =
        isoD e8 * (liveProj S * K l * liveProj S) * (isoD e8)ᴴ := by
    intro l
    ext i j
    conv_lhs =>
      simp only [dec8Kraus, enc8Iso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (encMap8 S e8 j)]
    · rw [Finset.sum_eq_single (encMap8 S e8 i)]
      · simp only [↓reduceIte, star_one, one_mul, mul_one]
        rcases inD_or_inF1 e8 i with ⟨x, rfl⟩ | ⟨h₁, u₁, rfl⟩ <;>
        rcases inD_or_inF1 e8 j with ⟨z, rfl⟩ | ⟨h₂, u₂, rfl⟩
        · have hR : (isoD e8 * (liveProj S * K l * liveProj S) * (isoD e8)ᴴ)
              (inD e8 x) (inD e8 z) = (liveProj S * K l * liveProj S) x z := by
            rw [Matrix.mul_apply]
            rw [Finset.sum_eq_single z]
            · rw [Matrix.mul_apply, Finset.sum_eq_single x]
              · simp [isoD]
              · intro w _ hw; simp [isoD, Ne.symm hw]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · intro w _ hw; simp [isoD, Ne.symm hw]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [hR, mul_liveProj_apply_eq, liveProj_mul_apply_eq]
          cases hx : isLive S x <;> cases hz : isLive S z <;>
            simp [encMap8_inD, hx, hz, K, kraus_box1_one_apply_d0_eq_zero]
        · have hR : (isoD e8 * (liveProj S * K l * liveProj S) * (isoD e8)ᴴ)
              (inD e8 x) (inF1 e8 h₂ u₂) = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun w _ => by simp [isoD]
          rw [hR]
          cases hx : isLive S x <;>
            simp [encMap8_inD, encMap8_inF1, hx, K, kraus_box1_one_apply_d0_eq_zero]
        · have hR : (isoD e8 * (liveProj S * K l * liveProj S) * (isoD e8)ᴴ)
              (inF1 e8 h₁ u₁) (inD e8 z) = 0 := by
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [Matrix.mul_apply]
            have hL : ∑ y, isoD e8 (inF1 e8 h₁ u₁) y * (liveProj S * K l * liveProj S) y w = 0 :=
              Finset.sum_eq_zero fun y _ => by simp [isoD]
            rw [hL, zero_mul]
          rw [hR]
          cases hz : isLive S z <;>
            simp [encMap8_inD, encMap8_inF1, hz, K, kraus_box1_one_apply_d0_eq_zero]
        · have hR : (isoD e8 * (liveProj S * K l * liveProj S) * (isoD e8)ᴴ)
              (inF1 e8 h₁ u₁) (inF1 e8 h₂ u₂) = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun w _ => by simp [isoD]
          rw [hR]
          simp [encMap8_inF1, K, kraus_box1_one_apply_d0_eq_zero]
      · intro p' _ hp'; simp [hp']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro p' _ hp'; simp [hp']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hPnon_add : ∀ (M : CMatrix (Fin d)),
      M * Pnon = M * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) +
        M * (isoD e8 * S.unusedProj * (isoD e8)ᴴ) + M * projF1 e8 := by
    intro M
    simp only [Pnon, Matrix.mul_add, Matrix.add_mul]
  have hK4 : ∀ (y : Fin D) (l : LC.Lab1 k κ),
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) *
        (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 =
      (if y ≠ S.lvl .zero 0 0 then K l y (S.lvl .zero 0 0) else 0) •
        (projF1 e8 * swapFlag S e8) := by
    intro y l
    by_cases hy : y ≠ S.lvl .zero 0 0
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmat : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) =
          Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) =>
            if q.1 = y then match q.2 with | some j => (projF1 e8 * swapFlag S e8) i j | none => 0
            else 0 := by
        ext i q; simp [dec8Kraus, hy]
      rw [hmat, hprod_some (projF1 e8 * swapFlag S e8) y l, hPnon_add]
      have hA : projF1 e8 * swapFlag S e8 * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) =
          projF1 e8 * swapFlag S e8 := (projF1_mul_swapFlag_eq_mul_F0 S e8).symm
      have hB : projF1 e8 * swapFlag S e8 * (isoD e8 * S.unusedProj * (isoD e8)ᴴ) = 0 := by
        calc _ = projF1 e8 * (swapFlag S e8 * (isoD e8 * S.unusedProj)) * (isoD e8)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = (projF1 e8 * isoD e8) * S.unusedProj * (isoD e8)ᴴ := by
                rw [swapFlag_mul_isoD_mul_unusedProj]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [projF1_mul_isoD, Matrix.zero_mul, Matrix.zero_mul]
      have hC : projF1 e8 * swapFlag S e8 * projF1 e8 = 0 := by
        rw [projF1_mul_swapFlag_eq_mul_F0 S e8]
        simp only [Matrix.mul_assoc, isoD_adj_mul_projF1, Matrix.mul_zero]
      rw [hA, hB, hC, add_zero, add_zero]
    · simp only [hy, ↓reduceIte, zero_smul]
      have hmat : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) = 0 := by
        ext i q; simp [dec8Kraus, hy]
      rw [hmat, Matrix.zero_mul, Matrix.zero_mul]
  have hK5 : ∀ (y : Fin D) (m : IncomingIdx k) (l : LC.Lab1 k κ),
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))))) *
        (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 =
      (if y ≠ S.lvl .zero 0 0 then K l y (S.lvl .zero 0 0) else 0) •
        (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8) := by
    intro y m l
    by_cases hy : y ≠ S.lvl .zero 0 0
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmat : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))))) =
          Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) =>
            if q.1 = y then match q.2 with
              | some j => (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8) i j
              | none => 0
            else 0 := by
        ext i q; simp [dec8Kraus, hy]
      rw [hmat, hprod_some _ y l, hPnon_add]
      have hfac : isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8 =
          isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8 * projF1 e8 := by
        calc isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8
            = isoD e8 * (incomingKraus S (lowPolicy p hp) m * S.pathProj .bot) *
                (isoD e8)ᴴ * swapFlag S e8 := by rw [incomingKraus_mul_pathProj_bot]
          _ = isoD e8 * incomingKraus S (lowPolicy p hp) m *
                (S.pathProj .bot * (isoD e8)ᴴ * swapFlag S e8) := by simp only [Matrix.mul_assoc]
          _ = isoD e8 * incomingKraus S (lowPolicy p hp) m *
                (S.pathProj .bot * (isoD e8)ᴴ * swapFlag S e8 * projF1 e8) := by
                  conv_lhs => rw [pathProj_bot_mul_isoD_adj_mul_swapFlag]
          _ = isoD e8 * (incomingKraus S (lowPolicy p hp) m * S.pathProj .bot) *
                (isoD e8)ᴴ * swapFlag S e8 * projF1 e8 := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [incomingKraus_mul_pathProj_bot]
      have hA : (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8) *
          (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) = 0 := by
        rw [hfac]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (projF1 e8) (isoD e8), projF1_mul_isoD,
          Matrix.zero_mul, Matrix.mul_zero]
      have hB : (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8) *
          (isoD e8 * S.unusedProj * (isoD e8)ᴴ) = 0 := by
        rw [hfac]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (projF1 e8) (isoD e8), projF1_mul_isoD,
          Matrix.zero_mul, Matrix.mul_zero]
      rw [hA, hB, zero_add, zero_add, ← hfac]
    · simp only [hy, ↓reduceIte, zero_smul]
      have hmat : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))))) = 0 := by
        ext i q; simp [dec8Kraus, hy]
      rw [hmat, Matrix.zero_mul, Matrix.zero_mul]
  have hK6 : ∀ (y : Fin D) (l : LC.Lab1 k κ),
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) *
        (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 =
      (if y ≠ S.lvl .zero 0 0 then K l y (S.lvl .zero 0 0) else 0) •
        (isoD e8 * S.unusedProj * (isoD e8)ᴴ) := by
    intro y l
    by_cases hy : y ≠ S.lvl .zero 0 0
    · simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmat : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) =
          Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) =>
            if q.1 = y then match q.2 with
              | some j => (isoD e8 * S.unusedProj * (isoD e8)ᴴ) i j | none => 0
            else 0 := by
        ext i q; simp [dec8Kraus, hy]
      rw [hmat, hprod_some _ y l, hPnon_add]
      have hA : (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) = 0 := by
        calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * S.pathProj .bot)) * (isoD e8)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [isoD_isometry, Matrix.one_mul, TC.Sectors.unusedProj_mul_pathProj,
                Matrix.mul_zero, Matrix.zero_mul]
      have hB : (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (isoD e8 * S.unusedProj * (isoD e8)ᴴ) =
          isoD e8 * S.unusedProj * (isoD e8)ᴴ := by
        calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * S.unusedProj)) * (isoD e8)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [isoD_isometry, Matrix.one_mul, TC.Sectors.unusedProj_mul_unusedProj]
      have hC : (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * projF1 e8 = 0 := by
        simp only [Matrix.mul_assoc, isoD_adj_mul_projF1, Matrix.mul_zero]
      rw [hA, hB, hC, zero_add, add_zero]
    · simp only [hy, ↓reduceIte, zero_smul]
      have hmat : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) = 0 := by
        ext i q; simp [dec8Kraus, hy]
      rw [hmat, Matrix.zero_mul, Matrix.zero_mul]
  have hK7 : ∀ (y : Fin D) (l : LC.Lab1 k κ),
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))) *
        (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 = 0 := by
    intro y l
    have hmat : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))) =
        Matrix.of fun (i : Fin d) (q : Fin D × Tag8 d) =>
          if q.1 = y then match q.2 with
            | some j => (isoD e8 * liveProj S * (isoD e8)ᴴ) i j | none => 0
          else 0 := rfl
    rw [hmat, hprod_some _ y l, hPnon_add]
    have hA : (isoD e8 * liveProj S * (isoD e8)ᴴ) * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) = 0 := by
      calc _ = isoD e8 * (liveProj S * (((isoD e8)ᴴ * isoD e8) * S.pathProj .bot)) * (isoD e8)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [isoD_isometry, Matrix.one_mul, liveProj_mul_pathProj_bot,
              Matrix.mul_zero, Matrix.zero_mul]
    have hB : (isoD e8 * liveProj S * (isoD e8)ᴴ) * (isoD e8 * S.unusedProj * (isoD e8)ᴴ) = 0 := by
      calc _ = isoD e8 * (liveProj S * (((isoD e8)ᴴ * isoD e8) * S.unusedProj)) * (isoD e8)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [isoD_isometry, Matrix.one_mul, liveProj_mul_unusedProj,
              Matrix.mul_zero, Matrix.zero_mul]
    have hC : (isoD e8 * liveProj S * (isoD e8)ᴴ) * projF1 e8 = 0 := by
      simp only [Matrix.mul_assoc, isoD_adj_mul_projF1, Matrix.mul_zero]
    rw [hA, hB, hC, add_zero, add_zero, smul_zero]
  have hsand : ∀ (A : Matrix (Fin d) (Fin D × Tag8 d) ℂ),
      A * (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
        (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) * Aᴴ =
      ∑ l : LC.Lab1 k κ,
        (A * (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8) * ρ *
        (A * (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8)ᴴ := by
    intro A
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcoeff : ∑ y : Fin D, ∑ l : LC.Lab1 k κ,
      (if y ≠ S.lvl .zero 0 0 then K l y (S.lvl .zero 0 0) * star (K l y (S.lvl .zero 0 0))
       else 0) = 1 := by
    rw [Finset.sum_comm]
    exact sum_kraus_box1_one_sq_ne_d0 S hp hη X Z T
  have hS1 : dec8Kraus S e8 p hp (Sum.inl ()) *
      (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
        (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
      (dec8Kraus S e8 p hp (Sum.inl ()))ᴴ =
      isoD e8 * (liveProj S * MatrixMap.ofKraus K (liveProj S * ((isoD e8)ᴴ * ρ * isoD e8) *
        liveProj S) * liveProj S) * (isoD e8)ᴴ := by
    rw [hsand, TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hK1 l]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_liveProj,
      Matrix.mul_assoc]
  have hS2 : ∑ q : TC.Dat k × TC.Dat k,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inl q)) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
          (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inl q)))ᴴ =
      isoD e8 * (∑ q : TC.Dat k × TC.Dat k, eraseBotKraus S q.1 q.2 *
        MatrixMap.ofKraus K (liveProj S * ((isoD e8)ᴴ * ρ * isoD e8) * liveProj S) *
        (eraseBotKraus S q.1 q.2)ᴴ) * (isoD e8)ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ⟨v, u⟩ _ => ?_
    rw [hsand, TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show dec8Kraus S e8 p hp (Sum.inr (Sum.inl (v, u))) * (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
      enc8Iso S e8 = (isoD e8 * eraseBotKraus S v u) * K l * liveProj S * (isoD e8)ᴴ from
      hprod_none (isoD e8 * eraseBotKraus S v u) l]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_liveProj,
      Matrix.mul_assoc]
  have hS3 : dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ()))) *
      (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
        (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
      (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ()))))ᴴ = 0 := by
    rw [hsand]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inl ()))) *
      (K l ⊗ₖ (1 : CMatrix (Tag8 d))) * enc8Iso S e8 =
      (isoD e8 * S.unusedProj) * K l * liveProj S * (isoD e8)ᴴ from
      hprod_none (isoD e8 * S.unusedProj) l]
    have hz : isoD e8 * S.unusedProj * K l * liveProj S = 0 := by
      calc isoD e8 * S.unusedProj * K l * liveProj S
          = isoD e8 * (S.unusedProj * (K l * liveProj S)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [unusedProj_mul_kraus_box1_one_mul_liveProj, Matrix.mul_zero]
    rw [hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hS4 : ∑ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
          (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))ᴴ =
      projF1 e8 * (swapFlag S e8 * ρ * swapFlag S e8) * projF1 e8 := by
    have hterm : ∀ y : Fin D,
        dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) *
          (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
            (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
          (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))ᴴ =
        (∑ l : LC.Lab1 k κ, if y ≠ S.lvl .zero 0 0 then
            K l y (S.lvl .zero 0 0) * star (K l y (S.lvl .zero 0 0)) else 0) •
          (projF1 e8 * (swapFlag S e8 * ρ * swapFlag S e8) * projF1 e8) := by
      intro y
      rw [hsand, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hK4 y l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, swapFlag_conjTranspose,
        projF1_conjTranspose]
      simp only [Matrix.mul_assoc]
      by_cases hy : y ≠ S.lvl .zero 0 0 <;> simp [hy]
    simp_rw [hterm, ← Finset.sum_smul, hcoeff, one_smul]
  have hS5 : ∑ ym : Fin D × IncomingIdx k,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym))))) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
          (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ym))))))ᴴ =
      isoD e8 * incoming S (lowPolicy p hp)
        ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) * (isoD e8)ᴴ := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (y : Fin D) (m : IncomingIdx k),
        dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))))) *
          (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
            (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
          (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, m)))))))ᴴ =
        (∑ l : LC.Lab1 k κ, if y ≠ S.lvl .zero 0 0 then
            K l y (S.lvl .zero 0 0) * star (K l y (S.lvl .zero 0 0)) else 0) •
          (isoD e8 * (incomingKraus S (lowPolicy p hp) m *
            ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) *
            (incomingKraus S (lowPolicy p hp) m)ᴴ) * (isoD e8)ᴴ) := by
      intro y m
      rw [hsand, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hK5 y m l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, swapFlag_conjTranspose]
      simp only [Matrix.mul_assoc]
      by_cases hy : y ≠ S.lvl .zero 0 0 <;> simp [hy]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hcoeff, one_smul]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← TC.ofKraus_apply, ofKraus_incomingKraus]
  have hS6 : ∑ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
          (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))))ᴴ =
      isoD e8 * (S.unusedProj * ((isoD e8)ᴴ * ρ * isoD e8) * S.unusedProj) * (isoD e8)ᴴ := by
    have hterm : ∀ y : Fin D,
        dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) *
          (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
            (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
          (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))))ᴴ =
        (∑ l : LC.Lab1 k κ, if y ≠ S.lvl .zero 0 0 then
            K l y (S.lvl .zero 0 0) * star (K l y (S.lvl .zero 0 0)) else 0) •
          (isoD e8 * (S.unusedProj * ((isoD e8)ᴴ * ρ * isoD e8) * S.unusedProj) * (isoD e8)ᴴ) := by
      intro y
      rw [hsand, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hK6 y l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, TC.Sectors.conjTranspose_unusedProj]
      simp only [Matrix.mul_assoc]
      by_cases hy : y ≠ S.lvl .zero 0 0 <;> simp [hy]
    simp_rw [hterm, ← Finset.sum_smul, hcoeff, one_smul]
  have hS7 : ∑ y : Fin D,
      dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))) *
        (∑ l : LC.Lab1 k κ, (K l ⊗ₖ (1 : CMatrix (Tag8 d))) *
          (enc8Iso S e8 * ρ * (enc8Iso S e8)ᴴ) * (K l ⊗ₖ (1 : CMatrix (Tag8 d)))ᴴ) *
        (dec8Kraus S e8 p hp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))))ᴴ = 0 :=
    Finset.sum_eq_zero fun y _ => by
      rw [hsand]
      exact Finset.sum_eq_zero fun l _ => by rw [hK7 y l, Matrix.zero_mul, Matrix.zero_mul]
  rw [hS1, hS2, hS3, hS4, hS5, hS6, hS7, add_zero, zero_add,
    extendActive_map_of_realizes S e8 hp X Z T E hE ρ]
  have hS12 : isoD e8 * (liveProj S * MatrixMap.ofKraus K
        (liveProj S * ((isoD e8)ᴴ * ρ * isoD e8) * liveProj S) * liveProj S) * (isoD e8)ᴴ +
      isoD e8 * (∑ q : TC.Dat k × TC.Dat k, eraseBotKraus S q.1 q.2 *
        MatrixMap.ofKraus K (liveProj S * ((isoD e8)ᴴ * ρ * isoD e8) * liveProj S) *
        (eraseBotKraus S q.1 q.2)ᴴ) * (isoD e8)ᴴ =
      isoD e8 * lowLive S p η X Z T
        (liveProj S * ((isoD e8)ᴴ * ρ * isoD e8) * liveProj S) * (isoD e8)ᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← eraseFlagData_eq_live_add_eraseBot]
    unfold lowLive
    rw [TC.EnvBox.krausOf_iso]
  rw [← add_assoc, ← add_assoc, ← add_assoc, hS12]

/-- Master single-box identity for the `8n` coherent wrapper: works for ANY `r ∈ [0, 1]`
without the wrapper depending on `r`. -/
theorem dec8_comp_oldLowBox_comp_enc8 (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) {p η r : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
    (E : Box D) (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    (dec8 S e8 p hp).comp (((oldLowBox S hp hη hr X Z T).prod
      (Channel.idChannel (Tag8 d))).comp (enc8 S e8)) =
      mixTwoBoxes r hr (extendActive S e8 E) (Channel.idChannel (Fin d)) := by
  have hact := dec8_comp_oldLowBox_one_comp_enc8 S e8 hp hη X Z T E hE
  have hid := dec8_comp_id_comp_enc8 S e8 p hp
  have hlin : ((oldLowBox S hp hη hr X Z T).prod (Channel.idChannel (Tag8 d))).map =
      (r : ℂ) • ((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod
        (Channel.idChannel (Tag8 d))).map +
      ((1 - r : ℝ) : ℂ) • ((Channel.idChannel (Fin D)).prod
        (Channel.idChannel (Tag8 d))).map := by
    have hmap : (oldLowBox S hp hη hr X Z T).map =
        (r : ℂ) • (oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).map +
        ((1 - r : ℝ) : ℂ) • (Channel.idChannel (Fin D)).map := by
      refine LinearMap.ext fun ρ => ?_
      change MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η r X Z T).iso) ρ =
        (r : ℂ) • MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 X Z T).iso) ρ +
        ((1 - r : ℝ) : ℂ) • (Channel.idChannel (Fin D)).map ρ
      rw [TC.idChannel_map_apply]
      exact ofKraus_box1_split S hr X Z T ρ
    have hid_tag : (Channel.idChannel (Tag8 d)).map =
        (LinearMap.id : MatrixMap (Tag8 d) (Tag8 d)) :=
      LinearMap.ext TC.idChannel_map_apply
    have hprod_eq : ∀ Φ : Box D,
        (Φ.prod (Channel.idChannel (Tag8 d))).map =
          Φ.map.kron (LinearMap.id : MatrixMap (Tag8 d) (Tag8 d)) := by
      intro Φ
      change Φ.map.kron (Channel.idChannel (Tag8 d)).map = _
      rw [hid_tag]
    rw [hprod_eq, hprod_eq, hprod_eq, hmap]
    refine LinearMap.ext fun W => ?_
    have hW : W = ∑ t₁ : Tag8 d, ∑ t₂ : Tag8 d,
        (Matrix.of fun x y => W (x, t₁) (y, t₂)) ⊗ₖ Matrix.single t₁ t₂ (1 : ℂ) := by
      ext ⟨x, t₁⟩ ⟨y, t₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single t₁]
      · rw [Finset.sum_eq_single t₂]
        · simp
        · intro s₂ _ hs2; simp [hs2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s₁ _ hs1; exact Finset.sum_eq_zero fun s₂ _ => by simp [hs1]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hW]
    conv_rhs => rw [hW]
    simp only [map_sum, LinearMap.add_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [kron_apply_kron, kron_apply_kron, kron_apply_kron]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.add_kronecker, Matrix.smul_kronecker]
  refine TC.channel_ext (LinearMap.ext fun ρ => ?_)
  change (dec8 S e8 p hp).map (((oldLowBox S hp hη hr X Z T).prod
    (Channel.idChannel (Tag8 d))).map ((enc8 S e8).map ρ)) =
    (mixTwoBoxes r hr (extendActive S e8 E) (Channel.idChannel (Fin d))).map ρ
  rw [hlin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_add, map_smul, map_smul, mixTwoBoxes_map, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply]
  have ha := congrArg (fun C : Box d => C.map ρ) hact
  have hi := congrArg (fun C : Box d => C.map ρ) hid
  exact congrArg₂ (· + ·) (congrArg ((r : ℂ) • ·) ha) (congrArg (((1 - r : ℝ) : ℂ) • ·) hi)

/-! ### Outer `8n` encoding/recovery channels and switch splitting -/

/-- Kraus operators for `rec8`: preserves `L ∪ U` inside `Fin D` and maps BOTH `F₀` and `F₁`
back to `|⊥, h, 0⟩`. -/
def rec8Kraus (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Option (TC.Dat k ⊕ TC.Dat k) → Matrix (Fin D) (Fin d) ℂ
  | none => (liveProj S + S.unusedProj) * (isoD e8)ᴴ
  | some (Sum.inl v) => S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1) * (isoD e8)ᴴ
  | some (Sum.inr v) =>
      S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1) *
        ((isoD e8)ᴴ * swapFlag S e8 * projF1 e8)

theorem rec8Kraus_complete (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    ∑ a : Option (TC.Dat k ⊕ TC.Dat k), (rec8Kraus S e8 a)ᴴ * rec8Kraus S e8 a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  have hsum_bot : ∑ v : TC.Dat k,
      (S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1))ᴴ *
      S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1) = S.pathProj .bot := by
    have hterm : ∀ v : TC.Dat k,
        (S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1))ᴴ *
        S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1) =
        S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single v v 1) := by
      intro v
      simp only [TC.Sectors.conjTranspose_coreOp, Matrix.conjTranspose_one, Matrix.conjTranspose_single,
        star_one, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
    simp_rw [hterm]
    ext i j
    rcases S.lvl_or_unusedLvl i with ⟨x₁, h₁, u₁, rfl⟩ | ⟨a, rfl⟩
    · rcases S.lvl_or_unusedLvl j with ⟨x₂, h₂, u₂, rfl⟩ | ⟨b, rfl⟩
      · simp only [Matrix.sum_apply, TC.Sectors.coreOp_apply_lvl_lvl, TC.Sectors.pathProj,
          Matrix.single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single u₁]
        · by_cases hx1 : (TC.Path.bot : TC.Path) = x₁ <;>
            by_cases hx2 : (TC.Path.bot : TC.Path) = x₂ <;>
            by_cases hh : h₁ = h₂ <;> by_cases hu : u₁ = u₂ <;> simp [hx1, hx2, hh, hu]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [Matrix.sum_apply, TC.Sectors.pathProj]
    · simp [Matrix.sum_apply, TC.Sectors.pathProj]
  have h0 : (rec8Kraus S e8 none)ᴴ * rec8Kraus S e8 none =
      isoD e8 * (liveProj S + S.unusedProj) * (isoD e8)ᴴ := by
    simp only [rec8Kraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_add, conjTranspose_liveProj, TC.Sectors.conjTranspose_unusedProj]
    calc isoD e8 * (liveProj S + S.unusedProj) * ((liveProj S + S.unusedProj) * (isoD e8)ᴴ)
        = isoD e8 * ((liveProj S + S.unusedProj) * (liveProj S + S.unusedProj)) * (isoD e8)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
            simp only [Matrix.add_mul, Matrix.mul_add, liveProj_mul_self, liveProj_mul_unusedProj,
              unusedProj_mul_liveProj, TC.Sectors.unusedProj_mul_unusedProj, add_zero, zero_add]
  have h1 : ∑ v : TC.Dat k, (rec8Kraus S e8 (some (Sum.inl v)))ᴴ *
      rec8Kraus S e8 (some (Sum.inl v)) = isoD e8 * S.pathProj .bot * (isoD e8)ᴴ := by
    have hterm : ∀ v : TC.Dat k,
        (rec8Kraus S e8 (some (Sum.inl v)))ᴴ * rec8Kraus S e8 (some (Sum.inl v)) =
        isoD e8 * ((S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1))ᴴ *
          S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1)) * (isoD e8)ᴴ := by
      intro v
      simp only [rec8Kraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum_bot]
  have h2 : ∑ v : TC.Dat k, (rec8Kraus S e8 (some (Sum.inr v)))ᴴ *
      rec8Kraus S e8 (some (Sum.inr v)) = projF1 e8 := by
    have hterm : ∀ v : TC.Dat k,
        (rec8Kraus S e8 (some (Sum.inr v)))ᴴ * rec8Kraus S e8 (some (Sum.inr v)) =
        projF1 e8 * swapFlag S e8 * (isoD e8 *
          ((S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1))ᴴ *
            S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1)) * (isoD e8)ᴴ) *
          swapFlag S e8 * projF1 e8 := by
      intro v
      simp only [rec8Kraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        projF1_conjTranspose, swapFlag_conjTranspose, Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
      hsum_bot]
    calc projF1 e8 * swapFlag S e8 * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) *
          swapFlag S e8 * projF1 e8
        = projF1 e8 * (swapFlag S e8 * (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ) *
            swapFlag S e8) * projF1 e8 := by simp only [Matrix.mul_assoc]
      _ = projF1 e8 * projF1 e8 * projF1 e8 := by rw [swapFlag_conj_F0_eq_projF1]
      _ = projF1 e8 := by rw [projF1_mul_projF1, projF1_mul_projF1]
  rw [h0, h1, h2]
  calc isoD e8 * (liveProj S + S.unusedProj) * (isoD e8)ᴴ +
        (isoD e8 * S.pathProj .bot * (isoD e8)ᴴ + projF1 e8)
      = isoD e8 * (liveProj S + S.pathProj .bot + S.unusedProj) * (isoD e8)ᴴ + projF1 e8 := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
    _ = projD e8 + projF1 e8 := by rw [liveProj_add_bot_add_unused, Matrix.mul_one]; rfl
    _ = 1 := projD_add_projF1 e8

/-- Recovery channel `Fin d → Fin D` merging `F₀` and `F₁` back to `|⊥, h, 0⟩`. -/
def rec8 (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Channel (Fin d) (Fin D) :=
  krausChannel (rec8Kraus S e8) (rec8Kraus_complete S e8)

/-- Outer encoding channel `ControlTarget D → ControlTarget d`. -/
def enc8Ch (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Channel (ControlTarget D) (ControlTarget d) :=
  (Channel.idChannel (Fin 2)).prod (TC.isoChannel (isoD e8) (isoD_isometry e8))

/-- Outer decoding channel `ControlTarget d → ControlTarget D`. -/
def dec8Ch (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)) :
    Channel (ControlTarget d) (ControlTarget D) :=
  (Channel.idChannel (Fin 2)).prod (rec8 S e8)

/-- Explicit Kraus family for `extendActive S e8 E` when `E` realizes `lowLive`. -/
def activeLow8Kraus (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (p η : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (T : LC.Pair (TC.Dat k)) :
    ((LC.Lab1 k κ ⊕ (TC.Dat k × TC.Dat k)) ⊕ Unit) ⊕ (IncomingIdx k ⊕ Unit) → CMatrix (Fin d) :=
  Sum.elim
    (Sum.elim
      (Sum.elim (fun l => isoD e8 * (liveProj S * (LC.box1 S p η 1 X Z T).kraus l * liveProj S) *
          (isoD e8)ᴴ)
        (fun q => isoD e8 * failErasedKraus S p q.1 q.2 * (isoD e8)ᴴ))
      (fun _ => projF1 e8 * swapFlag S e8))
    (Sum.elim
      (fun m => isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8)
      (fun _ => isoD e8 * S.unusedProj * (isoD e8)ᴴ))

theorem activeLow8Kraus_map (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (T : LC.Pair (TC.Dat k)) (E : Box D)
    (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    (extendActive S e8 E).map = MatrixMap.ofKraus (activeLow8Kraus S e8 p η hp X Z T) := by
  refine LinearMap.ext fun ρ => ?_
  rw [extendActive_map_of_realizes S e8 hp X Z T E hE ρ, lowLive_eq_ofKraus]
  conv_rhs =>
    rw [TC.ofKraus_apply, Fintype.sum_sum_type,
      Fintype.sum_sum_type (α₁ := LC.Lab1 k κ ⊕ (TC.Dat k × TC.Dat k)) (α₂ := Unit),
      Fintype.sum_sum_type (α₁ := IncomingIdx k) (α₂ := Unit),
      Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
  simp only [activeLow8Kraus, Sum.elim_inl, Sum.elim_inr]
  have h1 : isoD e8 * MatrixMap.ofKraus (lowLiveKraus S p η X Z T) ((isoD e8)ᴴ * ρ * isoD e8) *
      (isoD e8)ᴴ =
      ∑ a : LC.Lab1 k κ ⊕ (TC.Dat k × TC.Dat k),
        Sum.elim
          (fun l => isoD e8 * (liveProj S * (LC.box1 S p η 1 X Z T).kraus l * liveProj S) * (isoD e8)ᴴ)
          (fun q => isoD e8 * failErasedKraus S p q.1 q.2 * (isoD e8)ᴴ) a * ρ *
        (Sum.elim
          (fun l => isoD e8 * (liveProj S * (LC.box1 S p η 1 X Z T).kraus l * liveProj S) * (isoD e8)ᴴ)
          (fun q => isoD e8 * failErasedKraus S p q.1 q.2 * (isoD e8)ᴴ) a)ᴴ := by
    rw [TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases a <;> simp only [lowLiveKraus, Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 : projF1 e8 * (swapFlag S e8 * ρ * swapFlag S e8) * projF1 e8 =
      (projF1 e8 * swapFlag S e8) * ρ * (projF1 e8 * swapFlag S e8)ᴴ := by
    simp only [Matrix.conjTranspose_mul, swapFlag_conjTranspose, projF1_conjTranspose,
      Matrix.mul_assoc]
  have h3 : isoD e8 * incoming S (lowPolicy p hp)
        ((isoD e8)ᴴ * (swapFlag S e8 * ρ * swapFlag S e8) * isoD e8) * (isoD e8)ᴴ =
      ∑ m : IncomingIdx k,
        (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8) * ρ *
        (isoD e8 * incomingKraus S (lowPolicy p hp) m * (isoD e8)ᴴ * swapFlag S e8)ᴴ := by
    rw [← ofKraus_incomingKraus, TC.ofKraus_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, swapFlag_conjTranspose,
      Matrix.mul_assoc]
  have h4 : isoD e8 * (S.unusedProj * ((isoD e8)ᴴ * ρ * isoD e8) * S.unusedProj) * (isoD e8)ᴴ =
      (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * ρ * (isoD e8 * S.unusedProj * (isoD e8)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      TC.Sectors.conjTranspose_unusedProj, Matrix.mul_assoc]
  rw [h1, h2, h3, h4, ← add_assoc]

/-- Explicit Kraus family for `mixTwoBoxes r hr (extendActive S e8 EB_act) id_d`. -/
def mixedLow8Kraus (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (p η r : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (T : LC.Pair (TC.Dat k)) :
    (((LC.Lab1 k κ ⊕ (TC.Dat k × TC.Dat k)) ⊕ Unit) ⊕ (IncomingIdx k ⊕ Unit)) ⊕ Unit →
      CMatrix (Fin d) :=
  Sum.elim (fun i => (Real.sqrt r : ℂ) • activeLow8Kraus S e8 p η hp X Z T i)
    (fun _ => (Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d)))

theorem mixedLow8Kraus_map (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {p η r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) (E : Box D)
    (hE : RealizesActive S (lowPolicy p hp) (lowLive S p η X Z T) E) :
    (mixTwoBoxes r hr (extendActive S e8 E) (Channel.idChannel (Fin d))).map =
      MatrixMap.ofKraus (mixedLow8Kraus S e8 p η r hp X Z T) := by
  refine LinearMap.ext fun ρ => ?_
  rw [mixTwoBoxes_map, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    TC.idChannel_map_apply, activeLow8Kraus_map S e8 hp X Z T E hE]
  conv_rhs => rw [TC.ofKraus_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  rw [TC.ofKraus_apply]
  simp only [mixedLow8Kraus, Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr.1, Real.mul_self_sqrt (sub_nonneg.mpr hr.2), Finset.smul_sum]

/-- Rectangular block-diagonal sandwich identity for `switchKrausFull` on `Fin 2 × Fin d`. -/
theorem kron_one_mul_switchKrausFull_mul_isoD (R : Matrix (Fin D) (Fin d) ℂ)
    (A B : CMatrix (Fin d)) (J : Matrix (Fin d) (Fin D) ℂ) (Q : CMatrix (Fin D)) :
    ((1 : CMatrix (Fin 2)) ⊗ₖ R) * switchKrausFull A B * ((1 : CMatrix (Fin 2)) ⊗ₖ (J * Q)) =
      Matrix.of fun (p q : ControlTarget D) =>
        if p.1 = q.1 then
          if p.1 = 0 then (R * B * A * J * Q) p.2 q.2 else (R * A * B * J * Q) p.2 q.2
        else 0 := by
  have h1 : switchKrausFull A B * ((1 : CMatrix (Fin 2)) ⊗ₖ (J * Q)) =
      Matrix.of fun (p : ControlTarget d) (q : ControlTarget D) =>
        if p.1 = q.1 then
          if p.1 = 0 then (B * A * (J * Q)) p.2 q.2 else (A * B * (J * Q)) p.2 q.2
        else 0 := by
    ext ⟨c₁, i₁⟩ ⟨c₂, x₂⟩
    simp only [Matrix.mul_apply, switchKrausFull, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c₂]
    · by_cases hc : c₁ = c₂
      · subst hc; fin_cases c₁ <;> simp
      · simp [hc]
    · intro c _ hc; exact Finset.sum_eq_zero fun y _ => by simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc, h1]
  ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c₁]
  · by_cases hc : c₁ = c₂
    · subst hc
      fin_cases c₁
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_mul]
        have h : (R * (B * A * (J * Q))) x₁ x₂ = (R * B * A * J * Q) x₁ x₂ := by
          simp only [Matrix.mul_assoc]
        simpa [Matrix.mul_apply] using h
      · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_mul, Fin.one_eq_zero_iff]
        have h : (R * (A * B * (J * Q))) x₁ x₂ = (R * A * B * J * Q) x₁ x₂ := by
          simp only [Matrix.mul_assoc]
        simpa [Matrix.mul_apply] using h
    · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro c _ hc; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1200000 in
/-- **Switch splitting for the `8n` low-family reduction**: `channelSwitch oldA oldB` agrees with
`adaptiveChannel (sectorSplitInstr S) ![dec8Ch ∘ channelSwitch newA8n newB8n ∘ enc8Ch, id, id]`. -/
theorem channelSwitch_low8n_split (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) (EA EB_act : Box D)
    (hEA : RealizesActive S (lowPolicy pA hpA) (lowLive S pA ηA θ.Xh θ.Zh θ.UA) EA)
    (hEB : RealizesActive S (lowPolicy pB hpB)
      (lowLive S pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) EB_act) :
    channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![(dec8Ch S e8).comp ((channelSwitch (extendActive S e8 EA)
            (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d)))).comp
            (enc8Ch e8)),
          Channel.idChannel _, Channel.idChannel _] := by
  classical
  let KA : LC.Lab1 k κ → CMatrix (Fin D) := (LC.box1 S pA ηA 1 θ.Xh θ.Zh θ.UA).kraus
  let KB1 : LC.Lab1 k κ → CMatrix (Fin D) :=
    (LC.box1 S pB ηB 1 θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus
  let KB : LC.Lab1 k κ → CMatrix (Fin D) :=
    (LC.box1 S pB ηB r θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus
  let KA8 := activeLow8Kraus S e8 pA ηA hpA θ.Xh θ.Zh θ.UA
  let KB8 := mixedLow8Kraus S e8 pB ηB r hpB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
  have hKA_map : (oldLowA S hpA hηA θ).map = MatrixMap.ofKraus KA := by
    change MatrixMap.ofKraus (TC.krausOf (LC.boxA1 S pA ηA θ).iso) = _
    rw [TC.EnvBox.krausOf_iso]; rfl
  have hKB_map : (oldLowB S hpB hηB hr θ).map = MatrixMap.ofKraus KB := by
    change MatrixMap.ofKraus (TC.krausOf (LC.boxB1 S pB ηB r θ).iso) = _
    rw [TC.EnvBox.krausOf_iso]; rfl
  have hKA8_map : (extendActive S e8 EA).map = MatrixMap.ofKraus KA8 :=
    activeLow8Kraus_map S e8 hpA θ.Xh θ.Zh θ.UA EA hEA
  have hKB8_map : (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d))).map =
      MatrixMap.ofKraus KB8 :=
    mixedLow8Kraus_map S e8 hpB hr θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB EB_act hEB
  have hsw_old := switch_eq_of_representatives (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)
    KA KB hKA_map hKB_map
  have hsw_new := switch_eq_of_representatives (extendActive S e8 EA)
    (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d)))
    KA8 KB8 hKA8_map hKB8_map
  -- Channel maps for `enc8Ch` and `dec8Ch`
  have henc_map : (enc8Ch e8).map =
      MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix (Fin 2)) ⊗ₖ isoD e8) := by
    refine LinearMap.ext fun W => ?_
    have hid2 : (Channel.idChannel (Fin 2)).map = (LinearMap.id : MatrixMap (Fin 2) (Fin 2)) :=
      LinearMap.ext TC.idChannel_map_apply
    have hprod2 : (enc8Ch e8).map =
        MatrixMap.kron (LinearMap.id : MatrixMap (Fin 2) (Fin 2))
          (TC.isoChannel (isoD e8) (isoD_isometry e8)).map := by
      change MatrixMap.kron (Channel.idChannel (Fin 2)).map _ = _; rw [hid2]
    rw [hprod2]
    have hW : W = ∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
        Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ (Matrix.of fun x y => W (c₁, x) (c₂, y)) := by
      ext ⟨c₁, x⟩ ⟨c₂, y⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single c₁]
      · rw [Finset.sum_eq_single c₂]
        · simp
        · intro d₂ _ hd2; simp [hd2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro d₁ _ hd1; exact Finset.sum_eq_zero fun d₂ _ => by simp [hd1]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hW]
    conv_rhs => rw [hW]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    rw [kron_apply_kron, LinearMap.id_apply, TC.isoChannel_map, TC.ofKraus_apply,
      TC.ofKraus_apply, Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit),
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hdec_map : (dec8Ch S e8).map =
      MatrixMap.ofKraus (fun a : Option (TC.Dat k ⊕ TC.Dat k) =>
        (1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a) := by
    refine LinearMap.ext fun W => ?_
    have hid2 : (Channel.idChannel (Fin 2)).map = (LinearMap.id : MatrixMap (Fin 2) (Fin 2)) :=
      LinearMap.ext TC.idChannel_map_apply
    have hprod2 : (dec8Ch S e8).map =
        MatrixMap.kron (LinearMap.id : MatrixMap (Fin 2) (Fin 2)) (rec8 S e8).map := by
      change MatrixMap.kron (Channel.idChannel (Fin 2)).map _ = _; rw [hid2]
    rw [hprod2]
    have hW : W = ∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
        Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ (Matrix.of fun x y => W (c₁, x) (c₂, y)) := by
      ext ⟨c₁, x⟩ ⟨c₂, y⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single c₁]
      · rw [Finset.sum_eq_single c₂]
        · simp
        · intro d₂ _ hd2; simp [hd2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro d₁ _ hd1; exact Finset.sum_eq_zero fun d₂ _ => by simp [hd1]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hW]
    conv_rhs => rw [hW]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    have hrec : (rec8 S e8).map = MatrixMap.ofKraus (rec8Kraus S e8) := rfl
    rw [kron_apply_kron, LinearMap.id_apply, hrec, TC.ofKraus_apply, TC.ofKraus_apply]
    have hksum : Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ
        (∑ a : Option (TC.Dat k ⊕ TC.Dat k), rec8Kraus S e8 a *
          (Matrix.of fun x y => W (c₁, x) (c₂, y)) * (rec8Kraus S e8 a)ᴴ) =
        ∑ a : Option (TC.Dat k ⊕ TC.Dat k), Matrix.single c₁ c₂ (1 : ℂ) ⊗ₖ
          (rec8Kraus S e8 a * (Matrix.of fun x y => W (c₁, x) (c₂, y)) * (rec8Kraus S e8 a)ᴴ) := by
      ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [hksum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  -- Now prove channel equality on arbitrary `X : CMatrix (ControlTarget D)`
  refine TC.channel_ext (LinearMap.ext fun X => ?_)
  let P0 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ liveProj S
  let P1 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot
  let P2 : CMatrix (ControlTarget D) := (1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj
  have hP0_conj : P0ᴴ = P0 := by simp [P0, Matrix.conjTranspose_kronecker]
  have hP1_conj : P1ᴴ = P1 := by
    simp [P1, Matrix.conjTranspose_kronecker, TC.Sectors.conjTranspose_pathProj]
  have hP2_conj : P2ᴴ = P2 := by
    simp [P2, Matrix.conjTranspose_kronecker, TC.Sectors.conjTranspose_unusedProj]
  have hPsum : P0 + P1 + P2 = 1 := by
    simp only [P0, P1, P2, ← Matrix.kronecker_add, liveProj_add_bot_add_unused,
      Matrix.one_kronecker_one]
  -- Algebraic properties of `KA`, `KB1`, `KB`
  have hKB_of_ne_idle : ∀ l, l ≠ .idle → KB l = (Real.sqrt r : ℂ) • KB1 l :=
    fun l hl => LC.kraus_box1_of_ne_idle S pB ηB r _ _ _ hl
  have hKB_idle : KB .idle = (Real.sqrt (1 - r) : ℂ) • 1 :=
    LC.kraus_box1_idle S pB ηB r _ _ _
  have hKA_idle : KA .idle = 0 := kraus_box1_one_idle S pA ηA θ.Xh θ.Zh θ.UA
  have hKA_bot : KA .bot = S.pathProj .bot := by
    rw [show KA .bot = (Real.sqrt 1 : ℂ) • S.pathProj .bot from LC.kraus_box1_bot S pA ηA 1 _ _ _]
    simp
  have hKA_un : KA .unused = S.unusedProj := by
    rw [show KA .unused = (Real.sqrt 1 : ℂ) • S.unusedProj from LC.kraus_box1_unused S pA ηA 1 _ _ _]
    simp
  have hKB_bot : KB .bot = (Real.sqrt r : ℂ) • S.pathProj .bot := LC.kraus_box1_bot S pB ηB r _ _ _
  have hKB_un : KB .unused = (Real.sqrt r : ℂ) • S.unusedProj := LC.kraus_box1_unused S pB ηB r _ _ _
  have hKA_mul_bot : ∀ l, KA l * S.pathProj .bot = (if l = .bot then (1 : ℂ) else 0) • S.pathProj .bot := by
    intro l
    rw [show KA l * S.pathProj .bot = _ from LC.kraus_box1_mul_pathProj_bot S pA ηA 1 _ _ _ l]
    by_cases h1 : l = .bot <;> by_cases h2 : l = .idle <;> simp [h1, h2]
  have hKA_mul_un : ∀ l, KA l * S.unusedProj = (if l = .unused then (1 : ℂ) else 0) • S.unusedProj := by
    intro l
    rw [show KA l * S.unusedProj = _ from LC.kraus_box1_mul_unusedProj S pA ηA 1 _ _ _ l]
    by_cases h1 : l = .unused <;> by_cases h2 : l = .idle <;> simp [h1, h2]
  have hKB_mul_bot : ∀ l, KB l * S.pathProj .bot =
      (if l = .bot then (Real.sqrt r : ℂ) else if l = .idle then (Real.sqrt (1 - r) : ℂ) else 0) •
        S.pathProj .bot :=
    fun l => LC.kraus_box1_mul_pathProj_bot S pB ηB r _ _ _ l
  have hKB_mul_un : ∀ l, KB l * S.unusedProj =
      (if l = .unused then (Real.sqrt r : ℂ) else if l = .idle then (Real.sqrt (1 - r) : ℂ) else 0) •
        S.unusedProj :=
    fun l => LC.kraus_box1_mul_unusedProj S pB ηB r _ _ _ l
  -- Step 1: Split `channelSwitch oldA oldB` across `{P0, P1, P2}`:
  -- For any `(lA, lB)`, `switchKrausFull (KA lA) (KB lB)` acts on AT MOST ONE of `P0, P1, P2`!
  have hsw_old_term : ∀ lA lB : LC.Lab1 k κ,
      switchKrausFull (KA lA) (KB lB) =
        if lA = .bot ∧ (lB = .bot ∨ lB = .idle) then
          (if lB = .bot then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ)) • P1
        else if lA = .unused ∧ (lB = .unused ∨ lB = .idle) then
          (if lB = .unused then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ)) • P2
        else
          switchKrausFull (KA lA) (KB lB) * P0 := by
    intro lA lB
    have hsplit : switchKrausFull (KA lA) (KB lB) =
        switchKrausFull (KA lA) (KB lB) * P0 +
        switchKrausFull (KA lA) (KB lB) * P1 +
        switchKrausFull (KA lA) (KB lB) * P2 := by
      rw [← Matrix.mul_add, ← Matrix.mul_add, hPsum, Matrix.mul_one]
    have hP1_val : switchKrausFull (KA lA) (KB lB) * P1 =
        if lA = .bot ∧ (lB = .bot ∨ lB = .idle) then
          (if lB = .bot then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ)) • P1
        else 0 := by
      rw [switchKrausFull_mul_kron_proj]
      have h0 : KB lB * KA lA * S.pathProj .bot =
          (if lA = .bot ∧ (lB = .bot ∨ lB = .idle) then
            if lB = .bot then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ) else 0) •
            S.pathProj .bot := by
        rw [Matrix.mul_assoc, hKA_mul_bot, Matrix.mul_smul, hKB_mul_bot, smul_smul]
        by_cases hA : lA = .bot <;> by_cases hB1 : lB = .bot <;> by_cases hB2 : lB = .idle <;>
          simp [hA, hB1, hB2]
      have h1 : KA lA * KB lB * S.pathProj .bot =
          (if lA = .bot ∧ (lB = .bot ∨ lB = .idle) then
            if lB = .bot then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ) else 0) •
            S.pathProj .bot := by
        rw [Matrix.mul_assoc, hKB_mul_bot, Matrix.mul_smul, hKA_mul_bot, smul_smul]
        by_cases hA : lA = .bot <;> by_cases hB1 : lB = .bot <;> by_cases hB2 : lB = .idle <;>
          simp [hA, hB1, hB2]
      ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
      simp only [Matrix.of_apply, h0, h1, P1, Matrix.smul_apply, smul_eq_mul]
      by_cases hc : c₁ = c₂ <;> by_cases hcond : lA = .bot ∧ (lB = .bot ∨ lB = .idle) <;>
        simp [hc, hcond]
    have hP2_val : switchKrausFull (KA lA) (KB lB) * P2 =
        if lA = .unused ∧ (lB = .unused ∨ lB = .idle) then
          (if lB = .unused then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ)) • P2
        else 0 := by
      rw [switchKrausFull_mul_kron_proj]
      have h0 : KB lB * KA lA * S.unusedProj =
          (if lA = .unused ∧ (lB = .unused ∨ lB = .idle) then
            if lB = .unused then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ) else 0) •
            S.unusedProj := by
        rw [Matrix.mul_assoc, hKA_mul_un, Matrix.mul_smul, hKB_mul_un, smul_smul]
        by_cases hA : lA = .unused <;> by_cases hB1 : lB = .unused <;> by_cases hB2 : lB = .idle <;>
          simp [hA, hB1, hB2]
      have h1 : KA lA * KB lB * S.unusedProj =
          (if lA = .unused ∧ (lB = .unused ∨ lB = .idle) then
            if lB = .unused then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ) else 0) •
            S.unusedProj := by
        rw [Matrix.mul_assoc, hKB_mul_un, Matrix.mul_smul, hKA_mul_un, smul_smul]
        by_cases hA : lA = .unused <;> by_cases hB1 : lB = .unused <;> by_cases hB2 : lB = .idle <;>
          simp [hA, hB1, hB2]
      ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
      simp only [Matrix.of_apply, h0, h1, P2, Matrix.smul_apply, smul_eq_mul]
      by_cases hc : c₁ = c₂ <;> by_cases hcond : lA = .unused ∧ (lB = .unused ∨ lB = .idle) <;>
        simp [hc, hcond]
    conv_lhs => rw [hsplit, hP1_val, hP2_val]
    by_cases h1 : lA = .bot ∧ (lB = .bot ∨ lB = .idle)
    · have h2 : ¬ (lA = .unused ∧ (lB = .unused ∨ lB = .idle)) := by rcases h1 with ⟨rfl, _⟩; simp
      have h0 : switchKrausFull (KA lA) (KB lB) * P0 = 0 := by
        rw [switchKrausFull_mul_kron_proj]
        rcases h1 with ⟨rfl, rfl | rfl⟩
        · have ha : KB .bot * KA .bot * liveProj S = 0 := by
            rw [Matrix.mul_assoc, hKA_bot, pathProj_bot_mul_liveProj, Matrix.mul_zero]
          have hb : KA .bot * KB .bot * liveProj S = 0 := by
            rw [Matrix.mul_assoc, hKB_bot, Matrix.smul_mul, pathProj_bot_mul_liveProj, smul_zero,
              Matrix.mul_zero]
          ext p q; simp [ha, hb]
        · have ha : KB .idle * KA .bot * liveProj S = 0 := by
            rw [Matrix.mul_assoc, hKA_bot, pathProj_bot_mul_liveProj, Matrix.mul_zero]
          have hb : KA .bot * KB .idle * liveProj S = 0 := by
            rw [hKA_bot, hKB_idle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
              pathProj_bot_mul_liveProj, smul_zero]
          ext p q; simp [ha, hb]
      simp only [h0, if_pos h1, if_neg h2, zero_add, add_zero]
    · by_cases h2 : lA = .unused ∧ (lB = .unused ∨ lB = .idle)
      · have h0 : switchKrausFull (KA lA) (KB lB) * P0 = 0 := by
          rw [switchKrausFull_mul_kron_proj]
          rcases h2 with ⟨rfl, rfl | rfl⟩
          · have ha : KB .unused * KA .unused * liveProj S = 0 := by
              rw [Matrix.mul_assoc, hKA_un, unusedProj_mul_liveProj, Matrix.mul_zero]
            have hb : KA .unused * KB .unused * liveProj S = 0 := by
              rw [Matrix.mul_assoc, hKB_un, Matrix.smul_mul, unusedProj_mul_liveProj, smul_zero,
                Matrix.mul_zero]
            ext p q; simp [ha, hb]
          · have ha : KB .idle * KA .unused * liveProj S = 0 := by
              rw [Matrix.mul_assoc, hKA_un, unusedProj_mul_liveProj, Matrix.mul_zero]
            have hb : KA .unused * KB .idle * liveProj S = 0 := by
              rw [hKA_un, hKB_idle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
                unusedProj_mul_liveProj, smul_zero]
            ext p q; simp [ha, hb]
        simp only [h0, if_neg h1, if_pos h2, zero_add]
      · simp only [if_neg h1, if_neg h2, add_zero]
  -- Expand RHS (`adaptiveChannel (sectorSplitInstr S)`):
  change (channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).map X =
    ICO.InstrumentCompression.adaptiveMap (sectorSplitInstr S)
      ![(dec8Ch S e8).comp ((channelSwitch (extendActive S e8 EA)
          (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d)))).comp
          (enc8Ch e8)),
        Channel.idChannel _, Channel.idChannel _] X
  rw [ICO.InstrumentCompression.adaptiveMap_apply, Fin.sum_univ_three]
  simp only [sectorSplitInstr, sectorProj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, TC.idChannel_map_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, conjTranspose_liveProj,
    TC.Sectors.conjTranspose_pathProj, TC.Sectors.conjTranspose_unusedProj]
  change (channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).map X =
    ((dec8Ch S e8).comp ((channelSwitch (extendActive S e8 EA)
        (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d)))).comp
        (enc8Ch e8))).map (P0 * X * P0) + P1 * X * P1 + P2 * X * P2
  -- Expand LHS using `hsw_old` and `hsw_old_term`:
  let sw (A B : CMatrix (Fin D)) : CMatrix (ControlTarget D) :=
    (switchKrausFull A B * P0) * X * (switchKrausFull A B * P0)ᴴ
  have hLHS_decomp : (channelSwitch (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ)).map X =
      (∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ, sw (KA lA) (KB lB)) +
      P1 * X * P1 + P2 * X * P2 := by
    rw [hsw_old]
    change MatrixMap.ofKraus (fun p : LC.Lab1 k κ × LC.Lab1 k κ =>
      switchKrausFull (KA p.1) (KB p.2)) X = _
    rw [TC.ofKraus_apply, Fintype.sum_prod_type]
    have hterm : ∀ lA lB : LC.Lab1 k κ,
        switchKrausFull (KA lA) (KB lB) * X * (switchKrausFull (KA lA) (KB lB))ᴴ =
        sw (KA lA) (KB lB) +
        (if lA = .bot ∧ (lB = .bot ∨ lB = .idle) then
          (if lB = .bot then (r : ℂ) else ((1 - r : ℝ) : ℂ)) • (P1 * X * P1) else 0) +
        (if lA = .unused ∧ (lB = .unused ∨ lB = .idle) then
          (if lB = .unused then (r : ℂ) else ((1 - r : ℝ) : ℂ)) • (P2 * X * P2) else 0) := by
      intro lA lB
      have hr1 : star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.1]
      have hr2 : star (Real.sqrt (1 - r) : ℂ) * (Real.sqrt (1 - r) : ℂ) = ((1 - r : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (sub_nonneg.mpr hr.2)]
      rw [hsw_old_term lA lB]
      by_cases h1 : lA = .bot ∧ (lB = .bot ∨ lB = .idle)
      · have h2 : ¬ (lA = .unused ∧ (lB = .unused ∨ lB = .idle)) := by rcases h1 with ⟨rfl, _⟩; simp
        have hsw0 : sw (KA lA) (KB lB) = 0 := by
          have hz : switchKrausFull (KA lA) (KB lB) * P0 = 0 := by
            rw [hsw_old_term lA lB, if_pos h1, Matrix.smul_mul]
            have hp10 : P1 * P0 = 0 := by
              simp [P1, P0, ← Matrix.mul_kronecker_mul]
            rw [hp10, smul_zero]
          unfold sw; rw [hz]; simp
        simp only [if_pos h1, if_neg h2, hsw0, zero_add, add_zero, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP1_conj]
        rcases h1 with ⟨rfl, rfl | rfl⟩
        · simp only [↓reduceIte, hr1]
        · simp only [reduceCtorEq, ↓reduceIte, hr2]
      · by_cases h2 : lA = .unused ∧ (lB = .unused ∨ lB = .idle)
        · have hsw0 : sw (KA lA) (KB lB) = 0 := by
            have hz : switchKrausFull (KA lA) (KB lB) * P0 = 0 := by
              rw [hsw_old_term lA lB, if_neg h1, if_pos h2, Matrix.smul_mul]
              have hp20 : P2 * P0 = 0 := by
                simp [P2, P0, ← Matrix.mul_kronecker_mul]
              rw [hp20, smul_zero]
            unfold sw; rw [hz]; simp
          simp only [if_neg h1, if_pos h2, hsw0, zero_add, Matrix.conjTranspose_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2_conj]
          rcases h2 with ⟨rfl, rfl | rfl⟩
          · simp only [↓reduceIte, hr1]
          · simp only [reduceCtorEq, ↓reduceIte, hr2]
        · simp only [if_neg h1, if_neg h2, add_zero, sw]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ,
        (if lA = .bot ∧ (lB = .bot ∨ lB = .idle) then
          (if lB = .bot then (r : ℂ) else ((1 - r : ℝ) : ℂ)) • (P1 * X * P1) else 0) =
        P1 * X * P1 := by
      rw [Finset.sum_eq_single LC.Lab1.bot]
      · rw [LC.Lab1.sum_univ]
        simp only [true_and, reduceCtorEq, or_self, ↓reduceIte, Finset.sum_const_zero, add_zero,
          zero_add, or_true, true_or]
        rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
      · intro lA _ hlA; exact Finset.sum_eq_zero fun lB _ => by simp [hlA]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ,
        (if lA = .unused ∧ (lB = .unused ∨ lB = .idle) then
          (if lB = .unused then (r : ℂ) else ((1 - r : ℝ) : ℂ)) • (P2 * X * P2) else 0) =
        P2 * X * P2 := by
      rw [Finset.sum_eq_single LC.Lab1.unused]
      · rw [LC.Lab1.sum_univ]
        simp only [true_and, reduceCtorEq, or_self, ↓reduceIte, Finset.sum_const_zero, add_zero,
          zero_add, or_true, true_or]
        rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
      · intro lA _ hlA; exact Finset.sum_eq_zero fun lB _ => by simp [hlA]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2]
  rw [hLHS_decomp]
  -- Now it suffices to match the `P0` branch:
  -- `∑ lA, ∑ lB, sw (KA lA) (KB lB) = (dec8Ch ∘ channelSwitch newA8n newB8n ∘ enc8Ch).map (P0 * X * P0)`!
  congr 2
  let sw8 (R : Matrix (Fin D) (Fin d) ℂ) (A B : CMatrix (Fin d)) : CMatrix (ControlTarget D) :=
    (((1 : CMatrix (Fin 2)) ⊗ₖ R) * switchKrausFull A B * ((1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S))) * X *
    (((1 : CMatrix (Fin 2)) ⊗ₖ R) * switchKrausFull A B * ((1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S)))ᴴ
  have hRHS0 : ((dec8Ch S e8).comp ((channelSwitch (extendActive S e8 EA)
        (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d)))).comp
        (enc8Ch e8))).map (P0 * X * P0) =
      ∑ a : Option (TC.Dat k ⊕ TC.Dat k), ∑ i, ∑ j, sw8 (rec8Kraus S e8 a) (KA8 i) (KB8 j) := by
    change (dec8Ch S e8).map ((channelSwitch (extendActive S e8 EA)
      (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d)))).map
      ((enc8Ch e8).map (P0 * X * P0))) = _
    rw [henc_map, hsw_new, hdec_map]
    change MatrixMap.ofKraus (fun a : Option (TC.Dat k ⊕ TC.Dat k) =>
        (1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a)
      (MatrixMap.ofKraus (fun p : _ × _ => switchKrausFull (KA8 p.1) (KB8 p.2))
        (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix (Fin 2)) ⊗ₖ isoD e8) (P0 * X * P0))) = _
    rw [TC.ofKraus_apply, TC.ofKraus_apply, TC.ofKraus_apply, Fintype.sum_unique (ι := Unit)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hJP : ((1 : CMatrix (Fin 2)) ⊗ₖ isoD e8) * P0 =
        (1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S) := by
      simp [P0, ← Matrix.mul_kronecker_mul]
    have hL : ((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a) *
        (switchKrausFull (KA8 i) (KB8 j) * (((1 : CMatrix (Fin 2)) ⊗ₖ isoD e8) * P0)) =
        ((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a) * switchKrausFull (KA8 i) (KB8 j) *
          ((1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S)) := by
      rw [hJP, Matrix.mul_assoc]
    have hR : (P0 * (((1 : CMatrix (Fin 2)) ⊗ₖ isoD e8)ᴴ *
        ((switchKrausFull (KA8 i) (KB8 j))ᴴ * ((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a)ᴴ))) =
        (((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a) * switchKrausFull (KA8 i) (KB8 j) *
          ((1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S)))ᴴ := by
      have h := congrArg Matrix.conjTranspose hL
      simpa [Matrix.conjTranspose_mul, hP0_conj, Matrix.mul_assoc] using h
    calc ((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a) *
          (switchKrausFull (KA8 i) (KB8 j) * (((1 : CMatrix (Fin 2)) ⊗ₖ isoD e8) * (P0 * X * P0) *
            ((1 : CMatrix (Fin 2)) ⊗ₖ isoD e8)ᴴ) * (switchKrausFull (KA8 i) (KB8 j))ᴴ) *
          ((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a)ᴴ
        = (((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a) *
            (switchKrausFull (KA8 i) (KB8 j) * (((1 : CMatrix (Fin 2)) ⊗ₖ isoD e8) * P0))) * X *
          (P0 * (((1 : CMatrix (Fin 2)) ⊗ₖ isoD e8)ᴴ *
            ((switchKrausFull (KA8 i) (KB8 j))ᴴ *
              ((1 : CMatrix (Fin 2)) ⊗ₖ rec8Kraus S e8 a)ᴴ))) := by simp only [Matrix.mul_assoc]
      _ = sw8 (rec8Kraus S e8 a) (KA8 i) (KB8 j) := by rw [hL, hR]
  rw [hRHS0]
  -- Helper lemmas for comparing `sw8` and `sw` on `liveProj S`!
  have hsw8_zero : ∀ R A B, R * B * A * isoD e8 * liveProj S = 0 →
      R * A * B * isoD e8 * liveProj S = 0 → sw8 R A B = 0 := by
    intro R A B h0 h1
    have hM : ((1 : CMatrix (Fin 2)) ⊗ₖ R) * switchKrausFull A B *
        ((1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S)) = 0 := by
      rw [kron_one_mul_switchKrausFull_mul_isoD]; ext p q; simp [h0, h1]
    unfold sw8; rw [hM]; simp
  have hsw_zero : ∀ A B, B * A * liveProj S = 0 → A * B * liveProj S = 0 → sw A B = 0 := by
    intro A B h0 h1
    have hM : switchKrausFull A B * P0 = 0 := by
      rw [switchKrausFull_mul_kron_proj]; ext p q; simp [h0, h1]
    unfold sw; rw [hM]; simp
  have hsw8_eq_sw : ∀ R A B A' B',
      R * B * A * isoD e8 * liveProj S = B' * A' * liveProj S →
      R * A * B * isoD e8 * liveProj S = A' * B' * liveProj S →
      sw8 R A B = sw A' B' := by
    intro R A B A' B' h0 h1
    have hM : ((1 : CMatrix (Fin 2)) ⊗ₖ R) * switchKrausFull A B *
        ((1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S)) = switchKrausFull A' B' * P0 := by
      rw [kron_one_mul_switchKrausFull_mul_isoD, switchKrausFull_mul_kron_proj]
      ext p q; simp [h0, h1]
    unfold sw8 sw; rw [hM]
  have hsw8_smul_sw : ∀ (c : ℂ) R A B A' B',
      R * B * A * isoD e8 * liveProj S = c • (B' * A' * liveProj S) →
      R * A * B * isoD e8 * liveProj S = c • (A' * B' * liveProj S) →
      sw8 R A B = (c * star c) • sw A' B' := by
    intro c R A B A' B' h0 h1
    have hM : ((1 : CMatrix (Fin 2)) ⊗ₖ R) * switchKrausFull A B *
        ((1 : CMatrix (Fin 2)) ⊗ₖ (isoD e8 * liveProj S)) =
        c • (switchKrausFull A' B' * P0) := by
      rw [kron_one_mul_switchKrausFull_mul_isoD, switchKrausFull_mul_kron_proj]
      ext p q; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h0, h1]
      split_ifs <;> simp
    unfold sw8 sw
    rw [hM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  -- Useful vanishing identities on `isoD e8 * liveProj S` and `isoD e8 * S.pathProj .bot`
  have hf0to1_L : (projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S) = 0 := by
    rw [Matrix.mul_assoc, swapFlag_mul_isoD_mul_liveProj, ← Matrix.mul_assoc, projF1_mul_isoD,
      Matrix.zero_mul]
  have hf1inc_D : ∀ π (m : IncomingIdx k),
      (isoD e8 * incomingKraus S π m * (isoD e8)ᴴ * swapFlag S e8) * isoD e8 = 0 := by
    intro π m
    calc _ = isoD e8 * (incomingKraus S π m * S.pathProj .bot) * (isoD e8)ᴴ * swapFlag S e8 *
            isoD e8 := by rw [incomingKraus_mul_pathProj_bot]
      _ = isoD e8 * incomingKraus S π m * (S.pathProj .bot * (isoD e8)ᴴ * swapFlag S e8) *
            isoD e8 := by simp only [Matrix.mul_assoc]
      _ = isoD e8 * incomingKraus S π m * (S.pathProj .bot * (isoD e8)ᴴ * swapFlag S e8 *
            projF1 e8) * isoD e8 := by conv_lhs => rw [pathProj_bot_mul_isoD_adj_mul_swapFlag]
      _ = 0 := by simp only [Matrix.mul_assoc, projF1_mul_isoD, Matrix.mul_zero]
  have hun8_L : (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (isoD e8 * liveProj S) = 0 := by
    calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * liveProj S)) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [isoD_isometry, Matrix.one_mul, unusedProj_mul_liveProj, Matrix.mul_zero]
  have hun8_bot : (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (isoD e8 * S.pathProj .bot) = 0 := by
    calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * S.pathProj .bot)) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [isoD_isometry, Matrix.one_mul, TC.Sectors.unusedProj_mul_pathProj,
            Matrix.mul_zero]
  -- Key observation: ANY `KA8 i * (isoD * liveProj)` and `KB8 j * (isoD * liveProj)` lies in `projD`!
  -- Therefore `f1inc` and `unused` ALWAYS vanish as EITHER first or second box!
  have hKA8_L_in_D : ∀ i, projD e8 * (KA8 i * (isoD e8 * liveProj S)) = KA8 i * (isoD e8 * liveProj S) := by
    intro i
    rcases i with ((l | ⟨v, u⟩) | ⟨⟩) | (m | ⟨⟩)
    · simp only [KA8, activeLow8Kraus, Sum.elim_inl, ← Matrix.mul_assoc, projD_mul_isoD]
    · simp only [KA8, activeLow8Kraus, Sum.elim_inl, Sum.elim_inr, ← Matrix.mul_assoc, projD_mul_isoD]
    · change projD e8 * ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) =
        (projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)
      rw [hf0to1_L, Matrix.mul_zero]
    · change projD e8 * ((isoD e8 * incomingKraus S (lowPolicy pA hpA) m * (isoD e8)ᴴ * swapFlag S e8) *
        (isoD e8 * liveProj S)) =
        (isoD e8 * incomingKraus S (lowPolicy pA hpA) m * (isoD e8)ᴴ * swapFlag S e8) *
        (isoD e8 * liveProj S)
      rw [← Matrix.mul_assoc _ (isoD e8), hf1inc_D, Matrix.zero_mul, Matrix.mul_zero]
    · simp only [KA8, activeLow8Kraus, Sum.elim_inr, ← Matrix.mul_assoc, projD_mul_isoD]
  have hKB8_L_in_D : ∀ j, projD e8 * (KB8 j * (isoD e8 * liveProj S)) = KB8 j * (isoD e8 * liveProj S) := by
    intro j
    rcases j with (((l | ⟨v, u⟩) | ⟨⟩) | (m | ⟨⟩)) | ⟨⟩
    · simp only [KB8, mixedLow8Kraus, Sum.elim_inl, activeLow8Kraus, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc, projD_mul_isoD]
    · simp only [KB8, mixedLow8Kraus, Sum.elim_inl, Sum.elim_inr, activeLow8Kraus, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc, projD_mul_isoD]
    · change projD e8 * (((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
        (isoD e8 * liveProj S)) =
        ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * (isoD e8 * liveProj S)
      rw [Matrix.smul_mul, hf0to1_L, smul_zero, Matrix.mul_zero]
    · change projD e8 * (((Real.sqrt r : ℂ) • (isoD e8 * incomingKraus S (lowPolicy pB hpB) m *
        (isoD e8)ᴴ * swapFlag S e8)) * (isoD e8 * liveProj S)) =
        ((Real.sqrt r : ℂ) • (isoD e8 * incomingKraus S (lowPolicy pB hpB) m *
        (isoD e8)ᴴ * swapFlag S e8)) * (isoD e8 * liveProj S)
      rw [Matrix.smul_mul, ← Matrix.mul_assoc _ (isoD e8), hf1inc_D, Matrix.zero_mul, smul_zero,
        Matrix.mul_zero]
    · simp only [KB8, mixedLow8Kraus, Sum.elim_inl, Sum.elim_inr, activeLow8Kraus, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc, projD_mul_isoD]
    · simp only [KB8, mixedLow8Kraus, Sum.elim_inr, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc, projD_mul_isoD]
  have hf1inc_projD : ∀ π (m : IncomingIdx k),
      (isoD e8 * incomingKraus S π m * (isoD e8)ᴴ * swapFlag S e8) * projD e8 = 0 := by
    intro π m
    unfold projD
    rw [← Matrix.mul_assoc, hf1inc_D, Matrix.zero_mul]
  have hKA8_L_no_un : ∀ i, (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (KA8 i * (isoD e8 * liveProj S)) = 0 := by
    intro i
    rcases i with ((l | ⟨v, u⟩) | ⟨⟩) | (m | ⟨⟩)
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        ((isoD e8 * (liveProj S * KA l * liveProj S) * (isoD e8)ᴴ) * (isoD e8 * liveProj S)) = 0
      calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * liveProj S)) *
            KA l * liveProj S * (isoD e8)ᴴ * (isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [isoD_isometry, Matrix.one_mul, unusedProj_mul_liveProj, Matrix.mul_zero,
              Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        ((isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * (isoD e8 * liveProj S)) = 0
      have huf : S.unusedProj * failErasedKraus S pA v u = 0 := by simp [failErasedKraus]
      calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * failErasedKraus S pA v u)) *
            (isoD e8)ᴴ * (isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [isoD_isometry, Matrix.one_mul, huf, Matrix.mul_zero, Matrix.zero_mul,
              Matrix.zero_mul]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) = 0
      rw [hf0to1_L, Matrix.mul_zero]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        ((isoD e8 * incomingKraus S (lowPolicy pA hpA) m * (isoD e8)ᴴ * swapFlag S e8) *
          (isoD e8 * liveProj S)) = 0
      rw [← Matrix.mul_assoc _ (isoD e8), hf1inc_D, Matrix.zero_mul, Matrix.mul_zero]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        ((isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (isoD e8 * liveProj S)) = 0
      rw [hun8_L, Matrix.mul_zero]
  have hKB8_L_no_un : ∀ j, (isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (KB8 j * (isoD e8 * liveProj S)) = 0 := by
    intro j
    rcases j with (((l | ⟨v, u⟩) | ⟨⟩) | (m | ⟨⟩)) | ⟨⟩
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        (((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 l * liveProj S) * (isoD e8)ᴴ)) *
          (isoD e8 * liveProj S)) = 0
      rw [Matrix.smul_mul, Matrix.mul_smul]
      have hz : (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
          ((isoD e8 * (liveProj S * KB1 l * liveProj S) * (isoD e8)ᴴ) * (isoD e8 * liveProj S)) = 0 := by
        calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * liveProj S)) *
              KB1 l * liveProj S * (isoD e8)ᴴ * (isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [isoD_isometry, Matrix.one_mul, unusedProj_mul_liveProj, Matrix.mul_zero,
                Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      rw [hz, smul_zero]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        (((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
          (isoD e8 * liveProj S)) = 0
      rw [Matrix.smul_mul, Matrix.mul_smul]
      have huf : S.unusedProj * failErasedKraus S pB v u = 0 := by simp [failErasedKraus]
      have hz : (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
          ((isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ) * (isoD e8 * liveProj S)) = 0 := by
        calc _ = isoD e8 * (S.unusedProj * (((isoD e8)ᴴ * isoD e8) * failErasedKraus S pB v u)) *
              (isoD e8)ᴴ * (isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [isoD_isometry, Matrix.one_mul, huf, Matrix.mul_zero, Matrix.zero_mul,
                Matrix.zero_mul]
      rw [hz, smul_zero]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        (((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * (isoD e8 * liveProj S)) = 0
      rw [Matrix.smul_mul, hf0to1_L, smul_zero, Matrix.mul_zero]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        (((Real.sqrt r : ℂ) • (isoD e8 * incomingKraus S (lowPolicy pB hpB) m * (isoD e8)ᴴ *
          swapFlag S e8)) * (isoD e8 * liveProj S)) = 0
      rw [Matrix.smul_mul, ← Matrix.mul_assoc _ (isoD e8), hf1inc_D, Matrix.zero_mul, smul_zero,
        Matrix.mul_zero]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        (((Real.sqrt r : ℂ) • (isoD e8 * S.unusedProj * (isoD e8)ᴴ)) * (isoD e8 * liveProj S)) = 0
      rw [Matrix.smul_mul, hun8_L, smul_zero, Matrix.mul_zero]
    · change (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        (((Real.sqrt (1 - r) : ℂ) • 1) * (isoD e8 * liveProj S)) = 0
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hun8_L, smul_zero]
  -- Kill `f1inc` and `unused` on BOTH A and B for EVERY `a`!
  have hkill_incA : ∀ a m j, sw8 (rec8Kraus S e8 a) (KA8 (Sum.inr (Sum.inl m))) (KB8 j) = 0 := by
    intro a m j
    refine hsw8_zero _ _ _ ?_ ?_
    · change rec8Kraus S e8 a * KB8 j *
        (isoD e8 * incomingKraus S (lowPolicy pA hpA) m * (isoD e8)ᴴ * swapFlag S e8) *
        isoD e8 * liveProj S = 0
      rw [Matrix.mul_assoc _ (isoD e8 * incomingKraus _ _ _ * _ * _), hf1inc_D, Matrix.mul_zero,
        Matrix.zero_mul]
    · calc _ = rec8Kraus S e8 a * (KA8 (Sum.inr (Sum.inl m)) * (KB8 j * (isoD e8 * liveProj S))) := by
            simp only [Matrix.mul_assoc]
        _ = rec8Kraus S e8 a * ((isoD e8 * incomingKraus S (lowPolicy pA hpA) m * (isoD e8)ᴴ *
              swapFlag S e8) * projD e8 * (KB8 j * (isoD e8 * liveProj S))) := by
            conv_lhs => rw [← hKB8_L_in_D j]
            simp only [KA8, activeLow8Kraus, Sum.elim_inl, Sum.elim_inr, Matrix.mul_assoc]
        _ = 0 := by rw [hf1inc_projD, Matrix.zero_mul, Matrix.mul_zero]
  have hkill_unA : ∀ a j, sw8 (rec8Kraus S e8 a) (KA8 (Sum.inr (Sum.inr ()))) (KB8 j) = 0 := by
    intro a j
    refine hsw8_zero _ _ _ ?_ ?_
    · change rec8Kraus S e8 a * KB8 j * (isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
        isoD e8 * liveProj S = 0
      calc _ = rec8Kraus S e8 a * KB8 j *
            ((isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (isoD e8 * liveProj S)) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hun8_L, Matrix.mul_zero]
    · calc _ = rec8Kraus S e8 a * ((isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
            (KB8 j * (isoD e8 * liveProj S))) := by
              simp only [KA8, activeLow8Kraus, Sum.elim_inr, Matrix.mul_assoc]
        _ = 0 := by rw [hKB8_L_no_un j, Matrix.mul_zero]
  have hkill_incB : ∀ a i m,
      sw8 (rec8Kraus S e8 a) (KA8 i) (KB8 (Sum.inl (Sum.inr (Sum.inl m)))) = 0 := by
    intro a i m
    refine hsw8_zero _ _ _ ?_ ?_
    · calc _ = rec8Kraus S e8 a * (KB8 (Sum.inl (Sum.inr (Sum.inl m))) *
            (KA8 i * (isoD e8 * liveProj S))) := by simp only [Matrix.mul_assoc]
        _ = rec8Kraus S e8 a * (((Real.sqrt r : ℂ) • (isoD e8 * incomingKraus S (lowPolicy pB hpB) m *
              (isoD e8)ᴴ * swapFlag S e8)) * projD e8 * (KA8 i * (isoD e8 * liveProj S))) := by
            conv_lhs => rw [← hKA8_L_in_D i]
            simp only [KB8, mixedLow8Kraus, activeLow8Kraus, Sum.elim_inl, Sum.elim_inr,
              Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.smul_mul, hf1inc_projD, smul_zero, Matrix.zero_mul, Matrix.mul_zero]
    · change rec8Kraus S e8 a * KA8 i *
        ((Real.sqrt r : ℂ) • (isoD e8 * incomingKraus S (lowPolicy pB hpB) m * (isoD e8)ᴴ *
          swapFlag S e8)) * isoD e8 * liveProj S = 0
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc _ (isoD e8 * incomingKraus _ _ _ * _ * _), hf1inc_D, Matrix.mul_zero,
        Matrix.zero_mul, smul_zero]
  have hkill_unB : ∀ a i,
      sw8 (rec8Kraus S e8 a) (KA8 i) (KB8 (Sum.inl (Sum.inr (Sum.inr ())))) = 0 := by
    intro a i
    refine hsw8_zero _ _ _ ?_ ?_
    · change rec8Kraus S e8 a * ((Real.sqrt r : ℂ) • (isoD e8 * S.unusedProj * (isoD e8)ᴴ)) *
        KA8 i * isoD e8 * liveProj S = 0
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
      calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a * ((isoD e8 * S.unusedProj * (isoD e8)ᴴ) *
            (KA8 i * (isoD e8 * liveProj S)))) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hKA8_L_no_un i, Matrix.mul_zero, smul_zero]
    · change rec8Kraus S e8 a * KA8 i * ((Real.sqrt r : ℂ) • (isoD e8 * S.unusedProj * (isoD e8)ᴴ)) *
        isoD e8 * liveProj S = 0
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a * KA8 i *
            ((isoD e8 * S.unusedProj * (isoD e8)ᴴ) * (isoD e8 * liveProj S))) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hun8_L, Matrix.mul_zero, smul_zero]
  -- Also `fail` * `fail` = 0, `f0to1` * `f0to1` = 0, `(live, f0to1)` = 0, `(f0to1, live)` = 0, `(f0to1, idle)` = 0!
  have hfail_L_cancel : ∀ p v u (M : CMatrix (Fin D)),
      (isoD e8 * (liveProj S * M * liveProj S) * (isoD e8)ᴴ) *
      (isoD e8 * failErasedKraus S p v u * (isoD e8)ᴴ) = 0 := by
    intro p v u M
    have hlf : liveProj S * failErasedKraus S p v u = 0 := by
      simp [liveProj, failErasedKraus, Matrix.add_mul, TC.Sectors.pathProj]
    calc _ = isoD e8 * liveProj S * M * (liveProj S * (((isoD e8)ᴴ * isoD e8) *
          failErasedKraus S p v u)) * (isoD e8)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [isoD_isometry, Matrix.one_mul, hlf, Matrix.mul_zero, Matrix.zero_mul]
  have hfail_fail_cancel : ∀ p₁ v₁ u₁ p₂ v₂ u₂,
      (isoD e8 * failErasedKraus S p₁ v₁ u₁ * (isoD e8)ᴴ) *
      (isoD e8 * failErasedKraus S p₂ v₂ u₂ * (isoD e8)ᴴ) = 0 := by
    intro p₁ v₁ u₁ p₂ v₂ u₂
    have hff : failErasedKraus S p₁ v₁ u₁ * failErasedKraus S p₂ v₂ u₂ = 0 := by
      simp [failErasedKraus]
    calc _ = isoD e8 * (failErasedKraus S p₁ v₁ u₁ * (((isoD e8)ᴴ * isoD e8) *
          failErasedKraus S p₂ v₂ u₂)) * (isoD e8)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [isoD_isometry, Matrix.one_mul, hff, Matrix.mul_zero, Matrix.zero_mul]
  have hf0to1_live_cancel : ∀ (M : CMatrix (Fin D)),
      (projF1 e8 * swapFlag S e8) * (isoD e8 * (liveProj S * M * liveProj S) * (isoD e8)ᴴ) = 0 := by
    intro M
    calc _ = ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) * M * liveProj S * (isoD e8)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hf0to1_L, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  -- Rec8 multiplication identities:
  have hrec0_isoD_live : rec8Kraus S e8 none * (isoD e8 * liveProj S) = liveProj S := by
    calc rec8Kraus S e8 none * (isoD e8 * liveProj S)
        = (liveProj S + S.unusedProj) * (((isoD e8)ᴴ * isoD e8) * liveProj S) := by
            simp only [rec8Kraus, Matrix.mul_assoc]
      _ = liveProj S := by
            rw [isoD_isometry, Matrix.one_mul, Matrix.add_mul, liveProj_mul_self,
              unusedProj_mul_liveProj, add_zero]
  have hrec0_isoD_bot : rec8Kraus S e8 none * (isoD e8 * S.pathProj .bot) = 0 := by
    calc rec8Kraus S e8 none * (isoD e8 * S.pathProj .bot)
        = (liveProj S + S.unusedProj) * (((isoD e8)ᴴ * isoD e8) * S.pathProj .bot) := by
            simp only [rec8Kraus, Matrix.mul_assoc]
      _ = 0 := by
            rw [isoD_isometry, Matrix.one_mul, Matrix.add_mul, liveProj_mul_pathProj_bot,
              TC.Sectors.unusedProj_mul_pathProj, add_zero]
  have hrec0_projF1 : rec8Kraus S e8 none * projF1 e8 = 0 := by
    simp [rec8Kraus, Matrix.mul_assoc]
  have hrec1_isoD_live : ∀ v, rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * liveProj S) = 0 := by
    intro v
    calc _ = S.coreOp (Matrix.single .bot .bot 1) 1 (Matrix.single 0 v 1) *
          (((isoD e8)ᴴ * isoD e8) * liveProj S) := by simp only [rec8Kraus, Matrix.mul_assoc]
      _ = 0 := by
          rw [isoD_isometry, Matrix.one_mul, liveProj, Matrix.mul_add]
          simp [TC.Sectors.pathProj]
  have hrec1_projF1 : ∀ v, rec8Kraus S e8 (some (Sum.inl v)) * projF1 e8 = 0 := by
    intro v; simp [rec8Kraus, Matrix.mul_assoc]
  have hrec2_isoD : ∀ v, rec8Kraus S e8 (some (Sum.inr v)) * isoD e8 = 0 := by
    intro v; simp [rec8Kraus, Matrix.mul_assoc]
  have hrec1_fail : ∀ (p η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
      (v' v u : TC.Dat k),
      rec8Kraus S e8 (some (Sum.inl v')) * (isoD e8 * failErasedKraus S p v u) =
        if v' = v then (Real.sqrt (2 ^ k) : ℂ)⁻¹ • (LC.box1 S p η 1 X Z T).kraus (.fail u) else 0 := by
    intro p η X Z T v' v u
    calc rec8Kraus S e8 (some (Sum.inl v')) * (isoD e8 * failErasedKraus S p v u)
        = recoverKraus S (some v') * (((isoD e8)ᴴ * isoD e8) * failErasedKraus S p v u) := by
            simp only [rec8Kraus, recoverKraus, Matrix.mul_assoc]
      _ = recoverKraus S (some v') * failErasedKraus S p v u := by
            rw [isoD_isometry, Matrix.one_mul]
      _ = _ := recoverKraus_mul_failErasedKraus S p η X Z T v' v u
  have hrec2_f0to1_fail : ∀ (p η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k))
      (v' v u : TC.Dat k),
      rec8Kraus S e8 (some (Sum.inr v')) * (projF1 e8 * swapFlag S e8) *
        (isoD e8 * failErasedKraus S p v u) =
        if v' = v then (Real.sqrt (2 ^ k) : ℂ)⁻¹ • (LC.box1 S p η 1 X Z T).kraus (.fail u) else 0 := by
    intro p η X Z T v' v u
    calc rec8Kraus S e8 (some (Sum.inr v')) * (projF1 e8 * swapFlag S e8) *
          (isoD e8 * failErasedKraus S p v u)
        = recoverKraus S (some v') * (isoD e8)ᴴ * swapFlag S e8 * (projF1 e8 * projF1 e8) *
            swapFlag S e8 * (isoD e8 * failErasedKraus S p v u) := by
              simp only [rec8Kraus, recoverKraus, Matrix.mul_assoc]
      _ = recoverKraus S (some v') * (isoD e8)ᴴ * (swapFlag S e8 * projF1 e8 * swapFlag S e8) *
            (isoD e8 * failErasedKraus S p v u) := by
              rw [projF1_mul_projF1]; simp only [Matrix.mul_assoc]
      _ = recoverKraus S (some v') * ((isoD e8)ᴴ * isoD e8) * S.pathProj .bot *
            ((isoD e8)ᴴ * isoD e8) * failErasedKraus S p v u := by
              rw [swapFlag_conj_projF1_eq_F0]; simp only [Matrix.mul_assoc]
      _ = recoverKraus S (some v') * (S.pathProj .bot * failErasedKraus S p v u) := by
              rw [isoD_isometry, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = recoverKraus S (some v') * failErasedKraus S p v u := by
              have hf : S.pathProj .bot * failErasedKraus S p v u = failErasedKraus S p v u := by
                simp [failErasedKraus, TC.Sectors.pathProj]
              rw [hf]
      _ = _ := recoverKraus_mul_failErasedKraus S p η X Z T v' v u
  have hsq : (Real.sqrt (2 ^ k) : ℂ)⁻¹ * star (Real.sqrt (2 ^ k) : ℂ)⁻¹ = ((2 : ℂ) ^ k)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (pow_nonneg zero_le_two k), Complex.ofReal_pow, Complex.ofReal_ofNat]
  -- Now evaluate the 3 `a` branches of `∑ a, ∑ i, ∑ j, sw8 (rec8Kraus S e8 a) (KA8 i) (KB8 j)`!
  rw [Fintype.sum_option, Fintype.sum_sum_type (α₁ := TC.Dat k) (α₂ := TC.Dat k)]
  -- Simplify each inner `∑ i, ∑ j, sw8 R (KA8 i) (KB8 j)` by dropping `incA, unA, incB, unB`
  have hdrop : ∀ a : Option (TC.Dat k ⊕ TC.Dat k),
      ∑ i, ∑ j, sw8 (rec8Kraus S e8 a) (KA8 i) (KB8 j) =
        (∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ,
          sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
            (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB)))))) +
        (∑ lA : LC.Lab1 k κ,
          sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inl lA)))) (KB8 (Sum.inr ()))) +
        (∑ lA : LC.Lab1 k κ, ∑ qB : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
            (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB)))))) +
        (∑ qA : TC.Dat k × TC.Dat k, ∑ lB : LC.Lab1 k κ,
          sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
            (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB)))))) +
        (∑ qA : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inr qA)))) (KB8 (Sum.inr ()))) +
        (∑ qA : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
            (KB8 (Sum.inl (Sum.inl (Sum.inr ()))))) +
        (∑ qB : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inr ())))
            (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB)))))) := by
    intro a
    -- First show the 5 dead pairs among `{live, fail, f0to1} × {live, fail, f0to1, idle}` vanish:
    have hd1 : ∀ lA, sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
        (KB8 (Sum.inl (Sum.inl (Sum.inr ())))) = 0 := fun lA =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 a * ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
            (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * (liveProj S * KA lA * liveProj S) *
                  (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_live_cancel, Matrix.mul_zero, Matrix.zero_mul,
                  Matrix.zero_mul, smul_zero])
        (by
          change rec8Kraus S e8 a * (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
            ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a *
                (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S))) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_L, Matrix.mul_zero, smul_zero])
    have hd2 : ∀ qA qB : TC.Dat k × TC.Dat k,
        sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
          (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB))))) = 0 := fun ⟨vA, uA⟩ ⟨vB, uB⟩ =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 a * ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) *
            (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a *
                ((isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ) *
                  (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hfail_fail_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                  smul_zero])
        (by
          change rec8Kraus S e8 a * (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) *
            ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) *
            isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a *
                ((isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) *
                  (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hfail_fail_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                  smul_zero])
    have hd3 : ∀ lB, sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inr ())))
        (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB))))) = 0 := fun lB =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 a *
            ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
            (projF1 e8 * swapFlag S e8) * isoD e8 * liveProj S = 0
          calc _ = rec8Kraus S e8 a *
                ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_L, Matrix.mul_zero])
        (by
          change rec8Kraus S e8 a * (projF1 e8 * swapFlag S e8) *
            ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
            isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * (liveProj S * KB1 lB * liveProj S) *
                  (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_live_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                  smul_zero])
    have hd4 : sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inr ())))
        (KB8 (Sum.inl (Sum.inl (Sum.inr ())))) = 0 :=
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 a * ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
            (projF1 e8 * swapFlag S e8) * isoD e8 * liveProj S = 0
          calc _ = rec8Kraus S e8 a * ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_L, Matrix.mul_zero])
        (by
          change rec8Kraus S e8 a * (projF1 e8 * swapFlag S e8) *
            ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 a * (projF1 e8 * swapFlag S e8) *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S))) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_L, Matrix.mul_zero, smul_zero])
    have hd5 : sw8 (rec8Kraus S e8 a) (KA8 (Sum.inl (Sum.inr ()))) (KB8 (Sum.inr ())) = 0 :=
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 a * ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) *
            (projF1 e8 * swapFlag S e8) * isoD e8 * liveProj S = 0
          calc _ = rec8Kraus S e8 a * ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_L, Matrix.mul_zero])
        (by
          change rec8Kraus S e8 a * (projF1 e8 * swapFlag S e8) *
            ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt (1 - r) : ℂ) • (rec8Kraus S e8 a *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S))) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_L, Matrix.mul_zero, smul_zero])
    simp_rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
      hkill_incA, hkill_unA, hkill_incB, hkill_unB, hd1, hd2, hd3, hd4, hd5,
      Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
    simp only [Finset.sum_const_zero, add_zero]
    abel
  -- Evaluate the 3 recovery outcomes: `none`, `some (inl v)`, `some (inr v)`!
  have hRec_none : ∑ i, ∑ j, sw8 (rec8Kraus S e8 none) (KA8 i) (KB8 j) =
      (∑ lA : LC.Lab1 k κ, ∑ lB : LC.Lab1 k κ,
        sw (liveProj S * KA lA * liveProj S) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
      (∑ lA : LC.Lab1 k κ, sw (liveProj S * KA lA * liveProj S) (KB .idle)) := by
    rw [hdrop none]
    have hfail_bot : ∀ p v u, S.pathProj .bot * failErasedKraus S p v u = failErasedKraus S p v u := by
      intro p v u; simp [failErasedKraus, TC.Sectors.pathProj]
    have hrec0_fail : ∀ p v u, rec8Kraus S e8 none * (isoD e8 * failErasedKraus S p v u) = 0 := by
      intro p v u
      rw [← hfail_bot p v u, ← Matrix.mul_assoc (isoD e8), ← Matrix.mul_assoc (rec8Kraus _ _ _),
        hrec0_isoD_bot, Matrix.zero_mul]
    have h1 : ∀ lA lB, sw8 (rec8Kraus S e8 none) (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
        (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB))))) =
        sw (liveProj S * KA lA * liveProj S)
          ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) := by
      intro lA lB
      refine hsw8_eq_sw _ _ _ _ _ ?_ ?_
      · change rec8Kraus S e8 none *
          ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
          (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = _
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.smul_mul]
        congr 1
        calc _ = (rec8Kraus S e8 none * (isoD e8 * liveProj S)) * KB1 lB * liveProj S *
              ((isoD e8)ᴴ * isoD e8) * (liveProj S * KA lA * liveProj S) *
              ((isoD e8)ᴴ * isoD e8) * liveProj S := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hrec0_isoD_live, isoD_isometry, Matrix.mul_one, Matrix.mul_one]
      · change rec8Kraus S e8 none *
          (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
          ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
          isoD e8 * liveProj S = _
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc _ = (rec8Kraus S e8 none * (isoD e8 * liveProj S)) * KA lA * liveProj S *
              ((isoD e8)ᴴ * isoD e8) * (liveProj S * KB1 lB * liveProj S) *
              ((isoD e8)ᴴ * isoD e8) * liveProj S := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hrec0_isoD_live, isoD_isometry, Matrix.mul_one, Matrix.mul_one]
    have h2 : ∀ lA, sw8 (rec8Kraus S e8 none) (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
        (KB8 (Sum.inr ())) = sw (liveProj S * KA lA * liveProj S) (KB .idle) := by
      intro lA
      refine hsw8_eq_sw _ _ _ _ _ ?_ ?_
      · change rec8Kraus S e8 none * ((Real.sqrt (1 - r) : ℂ) • 1) *
          (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = _
        rw [hKB_idle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
        congr 1
        calc _ = (rec8Kraus S e8 none * (isoD e8 * liveProj S)) * KA lA * liveProj S *
              ((isoD e8)ᴴ * isoD e8) * liveProj S := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hrec0_isoD_live, isoD_isometry, Matrix.mul_one]
      · change rec8Kraus S e8 none *
          (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
          ((Real.sqrt (1 - r) : ℂ) • 1) * isoD e8 * liveProj S = _
        rw [hKB_idle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        congr 1
        calc _ = (rec8Kraus S e8 none * (isoD e8 * liveProj S)) * KA lA * liveProj S *
              ((isoD e8)ᴴ * isoD e8) * liveProj S := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hrec0_isoD_live, isoD_isometry, Matrix.mul_one]
    have h3 : ∀ lA qB, sw8 (rec8Kraus S e8 none) (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
        (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB))))) = 0 := fun lA ⟨v, u⟩ =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 none * ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
            (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pB v u)) *
                (isoD e8)ᴴ * (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
                isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hrec0_fail, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                  Matrix.zero_mul, smul_zero])
        (by
          change rec8Kraus S e8 none * (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
            ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
            isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 none *
                ((isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
                  (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hfail_L_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                  smul_zero])
    have h4 : ∀ qA lB, sw8 (rec8Kraus S e8 none) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
        (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB))))) = 0 := fun ⟨v, u⟩ lB =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 none *
            ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
            (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 none *
                ((isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ) *
                  (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hfail_L_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                  smul_zero])
        (by
          change rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) *
            ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
            isoD e8 * liveProj S = 0
          calc _ = (rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pA v u)) * (isoD e8)ᴴ *
                ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
                isoD e8 * liveProj S := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hrec0_fail, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                  Matrix.zero_mul])
    have h5 : ∀ qA, sw8 (rec8Kraus S e8 none) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
        (KB8 (Sum.inr ())) = 0 := fun ⟨v, u⟩ =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 none * ((Real.sqrt (1 - r) : ℂ) • 1) *
            (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
          calc _ = (Real.sqrt (1 - r) : ℂ) • ((rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pA v u)) *
                (isoD e8)ᴴ * isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hrec0_fail, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero])
        (by
          change rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) *
            ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) * isoD e8 * liveProj S = 0
          calc _ = (rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pA v u)) * (isoD e8)ᴴ *
                ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) * isoD e8 * liveProj S := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hrec0_fail, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                  Matrix.zero_mul])
    have h6 : ∀ qA, sw8 (rec8Kraus S e8 none) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
        (KB8 (Sum.inl (Sum.inl (Sum.inr ())))) = 0 := fun ⟨v, u⟩ =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 none * ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
            (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
            ← Matrix.mul_assoc (rec8Kraus _ _ _), hrec0_projF1, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mul, Matrix.zero_mul, smul_zero])
        (by
          change rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) *
            ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * isoD e8 * liveProj S = 0
          calc _ = (rec8Kraus S e8 none * (isoD e8 * failErasedKraus S pA v u)) * (isoD e8)ᴴ *
                ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * isoD e8 * liveProj S := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hrec0_fail, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                  Matrix.zero_mul])
    have h7 : ∀ qB, sw8 (rec8Kraus S e8 none) (KA8 (Sum.inl (Sum.inr ())))
        (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB))))) = 0 := fun ⟨v, u⟩ =>
      hsw8_zero _ _ _
        (by
          change rec8Kraus S e8 none * ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
            (projF1 e8 * swapFlag S e8) * isoD e8 * liveProj S = 0
          calc _ = rec8Kraus S e8 none * ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
                ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) := by
                  simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hf0to1_L, Matrix.mul_zero])
        (by
          change rec8Kraus S e8 none * (projF1 e8 * swapFlag S e8) *
            ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
            isoD e8 * liveProj S = 0
          rw [← Matrix.mul_assoc (rec8Kraus _ _ _), hrec0_projF1, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mul, Matrix.zero_mul])
    simp_rw [h1, h2, h3, h4, h5, h6, h7, Finset.sum_const_zero, add_zero]
  have hRec_inl : ∑ v : TC.Dat k, ∑ i, ∑ j, sw8 (rec8Kraus S e8 (some (Sum.inl v))) (KA8 i) (KB8 j) =
      (∑ lA : LC.Lab1 k κ, ∑ u : TC.Dat k, sw (liveProj S * KA lA * liveProj S) (KB (.fail u))) +
      (∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
        sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
      (∑ u : TC.Dat k, sw (KA (.fail u)) (KB .idle)) := by
    have hper_v : ∀ v : TC.Dat k,
        ∑ i, ∑ j, sw8 (rec8Kraus S e8 (some (Sum.inl v))) (KA8 i) (KB8 j) =
          ((2 : ℂ) ^ k)⁻¹ •
            ((∑ lA : LC.Lab1 k κ, ∑ u : TC.Dat k,
                sw (liveProj S * KA lA * liveProj S) (KB (.fail u))) +
             (∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
                sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
             (∑ u : TC.Dat k, sw (KA (.fail u)) (KB .idle))) := by
      intro v
      rw [hdrop (some (Sum.inl v))]
      have h1 : ∀ lA lB, sw8 (rec8Kraus S e8 (some (Sum.inl v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
          (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB))))) = 0 := fun lA lB =>
        hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * liveProj S)) *
                  KB1 lB * liveProj S * (isoD e8)ᴴ * (isoD e8 * (liveProj S * KA lA * liveProj S) *
                    (isoD e8)ᴴ) * isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hrec1_isoD_live, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                    Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            calc _ = (rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * liveProj S)) * KA lA *
                  liveProj S * (isoD e8)ᴴ * ((Real.sqrt r : ℂ) • (isoD e8 *
                    (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) * isoD e8 * liveProj S := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hrec1_isoD_live, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                    Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul])
      have h2 : ∀ lA, sw8 (rec8Kraus S e8 (some (Sum.inl v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inl lA)))) (KB8 (Sum.inr ())) = 0 := fun lA =>
        hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) * ((Real.sqrt (1 - r) : ℂ) • 1) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt (1 - r) : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) *
                  (isoD e8 * liveProj S)) * KA lA * liveProj S * (isoD e8)ᴴ * isoD e8 *
                  liveProj S) := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hrec1_isoD_live, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                    Matrix.zero_mul, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
              ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) * isoD e8 * liveProj S = 0
            calc _ = (rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * liveProj S)) * KA lA *
                  liveProj S * (isoD e8)ᴴ * ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) *
                  isoD e8 * liveProj S := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hrec1_isoD_live, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
                    Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul])
      have h6 : ∀ qA, sw8 (rec8Kraus S e8 (some (Sum.inl v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inr qA)))) (KB8 (Sum.inl (Sum.inl (Sum.inr ())))) = 0 :=
        fun ⟨vA, uA⟩ => hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) * ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
              (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
              ← Matrix.mul_assoc (rec8Kraus _ _ _), hrec1_projF1, Matrix.zero_mul,
              Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * isoD e8 * liveProj S = 0
            calc _ = rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) *
                  ((Real.sqrt r : ℂ) • ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S))) := by
                    simp only [Matrix.smul_mul, Matrix.mul_assoc]
              _ = 0 := by rw [hf0to1_L, smul_zero, Matrix.mul_zero])
      have h7 : ∀ qB, sw8 (rec8Kraus S e8 (some (Sum.inl v)))
          (KA8 (Sum.inl (Sum.inr ()))) (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB))))) = 0 :=
        fun ⟨vB, uB⟩ => hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) *
              (projF1 e8 * swapFlag S e8) * isoD e8 * liveProj S = 0
            calc _ = rec8Kraus S e8 (some (Sum.inl v)) *
                  ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) *
                  ((projF1 e8 * swapFlag S e8) * (isoD e8 * liveProj S)) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hf0to1_L, Matrix.mul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inl v)) * (projF1 e8 * swapFlag S e8) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            rw [← Matrix.mul_assoc (rec8Kraus _ _ _), hrec1_projF1, Matrix.zero_mul,
              Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul])
      have h3 : ∀ lA, ∑ qB : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 (some (Sum.inl v))) (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
            (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB))))) =
          ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k,
            sw (liveProj S * KA lA * liveProj S) (KB (.fail u)) := by
        intro lA
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← hsq]
          refine hsw8_smul_sw (Real.sqrt (2 ^ k) : ℂ)⁻¹ _ _ _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = _
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
              hKB_of_ne_idle (.fail u) (by simp)]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) *
                  (isoD e8 * failErasedKraus S pB v u)) * ((isoD e8)ᴴ * isoD e8) *
                  (liveProj S * KA lA * liveProj S) * ((isoD e8)ᴴ * isoD e8) * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = (Real.sqrt r : ℂ) • (((Real.sqrt (2 ^ k) : ℂ)⁻¹ • KB1 (.fail u)) *
                  (liveProj S * KA lA * liveProj S) * liveProj S) := by
                    rw [hrec1_fail pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB v v u,
                      if_pos rfl, isoD_isometry, Matrix.mul_one, Matrix.mul_one]
              _ = _ := by
                    simp only [Matrix.smul_mul, smul_smul, mul_comm (Real.sqrt r : ℂ)]
          · have hLb : liveProj S * KB (.fail u) = 0 := by
              rw [hKB_of_ne_idle (.fail u) (by simp), Matrix.mul_smul,
                show KB1 (.fail u) = (LC.box1 S pB ηB 1 _ _ _).kraus (.fail u) from rfl,
                LC.kraus_box1_fail]
              simp [liveProj, LC.box1, Matrix.add_mul, TC.Sectors.pathProj]
            change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = _
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
            have hL0 : (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
                (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ) = 0 := hfail_L_cancel _ _ _ _
            have hR0 : (liveProj S * KA lA * liveProj S) * KB (.fail u) * liveProj S = 0 := by
              rw [Matrix.mul_assoc (liveProj S * KA lA), hLb, Matrix.mul_zero, Matrix.zero_mul]
            rw [hR0, smul_zero]
            calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 (some (Sum.inl v)) *
                  ((isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
                    (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hL0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun u _ => hsw8_zero _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v' u * (isoD e8)ᴴ)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) *
                  (isoD e8 * failErasedKraus S pB v' u)) * (isoD e8)ᴴ *
                  (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hrec1_fail pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB v v' u,
                      if_neg (Ne.symm hv')]
                    simp
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v' u * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 (some (Sum.inl v)) *
                  ((isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
                    (isoD e8 * failErasedKraus S pB v' u * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hfail_L_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                    smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h4 : ∑ qA : TC.Dat k × TC.Dat k, ∑ lB : LC.Lab1 k κ,
          sw8 (rec8Kraus S e8 (some (Sum.inl v))) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
            (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB))))) =
          ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
            sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun lB _ => ?_
          rw [← hsq]
          refine hsw8_smul_sw (Real.sqrt (2 ^ k) : ℂ)⁻¹ _ _ _ _ _ ?_ ?_
          · have hLa : liveProj S * KA (.fail u) = 0 := by
              rw [show KA (.fail u) = (LC.box1 S pA ηA 1 _ _ _).kraus (.fail u) from rfl,
                LC.kraus_box1_fail]
              simp [liveProj, LC.box1, Matrix.add_mul, TC.Sectors.pathProj]
            change rec8Kraus S e8 (some (Sum.inl v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * isoD e8 * liveProj S = _
            have hR0 : ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) * KA (.fail u) *
                liveProj S = 0 := by
              rw [Matrix.smul_mul, Matrix.mul_assoc (liveProj S * KB1 lB), hLa, Matrix.mul_zero,
                smul_zero, Matrix.zero_mul]
            rw [hR0, smul_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 (some (Sum.inl v)) *
                  ((isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ) *
                    (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hfail_L_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                    smul_zero]
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = _
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) *
                  (isoD e8 * failErasedKraus S pA v u)) * ((isoD e8)ᴴ * isoD e8) *
                  (liveProj S * KB1 lB * liveProj S) * ((isoD e8)ᴴ * isoD e8) * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = (Real.sqrt r : ℂ) • (((Real.sqrt (2 ^ k) : ℂ)⁻¹ • KA (.fail u)) *
                  (liveProj S * KB1 lB * liveProj S) * liveProj S) := by
                    rw [hrec1_fail pA ηA θ.Xh θ.Zh θ.UA v v u, if_pos rfl, isoD_isometry,
                      Matrix.mul_one, Matrix.mul_one]
              _ = _ := by
                    simp only [Matrix.smul_mul, smul_smul, mul_comm (Real.sqrt r : ℂ)]
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun lB _ => hsw8_zero _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              (isoD e8 * failErasedKraus S pA v' u * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • (rec8Kraus S e8 (some (Sum.inl v)) *
                  ((isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ) *
                    (isoD e8 * failErasedKraus S pA v' u * (isoD e8)ᴴ)) * isoD e8 * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hfail_L_cancel, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                    smul_zero]
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * failErasedKraus S pA v' u * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            calc _ = (rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * failErasedKraus S pA v' u)) *
                  (isoD e8)ᴴ * ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) *
                    (isoD e8)ᴴ)) * isoD e8 * liveProj S := by simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hrec1_fail pA ηA θ.Xh θ.Zh θ.UA v v' u, if_neg (Ne.symm hv')]
                    simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have h5 : ∑ qA : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 (some (Sum.inl v))) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
            (KB8 (Sum.inr ())) =
          ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k, sw (KA (.fail u)) (KB .idle) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← hsq]
          refine hsw8_smul_sw (Real.sqrt (2 ^ k) : ℂ)⁻¹ _ _ _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inl v)) * ((Real.sqrt (1 - r) : ℂ) • 1) *
              (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * isoD e8 * liveProj S = _
            rw [hKB_idle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt (1 - r) : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) *
                  (isoD e8 * failErasedKraus S pA v u)) * ((isoD e8)ᴴ * isoD e8) * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = (Real.sqrt (1 - r) : ℂ) • (((Real.sqrt (2 ^ k) : ℂ)⁻¹ • KA (.fail u)) *
                  liveProj S) := by
                    rw [hrec1_fail pA ηA θ.Xh θ.Zh θ.UA v v u, if_pos rfl, isoD_isometry,
                      Matrix.mul_one]
              _ = _ := by
                    simp only [Matrix.smul_mul, smul_smul, mul_comm (Real.sqrt (1 - r) : ℂ)]
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * ((Real.sqrt (1 - r) : ℂ) • 1) *
              isoD e8 * liveProj S = _
            rw [hKB_idle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
            calc _ = (Real.sqrt (1 - r) : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) *
                  (isoD e8 * failErasedKraus S pA v u)) * ((isoD e8)ᴴ * isoD e8) * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = (Real.sqrt (1 - r) : ℂ) • (((Real.sqrt (2 ^ k) : ℂ)⁻¹ • KA (.fail u)) *
                  liveProj S) := by
                    rw [hrec1_fail pA ηA θ.Xh θ.Zh θ.UA v v u, if_pos rfl, isoD_isometry,
                      Matrix.mul_one]
              _ = _ := by
                    simp only [Matrix.smul_mul, smul_smul, mul_comm (Real.sqrt (1 - r) : ℂ)]
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun u _ => hsw8_zero _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inl v)) * ((Real.sqrt (1 - r) : ℂ) • 1) *
              (isoD e8 * failErasedKraus S pA v' u * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt (1 - r) : ℂ) • ((rec8Kraus S e8 (some (Sum.inl v)) *
                  (isoD e8 * failErasedKraus S pA v' u)) * (isoD e8)ᴴ * isoD e8 * liveProj S) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hrec1_fail pA ηA θ.Xh θ.Zh θ.UA v v' u, if_neg (Ne.symm hv')]
                    simp
          · change rec8Kraus S e8 (some (Sum.inl v)) *
              (isoD e8 * failErasedKraus S pA v' u * (isoD e8)ᴴ) *
              ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) * isoD e8 * liveProj S = 0
            calc _ = (rec8Kraus S e8 (some (Sum.inl v)) * (isoD e8 * failErasedKraus S pA v' u)) *
                  (isoD e8)ᴴ * ((Real.sqrt (1 - r) : ℂ) • (1 : CMatrix (Fin d))) * isoD e8 *
                  liveProj S := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hrec1_fail pA ηA θ.Xh θ.Zh θ.UA v v' u, if_neg (Ne.symm hv')]
                    simp
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, h2, h6, h7, h3, h4, h5, Finset.sum_const_zero, zero_add, add_zero,
        ← Finset.smul_sum, ← smul_add]
    simp_rw [hper_v, Finset.sum_const, Finset.card_univ, TC.card_dat,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul]
  have hRec_inr : ∑ v : TC.Dat k, ∑ i, ∑ j, sw8 (rec8Kraus S e8 (some (Sum.inr v))) (KA8 i) (KB8 j) =
      (∑ u : TC.Dat k, sw (KA (.fail u)) (KB .bot)) +
      (∑ u : TC.Dat k, sw (KA .bot) (KB (.fail u))) := by
    have hper_v : ∀ v : TC.Dat k,
        ∑ i, ∑ j, sw8 (rec8Kraus S e8 (some (Sum.inr v))) (KA8 i) (KB8 j) =
          ((2 : ℂ) ^ k)⁻¹ •
            ((∑ u : TC.Dat k, sw (KA (.fail u)) (KB .bot)) +
             (∑ u : TC.Dat k, sw (KA .bot) (KB (.fail u)))) := by
      intro v
      rw [hdrop (some (Sum.inr v))]
      have h1 : ∀ lA lB, sw8 (rec8Kraus S e8 (some (Sum.inr v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
          (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB))))) = 0 := fun lA lB =>
        hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul])
      have h2 : ∀ lA, sw8 (rec8Kraus S e8 (some (Sum.inr v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inl lA)))) (KB8 (Sum.inr ())) = 0 := fun lA =>
        hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) * ((Real.sqrt (1 - r) : ℂ) • 1) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
              ((Real.sqrt (1 - r) : ℂ) • 1) * isoD e8 * liveProj S = 0
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul])
      have h3 : ∀ lA qB, sw8 (rec8Kraus S e8 (some (Sum.inr v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inl lA))))
          (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB))))) = 0 := fun lA ⟨vB, uB⟩ =>
        hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              (isoD e8 * (liveProj S * KA lA * liveProj S) * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB vB uB * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul])
      have h4 : ∀ qA lB, sw8 (rec8Kraus S e8 (some (Sum.inr v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
          (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inl lB))))) = 0 := fun ⟨vA, uA⟩ lB =>
        hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (isoD e8 * (liveProj S * KB1 lB * liveProj S) * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul])
      have h5 : ∀ qA, sw8 (rec8Kraus S e8 (some (Sum.inr v)))
          (KA8 (Sum.inl (Sum.inl (Sum.inr qA)))) (KB8 (Sum.inr ())) = 0 := fun ⟨vA, uA⟩ =>
        hsw8_zero _ _ _
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) * ((Real.sqrt (1 - r) : ℂ) • 1) *
              (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul, smul_zero])
          (by
            change rec8Kraus S e8 (some (Sum.inr v)) *
              (isoD e8 * failErasedKraus S pA vA uA * (isoD e8)ᴴ) *
              ((Real.sqrt (1 - r) : ℂ) • 1) * isoD e8 * liveProj S = 0
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul])
      have h6 : ∑ qA : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 (some (Sum.inr v))) (KA8 (Sum.inl (Sum.inl (Sum.inr qA))))
            (KB8 (Sum.inl (Sum.inl (Sum.inr ())))) =
          ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k, sw (KA (.fail u)) (KB .bot) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← hsq]
          refine hsw8_smul_sw (Real.sqrt (2 ^ k) : ℂ)⁻¹ _ _ _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inr v)) *
              ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
              (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) * isoD e8 * liveProj S = _
            have hbot_failA : S.pathProj .bot * KA (.fail u) = KA (.fail u) := by
              rw [show KA (.fail u) = (LC.box1 S pA ηA 1 _ _ _).kraus (.fail u) from rfl,
                LC.kraus_box1_fail]
              simp [LC.box1, TC.Sectors.pathProj]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hKB_bot,
              Matrix.smul_mul, Matrix.smul_mul, hbot_failA]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inr v)) *
                  (projF1 e8 * swapFlag S e8) * (isoD e8 * failErasedKraus S pA v u)) *
                  ((isoD e8)ᴴ * isoD e8) * liveProj S) := by simp only [Matrix.mul_assoc]
              _ = (Real.sqrt r : ℂ) • (((Real.sqrt (2 ^ k) : ℂ)⁻¹ • KA (.fail u)) * liveProj S) := by
                    rw [hrec2_f0to1_fail pA ηA θ.Xh θ.Zh θ.UA v v u, if_pos rfl, isoD_isometry,
                      Matrix.mul_one]
              _ = _ := by simp only [Matrix.smul_mul, smul_smul, mul_comm (Real.sqrt r : ℂ)]
          · change rec8Kraus S e8 (some (Sum.inr v)) *
              (isoD e8 * failErasedKraus S pA v u * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * isoD e8 * liveProj S = _
            have hR0 : KA (.fail u) * KB .bot * liveProj S = 0 := by
              rw [hKB_bot, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
                pathProj_bot_mul_liveProj, Matrix.mul_zero, smul_zero]
            rw [hR0, smul_zero]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul]
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun u _ => hsw8_zero _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inr v)) *
              ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) *
              (isoD e8 * failErasedKraus S pA v' u * (isoD e8)ᴴ) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inr v)) *
                  (projF1 e8 * swapFlag S e8) * (isoD e8 * failErasedKraus S pA v' u)) *
                  (isoD e8)ᴴ * isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hrec2_f0to1_fail pA ηA θ.Xh θ.Zh θ.UA v v' u, if_neg (Ne.symm hv')]
                    simp
          · change rec8Kraus S e8 (some (Sum.inr v)) *
              (isoD e8 * failErasedKraus S pA v' u * (isoD e8)ᴴ) *
              ((Real.sqrt r : ℂ) • (projF1 e8 * swapFlag S e8)) * isoD e8 * liveProj S = 0
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h7 : ∑ qB : TC.Dat k × TC.Dat k,
          sw8 (rec8Kraus S e8 (some (Sum.inr v))) (KA8 (Sum.inl (Sum.inr ())))
            (KB8 (Sum.inl (Sum.inl (Sum.inl (Sum.inr qB))))) =
          ((2 : ℂ) ^ k)⁻¹ • ∑ u : TC.Dat k, sw (KA .bot) (KB (.fail u)) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← hsq]
          refine hsw8_smul_sw (Real.sqrt (2 ^ k) : ℂ)⁻¹ _ _ _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inr v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
              (projF1 e8 * swapFlag S e8) * isoD e8 * liveProj S = _
            have hR0 : KB (.fail u) * KA .bot * liveProj S = 0 := by
              rw [hKA_bot, Matrix.mul_assoc, pathProj_bot_mul_liveProj, Matrix.mul_zero]
            rw [hR0, smul_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul, smul_zero]
          · change rec8Kraus S e8 (some (Sum.inr v)) * (projF1 e8 * swapFlag S e8) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v u * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = _
            have hbot_failB : S.pathProj .bot * KB1 (.fail u) = KB1 (.fail u) := by
              rw [show KB1 (.fail u) = (LC.box1 S pB ηB 1 _ _ _).kraus (.fail u) from rfl,
                LC.kraus_box1_fail]
              simp [LC.box1, TC.Sectors.pathProj]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hKA_bot,
              hKB_of_ne_idle (.fail u) (by simp), Matrix.mul_smul, Matrix.smul_mul, hbot_failB]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inr v)) *
                  (projF1 e8 * swapFlag S e8) * (isoD e8 * failErasedKraus S pB v u)) *
                  ((isoD e8)ᴴ * isoD e8) * liveProj S) := by simp only [Matrix.mul_assoc]
              _ = (Real.sqrt r : ℂ) • (((Real.sqrt (2 ^ k) : ℂ)⁻¹ • KB1 (.fail u)) * liveProj S) := by
                    rw [hrec2_f0to1_fail pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB v v u,
                      if_pos rfl, isoD_isometry, Matrix.mul_one]
              _ = _ := by simp only [Matrix.smul_mul, smul_smul, mul_comm (Real.sqrt r : ℂ)]
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun u _ => hsw8_zero _ _ _ ?_ ?_
          · change rec8Kraus S e8 (some (Sum.inr v)) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v' u * (isoD e8)ᴴ)) *
              (projF1 e8 * swapFlag S e8) * isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [← Matrix.mul_assoc, hrec2_isoD, Matrix.zero_mul, smul_zero]
          · change rec8Kraus S e8 (some (Sum.inr v)) * (projF1 e8 * swapFlag S e8) *
              ((Real.sqrt r : ℂ) • (isoD e8 * failErasedKraus S pB v' u * (isoD e8)ᴴ)) *
              isoD e8 * liveProj S = 0
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
            calc _ = (Real.sqrt r : ℂ) • ((rec8Kraus S e8 (some (Sum.inr v)) *
                  (projF1 e8 * swapFlag S e8) * (isoD e8 * failErasedKraus S pB v' u)) *
                  (isoD e8)ᴴ * isoD e8 * liveProj S) := by simp only [Matrix.mul_assoc]
              _ = 0 := by
                    rw [hrec2_f0to1_fail pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB v v' u,
                      if_neg (Ne.symm hv')]
                    simp
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, h2, h3, h4, h5, h6, h7, Finset.sum_const_zero, zero_add, ← smul_add]
    simp_rw [hper_v, Finset.sum_const, Finset.card_univ, TC.card_dat,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)), one_smul]
  rw [hRec_none, hRec_inl, hRec_inr]
  -- Finally expand LHS `∑ lA, ∑ lB, sw (KA lA) (KB lB)` via `LC.Lab1.sum_univ` to match all 7 sums!
  have hKA_live_range : ∀ lA, S.pathProj .bot * (liveProj S * KA lA * liveProj S) = 0 := fun lA => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pathProj_bot_mul_liveProj, Matrix.zero_mul,
      Matrix.zero_mul]
  have hKB1_live_range : ∀ lB, S.pathProj .bot * (liveProj S * KB1 lB * liveProj S) = 0 := fun lB => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pathProj_bot_mul_liveProj, Matrix.zero_mul,
      Matrix.zero_mul]
  have hsw_zeroL : ∀ B, sw (0 : CMatrix (Fin D)) B = 0 := fun B =>
    hsw_zero _ _ (by simp) (by simp)
  have hsw_zeroR : ∀ A, sw A (0 : CMatrix (Fin D)) = 0 := fun A =>
    hsw_zero _ _ (by simp) (by simp)
  have hsw_KA_idle : ∀ lB, sw (KA .idle) (KB lB) = 0 := fun lB =>
    hsw_zero _ _ (by rw [hKA_idle, Matrix.mul_zero, Matrix.zero_mul])
      (by rw [hKA_idle, Matrix.zero_mul, Matrix.zero_mul])
  have hsw_KA_un : ∀ lB, sw (KA .unused) (KB lB) = 0 := fun lB =>
    hsw_zero _ _
      (by rw [hKA_un, Matrix.mul_assoc, unusedProj_mul_liveProj, Matrix.mul_zero])
      (by
        rw [hKA_un, Matrix.mul_assoc]
        by_cases hl : lB = .idle
        · subst hl; rw [hKB_idle, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
            unusedProj_mul_liveProj, smul_zero]
        · rw [hKB_of_ne_idle lB hl, Matrix.smul_mul, Matrix.mul_smul,
            unusedProj_mul_kraus_box1_one_mul_liveProj, smul_zero])
  have hsw_KB_un : ∀ lA, sw (KA lA) (KB .unused) = 0 := fun lA =>
    hsw_zero _ _
      (by rw [hKB_un, Matrix.mul_assoc, Matrix.smul_mul,
            unusedProj_mul_kraus_box1_one_mul_liveProj, smul_zero])
      (by rw [hKB_un, Matrix.mul_assoc, Matrix.smul_mul, unusedProj_mul_liveProj, smul_zero,
            Matrix.mul_zero])
  have hsw_fail_fail : ∀ u u', sw (KA (.fail u)) (KB (.fail u')) = 0 := fun u u' =>
    hsw_zero _ _
      (by
        rw [hKB_of_ne_idle (.fail u') (by simp), Matrix.smul_mul, Matrix.smul_mul]
        have hff : KB1 (.fail u') * KA (.fail u) = 0 := by
          rw [show KB1 (.fail u') = (LC.box1 S pB ηB 1 _ _ _).kraus (.fail u') from rfl,
            show KA (.fail u) = (LC.box1 S pA ηA 1 _ _ _).kraus (.fail u) from rfl,
            LC.kraus_box1_fail, LC.kraus_box1_fail]
          simp [LC.box1]
        rw [hff, Matrix.zero_mul, smul_zero])
      (by
        rw [hKB_of_ne_idle (.fail u') (by simp), Matrix.mul_smul, Matrix.smul_mul]
        have hff : KA (.fail u) * KB1 (.fail u') = 0 := by
          rw [show KB1 (.fail u') = (LC.box1 S pB ηB 1 _ _ _).kraus (.fail u') from rfl,
            show KA (.fail u) = (LC.box1 S pA ηA 1 _ _ _).kraus (.fail u) from rfl,
            LC.kraus_box1_fail, LC.kraus_box1_fail]
          simp [LC.box1]
        rw [hff, Matrix.zero_mul, smul_zero])
  have hsw_bot_liveB : ∀ lB, sw (KA .bot) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) = 0 :=
    fun lB => hsw_zero _ _
      (by rw [hKA_bot, Matrix.mul_assoc, pathProj_bot_mul_liveProj, Matrix.mul_zero])
      (by rw [hKA_bot, Matrix.mul_smul, Matrix.smul_mul, hKB1_live_range, Matrix.zero_mul, smul_zero])
  have hsw_liveA_bot : ∀ lA, sw (liveProj S * KA lA * liveProj S) (KB .bot) = 0 :=
    fun lA => hsw_zero _ _
      (by rw [hKB_bot, Matrix.smul_mul, Matrix.smul_mul, hKA_live_range, Matrix.zero_mul, smul_zero])
      (by rw [hKB_bot, Matrix.mul_assoc, Matrix.smul_mul, pathProj_bot_mul_liveProj, smul_zero,
            Matrix.mul_zero])
  have hsw_bot_bot : sw (KA .bot) (KB .bot) = 0 :=
    hsw_zero _ _
      (by rw [hKA_bot, Matrix.mul_assoc, pathProj_bot_mul_liveProj, Matrix.mul_zero])
      (by rw [hKB_bot, Matrix.mul_assoc, Matrix.smul_mul, pathProj_bot_mul_liveProj, smul_zero,
            Matrix.mul_zero])
  have hsw_bot_idle : sw (KA .bot) (KB .idle) = 0 :=
    hsw_zero _ _
      (by rw [hKA_bot, Matrix.mul_assoc, pathProj_bot_mul_liveProj, Matrix.mul_zero])
      (by rw [hKA_bot, hKB_idle, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            pathProj_bot_mul_liveProj, smul_zero])
  have hsum_live_A : ∀ (f : CMatrix (Fin D) → CMatrix (ControlTarget D)), f 0 = 0 →
      ∑ lA : LC.Lab1 k κ, f (liveProj S * KA lA * liveProj S) =
        (∑ j, ∑ v, f (KA (.tagP j v))) + (∑ u, ∑ a, f (KA (.tagC u a))) +
        (∑ x, ∑ y, f (KA (.core x y))) := by
    intro f hf0
    rw [LC.Lab1.sum_univ]
    simp [liveProj_mul_kraus_box1_one_mul_liveProj_eq, KA, hf0]
  have hsum_live_B : ∀ (A : CMatrix (Fin D)),
      ∑ lB : LC.Lab1 k κ, sw A ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)) =
        (∑ j, ∑ v, sw A (KB (.tagP j v))) + (∑ u, ∑ a, sw A (KB (.tagC u a))) +
        (∑ x, ∑ y, sw A (KB (.core x y))) := by
    intro A
    rw [LC.Lab1.sum_univ]
    simp only [liveProj_mul_kraus_box1_one_mul_liveProj_eq, KB1, smul_zero, hsw_zeroR,
      Finset.sum_const_zero, add_zero]
    have h1 : ∀ j v, (Real.sqrt r : ℂ) • KB1 (.tagP j v) = KB (.tagP j v) :=
      fun j v => (hKB_of_ne_idle (.tagP j v) (by simp)).symm
    have h2 : ∀ u a, (Real.sqrt r : ℂ) • KB1 (.tagC u a) = KB (.tagC u a) :=
      fun u a => (hKB_of_ne_idle (.tagC u a) (by simp)).symm
    have h3 : ∀ x y, (Real.sqrt r : ℂ) • KB1 (.core x y) = KB (.core x y) :=
      fun x y => (hKB_of_ne_idle (.core x y) (by simp)).symm
    simp_rw [show ∀ j v, (Real.sqrt r : ℂ) • (LC.box1 S pB ηB 1 θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus (.tagP j v) = KB (.tagP j v) from h1,
      show ∀ u a, (Real.sqrt r : ℂ) • (LC.box1 S pB ηB 1 θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus (.tagC u a) = KB (.tagC u a) from h2,
      show ∀ x y, (Real.sqrt r : ℂ) • (LC.box1 S pB ηB 1 θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB).kraus (.core x y) = KB (.core x y) from h3]
  have hInner_L : ∀ lA : LC.Lab1 k κ,
      ∑ lB : LC.Lab1 k κ, sw (KA lA) (KB lB) =
        (∑ j, ∑ v, sw (KA lA) (KB (.tagP j v))) + (∑ u, ∑ a, sw (KA lA) (KB (.tagC u a))) +
        (∑ x, ∑ y, sw (KA lA) (KB (.core x y))) +
        (∑ u, sw (KA lA) (KB (.fail u))) + sw (KA lA) (KB .idle) + sw (KA lA) (KB .bot) := by
    intro lA
    rw [LC.Lab1.sum_univ, hsw_KB_un, add_zero]
  rw [LC.Lab1.sum_univ]
  simp only [hsw_KA_idle, hsw_KA_un, Finset.sum_const_zero, add_zero]
  simp_rw [hInner_L]
  have hbot_row :
      (∑ j, ∑ v, sw (KA .bot) (KB (.tagP j v))) + (∑ u, ∑ a, sw (KA .bot) (KB (.tagC u a))) +
      (∑ x, ∑ y, sw (KA .bot) (KB (.core x y))) +
      (∑ u, sw (KA .bot) (KB (.fail u))) + sw (KA .bot) (KB .idle) + sw (KA .bot) (KB .bot) =
      ∑ u, sw (KA .bot) (KB (.fail u)) := by
    rw [← hsum_live_B (KA .bot)]
    simp only [hsw_bot_liveB, Finset.sum_const_zero, hsw_bot_idle, hsw_bot_bot, zero_add, add_zero]
  have hfail_row : ∑ u : TC.Dat k,
      ((∑ j, ∑ v, sw (KA (.fail u)) (KB (.tagP j v))) +
       (∑ u', ∑ a, sw (KA (.fail u)) (KB (.tagC u' a))) +
       (∑ x, ∑ y, sw (KA (.fail u)) (KB (.core x y))) +
       (∑ u', sw (KA (.fail u)) (KB (.fail u'))) +
       sw (KA (.fail u)) (KB .idle) + sw (KA (.fail u)) (KB .bot)) =
      (∑ u : TC.Dat k, ∑ lB : LC.Lab1 k κ,
        sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
      (∑ u : TC.Dat k, sw (KA (.fail u)) (KB .idle)) +
      (∑ u : TC.Dat k, sw (KA (.fail u)) (KB .bot)) := by
    have hterm : ∀ u : TC.Dat k,
        (∑ j, ∑ v, sw (KA (.fail u)) (KB (.tagP j v))) +
        (∑ u', ∑ a, sw (KA (.fail u)) (KB (.tagC u' a))) +
        (∑ x, ∑ y, sw (KA (.fail u)) (KB (.core x y))) +
        (∑ u', sw (KA (.fail u)) (KB (.fail u'))) +
        sw (KA (.fail u)) (KB .idle) + sw (KA (.fail u)) (KB .bot) =
        (∑ lB : LC.Lab1 k κ,
          sw (KA (.fail u)) ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S))) +
        sw (KA (.fail u)) (KB .idle) + sw (KA (.fail u)) (KB .bot) := by
      intro u
      simp only [hsw_fail_fail, Finset.sum_const_zero, add_zero, hsum_live_B]
    simp_rw [hterm, Finset.sum_add_distrib]
  have hbot_tagP : ∀ j v, sw (KA (.tagP j v)) (KB .bot) = 0 := fun j v => by
    have := hsw_liveA_bot (.tagP j v)
    simpa [liveProj_mul_kraus_box1_one_mul_liveProj_eq, KA] using this
  have hbot_tagC : ∀ u a, sw (KA (.tagC u a)) (KB .bot) = 0 := fun u a => by
    have := hsw_liveA_bot (.tagC u a)
    simpa [liveProj_mul_kraus_box1_one_mul_liveProj_eq, KA] using this
  have hbot_core : ∀ x y, sw (KA (.core x y)) (KB .bot) = 0 := fun x y => by
    have := hsw_liveA_bot (.core x y)
    simpa [liveProj_mul_kraus_box1_one_mul_liveProj_eq, KA] using this
  rw [hbot_row, hfail_row]
  simp only [hbot_tagP, hbot_tagC, hbot_core, add_zero]
  rw [hsum_live_A (fun A => ∑ lB : LC.Lab1 k κ,
    sw A ((Real.sqrt r : ℂ) • (liveProj S * KB1 lB * liveProj S)))
    (by simp [hsw_zeroL])]
  rw [hsum_live_A (fun A => sw A (KB .idle)) (hsw_zeroL _)]
  rw [hsum_live_A (fun A => ∑ u : TC.Dat k, sw A (KB (.fail u))) (by simp [hsw_zeroL])]
  simp_rw [hsum_live_B]
  simp only [Finset.sum_add_distrib]
  abel

/-! ### `8n` Low-family reduction tree and `FullReductionTarget` theorems -/

/-- The `8n` low-family full reduction tree: bypasses `⊥` and `unused` via `sectorSplitInstr S`,
and on the live sector `L` runs `T` (on `Fin d`) with 1-call coherent wrappers `enc8`/`dec8`
sandwiched between `enc8Ch` and `dec8Ch`. -/
def lowReduceTree8n (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (pA : ℝ) (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (pB : ℝ) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M) :
    Simulator D q (Tag8 d × M) :=
  .node (sectorSplitInstr S)
    ![ICO.C6ChoiceCompiler.prepend (enc8Ch e8) (TC.mapOut (dec8Ch S e8)
        (TC.subst (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pA hpA) false)
                  (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pB hpB) true) T)),
      .stop (Channel.idChannel _),
      .stop (Channel.idChannel _)]

theorem boxCalls_lowReduceTree8n_le (S : TC.Sectors k D) (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    (pA : ℝ) (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (pB : ℝ) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M) (b : Bool) :
    TC.boxCalls b (lowReduceTree8n S e8 pA hpA pB hpB T) ≤ TC.boxCalls b T := by
  unfold lowReduceTree8n
  rw [TC.boxCalls_node]
  refine Finset.sup_le fun i _ => ?_
  fin_cases i
  · change TC.boxCalls b (ICO.C6ChoiceCompiler.prepend (enc8Ch e8) (TC.mapOut (dec8Ch S e8) _)) ≤
      TC.boxCalls b T
    refine (TC.boxCalls_prepend_le b _ _).trans ?_
    rw [TC.boxCalls_mapOut]
    have hsub := TC.boxCalls_subst_le b
      (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pA hpA) false)
      (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pB hpB) true) T
    have hgA := boxCalls_liftTagGadget_le (M := M) (enc8 S e8) (dec8 S e8 pA hpA) false b
    have hgB := boxCalls_liftTagGadget_le (M := M) (enc8 S e8) (dec8 S e8 pB hpB) true b
    cases b
    · simp only [↓reduceIte, Bool.true_eq_false] at hgA hgB
      calc TC.boxCalls false (TC.subst _ _ T)
          ≤ TC.boxCalls false T * TC.boxCalls false
              (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pA hpA) false) +
            TC.boxCalls true T * TC.boxCalls false
              (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pB hpB) true) := hsub
        _ ≤ TC.boxCalls false T * 1 + TC.boxCalls true T * 0 := by gcongr
        _ = TC.boxCalls false T := by ring
    · simp only [Bool.false_eq_true, ↓reduceIte] at hgA hgB
      calc TC.boxCalls true (TC.subst _ _ T)
          ≤ TC.boxCalls false T * TC.boxCalls true
              (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pA hpA) false) +
            TC.boxCalls true T * TC.boxCalls true
              (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pB hpB) true) := hsub
        _ ≤ TC.boxCalls false T * 0 + TC.boxCalls true T * 1 := by gcongr
        _ = TC.boxCalls true T := by ring
  · change TC.boxCalls b (.stop (Channel.idChannel _)) ≤ _
    rw [TC.boxCalls_stop]; exact Nat.zero_le _
  · change TC.boxCalls b (.stop (Channel.idChannel _)) ≤ _
    rw [TC.boxCalls_stop]; exact Nat.zero_le _

private theorem oldLowA_eq_oldLowBox (S : TC.Sectors k D) {pA ηA : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1) (θ : LC.Theta1 k κ) :
    oldLowA S hpA hηA θ =
      oldLowBox S hpA hηA ⟨zero_le_one, le_rfl⟩ θ.Xh θ.Zh θ.UA :=
  rfl

private theorem oldLowB_eq_oldLowBox (S : TC.Sectors k D) {pB ηB r : ℝ}
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) :
    oldLowB S hpB hηB hr θ =
      oldLowBox S hpB hηB hr θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB :=
  rfl

theorem channelError_lowReduceTree8n_le [NeZero D] [NeZero d] (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (θ : LC.Theta1 k κ) (EA EB_act : Box D)
    (hEA : RealizesActive S (lowPolicy pA hpA) (lowLive S pA ηA θ.Xh θ.Zh θ.UA) EA)
    (hEB : RealizesActive S (lowPolicy pB hpB)
      (lowLive S pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) EB_act)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M) :
    channelError (lowReduceTree8n S e8 pA hpA pB hpB T)
      (oldLowA S hpA hηA θ) (oldLowB S hpB hηB hr θ) ≤
      channelError T (extendActive S e8 EA)
        (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d))) := by
  have hgA : (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pA hpA) false).channel
      ((oldLowA S hpA hηA θ).prod (Channel.idChannel (Tag8 d × M)))
      ((oldLowB S hpB hηB hr θ).prod (Channel.idChannel (Tag8 d × M))) =
      (extendActive S e8 EA).prod (Channel.idChannel M) := by
    rw [liftTagGadget_channel, if_neg Bool.false_ne_true, oldLowA_eq_oldLowBox,
      dec8_comp_oldLowBox_one_comp_enc8 S e8 hpA hηA θ.Xh θ.Zh θ.UA EA hEA]
  have hgB : (liftTagGadget (M := M) (enc8 S e8) (dec8 S e8 pB hpB) true).channel
      ((oldLowA S hpA hηA θ).prod (Channel.idChannel (Tag8 d × M)))
      ((oldLowB S hpB hηB hr θ).prod (Channel.idChannel (Tag8 d × M))) =
      (mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d))).prod
        (Channel.idChannel M) := by
    rw [liftTagGadget_channel, if_pos rfl, oldLowB_eq_oldLowBox,
      dec8_comp_oldLowBox_comp_enc8 S e8 hpB hηB hr θ.Yh
        (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB EB_act hEB]
  have htree : (lowReduceTree8n S e8 pA hpA pB hpB T).channel
      ((oldLowA S hpA hηA θ).prod (Channel.idChannel (Tag8 d × M)))
      ((oldLowB S hpB hηB hr θ).prod (Channel.idChannel (Tag8 d × M))) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![(dec8Ch S e8).comp ((T.channel ((extendActive S e8 EA).prod (Channel.idChannel M))
            ((mixTwoBoxes r hr (extendActive S e8 EB_act) (Channel.idChannel (Fin d))).prod
              (Channel.idChannel M))).comp (enc8Ch e8)),
          Channel.idChannel _, Channel.idChannel _] := by
    rw [lowReduceTree8n, TC.tree_node_channel]
    congr 1
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [TC.tree_prepend_channel, TC.mapOut_map, TC.subst_map, hgA, hgB]
      exact TC.channel_ext (LinearMap.comp_assoc _ _ _)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        TC.tree_stop_channel]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        TC.tree_stop_channel]
  have hsw := channelSwitch_low8n_split S e8 hpA hηA hpB hηB hr θ EA EB_act hEA hEB
  unfold channelError
  rw [htree, hsw]
  refine (adaptiveChannel_diamond_le_of_eq_on_other (sectorSplitInstr S) (0 : Fin 3) _ _ ?_).trans ?_
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · simp only [Matrix.cons_val_zero]
    exact diamond_sandwich_le_any _ _ (enc8Ch e8) (dec8Ch S e8)

/-- **`8n` Low-family `FullReductionTarget`** (given active realizations of `EA` and `EB_act` on
`Fin D`, lifting to `Fin d` via any `e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k)`). -/
theorem low_full_reduction_of_realizes [NeZero D] [NeZero d] (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (EA EB_act : LC.Theta1 k κ → Box D)
    (hA : ∀ θ, RealizesActive S (lowPolicy pA hpA) (lowLive S pA ηA θ.Xh θ.Zh θ.UA) (EA θ))
    (hB : ∀ θ, RealizesActive S (lowPolicy pB hpB)
      (lowLive S pB ηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB) (EB_act θ)) :
    FullReductionTarget (oldLowA S hpA hηA) (oldLowB S hpB hηB hr)
      (fun θ => extendActive S e8 (EA θ))
      (fun θ => mixTwoBoxes r hr (extendActive S e8 (EB_act θ)) (Channel.idChannel (Fin d))) := by
  refine ⟨fun θ => ⟨extendActive_isMixedUnitary S e8 (hA θ).1,
    mixTwoBoxes_isMixedUnitary r hr (extendActive_isMixedUnitary S e8 (hB θ).1)
      (isMixedUnitary_idChannel d)⟩, ?_⟩
  intro q M _ _ T
  refine ⟨Tag8 d × M, inferInstance, inferInstance, lowReduceTree8n S e8 pA hpA pB hpB T,
    fun b => boxCalls_lowReduceTree8n_le S e8 pA hpA pB hpB T b, fun θ =>
      channelError_lowReduceTree8n_le S e8 hpA hηA hpB hηB hr θ (EA θ) (EB_act θ)
        (hA θ) (hB θ) T⟩

/-- `8n` Low-family `FullReductionTarget` parameterized by `LowActiveTarget`. -/
theorem low_full_reduction [NeZero D] [NeZero d] (hLow : LowActiveTarget) (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ newA newB : LC.Theta1 k κ → Box d,
      FullReductionTarget (oldLowA S hpA hηA) (oldLowB S hpB hηB hr) newA newB := by
  choose EA hA using fun θ : LC.Theta1 k κ =>
    hLow S pA hpA ηA hηA θ.Xh θ.Zh θ.UA
  choose EB_act hB using fun θ : LC.Theta1 k κ =>
    hLow S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB
  exact ⟨fun θ => extendActive S e8 (EA θ),
    fun θ => mixTwoBoxes r hr (extendActive S e8 (EB_act θ)) (Channel.idChannel (Fin d)),
    low_full_reduction_of_realizes S e8 hpA hηA hpB hηB hr EA EB_act hA hB⟩

/-- `8n` Low-family `FullReductionTarget` for any `8 · 2^k ≤ d` (canonical `D = d - 2 · 2^k` and
`S = TC.Sectors.std`). -/
theorem low_full_reduction_of_eight_mul_le (hLow : LowActiveTarget) {k d : ℕ}
    (h8 : 8 * 2 ^ k ≤ d)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    have h6 : 6 * 2 ^ k ≤ d - 2 * 2 ^ k := by omega
    haveI : NeZero (d - 2 * 2 ^ k) := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
    haveI : NeZero d := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
    ∃ newA newB : LC.Theta1 k κ → Box d,
      FullReductionTarget (oldLowA (TC.Sectors.std h6) hpA hηA)
        (oldLowB (TC.Sectors.std h6) hpB hηB hr) newA newB := by
  have h6 : 6 * 2 ^ k ≤ d - 2 * 2 ^ k := by omega
  haveI : NeZero (d - 2 * 2 ^ k) := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
  haveI : NeZero d := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
  exact low_full_reduction hLow (TC.Sectors.std h6)
    (equiv8n (D := d - 2 * 2 ^ k) (d := d) (by omega)) hpA hηA hpB hηB hr

end LowFullReduction8n

/-! ## Section 6: Concrete 0-hypothesis instantiations against `Indefinite.V2ActiveBoxes` -/

section ConcreteV2Reductions

variable {k D d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Concrete exact `6n` High-family `FullReductionTarget` using `highActiveBoxA` and `highBoxB`. -/
theorem high_full_reduction_v2 [NeZero D] (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) :
    FullReductionTarget (oldHighA S hp hτ H Y) (oldHighB S)
      (fun θ => highActiveBoxA S p hp τ hτ H Y θ) (oldHighB S) :=
  high_full_reduction_of_realizes S hp hτ H Y
    (fun θ => highActiveBoxA S p hp τ hτ H Y θ)
    (fun θ => highActiveBoxA_realizes S p hp τ hτ H Y θ)
    (fun θ => boxB2_isMixedUnitary S θ)

/-- Concrete simultaneous `boxA2` bound for `highReduceTreeAdapt` at `highActiveBoxA`. -/
theorem channelError_highReduceTreeAdapt_boxA2_v2 [NeZero D] (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M) :
    channelError (highReduceTreeAdapt S T) (oldHighA S hp hτ H Y θ) (oldHighB S θ) ≤
      channelError T (highActiveBoxA S p hp τ hτ H Y θ) (oldHighB S θ) :=
  channelError_highReduceTreeAdapt_boxA2_le S hp hp0 hτ H Y θ
    (highActiveBoxA S p hp τ hτ H Y θ) (highActiveBoxA_realizes S p hp τ hτ H Y θ) T

/-- Concrete simultaneous `mixA2` bound for `highReduceTreeAdapt` at the mixed-unitary mixture of
`highActiveBoxA` at `p` and `1`. -/
theorem channelError_highReduceTreeAdapt_mixA2_v2 [NeZero D] (S : TC.Sectors k D)
    {p τ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M) :
    have hw : 1 / (1 + p) ∈ Set.Icc (0 : ℝ) 1 := by
      have h1p : 0 < 1 + p := by linarith [hp.1]
      exact ⟨div_nonneg zero_le_one h1p.le, (div_le_one h1p).mpr (by linarith [hp.1])⟩
    channelError (highReduceTreeAdapt S T) (oldMixHighA S hp hτ H Y θ) (oldHighB S θ) ≤
      channelError T
        (mixTwoBoxes (1 / (1 + p)) hw
          (highActiveBoxA S p hp τ hτ H Y θ)
          (highActiveBoxA S 1 ⟨zero_le_one, le_rfl⟩ τ hτ H Y θ))
        (oldHighB S θ) :=
  channelError_highReduceTreeAdapt_mixA2_le S hp hp0 hτ H Y θ
    (highActiveBoxA S p hp τ hτ H Y θ) (highActiveBoxA S 1 ⟨zero_le_one, le_rfl⟩ τ hτ H Y θ)
    (highActiveBoxA_realizes S p hp τ hτ H Y θ)
    (highActiveBoxA_realizes S 1 ⟨zero_le_one, le_rfl⟩ τ hτ H Y θ) T

/-- Concrete exact `6n` Low-family `PathReductionTarget` using `lowActiveBox`. -/
theorem low_path_reduction_v2 [NeZero D] (S : TC.Sectors k D)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    PathReductionTarget S (oldLowA S hpA hηA) (oldLowB S hpB hηB hr)
      (fun θ : LC.Theta1 k κ => lowActiveBox S pA hpA ηA hηA θ.Xh θ.Zh θ.UA)
      (fun θ : LC.Theta1 k κ =>
        mixTwoBoxes r hr
          (lowActiveBox S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB)
          (Channel.idChannel (Fin D))) :=
  low_path_reduction_of_realizes S hpA hηA hpB hηB hr
    (fun θ => lowActiveBox S pA hpA ηA hηA θ.Xh θ.Zh θ.UA)
    (fun θ => lowActiveBox S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB)
    (fun θ => lowActiveBox_realizes S pA hpA ηA hηA θ.Xh θ.Zh θ.UA)
    (fun θ => lowActiveBox_realizes S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB)

/-- Concrete `8n` Low-family `FullReductionTarget` using `lowActiveBox` and `extendActive`. -/
theorem low_full_reduction_v2 [NeZero D] [NeZero d] (S : TC.Sectors k D)
    (e8 : Fin d ≃ Fin D ⊕ (Fin 2 × TC.Dat k))
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    FullReductionTarget (oldLowA S hpA hηA) (oldLowB S hpB hηB hr)
      (fun θ : LC.Theta1 k κ =>
        extendActive S e8 (lowActiveBox S pA hpA ηA hηA θ.Xh θ.Zh θ.UA))
      (fun θ : LC.Theta1 k κ =>
        mixTwoBoxes r hr
          (extendActive S e8
            (lowActiveBox S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB))
          (Channel.idChannel (Fin d))) :=
  low_full_reduction_of_realizes S e8 hpA hηA hpB hηB hr
    (fun θ => lowActiveBox S pA hpA ηA hηA θ.Xh θ.Zh θ.UA)
    (fun θ => lowActiveBox S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB)
    (fun θ => lowActiveBox_realizes S pA hpA ηA hηA θ.Xh θ.Zh θ.UA)
    (fun θ => lowActiveBox_realizes S pB hpB ηB hηB θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB)

/-- Concrete `8n` Low-family `FullReductionTarget` for any `8 · 2^k ≤ d`. -/
theorem low_full_reduction_v2_of_eight_mul_le {k d : ℕ} (h8 : 8 * 2 ^ k ≤ d)
    {pA ηA pB ηB r : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    have h6 : 6 * 2 ^ k ≤ d - 2 * 2 ^ k := by omega
    haveI : NeZero (d - 2 * 2 ^ k) := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
    haveI : NeZero d := ⟨by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
    ∃ newA newB : LC.Theta1 k κ → Box d,
      FullReductionTarget (oldLowA (TC.Sectors.std h6) hpA hηA)
        (oldLowB (TC.Sectors.std h6) hpB hηB hr) newA newB :=
  low_full_reduction_of_eight_mul_le lowActive_realizes h8 hpA hηA hpB hηB hr

end ConcreteV2Reductions

end

end Indefinite.V2
