import Indefinite.HMWgFormula

/-!
# Lemma 7 blueprint, Haar engine 5: Gram estimates for slot evaluations

Appendix H (`sec:errproof`): "take two lists `X, Y` of total length `N`, using distinct column
indices within each list.  With normalization `d^{N/2}` the factor is `1 + O(N²/d)`.  If one
column occurs twice in each list, we still have operator norm `O(1)`."

A slot tensor has `α` unconjugated slots (list `X`, columns `cα`) and `β` conjugated slots (list
`Y`, columns `cβ`); its evaluation is
`ev(w)(U)_c = Σ_{x,y} w_{x,y,c} Π_s U_{x_s, cα s} Π_t conj(U_{y_t, cβ t})`.
It is traceless if every contraction of an `X` slot with a `Y` slot vanishes.

In the integration formula only row matchings permuting the lists separately survive, column
matchings permute equal columns, and the multiplicity of each `σ⁻¹τ` is bounded by the size of
the intersection of the two subgroups, `stabCard cα * stabCard cβ`.  Cross terms in which some
`Y` column of the first tensor does not occur among the `Y` columns of the second only see
permutations moving that slot (`wg_move`).
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d]

/-- Slot tensors with `α` unconjugated slots, `β` conjugated slots and circuit registers `C`. -/
abbrev STen (d α β : ℕ) (C : Type) [Fintype C] :=
  EuclideanSpace ℂ (((Fin α → Fin d) × (Fin β → Fin d)) × C)

/-- Evaluation of a slot tensor at `U`, with column lists `cα` and `cβ`. -/
def slotEv {α β : ℕ} {C : Type} [Fintype C] (cα : Fin α → Fin d) (cβ : Fin β → Fin d)
    (w : STen d α β C) (U : UG d) : EuclideanSpace ℂ C :=
  WithLp.toLp 2 (fun c => ∑ x : (Fin α → Fin d) × (Fin β → Fin d), w (x, c) *
    ((∏ s, (U : Matrix (Fin d) (Fin d) ℂ) (x.1 s) (cα s)) *
      ∏ s, star ((U : Matrix (Fin d) (Fin d) ℂ) (x.2 s) (cβ s))))

/-- Every contraction of an `X` slot with a `Y` slot vanishes. -/
def SlotTL {α β : ℕ} {C : Type} [Fintype C] (w : STen d α β C) : Prop :=
  ∀ (s : Fin α) (t : Fin β) (x : (Fin α → Fin d) × (Fin β → Fin d)) (c : C),
    ∑ a : Fin d, w ((Function.update x.1 s a, Function.update x.2 t a), c) = 0

/-- The number of permutations of a column list fixing it. -/
def stabCard {n : ℕ} (c : Fin n → Fin d) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => c ∘ π = c)).card

/-! ### Auxiliary lemmas

The proof expands `⟨ev w₁, ev w₂⟩_{L²}` with the Weingarten formula (`weingarten`).  For a row
matching `σ` the tensor sum collapses to `slotKz w₁ w₂ σ`, which vanishes unless `σ` maps the
unconjugated slots to themselves (tracelessness of `w₂`, `kz_eq_zero`); the remaining `σ` are
the block permutations `slotBlk πα πβ`, for which `slotKz` is an overlap of permuted copies of `w₁` and
`w₂`, bounded by `‖w₁‖ ‖w₂‖`.  The substitution `τ = slotBlk πα πβ * ρ` and a count of the pairs
`(πα, πβ)` (`card_fiber_le`) reduce the sums to the `ℓ¹` bounds of `HMWgBound`. -/

/-- The monomial attached to a slot index. -/
private def slotMon {α β : ℕ} (cα : Fin α → Fin d) (cβ : Fin β → Fin d)
    (x : (Fin α → Fin d) × (Fin β → Fin d)) (U : UG d) : ℂ :=
  (∏ s, (U : Matrix (Fin d) (Fin d) ℂ) (x.1 s) (cα s)) *
    ∏ s, star ((U : Matrix (Fin d) (Fin d) ℂ) (x.2 s) (cβ s))

omit [NeZero d] in
private theorem continuous_entry (a b : Fin d) :
    Continuous (fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) a b) :=
  continuous_subtype_val.matrix_elem a b

omit [NeZero d] in
private theorem continuous_mon {α β : ℕ} (cα : Fin α → Fin d) (cβ : Fin β → Fin d)
    (x : (Fin α → Fin d) × (Fin β → Fin d)) : Continuous (fun U => slotMon cα cβ x U) := by
  simp only [slotMon]
  exact (continuous_finsetProd _ fun s _ => continuous_entry _ _).mul
    (continuous_finsetProd _ fun s _ => (continuous_entry _ _).star)

private theorem integrable_of_cont {f : UG d → ℂ} (hf : Continuous f) :
    Integrable f (haar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NeZero d] in
/-- The inner product of two evaluations, expanded. -/
private theorem inner_slotEv {α β : ℕ} {C : Type} [Fintype C]
    (cα₁ cα₂ : Fin α → Fin d) (cβ₁ cβ₂ : Fin β → Fin d) (w₁ w₂ : STen d α β C) (U : UG d) :
    inner ℂ (slotEv cα₁ cβ₁ w₁ U) (slotEv cα₂ cβ₂ w₂ U) =
      ∑ c, ∑ x : (Fin α → Fin d) × (Fin β → Fin d), ∑ x' : (Fin α → Fin d) × (Fin β → Fin d),
        (w₂ (x', c) * star (w₁ (x, c))) * (slotMon cα₂ cβ₂ x' U * star (slotMon cα₁ cβ₁ x U)) := by
  change inner ℂ (WithLp.toLp 2 (fun c => ∑ x, w₁ (x, c) * slotMon cα₁ cβ₁ x U) :
      EuclideanSpace ℂ C) (WithLp.toLp 2 (fun c => ∑ x, w₂ (x, c) * slotMon cα₂ cβ₂ x U)) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- The `L²` inner product of two evaluations, expanded into monomial integrals. -/
private theorem l2inner_slotEv {α β : ℕ} {C : Type} [Fintype C]
    (cα₁ cα₂ : Fin α → Fin d) (cβ₁ cβ₂ : Fin β → Fin d) (w₁ w₂ : STen d α β C) :
    l2inner (slotEv cα₁ cβ₁ w₁) (slotEv cα₂ cβ₂ w₂) =
      ∑ c, ∑ x : (Fin α → Fin d) × (Fin β → Fin d), ∑ x' : (Fin α → Fin d) × (Fin β → Fin d),
        (w₂ (x', c) * star (w₁ (x, c))) *
          ∫ U, slotMon cα₂ cβ₂ x' U * star (slotMon cα₁ cβ₁ x U) ∂haar d := by
  have hc : ∀ x x' : (Fin α → Fin d) × (Fin β → Fin d),
      Continuous (fun U => slotMon cα₂ cβ₂ x' U * star (slotMon cα₁ cβ₁ x U)) :=
    fun x x' => (continuous_mon cα₂ cβ₂ x').mul (continuous_mon cα₁ cβ₁ x).star
  have hi3 : ∀ (c : C) (x x' : (Fin α → Fin d) × (Fin β → Fin d)),
      Integrable (fun U => (w₂ (x', c) * star (w₁ (x, c))) *
        (slotMon cα₂ cβ₂ x' U * star (slotMon cα₁ cβ₁ x U))) (haar d) :=
    fun c x x' => integrable_of_cont (continuous_const.mul (hc x x'))
  have hi2 : ∀ (c : C) (x : (Fin α → Fin d) × (Fin β → Fin d)),
      Integrable (fun U => ∑ x' : (Fin α → Fin d) × (Fin β → Fin d),
        (w₂ (x', c) * star (w₁ (x, c))) *
          (slotMon cα₂ cβ₂ x' U * star (slotMon cα₁ cβ₁ x U))) (haar d) :=
    fun c x => integrable_finsetSum _ fun x' _ => hi3 c x x'
  have hi1 : ∀ c : C,
      Integrable (fun U => ∑ x : (Fin α → Fin d) × (Fin β → Fin d),
        ∑ x' : (Fin α → Fin d) × (Fin β → Fin d), (w₂ (x', c) * star (w₁ (x, c))) *
          (slotMon cα₂ cβ₂ x' U * star (slotMon cα₁ cβ₁ x U))) (haar d) :=
    fun c => integrable_finsetSum _ fun x _ => hi2 c x
  unfold l2inner
  simp only [inner_slotEv]
  rw [integral_finsetSum _ fun c _ => hi1 c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun x _ => hi2 c x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun x' _ => hi3 c x x']
  refine Finset.sum_congr rfl fun x' _ => ?_
  exact integral_const_mul _ _

/-- The Weingarten formula for one pair of monomials. -/
private theorem integral_mon {α β : ℕ} (cα₁ cα₂ : Fin α → Fin d) (cβ₁ cβ₂ : Fin β → Fin d)
    (hN : 4 * (α + β) ^ 2 ≤ d) (x x' : (Fin α → Fin d) × (Fin β → Fin d)) :
    ∫ U, slotMon cα₂ cβ₂ x' U * star (slotMon cα₁ cβ₁ x U) ∂haar d =
      ∑ σ : Equiv.Perm (Fin (α + β)), ∑ τ : Equiv.Perm (Fin (α + β)),
        if Fin.append x'.1 x.2 = Fin.append x.1 x'.2 ∘ σ ∧
            Fin.append cα₂ cβ₁ = Fin.append cα₁ cβ₂ ∘ τ
        then ((wg d (α + β) (σ⁻¹ * τ) : ℝ) : ℂ) else 0 := by
  rw [← weingarten (α + β) hN (Fin.append x'.1 x.2) (Fin.append cα₂ cβ₁) (Fin.append x.1 x'.2)
    (Fin.append cα₁ cβ₂)]
  congr 1
  funext U
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.prod_mul_distrib, slotMon, star_mul',
    star_prod, star_star]
  ring

/-- Five nested sums: move the last two to the front. -/
private theorem sum_comm_5 {A B C D E M : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [AddCommMonoid M] (f : A → B → C → D → E → M) :
    ∑ a, ∑ b, ∑ c, ∑ u, ∑ v, f a b c u v = ∑ u, ∑ v, ∑ a, ∑ b, ∑ c, f a b c u v := by
  calc ∑ a, ∑ b, ∑ c, ∑ u, ∑ v, f a b c u v
      = ∑ a, ∑ b, ∑ u, ∑ v, ∑ c, f a b c u v := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ a, ∑ u, ∑ v, ∑ b, ∑ c, f a b c u v := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ a, ∑ b, ∑ c, f a b c u v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- The tensor sum for a row matching `σ`, before collapsing the constraint. -/
private def slotKx {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C)
    (σ : Equiv.Perm (Fin (α + β))) : ℂ :=
  ∑ c, ∑ x : (Fin α → Fin d) × (Fin β → Fin d), ∑ x' : (Fin α → Fin d) × (Fin β → Fin d),
    if Fin.append x'.1 x.2 = Fin.append x.1 x'.2 ∘ σ then w₂ (x', c) * star (w₁ (x, c)) else 0

/-- The tensor sum for a row matching `σ`, parametrized by the common row string `z`. -/
private def slotKz {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C)
    (σ : Equiv.Perm (Fin (α + β))) : ℂ :=
  ∑ c, ∑ z : Fin (α + β) → Fin d,
    w₂ ((fun s => z (σ (Fin.castAdd β s)), fun t => z (Fin.natAdd α t)), c) *
      star (w₁ ((fun s => z (Fin.castAdd β s), fun t => z (σ (Fin.natAdd α t))), c))

/-- The expansion of the normalized `L²` inner product. -/
private theorem slot_expand {α β : ℕ} {C : Type} [Fintype C]
    (cα₁ cα₂ : Fin α → Fin d) (cβ₁ cβ₂ : Fin β → Fin d) (hN : 4 * (α + β) ^ 2 ≤ d)
    (w₁ w₂ : STen d α β C) :
    (d : ℂ) ^ (α + β) * l2inner (slotEv cα₁ cβ₁ w₁) (slotEv cα₂ cβ₂ w₂) =
      ∑ σ : Equiv.Perm (Fin (α + β)), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα₂ cβ₁ = Fin.append cα₁ cβ₂ ∘ τ then
          (((d : ℝ) ^ (α + β) * wg d (α + β) (σ⁻¹ * τ) : ℝ) : ℂ) else 0) * slotKx w₁ w₂ σ := by
  rw [l2inner_slotEv]
  simp only [integral_mon cα₁ cα₂ cβ₁ cβ₂ hN]
  unfold slotKx
  simp only [Finset.mul_sum]
  refine (sum_comm_5 _).trans ?_
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun x' _ => ?_
  by_cases hP : Fin.append x'.1 x.2 = Fin.append x.1 x'.2 ∘ σ <;>
    by_cases hQ : Fin.append cα₂ cβ₁ = Fin.append cα₁ cβ₂ ∘ τ <;>
    simp only [hP, hQ, and_self, and_true, and_false, if_true, if_false, mul_zero, zero_mul]
  push_cast
  ring

/-- Reparametrization of pairs of slot indices by the two row strings. -/
private def slotPairEquiv (α β : ℕ) :
    ((Fin α → Fin d) × (Fin β → Fin d)) × ((Fin α → Fin d) × (Fin β → Fin d)) ≃
      (Fin (α + β) → Fin d) × (Fin (α + β) → Fin d) where
  toFun p := (Fin.append p.1.1 p.2.2, Fin.append p.2.1 p.1.2)
  invFun q := ((fun s => q.1 (Fin.castAdd β s), fun t => q.2 (Fin.natAdd α t)),
    (fun s => q.2 (Fin.castAdd β s), fun t => q.1 (Fin.natAdd α t)))
  left_inv p := by
    obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := p
    simp only [Fin.append_left, Fin.append_right]
  right_inv q := by
    obtain ⟨z, z'⟩ := q
    simp only [Fin.append_castAdd_natAdd]

omit [NeZero d] in
private theorem kx_eq_kz {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C)
    (σ : Equiv.Perm (Fin (α + β))) : slotKx w₁ w₂ σ = slotKz w₁ w₂ σ := by
  unfold slotKx slotKz
  refine Finset.sum_congr rfl fun c _ => ?_
  calc ∑ x : (Fin α → Fin d) × (Fin β → Fin d), ∑ x' : (Fin α → Fin d) × (Fin β → Fin d),
        (if Fin.append x'.1 x.2 = Fin.append x.1 x'.2 ∘ σ then
          w₂ (x', c) * star (w₁ (x, c)) else 0)
      = ∑ p : ((Fin α → Fin d) × (Fin β → Fin d)) × ((Fin α → Fin d) × (Fin β → Fin d)),
        (if Fin.append p.2.1 p.1.2 = Fin.append p.1.1 p.2.2 ∘ σ then
          w₂ (p.2, c) * star (w₁ (p.1, c)) else 0) :=
        (Fintype.sum_prod_type' (fun x x' : (Fin α → Fin d) × (Fin β → Fin d) =>
          if Fin.append x'.1 x.2 = Fin.append x.1 x'.2 ∘ σ then
            w₂ (x', c) * star (w₁ (x, c)) else 0)).symm
    _ = ∑ q : (Fin (α + β) → Fin d) × (Fin (α + β) → Fin d),
        (if q.2 = q.1 ∘ σ then
          w₂ ((fun s => q.2 (Fin.castAdd β s), fun t => q.1 (Fin.natAdd α t)), c) *
            star (w₁ ((fun s => q.1 (Fin.castAdd β s), fun t => q.2 (Fin.natAdd α t)), c))
        else 0) := by
        refine Fintype.sum_equiv (slotPairEquiv α β) _ _ fun p => ?_
        obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := p
        simp only [slotPairEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]
    _ = ∑ z : Fin (α + β) → Fin d, ∑ z' : Fin (α + β) → Fin d,
        (if z' = z ∘ σ then
          w₂ ((fun s => z' (Fin.castAdd β s), fun t => z (Fin.natAdd α t)), c) *
            star (w₁ ((fun s => z (Fin.castAdd β s), fun t => z' (Fin.natAdd α t)), c))
        else 0) :=
        Fintype.sum_prod_type' (fun z z' : Fin (α + β) → Fin d =>
          if z' = z ∘ σ then
            w₂ ((fun s => z' (Fin.castAdd β s), fun t => z (Fin.natAdd α t)), c) *
              star (w₁ ((fun s => z (Fin.castAdd β s), fun t => z' (Fin.natAdd α t)), c))
          else 0)
    _ = ∑ z : Fin (α + β) → Fin d,
        w₂ ((fun s => z (σ (Fin.castAdd β s)), fun t => z (Fin.natAdd α t)), c) *
          star (w₁ ((fun s => z (Fin.castAdd β s), fun t => z (σ (Fin.natAdd α t))), c)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true, Function.comp_apply]

/-- A sum over strings vanishes if all its fibres along one coordinate do. -/
private theorem sum_update_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι)
    (F : (ι → Fin d) → ℂ) (h : ∀ z, ∑ a : Fin d, F (Function.update z p a) = 0) :
    ∑ z, F z = 0 := by
  let e : {z : ι → Fin d // z p = 0} × Fin d ≃ (ι → Fin d) :=
    { toFun := fun q => Function.update q.1.1 p q.2
      invFun := fun z => (⟨Function.update z p 0, Function.update_self _ _ _⟩, z p)
      left_inv := fun q => by
        obtain ⟨⟨z, hz⟩, a⟩ := q
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [Function.update_idem]
          exact Function.update_eq_self_iff.mpr hz.symm
        · exact Function.update_self _ _ _
      right_inv := fun z => by
        simp only [Function.update_idem, Function.update_eq_self] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun z _ => h z.1

/-- Tracelessness of `w₂` kills every row matching sending an unconjugated slot to a
conjugated one. -/
private theorem kz_eq_zero {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C)
    (h₂ : SlotTL w₂) (σ : Equiv.Perm (Fin (α + β))) (s : Fin α) (t : Fin β)
    (hst : σ (Fin.castAdd β s) = Fin.natAdd α t) : slotKz w₁ w₂ σ = 0 := by
  unfold slotKz
  refine Finset.sum_eq_zero fun c _ => ?_
  refine sum_update_eq_zero (Fin.natAdd α t) _ fun z => ?_
  have hne1 : ∀ s' : Fin α, Fin.castAdd β s' ≠ Fin.natAdd α t := fun s' h => by
    have h' := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    have := s'.isLt
    omega
  have hne2 : ∀ t' : Fin β, σ (Fin.natAdd α t') ≠ Fin.natAdd α t := fun t' h => by
    rw [← hst] at h
    have h' := congrArg Fin.val (σ.injective h)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    have := s.isLt
    omega
  have e1 : ∀ a : Fin d, (fun s' => Function.update z (Fin.natAdd α t) a (Fin.castAdd β s')) =
      fun s' => z (Fin.castAdd β s') := fun a => funext fun s' =>
    Function.update_of_ne (hne1 s') _ _
  have e2 : ∀ a : Fin d,
      (fun t' => Function.update z (Fin.natAdd α t) a (σ (Fin.natAdd α t'))) =
        fun t' => z (σ (Fin.natAdd α t')) := fun a => funext fun t' =>
    Function.update_of_ne (hne2 t') _ _
  have e3 : ∀ a : Fin d,
      (fun s' => Function.update z (Fin.natAdd α t) a (σ (Fin.castAdd β s'))) =
        Function.update (fun s' => z (σ (Fin.castAdd β s'))) s a := by
    intro a
    funext s'
    by_cases hs : s' = s
    · subst hs
      rw [hst, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hs, Function.update_of_ne]
      intro h
      apply hs
      rw [← hst] at h
      exact Fin.castAdd_injective _ _ (σ.injective h)
  have e4 : ∀ a : Fin d,
      (fun t' => Function.update z (Fin.natAdd α t) a (Fin.natAdd α t')) =
        Function.update (fun t' => z (Fin.natAdd α t')) t a := by
    intro a
    funext t'
    by_cases ht : t' = t
    · subst ht
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne ht, Function.update_of_ne]
      intro h
      exact ht (Fin.natAdd_injective _ _ h)
  simp only [e1, e2, e3, e4]
  rw [← Finset.sum_mul]
  have h0 := h₂ s t (fun s' => z (σ (Fin.castAdd β s')), fun t' => z (Fin.natAdd α t')) c
  simp only at h0
  rw [h0, zero_mul]

/-- Block permutations: `πα` on the unconjugated slots, `πβ` on the conjugated ones. -/
private def slotBlk {α β : ℕ} (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β)) :
    Equiv.Perm (Fin (α + β)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr πα πβ)

private theorem blk_castAdd {α β : ℕ} (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β))
    (s : Fin α) : slotBlk πα πβ (Fin.castAdd β s) = Fin.castAdd β (πα s) := by
  simp [slotBlk, Equiv.permCongr_apply]

private theorem blk_natAdd {α β : ℕ} (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β))
    (t : Fin β) : slotBlk πα πβ (Fin.natAdd α t) = Fin.natAdd α (πβ t) := by
  simp [slotBlk, Equiv.permCongr_apply]

private theorem blk_one {α β : ℕ} :
    slotBlk (1 : Equiv.Perm (Fin α)) (1 : Equiv.Perm (Fin β)) = 1 :=
  Equiv.ext fun p => by simp [slotBlk, Equiv.permCongr_apply]

private theorem blk_injective {α β : ℕ} :
    Function.Injective
      (fun π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β) => slotBlk π.1 π.2) := by
  intro π π' h
  have h1 : ∀ s, π.1 s = π'.1 s := fun s => by
    have := congrArg (fun σ : Equiv.Perm (Fin (α + β)) => σ (Fin.castAdd β s)) h
    simpa [blk_castAdd] using this
  have h2 : ∀ t, π.2 t = π'.2 t := fun t => by
    have := congrArg (fun σ : Equiv.Perm (Fin (α + β)) => σ (Fin.natAdd α t)) h
    simpa [blk_natAdd] using this
  exact Prod.ext (Equiv.ext h1) (Equiv.ext h2)

/-- A permutation keeping the unconjugated slots among themselves is a block permutation. -/
private theorem exists_blk {α β : ℕ} (σ : Equiv.Perm (Fin (α + β)))
    (h : ∀ (s : Fin α) (t : Fin β), σ (Fin.castAdd β s) ≠ Fin.natAdd α t) :
    ∃ πα πβ, slotBlk πα πβ = σ := by
  have hmaps : Set.MapsTo (finSumFinEquiv.symm.permCongr σ) (Set.range Sum.inl)
      (Set.range Sum.inl) := by
    rintro _ ⟨s, rfl⟩
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_left]
    obtain ⟨p, hp⟩ : ∃ p, σ (Fin.castAdd β s) = p := ⟨_, rfl⟩
    rw [hp]
    induction p using Fin.addCases with
    | left i => exact ⟨i, by simp⟩
    | right i => exact absurd hp (h s i)
  have hmem := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  rw [MonoidHom.mem_range] at hmem
  obtain ⟨⟨πα, πβ⟩, hπ⟩ := hmem
  refine ⟨πα, πβ, Equiv.ext fun p => ?_⟩
  have := congrArg (fun π : Equiv.Perm (Fin α ⊕ Fin β) => π (finSumFinEquiv.symm p)) hπ
  simp only [Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply] at this
  simp only [slotBlk, Equiv.permCongr_apply, this, Equiv.apply_symm_apply]

/-- Sums over permutations vanishing off the block permutations. -/
private theorem sum_perm_eq_sum_blk {α β : ℕ} {M : Type*} [AddCommMonoid M]
    (G : Equiv.Perm (Fin (α + β)) → M)
    (hG : ∀ (σ : Equiv.Perm (Fin (α + β))) (s : Fin α) (t : Fin β),
      σ (Fin.castAdd β s) = Fin.natAdd α t → G σ = 0) :
    ∑ σ, G σ = ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), G (slotBlk πα πβ) := by
  calc ∑ σ, G σ
      = ∑ σ ∈ Finset.univ.image
          (fun π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β) => slotBlk π.1 π.2), G σ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
        by_contra hne
        apply hσ
        have h : ∀ (s : Fin α) (t : Fin β), σ (Fin.castAdd β s) ≠ Fin.natAdd α t :=
          fun s t hst => hne (hG σ s t hst)
        obtain ⟨πα, πβ, hb⟩ := exists_blk σ h
        exact Finset.mem_image.mpr ⟨(πα, πβ), Finset.mem_univ _, hb⟩
    _ = ∑ π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β), G (slotBlk π.1 π.2) :=
        Finset.sum_image fun π _ π' _ h => blk_injective h
    _ = ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), G (slotBlk πα πβ) :=
        Fintype.sum_prod_type' (fun πα πβ => G (slotBlk πα πβ))

/-- The surviving terms, indexed by block permutations. -/
private theorem expand_blk {α β : ℕ} {C : Type} [Fintype C]
    (cα₁ cα₂ : Fin α → Fin d) (cβ₁ cβ₂ : Fin β → Fin d) (hN : 4 * (α + β) ^ 2 ≤ d)
    (w₁ w₂ : STen d α β C) (h₂ : SlotTL w₂) :
    (d : ℂ) ^ (α + β) * l2inner (slotEv cα₁ cβ₁ w₁) (slotEv cα₂ cβ₂ w₂) =
      ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα₂ cβ₁ = Fin.append cα₁ cβ₂ ∘ τ then
          (((d : ℝ) ^ (α + β) * wg d (α + β) ((slotBlk πα πβ)⁻¹ * τ) : ℝ) : ℂ) else 0) *
          slotKz w₁ w₂ (slotBlk πα πβ) := by
  rw [slot_expand cα₁ cα₂ cβ₁ cβ₂ hN w₁ w₂]
  simp only [kx_eq_kz]
  exact sum_perm_eq_sum_blk (fun σ => ∑ τ : Equiv.Perm (Fin (α + β)),
      (if Fin.append cα₂ cβ₁ = Fin.append cα₁ cβ₂ ∘ τ then
        (((d : ℝ) ^ (α + β) * wg d (α + β) (σ⁻¹ * τ) : ℝ) : ℂ) else 0) * slotKz w₁ w₂ σ)
    (fun σ s t hst => by simp [kz_eq_zero w₁ w₂ h₂ σ s t hst])

omit [NeZero d] in
/-- The overlap for a block permutation. -/
private theorem kz_blk {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C)
    (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β)) :
    slotKz w₁ w₂ (slotBlk πα πβ) = ∑ c, ∑ x : (Fin α → Fin d) × (Fin β → Fin d),
      w₂ ((fun s => x.1 (πα s), x.2), c) * star (w₁ ((x.1, fun t => x.2 (πβ t)), c)) := by
  unfold slotKz
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [blk_castAdd, blk_natAdd]
  exact Fintype.sum_equiv (Fin.appendEquiv α β).symm _ _ fun z => rfl

/-- Cauchy–Schwarz for reindexed vectors. -/
private theorem norm_sum_reindex_le {ι κ : Type} [Fintype ι] [Fintype κ] (e₁ e₂ : ι ≃ κ)
    (w₁ w₂ : EuclideanSpace ℂ κ) :
    ‖∑ i, w₂ (e₂ i) * star (w₁ (e₁ i))‖ ≤ ‖w₁‖ * ‖w₂‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 (fun i => w₁ (e₁ i)) : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 (fun i => w₂ (e₂ i)) : EuclideanSpace ℂ ι)
  have n1 : ‖(WithLp.toLp 2 (fun i => w₁ (e₁ i)) : EuclideanSpace ℂ ι)‖ = ‖w₁‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e₁ _ _ fun i => rfl
  have n2 : ‖(WithLp.toLp 2 (fun i => w₂ (e₂ i)) : EuclideanSpace ℂ ι)‖ = ‖w₂‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e₂ _ _ fun i => rfl
  rw [n1, n2, EuclideanSpace.inner_toLp_toLp] at h
  simpa [dotProduct] using h

omit [NeZero d] in
private theorem norm_kz_blk_le {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C)
    (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β)) :
    ‖slotKz w₁ w₂ (slotBlk πα πβ)‖ ≤ ‖w₁‖ * ‖w₂‖ := by
  rw [kz_blk, ← Fintype.sum_prod_type']
  let e₁ : C × ((Fin α → Fin d) × (Fin β → Fin d)) ≃ ((Fin α → Fin d) × (Fin β → Fin d)) × C :=
    { toFun := fun p => ((p.2.1, fun t => p.2.2 (πβ t)), p.1)
      invFun := fun q => (q.2, (q.1.1, fun t => q.1.2 (πβ.symm t)))
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  let e₂ : C × ((Fin α → Fin d) × (Fin β → Fin d)) ≃ ((Fin α → Fin d) × (Fin β → Fin d)) × C :=
    { toFun := fun p => ((fun s => p.2.1 (πα s), p.2.2), p.1)
      invFun := fun q => (q.2, (fun s => q.1.1 (πα.symm s), q.1.2))
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  exact norm_sum_reindex_le e₁ e₂ w₁ w₂

omit [NeZero d] in
private theorem inner_STen {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C) :
    inner ℂ w₁ w₂ =
      ∑ c, ∑ x : (Fin α → Fin d) × (Fin β → Fin d), w₂ (x, c) * star (w₁ (x, c)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_comm, ← Fintype.sum_prod_type']
  rfl

omit [NeZero d] in
private theorem kz_one {α β : ℕ} {C : Type} [Fintype C] (w₁ w₂ : STen d α β C) :
    slotKz w₁ w₂ (slotBlk 1 1) = inner ℂ w₁ w₂ := by
  rw [kz_blk, inner_STen]
  rfl

omit [NeZero d] in
/-- The number of permutations carrying a column list to a given one is at most `stabCard`. -/
private theorem card_fiber_le {n : ℕ} (c g : Fin n → Fin d) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => c ∘ π = g)).card ≤ stabCard c := by
  by_cases h : ∃ π₀ : Equiv.Perm (Fin n), c ∘ π₀ = g
  · obtain ⟨π₀, h₀⟩ := h
    unfold stabCard
    refine Finset.card_le_card_of_injOn (fun π => π * π₀⁻¹) ?_ ?_
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      funext i
      have h1 := congrFun hπ (π₀.symm i)
      have h2 := congrFun h₀ (π₀.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      rw [h1, h2]
    · intro π _ π' _ hππ'
      exact mul_right_cancel hππ'
  · rw [Finset.filter_false_of_mem fun π _ hπ => h ⟨π, hπ⟩]
    simp

omit [NeZero d] in
private theorem stabCard_of_injective {n : ℕ} {c : Fin n → Fin d}
    (hc : Function.Injective c) : stabCard c = 1 := by
  unfold stabCard
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    exact Equiv.ext fun i => hc (congrFun h i)
  · rintro rfl
    rfl

omit [NeZero d] in
/-- Norm bound for the block expansion. -/
private theorem norm_triple_le {α β : ℕ} (j j' : Fin (α + β) → Fin d)
    (a : Equiv.Perm (Fin (α + β)) → ℝ) (K : Equiv.Perm (Fin (α + β)) → ℂ) (B : ℝ)
    (hK : ∀ πα πβ, ‖K (slotBlk πα πβ)‖ ≤ B) :
    ‖∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = j' ∘ τ then ((a ((slotBlk πα πβ)⁻¹ * τ) : ℝ) : ℂ) else 0) * K (slotBlk πα πβ)‖ ≤
      (∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = j' ∘ τ then |a ((slotBlk πα πβ)⁻¹ * τ)| else 0)) * B := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun πα _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun πβ _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [norm_mul]
  split_ifs with hP
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK πα πβ) (abs_nonneg _)
  · simp

omit [NeZero d] in
/-- Counting the block permutations compatible with a column matching. -/
private theorem triple_count_le {α β : ℕ} (c₁ : Fin α → Fin d) (c₂ : Fin β → Fin d)
    (j : Fin (α + β) → Fin d) (f : Equiv.Perm (Fin (α + β)) → ℝ) (hf : ∀ ρ, 0 ≤ f ρ)
    (R : Finset (Equiv.Perm (Fin (α + β))))
    (hR : ∀ πα πβ ρ, j = Fin.append c₁ c₂ ∘ ⇑(slotBlk πα πβ * ρ) → ρ ∈ R) :
    ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = Fin.append c₁ c₂ ∘ τ then f ((slotBlk πα πβ)⁻¹ * τ) else 0) ≤
      ((stabCard c₁ : ℝ) * stabCard c₂) * ∑ ρ ∈ R, f ρ := by
  have hsub : ∀ (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β)),
      ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = Fin.append c₁ c₂ ∘ τ then f ((slotBlk πα πβ)⁻¹ * τ) else 0) =
      ∑ ρ : Equiv.Perm (Fin (α + β)),
        (if j = Fin.append c₁ c₂ ∘ ⇑(slotBlk πα πβ * ρ) then f ρ else 0) := by
    intro πα πβ
    refine Fintype.sum_equiv (Equiv.mulLeft (slotBlk πα πβ)⁻¹) _ _ fun τ => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_cancel_left]
  have hbound : ∀ ρ : Equiv.Perm (Fin (α + β)),
      ∑ π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β),
        (if j = Fin.append c₁ c₂ ∘ ⇑(slotBlk π.1 π.2 * ρ) then f ρ else 0) ≤
      if ρ ∈ R then ((stabCard c₁ : ℝ) * stabCard c₂) * f ρ else 0 := by
    intro ρ
    split_ifs with hρ
    · have hsub2 : Finset.univ.filter (fun π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β) =>
            j = Fin.append c₁ c₂ ∘ ⇑(slotBlk π.1 π.2 * ρ)) ⊆
          (Finset.univ.filter (fun πα : Equiv.Perm (Fin α) =>
            c₁ ∘ πα = fun s => j (ρ⁻¹ (Fin.castAdd β s)))) ×ˢ
          (Finset.univ.filter (fun πβ : Equiv.Perm (Fin β) =>
            c₂ ∘ πβ = fun t => j (ρ⁻¹ (Fin.natAdd α t)))) := by
        intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hπ ⊢
        constructor
        · funext s
          have := congrFun hπ (ρ⁻¹ (Fin.castAdd β s))
          simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
            Equiv.apply_symm_apply, blk_castAdd, Fin.append_left] at this
          exact this.symm
        · funext t
          have := congrFun hπ (ρ⁻¹ (Fin.natAdd α t))
          simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
            Equiv.apply_symm_apply, blk_natAdd, Fin.append_right] at this
          exact this.symm
      have hcard := Finset.card_le_card hsub2
      rw [Finset.card_product] at hcard
      have h1 := card_fiber_le c₁ (fun s => j (ρ⁻¹ (Fin.castAdd β s)))
      have h2 := card_fiber_le c₂ (fun t => j (ρ⁻¹ (Fin.natAdd α t)))
      have hm : ((Finset.univ.filter (fun π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β) =>
            j = Fin.append c₁ c₂ ∘ ⇑(slotBlk π.1 π.2 * ρ))).card : ℝ) ≤
          (stabCard c₁ : ℝ) * stabCard c₂ := by
        exact_mod_cast hcard.trans (Nat.mul_le_mul h1 h2)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (hf ρ)
    · apply le_of_eq
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [if_neg]
      intro hP
      exact hρ (hR _ _ _ hP)
  calc ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = Fin.append c₁ c₂ ∘ τ then f ((slotBlk πα πβ)⁻¹ * τ) else 0)
      = ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ ρ : Equiv.Perm (Fin (α + β)),
          (if j = Fin.append c₁ c₂ ∘ ⇑(slotBlk πα πβ * ρ) then f ρ else 0) :=
        Finset.sum_congr rfl fun πα _ => Finset.sum_congr rfl fun πβ _ => hsub πα πβ
    _ = ∑ π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β), ∑ ρ : Equiv.Perm (Fin (α + β)),
          (if j = Fin.append c₁ c₂ ∘ ⇑(slotBlk π.1 π.2 * ρ) then f ρ else 0) :=
        (Fintype.sum_prod_type' (fun (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β)) =>
          ∑ ρ : Equiv.Perm (Fin (α + β)),
            (if j = Fin.append c₁ c₂ ∘ ⇑(slotBlk πα πβ * ρ) then f ρ else 0))).symm
    _ = ∑ ρ : Equiv.Perm (Fin (α + β)), ∑ π : Equiv.Perm (Fin α) × Equiv.Perm (Fin β),
          (if j = Fin.append c₁ c₂ ∘ ⇑(slotBlk π.1 π.2 * ρ) then f ρ else 0) :=
        Finset.sum_comm
    _ ≤ ∑ ρ : Equiv.Perm (Fin (α + β)),
          (if ρ ∈ R then ((stabCard c₁ : ℝ) * stabCard c₂) * f ρ else 0) :=
        Finset.sum_le_sum fun ρ _ => hbound ρ
    _ = ((stabCard c₁ : ℝ) * stabCard c₂) * ∑ ρ ∈ R, f ρ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

omit [NeZero d] in
/-- Subtracting two block expansions with the same matrix factors. -/
private theorem triple_sub {α β : ℕ} (j j' : Fin (α + β) → Fin d)
    (a b : Equiv.Perm (Fin (α + β)) → ℝ) (K : Equiv.Perm (Fin (α + β)) → ℂ) :
    (∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = j' ∘ τ then ((a ((slotBlk πα πβ)⁻¹ * τ) : ℝ) : ℂ) else 0) * K (slotBlk πα πβ)) -
      (∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = j' ∘ τ then ((b ((slotBlk πα πβ)⁻¹ * τ) : ℝ) : ℂ) else 0) * K (slotBlk πα πβ)) =
      ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if j = j' ∘ τ then ((a ((slotBlk πα πβ)⁻¹ * τ) - b ((slotBlk πα πβ)⁻¹ * τ) : ℝ) : ℂ)
          else 0) * K (slotBlk πα πβ) := by
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun πα _ => Finset.sum_congr rfl fun πβ _ =>
    Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> push_cast <;> ring

omit [NeZero d] in
/-- With injective column lists only the identity block survives the `δ` part. -/
private theorem delta_sum {α β : ℕ} (cα : Fin α → Fin d) (cβ : Fin β → Fin d)
    (hα : Function.Injective cα) (hβ : Function.Injective cβ)
    (K : Equiv.Perm (Fin (α + β)) → ℂ) :
    ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα cβ = Fin.append cα cβ ∘ τ then
          (((if (slotBlk πα πβ)⁻¹ * τ = 1 then 1 else 0 : ℝ)) : ℂ) else 0) * K (slotBlk πα πβ) =
      K (slotBlk 1 1) := by
  have h1 : ∀ (πα : Equiv.Perm (Fin α)) (πβ : Equiv.Perm (Fin β)),
      ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα cβ = Fin.append cα cβ ∘ τ then
          (((if (slotBlk πα πβ)⁻¹ * τ = 1 then 1 else 0 : ℝ)) : ℂ) else 0) * K (slotBlk πα πβ) =
      if Fin.append cα cβ = Fin.append cα cβ ∘ ⇑(slotBlk πα πβ) then K (slotBlk πα πβ) else 0 := by
    intro πα πβ
    rw [Finset.sum_eq_single (slotBlk πα πβ)]
    · simp
    · intro τ _ hτ
      have : (slotBlk πα πβ)⁻¹ * τ ≠ 1 := fun h => hτ (inv_mul_eq_one.mp h).symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 1]
    · rw [if_pos (by simp [blk_one])]
    · intro πβ _ hπβ
      rw [if_neg]
      intro h
      apply hπβ
      refine Equiv.ext fun t => hβ ?_
      have := congrFun h (Fin.natAdd α t)
      simpa [blk_natAdd] using this.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro πα _ hπα
    refine Finset.sum_eq_zero fun πβ _ => ?_
    rw [if_neg]
    intro h
    apply hπα
    refine Equiv.ext fun s => hα ?_
    have := congrFun h (Fin.castAdd β s)
    simpa [blk_castAdd] using this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem l2inner_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : UG d → E) : l2inner f f = ((l2sq f : ℝ) : ℂ) := by
  unfold l2inner l2sq
  rw [← integral_complex_ofReal]
  congr 1
  funext U
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  try rfl

/-! ### Main results -/

theorem slotEv_continuous {α β : ℕ} {C : Type} [Fintype C] (cα : Fin α → Fin d)
    (cβ : Fin β → Fin d) (w : STen d α β C) : Continuous (slotEv cα cβ w) := by
  have h : ∀ c : C, Continuous (fun U : UG d =>
      ∑ x : (Fin α → Fin d) × (Fin β → Fin d), w (x, c) * slotMon cα cβ x U) :=
    fun c => continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_mon cα cβ x)
  exact (PiLp.continuous_toLp 2 (fun _ : C => ℂ)).comp (continuous_pi h)

/-- Distinct columns within each list: the normalized evaluation is a near-isometry,
`|d^N ⟨ev w₁, ev w₂⟩_{L²} - ⟨w₁, w₂⟩| ≤ (4N²/d) ‖w₁‖ ‖w₂‖`, `N = α + β`. -/
theorem slot_gram_inj {α β : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    (cα : Fin α → Fin d) (cβ : Fin β → Fin d)
    (hα : Function.Injective cα) (hβ : Function.Injective cβ)
    (hN : 4 * (α + β) ^ 2 ≤ d) (w₁ w₂ : STen d α β C) (h₁ : SlotTL w₁) (h₂ : SlotTL w₂) :
    ‖(d : ℂ) ^ (α + β) * l2inner (slotEv cα cβ w₁) (slotEv cα cβ w₂) - inner ℂ w₁ w₂‖ ≤
      4 * ((α + β : ℕ) : ℝ) ^ 2 / d * ‖w₁‖ * ‖w₂‖ := by
  have key : (d : ℂ) ^ (α + β) * l2inner (slotEv cα cβ w₁) (slotEv cα cβ w₂) - inner ℂ w₁ w₂ =
      ∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα cβ = Fin.append cα cβ ∘ τ then
          (((d : ℝ) ^ (α + β) * wg d (α + β) ((slotBlk πα πβ)⁻¹ * τ) -
            (if (slotBlk πα πβ)⁻¹ * τ = 1 then 1 else 0) : ℝ) : ℂ) else 0) *
          slotKz w₁ w₂ (slotBlk πα πβ) := by
    rw [expand_blk cα cα cβ cβ hN w₁ w₂ h₂, ← kz_one w₁ w₂,
      ← delta_sum cα cβ hα hβ (slotKz w₁ w₂)]
    exact triple_sub (Fin.append cα cβ) (Fin.append cα cβ)
      (fun ρ => (d : ℝ) ^ (α + β) * wg d (α + β) ρ) (fun ρ => if ρ = 1 then 1 else 0)
      (slotKz w₁ w₂)
  rw [key]
  refine (norm_triple_le (Fin.append cα cβ) (Fin.append cα cβ)
    (fun ρ => (d : ℝ) ^ (α + β) * wg d (α + β) ρ - if ρ = 1 then 1 else 0) (slotKz w₁ w₂)
    (‖w₁‖ * ‖w₂‖) (fun πα πβ => norm_kz_blk_le w₁ w₂ πα πβ)).trans ?_
  have hc := triple_count_le cα cβ (Fin.append cα cβ)
    (fun ρ => |(d : ℝ) ^ (α + β) * wg d (α + β) ρ - if ρ = 1 then 1 else 0|)
    (fun _ => abs_nonneg _) Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  rw [stabCard_of_injective hα, stabCard_of_injective hβ] at hc
  have hl := wg_l1 hN
  have hpos : 0 ≤ ‖w₁‖ * ‖w₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc (∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα cβ = Fin.append cα cβ ∘ τ then
          |(d : ℝ) ^ (α + β) * wg d (α + β) ((slotBlk πα πβ)⁻¹ * τ) -
            (if (slotBlk πα πβ)⁻¹ * τ = 1 then 1 else 0)| else 0)) * (‖w₁‖ * ‖w₂‖)
      ≤ (4 * ((α + β : ℕ) : ℝ) ^ 2 / d) * (‖w₁‖ * ‖w₂‖) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos
        refine hc.trans ?_
        simpa using hl
    _ = 4 * ((α + β : ℕ) : ℝ) ^ 2 / d * ‖w₁‖ * ‖w₂‖ := by ring

/-- Arbitrary column lists: `d^N ‖ev w‖² ≤ |Stab cα| |Stab cβ| (1 + 4N²/d) ‖w‖²`. -/
theorem slot_norm_le {α β : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    (cα : Fin α → Fin d) (cβ : Fin β → Fin d) (hN : 4 * (α + β) ^ 2 ≤ d)
    (w : STen d α β C) (hw : SlotTL w) :
    (d : ℝ) ^ (α + β) * l2sq (slotEv cα cβ w) ≤
      (stabCard cα : ℝ) * stabCard cβ * (1 + 4 * ((α + β : ℕ) : ℝ) ^ 2 / d) * ‖w‖ ^ 2 := by
  have hre : (d : ℂ) ^ (α + β) * l2inner (slotEv cα cβ w) (slotEv cα cβ w) =
      (((d : ℝ) ^ (α + β) * l2sq (slotEv cα cβ w) : ℝ) : ℂ) := by
    rw [l2inner_self]
    push_cast
    ring
  have hle : (d : ℝ) ^ (α + β) * l2sq (slotEv cα cβ w) ≤
      ‖(d : ℂ) ^ (α + β) * l2inner (slotEv cα cβ w) (slotEv cα cβ w)‖ := by
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  refine hle.trans ?_
  rw [expand_blk cα cα cβ cβ hN w w hw]
  refine (norm_triple_le (Fin.append cα cβ) (Fin.append cα cβ)
    (fun ρ => (d : ℝ) ^ (α + β) * wg d (α + β) ρ) (slotKz w w)
    (‖w‖ * ‖w‖) (fun πα πβ => norm_kz_blk_le w w πα πβ)).trans ?_
  have hc := triple_count_le cα cβ (Fin.append cα cβ)
    (fun ρ => |(d : ℝ) ^ (α + β) * wg d (α + β) ρ|)
    (fun _ => abs_nonneg _) Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have hl := wg_l1 hN
  have hδ : ∑ ρ : Equiv.Perm (Fin (α + β)), |(if ρ = 1 then (1 : ℝ) else 0)| = 1 := by
    have : ∀ ρ : Equiv.Perm (Fin (α + β)),
        |(if ρ = 1 then (1 : ℝ) else 0)| = if ρ = 1 then (1 : ℝ) else 0 := fun ρ => by
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have habs : ∑ ρ : Equiv.Perm (Fin (α + β)), |(d : ℝ) ^ (α + β) * wg d (α + β) ρ| ≤
      1 + 4 * ((α + β : ℕ) : ℝ) ^ 2 / d := by
    calc ∑ ρ : Equiv.Perm (Fin (α + β)), |(d : ℝ) ^ (α + β) * wg d (α + β) ρ|
        ≤ ∑ ρ : Equiv.Perm (Fin (α + β)),
            (|(d : ℝ) ^ (α + β) * wg d (α + β) ρ - if ρ = 1 then 1 else 0| +
              |(if ρ = 1 then (1 : ℝ) else 0)|) := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          have := abs_sub_abs_le_abs_sub ((d : ℝ) ^ (α + β) * wg d (α + β) ρ)
            (if ρ = 1 then (1 : ℝ) else 0)
          linarith
      _ = ∑ ρ : Equiv.Perm (Fin (α + β)),
            |(d : ℝ) ^ (α + β) * wg d (α + β) ρ - if ρ = 1 then 1 else 0| + 1 := by
          rw [Finset.sum_add_distrib, hδ]
      _ ≤ 4 * ((α + β : ℕ) : ℝ) ^ 2 / d + 1 := by linarith
      _ = 1 + 4 * ((α + β : ℕ) : ℝ) ^ 2 / d := by ring
  have hpos : 0 ≤ ‖w‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hst : (0 : ℝ) ≤ (stabCard cα : ℝ) * stabCard cβ := by positivity
  calc (∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα cβ = Fin.append cα cβ ∘ τ then
          |(d : ℝ) ^ (α + β) * wg d (α + β) ((slotBlk πα πβ)⁻¹ * τ)| else 0)) * (‖w‖ * ‖w‖)
      ≤ ((stabCard cα : ℝ) * stabCard cβ *
          ∑ ρ : Equiv.Perm (Fin (α + β)), |(d : ℝ) ^ (α + β) * wg d (α + β) ρ|) *
          (‖w‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right hc hpos
    _ ≤ ((stabCard cα : ℝ) * stabCard cβ * (1 + 4 * ((α + β : ℕ) : ℝ) ^ 2 / d)) *
          (‖w‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hst) hpos
    _ = (stabCard cα : ℝ) * stabCard cβ * (1 + 4 * ((α + β : ℕ) : ℝ) ^ 2 / d) * ‖w‖ ^ 2 := by
        ring

/-- Cross terms: if a `Y` column of the first tensor is not a `Y` column of the second, the
normalized overlap is at most `(32N/d) ‖w₁‖ ‖w₂‖`. -/
theorem slot_cross {α β : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    (cα₁ cα₂ : Fin α → Fin d) (cβ₁ cβ₂ : Fin β → Fin d)
    (hα₁ : Function.Injective cα₁) (hβ₂ : Function.Injective cβ₂)
    (b : Fin β) (hb : cβ₁ b ∉ Set.range cβ₂) (hN : 4 * (α + β) ^ 2 ≤ d)
    (w₁ w₂ : STen d α β C) (h₁ : SlotTL w₁) (h₂ : SlotTL w₂) :
    ‖(d : ℂ) ^ (α + β) * l2inner (slotEv cα₁ cβ₁ w₁) (slotEv cα₂ cβ₂ w₂)‖ ≤
      32 * ((α + β : ℕ) : ℝ) / d * ‖w₁‖ * ‖w₂‖ := by
  rw [expand_blk cα₁ cα₂ cβ₁ cβ₂ hN w₁ w₂ h₂]
  refine (norm_triple_le (Fin.append cα₂ cβ₁) (Fin.append cα₁ cβ₂)
    (fun ρ => (d : ℝ) ^ (α + β) * wg d (α + β) ρ) (slotKz w₁ w₂)
    (‖w₁‖ * ‖w₂‖) (fun πα πβ => norm_kz_blk_le w₁ w₂ πα πβ)).trans ?_
  have hc := triple_count_le cα₁ cβ₂ (Fin.append cα₂ cβ₁)
    (fun ρ => |(d : ℝ) ^ (α + β) * wg d (α + β) ρ|) (fun _ => abs_nonneg _)
    (Finset.univ.filter
      (fun ρ : Equiv.Perm (Fin (α + β)) => ρ (Fin.natAdd α b) ≠ Fin.natAdd α b))
    (fun πα πβ ρ hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hρ
      apply hb
      have := congrFun hj (Fin.natAdd α b)
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, hρ, blk_natAdd,
        Fin.append_right] at this
      exact ⟨πβ b, this.symm⟩)
  rw [stabCard_of_injective hα₁, stabCard_of_injective hβ₂] at hc
  have hm := wg_move hN (Fin.natAdd α b)
  have hpos : 0 ≤ ‖w₁‖ * ‖w₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc (∑ πα : Equiv.Perm (Fin α), ∑ πβ : Equiv.Perm (Fin β), ∑ τ : Equiv.Perm (Fin (α + β)),
        (if Fin.append cα₂ cβ₁ = Fin.append cα₁ cβ₂ ∘ τ then
          |(d : ℝ) ^ (α + β) * wg d (α + β) ((slotBlk πα πβ)⁻¹ * τ)| else 0)) * (‖w₁‖ * ‖w₂‖)
      ≤ (32 * ((α + β : ℕ) : ℝ) / d) * (‖w₁‖ * ‖w₂‖) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos
        refine hc.trans ?_
        simpa using hm
    _ = 32 * ((α + β : ℕ) : ℝ) / d * ‖w₁‖ * ‖w₂‖ := by ring

end

end Indefinite.HM
