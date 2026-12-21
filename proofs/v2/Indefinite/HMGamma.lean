import Indefinite.HMSlotGram
import QIT.States.TraceNorm.Variational

/-!
# Lemma 7 blueprint: the evaluation `Γ_S` on traceless tensors

Consequences of the slot Gram estimates for the padded tensors of `HMBasic`
(Appendix H, `sec:errproof`):

* `gam_gram`: on traceless tensors `Γ_S` preserves inner products up to `16k²/d`
  (first claim of Lemma 12, `k = |S|`, `N = 2k` slots);
* `traceNorm_encoding`: removing the final encoding, `‖E_U |Γ_S w⟩⟨Γ_S w| - Tr_hid |w⟩⟨w|‖₁ ≤
  (16k²/d) ‖w‖²` ("each visible contraction `F` tests `F ⊗ H(Γ_S†Γ_S - I)H` on `w`");
* `l2sq_sum_omit`: the omission estimate (eq. `noise-omission`).
-/

open Matrix QIT MeasureTheory

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- The increasing enumeration of a label set. -/
def enumS (S : Finset (Fin d)) : Fin S.card → Fin d := fun s => S.orderEmbOfFin rfl s

/-- Pad a register list indexed by the positions of `S` with zeros outside `S`. -/
def padFun (S : Finset (Fin d)) (x : Fin S.card → Fin d) : Fin d → Fin d :=
  fun l => if h : l ∈ S then x ((S.orderIsoOfFin rfl).symm ⟨l, h⟩) else 0

/-- The slot tensor of a padded tensor. -/
def toSlot (S : Finset (Fin d)) (w : Ten d M) : STen d S.card S.card (Fin d × M) :=
  WithLp.toLp 2 (fun p => w ((padFun S p.1.1, padFun S p.1.2), p.2))

/-! ### Auxiliary material: padding along an enumeration of arbitrary length

The enumeration of `S` by `Fin n` (with a proof `S.card = n`) lets two label sets of the same
size produce slot tensors of the same type; `enumS`, `padFun` and `toSlot` are the case
`n = S.card`, `h = rfl` (definitionally). -/

/-- Padding along the enumeration of `S` by `Fin n`. -/
private def gmPad (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (x : Fin n → Fin d)
    (l : Fin d) : Fin d :=
  if hl : l ∈ S then x ((S.orderIsoOfFin h).symm ⟨l, hl⟩) else 0

/-- The slot tensor along the enumeration of `S` by `Fin n`. -/
private def gmSlot (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (w : Ten d M) :
    STen d n n (Fin d × M) :=
  WithLp.toLp 2 (fun p => w ((gmPad S h p.1.1, gmPad S h p.1.2), p.2))

private theorem gm_emb_symm (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (l : Fin d)
    (hl : l ∈ S) : S.orderEmbOfFin h ((S.orderIsoOfFin h).symm ⟨l, hl⟩) = l := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private theorem gm_symm_emb (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (s : Fin n) :
    (S.orderIsoOfFin h).symm ⟨S.orderEmbOfFin h s, S.orderEmbOfFin_mem h s⟩ = s := by
  have e : (⟨S.orderEmbOfFin h s, S.orderEmbOfFin_mem h s⟩ : {x // x ∈ S}) =
      S.orderIsoOfFin h s :=
    Subtype.ext (Finset.coe_orderIsoOfFin_apply S h s).symm
  rw [e, OrderIso.symm_apply_apply]

private theorem gm_pad_emb (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (x : Fin n → Fin d)
    (s : Fin n) : gmPad S h x (S.orderEmbOfFin h s) = x s := by
  rw [gmPad, dif_pos (S.orderEmbOfFin_mem h s), gm_symm_emb]

private theorem gm_pad_not_mem (S : Finset (Fin d)) {n : ℕ} (h : S.card = n)
    (x : Fin n → Fin d) (l : Fin d) (hl : l ∉ S) : gmPad S h x l = 0 := by
  rw [gmPad, dif_neg hl]

private theorem gm_pad_injective (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) :
    Function.Injective (gmPad S h) := by
  intro x y hxy
  funext s
  have := congrFun hxy (S.orderEmbOfFin h s)
  rwa [gm_pad_emb, gm_pad_emb] at this

private theorem gm_pad_unpad (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (f : Fin d → Fin d)
    (hf : ∀ l, l ∉ S → f l = 0) : gmPad S h (fun s => f (S.orderEmbOfFin h s)) = f := by
  funext l
  by_cases hl : l ∈ S
  · rw [gmPad, dif_pos hl, gm_emb_symm]
  · rw [gm_pad_not_mem S h _ l hl, hf l hl]

private theorem gm_pad_update (S : Finset (Fin d)) {n : ℕ} (h : S.card = n)
    (x : Fin n → Fin d) (s : Fin n) (a : Fin d) :
    gmPad S h (Function.update x s a) =
      Function.update (gmPad S h x) (S.orderEmbOfFin h s) a := by
  funext l
  by_cases hl : l ∈ S
  · obtain ⟨t, rfl⟩ : ∃ t, S.orderEmbOfFin h t = l := ⟨_, gm_emb_symm S h l hl⟩
    rw [gm_pad_emb]
    by_cases hts : t = s
    · subst hts
      rw [Function.update_self, Function.update_self]
    · have hne : S.orderEmbOfFin h t ≠ S.orderEmbOfFin h s :=
        fun e => hts ((S.orderEmbOfFin h).injective e)
      rw [Function.update_of_ne hts, Function.update_of_ne hne, gm_pad_emb]
  · have hne : l ≠ S.orderEmbOfFin h s := fun e => hl (e ▸ S.orderEmbOfFin_mem h s)
    rw [Function.update_of_ne hne, gm_pad_not_mem S h _ l hl, gm_pad_not_mem S h _ l hl]

/-- Sums over hidden indices supported on `S` are sums over register lists for `S`. -/
private theorem gm_sum_good {β : Type*} [AddCommMonoid β] (S : Finset (Fin d)) {n : ℕ}
    (h : S.card = n) (f : Hid d → β) (hf : ∀ z, ¬ Good S z → f z = 0) :
    ∑ z, f z = ∑ x : (Fin n → Fin d) × (Fin n → Fin d), f (gmPad S h x.1, gmPad S h x.2) := by
  symm
  refine Finset.sum_of_injOn (fun x => (gmPad S h x.1, gmPad S h x.2)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    exact Prod.ext (gm_pad_injective S h (congrArg Prod.fst hxy))
      (gm_pad_injective S h (congrArg Prod.snd hxy))
  · intro x _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro z _ hz
    apply hf
    intro hg
    apply hz
    have e : (gmPad S h (fun s => z.1 (S.orderEmbOfFin h s)),
        gmPad S h (fun s => z.2 (S.orderEmbOfFin h s))) = z :=
      Prod.ext (gm_pad_unpad S h z.1 (fun l hl => (hg l hl).1))
        (gm_pad_unpad S h z.2 (fun l hl => (hg l hl).2))
    rw [← e]
    exact Set.mem_image_of_mem (fun x => (gmPad S h x.1, gmPad S h x.2))
      (Finset.mem_coe.mpr (Finset.mem_univ
        ((fun s => z.1 (S.orderEmbOfFin h s)), (fun s => z.2 (S.orderEmbOfFin h s)))))
  · intro x _
    rfl

/-- Products over `S` are products over the enumeration. -/
private theorem gm_prod_enum {β : Type*} [CommMonoid β] (S : Finset (Fin d)) {n : ℕ}
    (h : S.card = n) (g : Fin d → β) :
    ∏ l ∈ S, g l = ∏ s : Fin n, g (S.orderEmbOfFin h s) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S h]
  exact Finset.prod_map _ _ _

private theorem gm_supp {S : Finset (Fin d)} {w : Ten d M} (hw : w ∈ suppSub (M := M) S)
    (z : Idx d M) (hz : ¬ Good S z.1) : w z = 0 := by
  simp only [suppSub, Submodule.mem_iInf, LinearMap.mem_ker] at hw
  exact hw z hz

private theorem gm_contrF_apply (i j : Fin d) (z : Idx d M) (w : Ten d M) :
    contrF i j z w =
      ∑ a : Fin d, w ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2) := by
  unfold contrF
  rw [LinearMap.sum_apply]
  rfl

private theorem gm_isTL {S : Finset (Fin d)} {w : Ten d M} (hw : IsTL S w) :
    w ∈ suppSub (M := M) S ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ z : Idx d M, contrF i j z w = 0 := by
  simp only [IsTL, tlSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hw
  exact hw

private theorem gm_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K x

/-- Inner products are preserved by the slot bridge. -/
private theorem gm_inner_slot (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (w₁ w₂ : Ten d M)
    (hw : w₁ ∈ suppSub (M := M) S) :
    inner ℂ (gmSlot S h w₁) (gmSlot S h w₂) = inner ℂ w₁ w₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply,
    Fintype.sum_prod_type (α₁ := (Fin n → Fin d) × (Fin n → Fin d)) (α₂ := Fin d × M),
    Fintype.sum_prod_type (α₁ := Hid d) (α₂ := Fin d × M)]
  symm
  refine (gm_sum_good S h (fun z => ∑ c, inner ℂ (w₁ (z, c)) (w₂ (z, c))) ?_).trans ?_
  · intro z hz
    refine Finset.sum_eq_zero (fun c _ => ?_)
    rw [gm_supp hw (z, c) hz, inner_zero_left]
  · rfl

private theorem gm_norm_slot (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (w : Ten d M)
    (hw : w ∈ suppSub (M := M) S) : ‖gmSlot S h w‖ = ‖w‖ := by
  have h1 := gm_inner_slot S h w w hw
  rw [gm_inner_self, gm_inner_self] at h1
  have h2 : ‖gmSlot S h w‖ ^ 2 = ‖w‖ ^ 2 := Complex.ofReal_injective h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- Tracelessness is transported by the slot bridge. -/
private theorem gm_slotTL (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (w : Ten d M)
    (hw : IsTL S w) : SlotTL (gmSlot S h w) := by
  intro s t x c
  have hc := (gm_isTL hw).2 (S.orderEmbOfFin h s) (S.orderEmbOfFin_mem h s)
    (S.orderEmbOfFin h t) (S.orderEmbOfFin_mem h t) ((gmPad S h x.1, gmPad S h x.2), c)
  rw [gm_contrF_apply] at hc
  simp only [gmSlot, PiLp.toLp_apply, gm_pad_update]
  exact hc

/-- The bridge `Γ_S w = d^n ev(gmSlot w)` for tensors supported on `S`. -/
private theorem gm_gam_eq (S : Finset (Fin d)) {n : ℕ} (h : S.card = n) (w : Ten d M)
    (hw : w ∈ suppSub (M := M) S) (U : UG d) :
    gam S w U = ((d : ℂ) ^ n) •
      slotEv (S.orderEmbOfFin h) (S.orderEmbOfFin h) (gmSlot S h w) U := by
  subst h
  refine PiLp.ext (fun c => ?_)
  simp only [gam, slotEv, gmSlot, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [gm_sum_good S rfl]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [gm_prod_enum S rfl, ← Finset.prod_mul_distrib]
    simp only [gm_pad_emb]
  · intro z hz
    rw [gm_supp hw (z, c) hz, zero_mul]

/-- `L²` inner products of scaled functions. -/
private theorem gm_l2inner_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) (f g : UG d → E) :
    l2inner (fun U => ((d : ℂ) ^ n) • f U) (fun U => ((d : ℂ) ^ n) • g U) =
      (d : ℂ) ^ (n + n) * l2inner f g := by
  unfold l2inner
  have h : ∀ U, inner ℂ (((d : ℂ) ^ n) • f U) (((d : ℂ) ^ n) • g U) =
      (d : ℂ) ^ (n + n) * inner ℂ (f U) (g U) := by
    intro U
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, pow_add]
    congr 2
    simp
  simp_rw [h]
  exact integral_const_mul _ _

/-- The `L²` inner product of a function with itself is its squared `L²` norm. -/
private theorem gm_l2inner_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : UG d → E) : l2inner f f = ((l2sq f : ℝ) : ℂ) := by
  unfold l2inner l2sq
  simp_rw [gm_inner_self]
  exact integral_complex_ofReal

/-- Expansion of the `L²` inner product of finite sums of continuous functions. -/
private theorem gm_l2inner_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → UG d → E) (hf : ∀ i, Continuous (f i)) :
    l2inner (fun U => ∑ i ∈ s, f i U) (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, ∑ j ∈ s, l2inner (f i) (f j) := by
  have hint : ∀ i j, Integrable (fun U => inner ℂ (f i U) (f j U)) (haar d) := fun i j =>
    (Continuous.inner (𝕜 := ℂ) (hf i) (hf j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold l2inner
  simp_rw [sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hint i j)]

/-- `Σ_{c,c'} v_c v̄_{c'} F_{c'c} = ⟨v, F v⟩` in coordinates. -/
private theorem gm_sum_outer {ι : Type*} [Fintype ι] (v : ι → ℂ) (F : Matrix ι ι ℂ) :
    ∑ c, ∑ c', v c * star (v c') * F c' c = ∑ c', (∑ c, F c' c * v c) * star (v c') := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun c _ => ?_))
  ring

/-- The Haar-averaged outer product tested against `F`. -/
private theorem gm_term_A (S : Finset (Fin d)) (w : Ten d M)
    (F : Matrix (Fin d × M) (Fin d × M) ℂ) :
    ∑ c, ∑ c', (∫ U, gam S w U c * star (gam S w U c') ∂haar d) * F c' c =
      l2inner (gam S w) (gam S (visAct F w)) := by
  have hcont : ∀ c, Continuous fun U => gam S w U c := fun c =>
    (PiLp.continuous_apply 2 _ c).comp (gam_continuous S w)
  have hint : ∀ c c', Integrable (fun U => gam S w U c * star (gam S w U c') * F c' c)
      (haar d) := fun c c' =>
    (((hcont c).mul (hcont c').star).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U, inner ℂ (gam S w U) (gam S (visAct F w) U) =
      ∑ c, ∑ c', gam S w U c * star (gam S w U c') * F c' c := by
    intro U
    rw [gam_visAct, gm_sum_outer]
    simp only [PiLp.inner_apply, RCLike.inner_apply, mact, Matrix.mulVec, dotProduct,
      starRingEnd_apply]
  unfold l2inner
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun c' _ => hint c c'))]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [integral_finsetSum _ (fun c' _ => hint c c')]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [integral_mul_const]

/-- The reduced state tested against `F`. -/
private theorem gm_term_B (w : Ten d M) (F : Matrix (Fin d × M) (Fin d × M) ℂ) :
    ∑ c, ∑ c', hidTrace w c c' * F c' c = inner ℂ w (visAct F w) := by
  have e1 : ∑ c, ∑ c', hidTrace w c c' * F c' c =
      ∑ z : Hid d, ∑ c, ∑ c', w (z, c) * star (w (z, c')) * F c' c := by
    simp only [hidTrace, Finset.sum_mul]
    calc ∑ c, ∑ c', ∑ z : Hid d, w (z, c) * star (w (z, c')) * F c' c
        = ∑ c, ∑ z : Hid d, ∑ c', w (z, c) * star (w (z, c')) * F c' c :=
          Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
      _ = ∑ z : Hid d, ∑ c, ∑ c', w (z, c) * star (w (z, c')) * F c' c := Finset.sum_comm
  have e2 : inner ℂ w (visAct F w) =
      ∑ p : Idx d M, (∑ c, F p.2 c * w (p.1, c)) * star (w p) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, visAct, PiLp.toLp_apply, starRingEnd_apply]
  rw [e1, e2, Fintype.sum_prod_type (α₁ := Hid d) (α₂ := Fin d × M)]
  exact Finset.sum_congr rfl (fun z _ => gm_sum_outer (fun c => w (z, c)) F)

/-- Bridge: on tensors supported on `S`, `Γ_S w = d^k ev(toSlot w)` with both column lists
the enumeration of `S`. -/
theorem gam_eq_slotEv (S : Finset (Fin d)) (w : Ten d M) (hw : w ∈ suppSub (M := M) S)
    (U : UG d) :
    gam S w U = ((d : ℂ) ^ S.card) • slotEv (enumS S) (enumS S) (toSlot S w) U := by
  exact gm_gam_eq S rfl w hw U

/-- Bridge: norms and tracelessness. -/
theorem toSlot_props (S : Finset (Fin d)) (w : Ten d M) (hw : IsTL S w) :
    ‖toSlot S w‖ = ‖w‖ ∧ SlotTL (toSlot S w) := by
  exact ⟨gm_norm_slot S rfl w (gm_isTL hw).1, gm_slotTL S rfl w hw⟩

theorem gam_add_smul (S : Finset (Fin d)) (a : ℂ) (w₁ w₂ : Ten d M) (U : UG d) :
    gam S (a • w₁ + w₂) U = a • gam S w₁ U + gam S w₂ U := by
  refine PiLp.ext (fun c => ?_)
  simp only [gam, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

theorem gam_dependsOn (S : Finset (Fin d)) (w : Ten d M) : DependsOn S (gam S w) := by
  intro U V hUV
  refine PiLp.ext (fun c => ?_)
  simp only [gam, PiLp.toLp_apply]
  congr 1
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun l hl => ?_)
  rw [hUV l hl (z.1 l), hUV l hl (z.2 l)]

/-- `Γ_S` preserves inner products of traceless tensors up to `16k²/d`. -/
theorem gam_gram (S : Finset (Fin d)) (hS : 16 * S.card ^ 2 ≤ d) (w₁ w₂ : Ten d M)
    (h₁ : IsTL S w₁) (h₂ : IsTL S w₂) :
    ‖l2inner (gam S w₁) (gam S w₂) - inner ℂ w₁ w₂‖ ≤
      16 * (S.card : ℝ) ^ 2 / d * ‖w₁‖ * ‖w₂‖ := by
  have hs₁ := (gm_isTL h₁).1
  have hs₂ := (gm_isTL h₂).1
  have hg₁ : gam S w₁ = fun U => ((d : ℂ) ^ S.card) •
      slotEv (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl) (gmSlot S rfl w₁) U :=
    funext (gm_gam_eq S rfl w₁ hs₁)
  have hg₂ : gam S w₂ = fun U => ((d : ℂ) ^ S.card) •
      slotEv (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl) (gmSlot S rfl w₂) U :=
    funext (gm_gam_eq S rfl w₂ hs₂)
  have hN : 4 * (S.card + S.card) ^ 2 ≤ d := by
    calc 4 * (S.card + S.card) ^ 2 = 16 * S.card ^ 2 := by ring
      _ ≤ d := hS
  have key := slot_gram_inj (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)
    (S.orderEmbOfFin rfl).injective (S.orderEmbOfFin rfl).injective hN
    (gmSlot S rfl w₁) (gmSlot S rfl w₂) (gm_slotTL S rfl w₁ h₁) (gm_slotTL S rfl w₂ h₂)
  rw [gm_norm_slot S rfl w₁ hs₁, gm_norm_slot S rfl w₂ hs₂,
    gm_inner_slot S rfl w₁ w₂ hs₁] at key
  rw [hg₁, hg₂, gm_l2inner_smul]
  calc _ ≤ 4 * ((S.card + S.card : ℕ) : ℝ) ^ 2 / d * ‖w₁‖ * ‖w₂‖ := key
    _ = 16 * (S.card : ℝ) ^ 2 / d * ‖w₁‖ * ‖w₂‖ := by push_cast; ring

/-- Squared norms are preserved up to the factor `1 ± 16k²/d`. -/
theorem l2sq_gam_sub (S : Finset (Fin d)) (hS : 16 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) :
    |l2sq (gam S w) - ‖w‖ ^ 2| ≤ 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 := by
  have h := gam_gram S hS w w hw hw
  rw [gm_l2inner_self, gm_inner_self, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  calc |l2sq (gam S w) - ‖w‖ ^ 2| ≤ 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ * ‖w‖ := h
    _ = 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 := by ring

theorem l2sq_gam_le (S : Finset (Fin d)) (hS : 16 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) : l2sq (gam S w) ≤ 2 * ‖w‖ ^ 2 := by
  have h := (abs_le.mp (l2sq_gam_sub S hS w hw)).2
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hfrac : 16 * (S.card : ℝ) ^ 2 / d ≤ 1 := by
    rw [div_le_one hd]
    exact_mod_cast hS
  have hw2 : 0 ≤ ‖w‖ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hfrac hw2
  linarith

/-- Removing the encoding: the Haar average of `|Γ_S w⟩⟨Γ_S w|` is the reduced state of `w`
up to `16k²/d ‖w‖²` in trace norm. -/
theorem traceNorm_encoding (S : Finset (Fin d)) (hS : 16 * S.card ^ 2 ≤ d) (w : Ten d M)
    (hw : IsTL S w) :
    traceNorm ((Matrix.of fun c c' => ∫ U, gam S w U c * star (gam S w U c') ∂haar d) -
        hidTrace w) ≤ 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 := by
  set X := (Matrix.of fun c c' => ∫ U, gam S w U c * star (gam S w U c') ∂haar d) -
    hidTrace w with hX
  obtain ⟨F, hF⟩ := traceNorm_variational_exists_unitary_abs_trace X
  have hFF : (F : Matrix (Fin d × M) (Fin d × M) ℂ)ᴴ * (F : Matrix (Fin d × M) (Fin d × M) ℂ)
      = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp F.2
  have hw' := isTL_visAct (F : Matrix (Fin d × M) (Fin d × M) ℂ) S w hw
  have hnorm := (norm_visAct (F : Matrix (Fin d × M) (Fin d × M) ℂ) hFF w).1
  have htr : (X * (F : Matrix (Fin d × M) (Fin d × M) ℂ)).trace =
      l2inner (gam S w) (gam S (visAct (F : Matrix (Fin d × M) (Fin d × M) ℂ) w)) -
        inner ℂ w (visAct (F : Matrix (Fin d × M) (Fin d × M) ℂ) w) := by
    rw [hX, ← gm_term_A, ← gm_term_B]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib]
  have key := gam_gram S hS w _ hw hw'
  rw [← htr, hnorm] at key
  have e : traceNorm X = ‖(X * (F : Matrix (Fin d × M) (Fin d × M) ℂ)).trace‖ := hF.symm
  rw [e]
  calc _ ≤ 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ * ‖w‖ := key
    _ = 16 * (S.card : ℝ) ^ 2 / d * ‖w‖ ^ 2 := by ring

/-- The omission estimate (eq. `noise-omission`). -/
theorem l2sq_sum_omit (S : Finset (Fin d)) (hS : 16 * S.card ^ 2 ≤ d) (z : Fin d → Ten d M)
    (hz : ∀ i ∈ S, IsTL (S.erase i) (z i)) :
    l2sq (fun U => ∑ i ∈ S, gam (S.erase i) (z i) U) ≤
      (1 + 80 * (S.card : ℝ) ^ 2 / d) * ∑ i ∈ S, ‖z i‖ ^ 2 := by
  have hgc : ∀ i, Continuous (gam (S.erase i) (z i)) := fun i => gam_continuous _ _
  -- expansion of the squared norm into pair terms
  have hexp : l2sq (fun U => ∑ i ∈ S, gam (S.erase i) (z i) U) =
      ∑ i ∈ S, ∑ j ∈ S, (l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j))).re := by
    have h1 : ((l2sq (fun U => ∑ i ∈ S, gam (S.erase i) (z i) U) : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j)) := by
      rw [← gm_l2inner_self]
      exact gm_l2inner_sum S (fun i => gam (S.erase i) (z i)) hgc
    have h2 := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.re_sum] at h2
    exact h2
  -- diagonal terms
  have hdiag : ∀ i ∈ S, (l2inner (gam (S.erase i) (z i)) (gam (S.erase i) (z i))).re ≤
      (1 + 16 * (S.card : ℝ) ^ 2 / d) * ‖z i‖ ^ 2 := by
    intro i hi
    have hc : (S.erase i).card ≤ S.card := Finset.card_erase_le
    have hS' : 16 * (S.erase i).card ^ 2 ≤ d := le_trans (by gcongr) hS
    have h := l2sq_gam_sub (S.erase i) hS' (z i) (hz i hi)
    rw [gm_l2inner_self, Complex.ofReal_re]
    have hc' : ((S.erase i).card : ℝ) ≤ S.card := by exact_mod_cast hc
    have h3 : 16 * ((S.erase i).card : ℝ) ^ 2 / d * ‖z i‖ ^ 2 ≤
        16 * (S.card : ℝ) ^ 2 / d * ‖z i‖ ^ 2 := by gcongr
    have h4 := (abs_le.mp h).2
    linarith
  -- cross terms
  have hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ‖l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j))‖ ≤
        64 * (S.card : ℝ) / d * (‖z i‖ * ‖z j‖) := by
    intro i hi j hj hij
    have hci : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
    have hcj : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hj
    have hsi := (gm_isTL (hz i hi)).1
    have hsj := (gm_isTL (hz j hj)).1
    have hgi : gam (S.erase i) (z i) = fun U => ((d : ℂ) ^ (S.card - 1)) •
        slotEv ((S.erase i).orderEmbOfFin hci) ((S.erase i).orderEmbOfFin hci)
          (gmSlot (S.erase i) hci (z i)) U :=
      funext (gm_gam_eq (S.erase i) hci (z i) hsi)
    have hgj : gam (S.erase j) (z j) = fun U => ((d : ℂ) ^ (S.card - 1)) •
        slotEv ((S.erase j).orderEmbOfFin hcj) ((S.erase j).orderEmbOfFin hcj)
          (gmSlot (S.erase j) hcj (z j)) U :=
      funext (gm_gam_eq (S.erase j) hcj (z j) hsj)
    have hjmem : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
    have hbr : (S.erase i).orderEmbOfFin hci (((S.erase i).orderIsoOfFin hci).symm ⟨j, hjmem⟩)
        ∉ Set.range ((S.erase j).orderEmbOfFin hcj) := by
      rw [gm_emb_symm, Finset.range_orderEmbOfFin]
      exact Finset.notMem_erase j S
    have hN : 4 * ((S.card - 1) + (S.card - 1)) ^ 2 ≤ d := by
      have h1 : S.card - 1 ≤ S.card := Nat.sub_le _ _
      calc 4 * ((S.card - 1) + (S.card - 1)) ^ 2 ≤ 4 * (S.card + S.card) ^ 2 := by gcongr
        _ = 16 * S.card ^ 2 := by ring
        _ ≤ d := hS
    have key := slot_cross ((S.erase i).orderEmbOfFin hci) ((S.erase j).orderEmbOfFin hcj)
      ((S.erase i).orderEmbOfFin hci) ((S.erase j).orderEmbOfFin hcj)
      ((S.erase i).orderEmbOfFin hci).injective ((S.erase j).orderEmbOfFin hcj).injective
      _ hbr hN (gmSlot (S.erase i) hci (z i)) (gmSlot (S.erase j) hcj (z j))
      (gm_slotTL (S.erase i) hci (z i) (hz i hi)) (gm_slotTL (S.erase j) hcj (z j) (hz j hj))
    rw [gm_norm_slot _ hci _ hsi, gm_norm_slot _ hcj _ hsj] at key
    rw [hgi, hgj, gm_l2inner_smul]
    have hcast : (((S.card - 1) + (S.card - 1) : ℕ) : ℝ) ≤ 2 * S.card := by
      have : (S.card - 1) + (S.card - 1) ≤ 2 * S.card := by omega
      exact_mod_cast this
    have hzz : 0 ≤ ‖z i‖ * ‖z j‖ := by positivity
    calc _ ≤ 32 * (((S.card - 1) + (S.card - 1) : ℕ) : ℝ) / d * ‖z i‖ * ‖z j‖ := key
      _ = 32 * (((S.card - 1) + (S.card - 1) : ℕ) : ℝ) / d * (‖z i‖ * ‖z j‖) := by ring
      _ ≤ 32 * (2 * S.card) / d * (‖z i‖ * ‖z j‖) := by gcongr
      _ = 64 * (S.card : ℝ) / d * (‖z i‖ * ‖z j‖) := by ring
  -- one row of pair terms
  have hrow : ∀ i ∈ S, ∑ j ∈ S, (l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j))).re ≤
      (1 + 16 * (S.card : ℝ) ^ 2 / d) * ‖z i‖ ^ 2 +
        64 * (S.card : ℝ) / d * ∑ j ∈ S, ‖z i‖ * ‖z j‖ := by
    intro i hi
    have e1 : (l2inner (gam (S.erase i) (z i)) (gam (S.erase i) (z i))).re +
        ∑ j ∈ S.erase i, (l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j))).re =
        ∑ j ∈ S, (l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j))).re :=
      Finset.add_sum_erase S
        (fun j => (l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j))).re) hi
    have e2 : ‖z i‖ * ‖z i‖ + ∑ j ∈ S.erase i, ‖z i‖ * ‖z j‖ = ∑ j ∈ S, ‖z i‖ * ‖z j‖ :=
      Finset.add_sum_erase S (fun j => ‖z i‖ * ‖z j‖) hi
    have h2 : ∑ j ∈ S.erase i, (l2inner (gam (S.erase i) (z i)) (gam (S.erase j) (z j))).re ≤
        64 * (S.card : ℝ) / d * ∑ j ∈ S.erase i, ‖z i‖ * ‖z j‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      exact (Complex.re_le_norm _).trans
        (hoff i hi j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj)))
    have h3 : 0 ≤ 64 * (S.card : ℝ) / d * (‖z i‖ * ‖z i‖) := by positivity
    have e3 : 64 * (S.card : ℝ) / d * ∑ j ∈ S, ‖z i‖ * ‖z j‖ =
        64 * (S.card : ℝ) / d * (‖z i‖ * ‖z i‖) +
          64 * (S.card : ℝ) / d * ∑ j ∈ S.erase i, ‖z i‖ * ‖z j‖ := by
      rw [← e2]; ring
    have h1 := hdiag i hi
    linarith
  rw [hexp]
  have hsum1 : ∑ i ∈ S, ∑ j ∈ S, ‖z i‖ * ‖z j‖ = (∑ i ∈ S, ‖z i‖) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hcs : (∑ i ∈ S, ‖z i‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖z i‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖z i‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hk : 0 ≤ 64 * (S.card : ℝ) / d := by positivity
  have htot := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1] at htot
  have h5 := mul_le_mul_of_nonneg_left hcs hk
  calc _ ≤ _ := htot
    _ ≤ (1 + 16 * (S.card : ℝ) ^ 2 / d) * ∑ i ∈ S, ‖z i‖ ^ 2 +
          64 * (S.card : ℝ) / d * ((S.card : ℝ) * ∑ i ∈ S, ‖z i‖ ^ 2) := by linarith
    _ = (1 + 80 * (S.card : ℝ) ^ 2 / d) * ∑ i ∈ S, ‖z i‖ ^ 2 := by ring

end

end Indefinite.HM
