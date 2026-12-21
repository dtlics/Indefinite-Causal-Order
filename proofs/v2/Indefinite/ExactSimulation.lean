import Indefinite.SignForm
import Indefinite.KrausSpan
import Indefinite.Response

/-!
# Theorem 1 (Exact simulation)

*For `d ≥ 2`, no finite ordinary circuit simulates the switch exactly even with control `|+⟩` and
`A = B` a uniform mixture of two unknown unitaries.  Thus `Q₀(d) = ∞`.*

Circuits are the October model `ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)`:
finite trees of quantum instruments (with adaptive choice of the next step from the outcome),
at most `q` oracle calls along every branch (each call is to `A` or to `B`, on `Fin d` tensored
with a finite memory `M`; a branch may stop early), and a final channel.  The oracle for a Kraus family `K` is
`ICO.AllChannelDilation.oracleChannel K _` (the channel `K ⊗ id_M`) and the target is
`ICO.EmbeddingSwitchChannels.switchMap K K` (the switch with control `|+⟩`, control kept).

`exact_simulation` gives, for every finite circuit, a qubit basis `U` such that the circuit fails
on `A = B = D_U`, where `D_U` is the uniform mixture of the two unitaries `√2 · mixKraus d U j`
(`mixKraus_mem_unitaryGroup`).  `no_bounded_circuit` derives the October statement
`¬ RealizesSwitch tree` (no exact simulation on all pairs of channels), now without the October
hypothesis `Nonempty M`.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

/-- The October predicate `ICO.BoundedSwitchObstruction.RealizesSwitch`, restated verbatim
(that module is not imported, to keep the dependency closure small): the tree realizes the
switch exactly on every pair of channels. -/
def RealizesSwitch {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J],
    ∀ (U : I → CMatrix (Fin d)) (V : J → CMatrix (Fin d))
      (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1),
      (tree.channel (ICO.AllChannelDilation.oracleChannel U hU)
        (ICO.AllChannelDilation.oracleChannel V hV)).map =
        ICO.EmbeddingSwitchChannels.switchMap U V

/-- Exactness at one basis forces the reflection shape on every path, with total flip weight one.
-/
theorem shape_of_exact {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h : (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd hU))
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
            (mixKraus_complete hd hU))).map =
        ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U)) :
    ∃ α β : tree.Path → ℂ,
      (∀ π, tree.pathOp (oracleKraus d M U) π * qubitEmbed d =
        α π • reflKrausPlus d + β π • reflKrausMinus d U) ∧
      ∑ π, star (β π) * β π = 1 := by
  have hmap : (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
      (mixKraus_complete hd hU)).map = MatrixMap.ofKraus (oracleKraus d M U) :=
    oracleMap_mix M U
  rw [ICO.BudgetQueryTree.Tree.channel_map_eq_ofKraus (oracleKraus d M U) hmap hmap tree,
    switchMap_mix] at h
  have h2 := ofKraus_mul_right_eq (tree.pathOp (oracleKraus d M U))
    (fun ij : Fin 2 × Fin 2 =>
      ICO.EmbeddedSwitch.switchKraus (flipKraus d U ij.1) (flipKraus d U ij.2)) h (qubitEmbed d)
  exact kraus_two_decomposition (fun π => tree.pathOp (oracleKraus d M U) π * qubitEmbed d)
    (reflKrausPlus d) (reflKrausMinus d U) (h2.trans (switch_reflection hd hU))
    (reflKrausPlus_trace hd) (reflKrausMinus_trace hd hU) (reflKraus_orth U)

/-! ### Helper lemmas for `exact_simulation` -/

section helpers

variable {d : ℕ}

/-- Entries of the qubit embedding. -/
private lemma exactSim_qubitEmbed_apply (hd : 2 ≤ d) (t : Fin d) (a : Fin 2) :
    qubitEmbed d t a = if t = lvl hd a then 1 else 0 := by
  by_cases h : t = lvl hd a
  · subst h
    simp only [qubitEmbed, of_apply, lvl_val, ↓reduceIte]
  · have h' : (t : ℕ) ≠ (a : ℕ) := fun h' => h (Fin.ext (by rw [lvl_val]; exact h'))
    simp only [qubitEmbed, of_apply, h', ↓reduceIte, h]

/-- Right multiplication by the qubit embedding selects the columns `lvl 0, lvl 1`. -/
private lemma exactSim_mul_qubitEmbed {X : Type*} (hd : 2 ≤ d) (T : Matrix X (Fin d) ℂ)
    (x : X) (a : Fin 2) : (T * qubitEmbed d) x a = T x (lvl hd a) := by
  simp only [Matrix.mul_apply, exactSim_qubitEmbed_apply hd, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma exactSim_Zq_lvl0 (hd : 2 ≤ d) (t : Fin d) :
    Zq d t (lvl hd 0) = if t = lvl hd 0 then 1 else 0 := by
  by_cases h : t = lvl hd 0
  · subst h
    simp only [Zq, Fin.isValue, of_apply, lvl_val, Fin.coe_ofNat_eq_mod, Nat.zero_mod, and_self,
      ↓reduceIte]
  · simp only [Zq, Fin.isValue, of_apply, h, false_and, ↓reduceIte]

private lemma exactSim_Zq_lvl11 (hd : 2 ≤ d) : Zq d (lvl hd 1) (lvl hd 1) = -1 := by
  simp only [Zq, Fin.isValue, of_apply, lvl_val, Fin.coe_ofNat_eq_mod, Nat.mod_succ, one_ne_zero,
    and_false, ↓reduceIte, and_self]

/-- The vector supported on the coordinates `(c, lvl 0)`, with value `a₀` at `c = 0` and `a₁`
at `c = 1`. -/
private def exactSim_vec (hd : 2 ≤ d) (a₀ a₁ : ℂ) : Fin 2 × Fin d → ℂ :=
  fun ct => if ct.2 = lvl hd 0 then (if ct.1 = 0 then a₀ else a₁) else 0

private lemma exactSim_dot_vec (hd : 2 ≤ d) (a₀ a₁ : ℂ) (w : Fin 2 × Fin d → ℂ) :
    star (exactSim_vec hd a₀ a₁) ⬝ᵥ w = star a₀ * w (0, lvl hd 0) + star a₁ * w (1, lvl hd 0) := by
  simp only [dotProduct, Pi.star_apply, exactSim_vec, Fintype.sum_prod_type, Fin.sum_univ_two,
    apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [RCLike.star_def, Fin.isValue, one_ne_zero, ↓reduceIte]

private lemma exactSim_star_comb_dot {ι : Type*} [Fintype ι] (a b : ℂ) (v₁ v₂ w : ι → ℂ) :
    star (a • v₁ + b • v₂) ⬝ᵥ w = star a * (star v₁ ⬝ᵥ w) + star b * (star v₂ ⬝ᵥ w) := by
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Columns `0` and `1` of an operator with the reflection shape at `U = 1`. -/
private lemma exactSim_column (hd : 2 ≤ d) (T : Matrix (Fin 2 × Fin d) (Fin d) ℂ) (α β : ℂ)
    (h : T * qubitEmbed d = α • reflKrausPlus d + β • reflKrausMinus d 1) :
    T *ᵥ Pi.single (lvl hd 0) 1 =
        α • exactSim_vec hd (1 / 2) (1 / 2) + β • exactSim_vec hd (1 / 2) (-(1 / 2)) ∧
      T (0, lvl hd 1) (lvl hd 1) - T (1, lvl hd 1) (lvl hd 1) = -β := by
  have hT : ∀ x a, T x (lvl hd a) = α * reflKrausPlus d x a + β * reflKrausMinus d 1 x a := by
    intro x a
    rw [← exactSim_mul_qubitEmbed hd T x a, h]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · ext ⟨c, t⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hT (c, t) 0]
    simp only [reflKrausPlus, reflKrausMinus, ZU_one, Matrix.of_apply, exactSim_mul_qubitEmbed hd,
      exactSim_qubitEmbed_apply hd, exactSim_Zq_lvl0 hd, exactSim_vec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · rw [hT, hT]
    simp only [reflKrausPlus, reflKrausMinus, ZU_one, Matrix.of_apply, exactSim_mul_qubitEmbed hd,
      exactSim_qubitEmbed_apply hd, exactSim_Zq_lvl11 hd, Fin.isValue, one_ne_zero, ↓reduceIte]
    ring

/-- The two contractions of a derivative column against the column-`0` vectors. -/
private lemma exactSim_pair (hd : 2 ≤ d) (D : Matrix (Fin 2 × Fin d) (Fin d) ℂ) (Δ : ℂ)
    (h0 : D (0, lvl hd 0) (lvl hd 1) = Δ) (h1 : D (1, lvl hd 0) (lvl hd 1) = -Δ) :
    star (exactSim_vec hd (1 / 2) (1 / 2)) ⬝ᵥ (D *ᵥ Pi.single (lvl hd 1) 1) = 0 ∧
      star (exactSim_vec hd (1 / 2) (-(1 / 2))) ⬝ᵥ (D *ᵥ Pi.single (lvl hd 1) 1) = Δ := by
  rw [exactSim_dot_vec, exactSim_dot_vec, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, h0, h1]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp only [one_div, star_inv₀, star_ofNat]
  rw [star_neg, hs]
  constructor <;> ring

/-- The final algebra: the core identity, the shape at `U = 1` and the equal responses are
incompatible. -/
private lemma exactSim_contradiction {H : Type} [Fintype H] [DecidableEq H] {q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree H (Fin 2 × Fin d) q (Fin d))
    (P Du Dw : tree.Path → Matrix (Fin 2 × Fin d) (Fin d) ℂ) (α β : tree.Path → ℂ)
    (hshape : ∀ π, P π * qubitEmbed d = α π • reflKrausPlus d + β π • reflKrausMinus d 1)
    (hβ : ∑ π, star (β π) * β π = 1)
    (hx : ∀ π, Du π (0, lvl hd 0) (lvl hd 1) =
        P π (0, lvl hd 1) (lvl hd 1) - P π (1, lvl hd 1) (lvl hd 1) ∧
      Du π (1, lvl hd 0) (lvl hd 1) =
        -(P π (0, lvl hd 1) (lvl hd 1) - P π (1, lvl hd 1) (lvl hd 1)))
    (hy : ∀ π, Dw π (0, lvl hd 0) (lvl hd 1) =
        P π (0, lvl hd 1) (lvl hd 1) - P π (1, lvl hd 1) (lvl hd 1) ∧
      Dw π (1, lvl hd 0) (lvl hd 1) =
        -(P π (0, lvl hd 1) (lvl hd 1) - P π (1, lvl hd 1) (lvl hd 1)))
    (hcore : tree.twistForm (fun π => P π *ᵥ Pi.single (lvl hd 0) 1)
        (fun π => Dw π *ᵥ Pi.single (lvl hd 1) 1) =
      ∑ π, star (P π *ᵥ Pi.single (lvl hd 0) 1) ⬝ᵥ (Du π *ᵥ Pi.single (lvl hd 1) 1)) :
    False := by
  have hcol := fun π => exactSim_column hd (P π) (α π) (β π) (hshape π)
  have hu : ∀ π, star (exactSim_vec hd (1 / 2) (1 / 2)) ⬝ᵥ (Du π *ᵥ Pi.single (lvl hd 1) 1) = 0 ∧
      star (exactSim_vec hd (1 / 2) (-(1 / 2))) ⬝ᵥ (Du π *ᵥ Pi.single (lvl hd 1) 1) = -β π :=
    fun π => exactSim_pair hd (Du π) (-β π) ((hx π).1.trans (hcol π).2)
      ((hx π).2.trans (by rw [(hcol π).2]))
  have hw : ∀ π, star (exactSim_vec hd (1 / 2) (1 / 2)) ⬝ᵥ (Dw π *ᵥ Pi.single (lvl hd 1) 1) = 0 ∧
      star (exactSim_vec hd (1 / 2) (-(1 / 2))) ⬝ᵥ (Dw π *ᵥ Pi.single (lvl hd 1) 1) = -β π :=
    fun π => exactSim_pair hd (Dw π) (-β π) ((hy π).1.trans (hcol π).2)
      ((hy π).2.trans (by rw [(hcol π).2]))
  have hR : ∑ π, star (P π *ᵥ Pi.single (lvl hd 0) 1) ⬝ᵥ (Du π *ᵥ Pi.single (lvl hd 1) 1) =
      -1 := by
    have hπ : ∀ π, star (P π *ᵥ Pi.single (lvl hd 0) 1) ⬝ᵥ (Du π *ᵥ Pi.single (lvl hd 1) 1) =
        -(star (β π) * β π) := by
      intro π
      rw [(hcol π).1, exactSim_star_comb_dot, (hu π).1, (hu π).2]
      ring
    rw [Finset.sum_congr rfl fun π _ => hπ π, Finset.sum_neg_distrib, hβ]
  have hL : tree.twistForm (fun π => P π *ᵥ Pi.single (lvl hd 0) 1)
      (fun π => Dw π *ᵥ Pi.single (lvl hd 1) 1) =
      -tree.twistForm (W := Unit) (fun π _ => β π) (fun π _ => β π) := by
    have hfun : (fun π => P π *ᵥ Pi.single (lvl hd 0) 1) = fun π =>
        α π • exactSim_vec hd (1 / 2) (1 / 2) + β π • exactSim_vec hd (1 / 2) (-(1 / 2)) :=
      funext fun π => (hcol π).1
    have hg0 : (fun (π : tree.Path) (_ : Unit) =>
        star (exactSim_vec hd (1 / 2) (1 / 2)) ⬝ᵥ (Dw π *ᵥ Pi.single (lvl hd 1) 1)) =
        fun _ => 0 := by
      funext π u
      exact (hw π).1
    have hg1 : (fun (π : tree.Path) (_ : Unit) =>
        star (exactSim_vec hd (1 / 2) (-(1 / 2))) ⬝ᵥ (Dw π *ᵥ Pi.single (lvl hd 1) 1)) =
        fun π => (-1 : ℂ) • fun (_ : Unit) => β π := by
      funext π u
      rw [(hw π).2]
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    rw [hfun, ICO.BudgetQueryTree.Tree.twistForm_add_left,
      ICO.BudgetQueryTree.Tree.twistForm_scalarize tree α,
      ICO.BudgetQueryTree.Tree.twistForm_scalarize tree β, hg0, hg1,
      ICO.BudgetQueryTree.Tree.twistForm_zero_right,
      ICO.BudgetQueryTree.Tree.twistForm_smul_right]
    ring
  have hJ : tree.twistForm (W := Unit) (fun π _ => β π) (fun π _ => β π) = 1 := by
    have h := hcore
    rw [hL, hR] at h
    exact neg_inj.mp h
  have hanti := ICO.BudgetQueryTree.Tree.twistForm_antisymm tree (W := Unit)
    (fun π _ => β π) (fun π _ => β π)
  rw [hJ, star_one] at hanti
  have h2 : (2 : ℂ) = 0 := by linear_combination hanti
  exact two_ne_zero h2

end helpers

/-- Exactness at every basis gives the reflection shape of every path operator at every basis. -/
private lemma exactSim_shape {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (hex : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd U.2))
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
            (mixKraus_complete hd U.2))).map =
        ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U))
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (π : tree.Path) :
    ReflShape d U (tree.pathOp (oracleKraus d M U) π) := by
  obtain ⟨α, β, h, -⟩ := shape_of_exact hd tree hU (hex ⟨U, hU⟩)
  exact ⟨α π, β π, h π⟩

/-- Equal response along the real direction. -/
private lemma exactSim_response_x {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (hshape : ∀ (t : ℝ) (π : tree.Path),
      ReflShape d (qubitCurve Gx t) (tree.pathOp (oracleKraus d M (qubitCurve Gx t)) π))
    (π : tree.Path) :
    tree.pathDeriv (oracleKraus d M 1) (fun _ => Zq d ⊗ₖ (1 : CMatrix M)) π
        (0, lvl hd 0) (lvl hd 1) =
        tree.pathOp (oracleKraus d M 1) π (0, lvl hd 1) (lvl hd 1) -
          tree.pathOp (oracleKraus d M 1) π (1, lvl hd 1) (lvl hd 1) ∧
      tree.pathDeriv (oracleKraus d M 1) (fun _ => Zq d ⊗ₖ (1 : CMatrix M)) π
          (1, lvl hd 0) (lvl hd 1) =
        -(tree.pathOp (oracleKraus d M 1) π (0, lvl hd 1) (lvl hd 1) -
          tree.pathOp (oracleKraus d M 1) π (1, lvl hd 1) (lvl hd 1)) := by
  have hT := ICO.BudgetQueryTree.Tree.hasMatDerivAt_pathOp
    (fun s => oracleKraus d M (qubitCurve Gx s)) (fun _ => Zq d ⊗ₖ (1 : CMatrix M)) 0
    (fun j => oracleKraus_hasMatDerivAt_x M hd j) tree π
  have h := response_x hd (fun t => tree.pathOp (oracleKraus d M (qubitCurve Gx t)) π) _ hT
    (fun t => hshape t π)
  simpa only [qubitCurve_zero] using h

/-- Equal response along the imaginary direction. -/
private lemma exactSim_response_y {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (hshape : ∀ (t : ℝ) (π : tree.Path),
      ReflShape d (qubitCurve Gy t) (tree.pathOp (oracleKraus d M (qubitCurve Gy t)) π))
    (π : tree.Path) :
    tree.pathDeriv (oracleKraus d M 1)
          ![Zq d ⊗ₖ (1 : CMatrix M), -(Zq d ⊗ₖ (1 : CMatrix M))] π (0, lvl hd 0) (lvl hd 1) =
        tree.pathOp (oracleKraus d M 1) π (0, lvl hd 1) (lvl hd 1) -
          tree.pathOp (oracleKraus d M 1) π (1, lvl hd 1) (lvl hd 1) ∧
      tree.pathDeriv (oracleKraus d M 1)
          ![Zq d ⊗ₖ (1 : CMatrix M), -(Zq d ⊗ₖ (1 : CMatrix M))] π (1, lvl hd 0) (lvl hd 1) =
        -(tree.pathOp (oracleKraus d M 1) π (0, lvl hd 1) (lvl hd 1) -
          tree.pathOp (oracleKraus d M 1) π (1, lvl hd 1) (lvl hd 1)) := by
  have hT := ICO.BudgetQueryTree.Tree.hasMatDerivAt_pathOp
    (fun s => oracleKraus d M (qubitCurve Gy s))
    (fun j => Complex.I • ![Zq d ⊗ₖ (1 : CMatrix M), -(Zq d ⊗ₖ (1 : CMatrix M))] j) 0
    (fun j => oracleKraus_hasMatDerivAt_y M hd j) tree π
  rw [ICO.BudgetQueryTree.Tree.pathDeriv_smul] at hT
  have h := response_y hd (fun t => tree.pathOp (oracleKraus d M (qubitCurve Gy t)) π) _ hT
    (fun t => hshape t π)
  simpa only [qubitCurve_zero] using h

/-- **Theorem 1 (Exact simulation).**  Every finite circuit fails, for some unknown qubit basis
`U`, to simulate exactly the switch of `D_U` with itself. -/
theorem exact_simulation {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd U.2))
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
            (mixKraus_complete hd U.2))).map ≠
        ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U) := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := one_mem _
  obtain ⟨α, β, hαβ, hβ⟩ := shape_of_exact hd tree h1 (hcon ⟨1, h1⟩)
  have hx := exactSim_response_x hd tree
    (fun t π => exactSim_shape hd tree hcon (qubitCurve_Gx_mem_unitaryGroup t) π)
  have hy := exactSim_response_y hd tree
    (fun t π => exactSim_shape hd tree hcon (qubitCurve_Gy_mem_unitaryGroup t) π)
  exact exactSim_contradiction hd tree (tree.pathOp (oracleKraus d M 1))
    (tree.pathDeriv (oracleKraus d M 1) (fun _ => Zq d ⊗ₖ (1 : CMatrix M)))
    (tree.pathDeriv (oracleKraus d M 1)
      ![Zq d ⊗ₖ (1 : CMatrix M), -(Zq d ⊗ₖ (1 : CMatrix M))])
    α β hαβ hβ hx hy
    (ICO.BudgetQueryTree.Tree.twistForm_core (oracleKraus d M 1) (oracleKraus_one_h01 M)
      (oracleKraus_one_h10 M) (oracleKraus_complete M hd h1) (Zq d ⊗ₖ (1 : CMatrix M)) tree
      (Pi.single (lvl hd 0) 1) (Pi.single (lvl hd 1) 1))

/-- `Q₀(d) = ∞`: no finite circuit realizes the switch exactly on all pairs of channels.  This is
the October `ICO.BoundedSwitchObstruction.no_bounded_circuit` without `[Nonempty M]`. -/
theorem no_bounded_circuit {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    ¬ RealizesSwitch tree := by
  intro h
  obtain ⟨U, hU⟩ := exact_simulation hd tree
  exact hU (h (Fin 2) (Fin 2) _ _ _ _)

end
end Indefinite
