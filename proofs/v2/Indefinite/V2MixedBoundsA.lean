import Indefinite.V2Interface
import Indefinite.V2ActiveBoxes
import Indefinite.V2Reduction
import Indefinite.LCBackward
import Indefinite.TCInterfaces
import Indefinite.TCCompileA

/-!
# Stinespring Protocol Pullback for v2 Lemma 8 (`V2MixedBoundsA`)

Generic Stinespring slot-gadget pullback (`CoherentGadget`, `wrapProtocol`, `postComposeProtocol`,
`bypassProtocol`, `pullbackBackwardData`) turning a `TC.CenteredTestInstance` on an auxiliary
wrapped protocol `P'` (evaluated on the old family `oldFam`) into a `TC.CenteredTestInstance` on
the original compiled protocol `Ckt` (evaluated on the mixed-unitary wrapped family `newFam`),
preserving `mean`, `normD`, and `normM` identically.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.V2

noncomputable section

/-! ## Section 1: Coherent 1-call Stinespring slot gadgets -/

section CoherentGadget

/-- A fixed (`θ`-independent) coherent 1-call Stinespring slot gadget on `Fin D`:
an isometric encoder `E : Matrix (Fin D × Tag) (Fin D) ℂ` (`Eᴴ * E = 1`) and a complete Kraus
decoder `D_op : Anc → Matrix (Fin D) (Fin D × Tag) ℂ` (`∑ a, (D_op a)ᴴ * D_op a = 1`). -/
structure CoherentGadget (D : ℕ) where
  Tag : Type
  Anc : Type
  [fTag : Fintype Tag]
  [dTag : DecidableEq Tag]
  [fAnc : Fintype Anc]
  [dAnc : DecidableEq Anc]
  E : Matrix (Fin D × Tag) (Fin D) ℂ
  D_op : Anc → Matrix (Fin D) (Fin D × Tag) ℂ
  E_iso : Eᴴ * E = 1
  D_complete : ∑ a, (D_op a)ᴴ * D_op a = 1

attribute [instance] CoherentGadget.fTag CoherentGadget.dTag CoherentGadget.fAnc CoherentGadget.dAnc

namespace CoherentGadget

variable {D : ℕ} (G : CoherentGadget D)

/-- The trivial identity gadget on `Fin D`. -/
def id (D : ℕ) : CoherentGadget D where
  Tag := Unit
  Anc := Unit
  E := Matrix.of fun p x => if p.1 = x then 1 else 0
  D_op := fun _ => Matrix.of fun y p => if y = p.1 then 1 else 0
  E_iso := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fintype.sum_unique]
    rw [Finset.sum_eq_single x]
    · by_cases h : x = y <;> simp [h]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  D_complete := by
    ext ⟨x₁, ⟨⟩⟩ ⟨x₂, ⟨⟩⟩
    simp only [Fintype.sum_unique, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, and_true]
    rw [Finset.sum_eq_single x₁]
    · by_cases h : x₁ = x₂ <;> simp [h]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ x₁) h

/-- Stinespring isometry of the decoder `D_op` (`Fin D × Tag → Fin D × Anc`). -/
def stineD : Matrix (Fin D × G.Anc) (Fin D × G.Tag) ℂ :=
  TC.stine G.D_op

theorem stineD_iso : G.stineDᴴ * G.stineD = 1 :=
  TC.stine_isometry G.D_complete

/-- Wrapped Kraus family `(l, a) ↦ D_op a * (K l ⊗ₖ 1_Tag) * E`. -/
def wrapKraus {L : Type} (K : L → CMatrix (Fin D)) : L × G.Anc → CMatrix (Fin D) :=
  fun la => G.D_op la.2 * (K la.1 ⊗ₖ (1 : CMatrix G.Tag)) * G.E

theorem wrapKraus_complete {L : Type} [Fintype L] (K : L → CMatrix (Fin D))
    (hK : ∑ l, (K l)ᴴ * K l = 1) :
    ∑ la : L × G.Anc, (G.wrapKraus K la)ᴴ * G.wrapKraus K la = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ l : L, ∑ a : G.Anc, (G.wrapKraus K (l, a))ᴴ * G.wrapKraus K (l, a) =
      G.Eᴴ * (((K l)ᴴ * K l) ⊗ₖ (1 : CMatrix G.Tag)) * G.E := by
    intro l
    have hterm : ∀ a : G.Anc, (G.wrapKraus K (l, a))ᴴ * G.wrapKraus K (l, a) =
        G.Eᴴ * (K l ⊗ₖ (1 : CMatrix G.Tag))ᴴ * ((G.D_op a)ᴴ * G.D_op a) *
          (K l ⊗ₖ (1 : CMatrix G.Tag)) * G.E := by
      intro a
      simp only [wrapKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, G.D_complete, Matrix.mul_one,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [Matrix.mul_assoc G.Eᴴ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp_rw [hinner]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hsum : ∑ l : L, ((K l)ᴴ * K l) ⊗ₖ (1 : CMatrix G.Tag) = 1 := by
    ext ⟨x₁, t₁⟩ ⟨x₂, t₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
      ← Finset.sum_mul]
    have hpt := congrFun (congrFun hK x₁) x₂
    simp only [Matrix.sum_apply, Matrix.one_apply] at hpt
    rw [hpt]
    by_cases hx : x₁ = x₂ <;> by_cases ht : t₁ = t₂ <;> simp [hx, ht]
  rw [hsum, Matrix.mul_one, G.E_iso]

/-- Wrapped Stinespring isometry `Fin D → Fin D × (L × Anc)`. -/
def wrapIso {L : Type} (V : Matrix (Fin D × L) (Fin D) ℂ) :
    Matrix (Fin D × (L × G.Anc)) (Fin D) ℂ :=
  TC.stine (G.wrapKraus (TC.krausOf V))

theorem krausOf_wrapIso {L : Type} (V : Matrix (Fin D × L) (Fin D) ℂ) :
    TC.krausOf (G.wrapIso V) = G.wrapKraus (TC.krausOf V) :=
  TC.krausOf_stine _

theorem wrapIso_isometry {L : Type} [Fintype L] (V : Matrix (Fin D × L) (Fin D) ℂ)
    (hV : Vᴴ * V = 1) : (G.wrapIso V)ᴴ * G.wrapIso V = 1 :=
  TC.stine_isometry (G.wrapKraus_complete (TC.krausOf V) (TC.krausOf_complete hV))

theorem wrapIso_map {L : Type} [Fintype L] (V : Matrix (Fin D × L) (Fin D) ℂ) (X : CMatrix (Fin D)) :
    MatrixMap.ofKraus (TC.krausOf (G.wrapIso V)) X =
      MatrixMap.ofKraus G.D_op
        (MatrixMap.kron (MatrixMap.ofKraus (TC.krausOf V)) (Channel.idChannel G.Tag).map
          (G.E * X * G.Eᴴ)) := by
  rw [krausOf_wrapIso, TC.ofKraus_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rw [TC.ofKraus_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hkron : MatrixMap.kron (MatrixMap.ofKraus (TC.krausOf V)) (Channel.idChannel G.Tag).map
      (G.E * X * G.Eᴴ) =
      ∑ l : L, (TC.krausOf V l ⊗ₖ (1 : CMatrix G.Tag)) * (G.E * X * G.Eᴴ) *
        (TC.krausOf V l ⊗ₖ (1 : CMatrix G.Tag))ᴴ := by
    have h1 : (Channel.idChannel G.Tag).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix G.Tag)) := rfl
    rw [h1, TC.kron_ofKraus]
    rw [TC.ofKraus_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_unique]
  rw [hkron, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [wrapKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem wrapIso_apply {L : Type} (V : Matrix (Fin D × L) (Fin D) ℂ)
    (y : Fin D) (l : L) (a : G.Anc) (x : Fin D) :
    G.wrapIso V (y, (l, a)) x =
      ∑ z : Fin D, ∑ t : G.Tag, ∑ w : Fin D,
        G.D_op a y (z, t) * V (z, l) w * G.E (w, t) x := by
  simp only [wrapIso, TC.stine_apply, wrapKraus, TC.krausOf_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h1 : ∀ z : Fin D, ∀ t : G.Tag,
      (∑ w : Fin D, ∑ t' : G.Tag, G.D_op a y (w, t') *
        (V (w, l) z * if t' = t then 1 else 0)) * G.E (z, t) x =
      ∑ w : Fin D, G.D_op a y (w, t) * V (w, l) z * G.E (z, t) x := by
    intro z t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single t]
    · simp [mul_assoc]
    · intro t' _ ht'; simp [ht']
    · intro h; exact absurd (Finset.mem_univ t) h
  simp_rw [h1]
  have hswap1 : ∀ (f : Fin D → G.Tag → Fin D → ℂ),
      ∑ z : Fin D, ∑ t : G.Tag, ∑ w : Fin D, f w t z =
      ∑ z : Fin D, ∑ t : G.Tag, ∑ w : Fin D, f z t w := by
    intro f
    rw [Finset.sum_comm]
    trans ∑ t : G.Tag, ∑ w : Fin D, ∑ z : Fin D, f w t z
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  exact hswap1 (fun z t w => G.D_op a y (z, t) * V (z, l) w * G.E (w, t) x)

theorem continuous_wrapIso {L : Type} {Θ : Type*} [TopologicalSpace Θ]
    {V : Θ → Matrix (Fin D × L) (Fin D) ℂ} (hV : Continuous V) :
    Continuous fun θ => G.wrapIso (V θ) := by
  refine continuous_pi fun ⟨y, l, a⟩ => continuous_pi fun x => ?_
  have heq : (fun θ => G.wrapIso (V θ) (y, (l, a)) x) =
      fun θ => ∑ z : Fin D, ∑ t : G.Tag, ∑ w : Fin D,
        G.D_op a y (z, t) * V θ (z, l) w * G.E (w, t) x :=
    funext fun θ => G.wrapIso_apply (V θ) y l a x
  rw [heq]
  refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun t _ =>
    continuous_finsetSum _ fun w _ => ?_
  exact (continuous_const.mul ((continuous_apply w).comp
    ((continuous_apply (z, l)).comp hV))).mul continuous_const

theorem wrapIso_hasDerivAt {L : Type} {V : ℝ → Matrix (Fin D × L) (Fin D) ℂ}
    {dV : Matrix (Fin D × L) (Fin D) ℂ}
    (hV : ∀ p y, HasDerivAt (fun s => V s p y) (dV p y) 0) :
    ∀ p y, HasDerivAt (fun s => G.wrapIso (V s) p y) (G.wrapIso dV p y) 0 := by
  rintro ⟨y, l, a⟩ x
  have heq : (fun s => G.wrapIso (V s) (y, (l, a)) x) =
      fun s => ∑ z : Fin D, ∑ t : G.Tag, ∑ w : Fin D,
        G.D_op a y (z, t) * V s (z, l) w * G.E (w, t) x :=
    funext fun s => G.wrapIso_apply (V s) y l a x
  rw [heq, G.wrapIso_apply dV y l a x]
  refine HasDerivAt.fun_sum fun z _ => HasDerivAt.fun_sum fun t _ => HasDerivAt.fun_sum fun w _ => ?_
  exact ((hV (z, l) w).const_mul (G.D_op a y (z, t))).mul_const (G.E (w, t) x)

theorem wrapIso_conjTranspose_mul_eq_zero {L : Type} [Fintype L]
    (V dV : Matrix (Fin D × L) (Fin D) ℂ) (h0 : Vᴴ * dV = 0) :
    (G.wrapIso V)ᴴ * G.wrapIso dV = 0 := by
  have hsum : ∑ l : L, (TC.krausOf V l)ᴴ * TC.krausOf dV l = 0 := by
    ext x y
    have hpt := congrFun (congrFun h0 x) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Fintype.sum_prod_type] at hpt
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, TC.krausOf_apply,
      Matrix.zero_apply]
    rw [Finset.sum_comm]
    exact hpt
  have h1 : (G.wrapIso V)ᴴ * G.wrapIso dV =
      ∑ la : L × G.Anc, (G.wrapKraus (TC.krausOf V) la)ᴴ * G.wrapKraus (TC.krausOf dV) la := by
    ext x y
    simp only [wrapIso, TC.stine_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [h1, Fintype.sum_prod_type]
  have hinner : ∀ l : L, ∑ a : G.Anc,
      (G.wrapKraus (TC.krausOf V) (l, a))ᴴ * G.wrapKraus (TC.krausOf dV) (l, a) =
      G.Eᴴ * (((TC.krausOf V l)ᴴ * TC.krausOf dV l) ⊗ₖ (1 : CMatrix G.Tag)) * G.E := by
    intro l
    have hterm : ∀ a : G.Anc,
        (G.wrapKraus (TC.krausOf V) (l, a))ᴴ * G.wrapKraus (TC.krausOf dV) (l, a) =
        G.Eᴴ * (TC.krausOf V l ⊗ₖ (1 : CMatrix G.Tag))ᴴ * ((G.D_op a)ᴴ * G.D_op a) *
          (TC.krausOf dV l ⊗ₖ (1 : CMatrix G.Tag)) * G.E := by
      intro a
      simp only [wrapKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, G.D_complete, Matrix.mul_one,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [Matrix.mul_assoc G.Eᴴ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp_rw [hinner]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hsum0 : ∑ l : L, ((TC.krausOf V l)ᴴ * TC.krausOf dV l) ⊗ₖ (1 : CMatrix G.Tag) = 0 := by
    ext ⟨x₁, t₁⟩ ⟨x₂, t₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, ← Finset.sum_mul]
    have hpt := congrFun (congrFun hsum x₁) x₂
    simp only [Matrix.sum_apply, Matrix.zero_apply] at hpt
    rw [hpt, zero_mul]
  rw [hsum0, Matrix.mul_zero, Matrix.zero_mul]

/-- Wrap a `LC.Family D` by two coherent gadgets `GA` (for box A) and `GB` (for box B). -/
def wrapFamily (GA GB : CoherentGadget D) (fam : LC.Family D) : LC.Family D where
  Θ := fam.Θ
  μ := fam.μ
  prob := fam.prob
  LA := fam.LA × GA.Anc
  LB := fam.LB × GB.Anc
  VA θ := GA.wrapIso (fam.VA θ)
  VB θ := GB.wrapIso (fam.VB θ)
  isoA θ := GA.wrapIso_isometry (fam.VA θ) (fam.isoA θ)
  isoB θ := GB.wrapIso_isometry (fam.VB θ) (fam.isoB θ)
  contA := GA.continuous_wrapIso fam.contA
  contB := GB.continuous_wrapIso fam.contB

end CoherentGadget

end CoherentGadget

/-! ## Section 2: Environment pullback and `BackwardData` pullback -/

section PullbackTest

variable {L : ℕ} {R LA LB AncA AncB : Type}

/-- Project a wrapped label `(LA × AncA) ⊕ (LB × AncB)` to the base label `LA ⊕ LB`. -/
def projLab : (LA × AncA) ⊕ (LB × AncB) → LA ⊕ LB
  | Sum.inl (l, _) => Sum.inl l
  | Sum.inr (l, _) => Sum.inr l

/-- Extract the gadget ancilla label `(LA × AncA) ⊕ (LB × AncB) → AncA ⊕ AncB`. -/
def ancLab : (LA × AncA) ⊕ (LB × AncB) → AncA ⊕ AncB
  | Sum.inl (_, a) => Sum.inl a
  | Sum.inr (_, a) => Sum.inr a

theorem lab_eq_iff (x y : (LA × AncA) ⊕ (LB × AncB)) :
    x = y ↔ projLab x = projLab y ∧ ancLab x = ancLab y := by
  cases x <;> cases y <;> simp [projLab, ancLab, Prod.ext_iff]

/-- Slot-by-slot projection of a wrapped environment to the base environment. -/
def projEnv (κ : TC.Env L ((LA × AncA) ⊕ (LB × AncB))) : TC.Env L (LA ⊕ LB) :=
  fun j => (κ j).map projLab

/-- Slot-by-slot ancilla extraction of a wrapped environment. -/
def ancEnv (κ : TC.Env L ((LA × AncA) ⊕ (LB × AncB))) : TC.Env L (AncA ⊕ AncB) :=
  fun j => (κ j).map ancLab

theorem env_eq_iff (κ κ' : TC.Env L ((LA × AncA) ⊕ (LB × AncB))) :
    κ = κ' ↔ projEnv κ = projEnv κ' ∧ ancEnv κ = ancEnv κ' := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hp, ha⟩
    funext j
    have hpj := congrFun hp j
    have haj := congrFun ha j
    cases h1 : κ j <;> cases h2 : κ' j <;> simp [projEnv, ancEnv, h1, h2] at hpj haj ⊢
    exact (lab_eq_iff _ _).mpr ⟨hpj, haj⟩

theorem projEnv_cutEnv (t : ℕ) (κ : TC.Env L ((LA × AncA) ⊕ (LB × AncB))) :
    projEnv (LC.cutEnv t κ) = LC.cutEnv t (projEnv κ) := by
  funext j
  simp only [projEnv, LC.cutEnv]
  split_ifs <;> rfl

theorem ancEnv_cutEnv (t : ℕ) (κ : TC.Env L ((LA × AncA) ⊕ (LB × AncB))) :
    ancEnv (LC.cutEnv t κ) = LC.cutEnv t (ancEnv κ) := by
  funext j
  simp only [ancEnv, LC.cutEnv]
  split_ifs <;> rfl

/-- Pull back a test operator `X` on `R × Env L (LA ⊕ LB)` to `R × Env L ((LA × AncA) ⊕ (LB × AncB))`
by acting as `X` on the base environment and as the identity on the gadget ancillas. -/
def pullbackTest [DecidableEq AncA] [DecidableEq AncB]
    (X : CMatrix (R × TC.Env L (LA ⊕ LB))) :
    CMatrix (R × TC.Env L ((LA × AncA) ⊕ (LB × AncB))) :=
  Matrix.of fun p q =>
    if ancEnv p.2 = ancEnv q.2 then X (p.1, projEnv p.2) (q.1, projEnv q.2) else 0

theorem pullbackTest_isHermitian [DecidableEq AncA] [DecidableEq AncB]
    {X : CMatrix (R × TC.Env L (LA ⊕ LB))} (hX : X.IsHermitian) :
    (pullbackTest (AncA := AncA) (AncB := AncB) X).IsHermitian := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  simp only [Matrix.conjTranspose_apply, pullbackTest, Matrix.of_apply]
  by_cases ha : ancEnv κ' = ancEnv κ
  · rw [if_pos ha, if_pos ha.symm]
    exact congrFun (congrFun hX.eq (r, projEnv κ)) (r', projEnv κ')
  · rw [if_neg ha, if_neg (Ne.symm ha), star_zero]

theorem pullbackTest_zero [DecidableEq AncA] [DecidableEq AncB] :
    pullbackTest (R := R) (L := L) (LA := LA) (LB := LB) (AncA := AncA) (AncB := AncB)
      (0 : CMatrix (R × TC.Env L (LA ⊕ LB))) = 0 := by
  ext p q; simp [pullbackTest]

theorem pullbackTest_add [DecidableEq AncA] [DecidableEq AncB]
    (X Y : CMatrix (R × TC.Env L (LA ⊕ LB))) :
    pullbackTest (AncA := AncA) (AncB := AncB) (X + Y) =
      pullbackTest X + pullbackTest Y := by
  ext p q
  simp only [pullbackTest, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem pullbackTest_sum [DecidableEq AncA] [DecidableEq AncB] {ι : Type*} (s : Finset ι)
    (f : ι → CMatrix (R × TC.Env L (LA ⊕ LB))) :
    pullbackTest (AncA := AncA) (AncB := AncB) (∑ i ∈ s, f i) =
      ∑ i ∈ s, pullbackTest (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pullbackTest_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pullbackTest_add, ih]

theorem continuous_pullbackTest [DecidableEq AncA] [DecidableEq AncB]
    {Θ : Type*} [TopologicalSpace Θ]
    {f : Θ → CMatrix (R × TC.Env L (LA ⊕ LB))} (hf : Continuous f) :
    Continuous fun θ => pullbackTest (AncA := AncA) (AncB := AncB) (f θ) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  simp only [pullbackTest, Matrix.of_apply]
  split_ifs
  · exact (continuous_apply (q.1, projEnv q.2)).comp
      ((continuous_apply (p.1, projEnv p.2)).comp hf)
  · exact continuous_const

theorem pullbackTest_suppLE [DecidableEq LA] [DecidableEq LB] [DecidableEq AncA] [DecidableEq AncB]
    {t : ℕ} {X : CMatrix (R × TC.Env L (LA ⊕ LB))} (hX : LC.SuppLE t X) :
    LC.SuppLE t (pullbackTest (AncA := AncA) (AncB := AncB) X) := by
  intro r r' κ κ'
  simp only [pullbackTest, Matrix.of_apply, projEnv_cutEnv, ancEnv_cutEnv]
  by_cases htail : ∀ j : Fin L, t + 1 ≤ (j : ℕ) → κ j = κ' j
  · rw [if_pos htail]
    have hanc : ancEnv κ = ancEnv κ' ↔ LC.cutEnv (t + 1) (ancEnv κ) = LC.cutEnv (t + 1) (ancEnv κ') := by
      constructor
      · intro h; rw [h]
      · intro h
        funext j
        by_cases hj : (j : ℕ) < t + 1
        · have := congrFun h j
          simpa [LC.cutEnv, hj] using this
        · have := htail j (by omega)
          simp [ancEnv, this]
    by_cases ha : ancEnv κ = ancEnv κ'
    · rw [if_pos ha, if_pos (hanc.mp ha)]
      have hproj := hX r r' (projEnv κ) (projEnv κ')
      rw [if_pos (fun j hj => by simp [projEnv, htail j hj])] at hproj
      exact hproj
    · rw [if_neg ha, if_neg (fun h => ha (hanc.mpr h))]
  · rw [if_neg htail]
    push Not at htail
    obtain ⟨j, hj, hne⟩ := htail
    by_cases ha : ancEnv κ = ancEnv κ'
    · rw [if_pos ha]
      have hproj_ne : projEnv κ j ≠ projEnv κ' j := by
        intro hp
        have haj := congrFun ha j
        cases h1 : κ j <;> cases h2 : κ' j
        · exact hne (h1.trans h2.symm)
        · simp [projEnv, h1, h2] at hp
        · simp [projEnv, h1, h2] at hp
        · simp only [projEnv, h1, h2, Option.map_some, Option.some.injEq] at hp
          simp only [ancEnv, h1, h2, Option.map_some, Option.some.injEq] at haj
          exact hne (by rw [h1, h2, (lab_eq_iff _ _).mpr ⟨hp, haj⟩])
      have hproj := hX r r' (projEnv κ) (projEnv κ')
      rw [if_neg (fun h => hproj_ne (h j hj))] at hproj
      exact hproj
    · rw [if_neg ha]

theorem pullbackTest_comm_refEnvOp {k D : ℕ}
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    [Fintype AncA] [DecidableEq AncA] [Fintype AncB] [DecidableEq AncB]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (Q : CMatrix (LC.Ref k))
    {X : CMatrix (LC.Ref k × TC.Env P.L (LA ⊕ LB))}
    (hX : X * (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) =
      (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) * X) :
    pullbackTest (AncA := AncA) (AncB := AncB) X *
        (Q ⊗ₖ (1 : CMatrix (TC.Env P.L ((LA × AncA) ⊕ (LB × AncB))))) =
      (Q ⊗ₖ (1 : CMatrix (TC.Env P.L ((LA × AncA) ⊕ (LB × AncB))))) *
        pullbackTest (AncA := AncA) (AncB := AncB) X := by
  ext ⟨r, κ⟩ ⟨r', κ'⟩
  have hlhs : (pullbackTest (AncA := AncA) (AncB := AncB) X *
      (Q ⊗ₖ (1 : CMatrix (TC.Env P.L ((LA × AncA) ⊕ (LB × AncB)))))) (r, κ) (r', κ') =
      if ancEnv κ = ancEnv κ' then ∑ s : LC.Ref k, X (r, projEnv κ) (s, projEnv κ') * Q s r' else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ s : LC.Ref k, ∑ κ'' : TC.Env P.L ((LA × AncA) ⊕ (LB × AncB)),
        pullbackTest (AncA := AncA) (AncB := AncB) X (r, κ) (s, κ'') *
          (Q ⊗ₖ (1 : CMatrix (TC.Env P.L ((LA × AncA) ⊕ (LB × AncB))))) (s, κ'') (r', κ') =
        if ancEnv κ = ancEnv κ' then X (r, projEnv κ) (s, projEnv κ') * Q s r' else 0 := by
      intro s
      rw [Finset.sum_eq_single κ']
      · simp [pullbackTest, Matrix.kroneckerMap_apply]
      · intro κ'' _ hne; simp [Matrix.kroneckerMap_apply, hne]
      · intro h; exact absurd (Finset.mem_univ κ') h
    simp_rw [h1]
    by_cases ha : ancEnv κ = ancEnv κ' <;> simp [ha]
  have hrhs : ((Q ⊗ₖ (1 : CMatrix (TC.Env P.L ((LA × AncA) ⊕ (LB × AncB))))) *
      pullbackTest (AncA := AncA) (AncB := AncB) X) (r, κ) (r', κ') =
      if ancEnv κ = ancEnv κ' then ∑ s : LC.Ref k, Q r s * X (s, projEnv κ) (r', projEnv κ') else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ s : LC.Ref k, ∑ κ'' : TC.Env P.L ((LA × AncA) ⊕ (LB × AncB)),
        (Q ⊗ₖ (1 : CMatrix (TC.Env P.L ((LA × AncA) ⊕ (LB × AncB))))) (r, κ) (s, κ'') *
          pullbackTest (AncA := AncA) (AncB := AncB) X (s, κ'') (r', κ') =
        if ancEnv κ = ancEnv κ' then Q r s * X (s, projEnv κ) (r', projEnv κ') else 0 := by
      intro s
      rw [Finset.sum_eq_single κ]
      · simp [pullbackTest, Matrix.kroneckerMap_apply]
      · intro κ'' _ hne; simp [Matrix.kroneckerMap_apply, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ κ) h
    simp_rw [h1]
    by_cases ha : ancEnv κ = ancEnv κ' <;> simp [ha]
  rw [hlhs, hrhs]
  by_cases ha : ancEnv κ = ancEnv κ'
  · rw [if_pos ha, if_pos ha]
    have hpt := congrFun (congrFun hX (r, projEnv κ)) (r', projEnv κ')
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type (f := fun p : LC.Ref k × TC.Env P.L (LA ⊕ LB) =>
        X (r, projEnv κ) p * (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) p (r', projEnv κ')),
      Fintype.sum_prod_type (f := fun p : LC.Ref k × TC.Env P.L (LA ⊕ LB) =>
        (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) (r, projEnv κ) p * X p (r', projEnv κ'))] at hpt
    have hl : ∀ s : LC.Ref k, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
        X (r, projEnv κ) (s, κ'') *
          (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) (s, κ'') (r', projEnv κ') =
        X (r, projEnv κ) (s, projEnv κ') * Q s r' := fun s => by
      rw [Finset.sum_eq_single (projEnv κ')]
      · simp [Matrix.kroneckerMap_apply]
      · intro κ'' _ hne; simp [Matrix.kroneckerMap_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hr : ∀ s : LC.Ref k, ∑ κ'' : TC.Env P.L (LA ⊕ LB),
        (Q ⊗ₖ (1 : CMatrix (TC.Env P.L (LA ⊕ LB)))) (r, projEnv κ) (s, κ'') *
          X (s, κ'') (r', projEnv κ') =
        Q r s * X (s, projEnv κ) (r', projEnv κ') := fun s => by
      rw [Finset.sum_eq_single (projEnv κ)]
      · simp [Matrix.kroneckerMap_apply]
      · intro κ'' _ hne; simp [Matrix.kroneckerMap_apply, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun s _ => hl s), Finset.sum_congr rfl (fun s _ => hr s)] at hpt
    exact hpt
  · rw [if_neg ha, if_neg ha]

theorem pullbackTest_comm_refEnvZh' {k D : ℕ}
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    [Fintype AncA] [DecidableEq AncA] [Fintype AncB] [DecidableEq AncB]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {X : CMatrix (LC.Ref k × TC.Env P.L (LA ⊕ LB))}
    (hX : X * LC.refEnvZh' P k LA LB = LC.refEnvZh' P k LA LB * X) :
    pullbackTest (AncA := AncA) (AncB := AncB) X *
        LC.refEnvZh' P k (LA × AncA) (LB × AncB) =
      LC.refEnvZh' P k (LA × AncA) (LB × AncB) *
        pullbackTest (AncA := AncA) (AncB := AncB) X :=
  pullbackTest_comm_refEnvOp P (LC.refQubitOp k !![1, 0; 0, -1]) hX

theorem pullbackTest_comm_refEnvXh' {k D : ℕ}
    [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]
    [Fintype AncA] [DecidableEq AncA] [Fintype AncB] [DecidableEq AncB]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    {X : CMatrix (LC.Ref k × TC.Env P.L (LA ⊕ LB))}
    (hX : X * LC.refEnvXh' P k LA LB = LC.refEnvXh' P k LA LB * X) :
    pullbackTest (AncA := AncA) (AncB := AncB) X *
        LC.refEnvXh' P k (LA × AncA) (LB × AncB) =
      LC.refEnvXh' P k (LA × AncA) (LB × AncB) *
        pullbackTest (AncA := AncA) (AncB := AncB) X :=
  pullbackTest_comm_refEnvOp P (LC.refQubitOp k !![0, 1; 1, 0]) hX

end PullbackTest

/-! ## Section 3: Concrete High coherent gadget (`highCoherentGadget`) -/

section HighGadget

variable {k D : ℕ}

/-- The coherent slot gadget for the high family (`highGadgetA_adapt`):
encodes `live`, `unused`, and each `|⊥, h, u⟩ ↦ |0, 0, 0⟩`, and decodes the flag branch via
`highFlagDecodeKraus S`. -/
def highCoherentGadget (S : TC.Sectors k D) : CoherentGadget D where
  Tag := Fin 2 ⊕ (Fin 2 × TC.Dat k)
  Anc := (Fin 2 ⊕ (Fin 2 × TC.Dat k)) × (((Fin 2 × TC.Dat k) × Fin D) ⊕ Unit)
  E := Matrix.of fun p x =>
    match p.2 with
    | Sum.inl 0 => liveProj S p.1 x
    | Sum.inl 1 => S.unusedProj p.1 x
    | Sum.inr (h, u) => Matrix.single (S.lvl .zero 0 0) (S.lvl .bot h u) (1 : ℂ) p.1 x
  D_op := fun a => Matrix.of fun y p =>
    if a.1 = p.2 then
      match a.1, a.2 with
      | Sum.inl _, Sum.inr () => if y = p.1 then 1 else 0
      | Sum.inr _, Sum.inl idx => highFlagDecodeKraus S idx y p.1
      | _, _ => 0
    else 0
  E_iso := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have h0 : ∑ z : Fin D, star (liveProj S z x) * liveProj S z y = liveProj S x y := by
      have h : (liveProj S)ᴴ * liveProj S = liveProj S := by
        rw [conjTranspose_liveProj S, liveProj_mul_self S]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun h x) y
    have h1 : ∑ z : Fin D, star (S.unusedProj z x) * S.unusedProj z y = S.unusedProj x y := by
      have h : S.unusedProjᴴ * S.unusedProj = S.unusedProj := by
        rw [TC.Sectors.conjTranspose_unusedProj S, TC.Sectors.unusedProj_mul_unusedProj S]
      have hpt := congrFun (congrFun h x) y
      rw [Matrix.mul_apply] at hpt
      simp only [Matrix.conjTranspose_apply] at hpt
      exact hpt
    have h2 : ∑ hu : Fin 2 × TC.Dat k, ∑ z : Fin D,
        star (Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) z x) *
          Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) z y =
        S.pathProj .bot x y := by
      rw [pathProj_eq_sum_single S .bot, Matrix.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (S.lvl .zero 0 0)]
      · by_cases hx : S.lvl .bot h u = x <;> by_cases hy : S.lvl .bot h u = y <;>
          simp [Matrix.single_apply, hx, hy]
      · intro z _ hz; simp [hz.symm]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    rw [h0, h1, h2]
    have hsum : liveProj S + S.unusedProj + S.pathProj .bot = 1 := by
      rw [← liveProj_add_bot_add_unused S]; abel
    have hpt := congrFun (congrFun hsum x) y
    simpa [Matrix.add_apply, Matrix.one_apply] using hpt
  D_complete := by
    ext ⟨x₁, t₁⟩ ⟨x₂, t₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t₁]
    · by_cases ht : t₁ = t₂
      · subst ht
        simp only [↓reduceIte, and_true]
        cases t₁ with
        | inl i =>
          rw [Fintype.sum_sum_type]
          simp only [Fintype.sum_unique, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single x₁]
          · by_cases hx : x₁ = x₂ <;> simp [hx]
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ x₁) h
        | inr hu =>
          rw [Fintype.sum_sum_type]
          simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero]
          have hc := congrFun (congrFun (highFlagDecodeKraus_complete S) x₁) x₂
          simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply] using hc
      · simp only [ht, ↓reduceIte, and_false]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
    · intro t _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ t₁) h

end HighGadget

/-! ## Section 4: Concrete Low coherent gadget (`lowCoherentGadget`) and mixed-unitary maps -/

section ConcreteGadgetMaps

variable {k D : ℕ}

/-- The coherent slot gadget for the low family (`enc6Iso S`, `dec6Kraus S p hp`). -/
def lowCoherentGadget (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    CoherentGadget D :=
  letI : DecidableEq (Dec6Idx k D) := Classical.decEq _
  { Tag := Tag6 D
    Anc := Dec6Idx k D
    E := enc6Iso S
    D_op := dec6Kraus S p hp
    E_iso := enc6Iso_isometry S
    D_complete := dec6Kraus_complete S p hp }

/-- Wrapping `LC.box1 S p η 1 X Z T` with `lowCoherentGadget S p hp` realizes `lowActiveBox`. -/
theorem lowCoherentGadget_wrapIso_map {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    MatrixMap.ofKraus (TC.krausOf
        ((lowCoherentGadget S p hp).wrapIso (LC.box1 S p η 1 X Z T).iso)) =
      (lowActiveBox S p hp η hη X Z T).map := by
  have hdec := dec6_comp_oldLowBox_one_comp_enc6 S hp hη X Z T
    (lowActiveBox S p hp η hη X Z T) (lowActiveBox_realizes S p hp η hη X Z T)
  refine LinearMap.ext fun ρ => ?_
  rw [(lowCoherentGadget S p hp).wrapIso_map]
  have hpt := LinearMap.congr_fun (congrArg Channel.map hdec) ρ
  have henc : (enc6 S).map ρ = enc6Iso S * ρ * (enc6Iso S)ᴴ := by
    change MatrixMap.ofKraus (fun _ : Unit => enc6Iso S) ρ = _
    rw [TC.ofKraus_apply, Fintype.sum_unique]
  change (dec6 S p hp).map
    (((oldLowBox S hp hη ⟨zero_le_one, le_rfl⟩ X Z T).prod (Channel.idChannel (Tag6 D))).map
      ((enc6 S).map ρ)) = (lowActiveBox S p hp η hη X Z T).map ρ at hpt
  rw [henc, TC.channel_prod_map] at hpt
  simpa [lowCoherentGadget, dec6, oldLowBox, TC.krausChannel_map] using hpt

theorem lowCoherentGadget_wrapIso_isMixedUnitary {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : LC.U (TC.Dat k ⊕ κ)) (T : LC.Pair (TC.Dat k)) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf
      ((lowCoherentGadget S p hp).wrapIso (LC.box1 S p η 1 X Z T).iso))) := by
  rw [lowCoherentGadget_wrapIso_map]
  exact lowActiveBox_isMixedUnitary S p hp η hη X Z T

/-- The wrapped low family `fam1Eq` lies in `MixedPair`. -/
theorem wrapFamily_fam1Eq_in_mixedPair (S : TC.Sectors k D) {p η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    FamilyIn (CoherentGadget.wrapFamily (lowCoherentGadget S p hp) (lowCoherentGadget S p hp)
      (LC.fam1Eq S p η hp hη)) MixedPair := by
  intro θ
  change TD.IsMixedUnitary (krausChannel _ _).map ∧ TD.IsMixedUnitary (krausChannel _ _).map
  rw [TC.krausChannel_map, TC.krausChannel_map]
  exact ⟨lowCoherentGadget_wrapIso_isMixedUnitary S hp hη θ.Xh θ.Zh θ.UA,
    lowCoherentGadget_wrapIso_isMixedUnitary S hp hη θ.Yh (Matrix.UnitaryGroup.transpose θ.Zh) θ.VB⟩

/-- Explicit Kraus action of `highCoherentGadget S` on any Kraus family `K`. -/
theorem highCoherentGadget_wrapKraus_apply {L : Type} (S : TC.Sectors k D)
    (K : L → CMatrix (Fin D)) (l : L) (t : (highCoherentGadget S).Tag)
    (a : ((Fin 2 × TC.Dat k) × Fin D) ⊕ Unit) :
    (highCoherentGadget S).wrapKraus K (l, (t, a)) =
      match t, a with
      | Sum.inl 0, Sum.inr () => K l * liveProj S
      | Sum.inl 1, Sum.inr () => K l * S.unusedProj
      | Sum.inr (h, u), Sum.inl idx =>
          highFlagDecodeKraus S idx * K l *
            Matrix.single (S.lvl .zero 0 0) (S.lvl .bot h u) (1 : ℂ)
      | _, _ => 0 := by
  ext y x
  change ((highCoherentGadget S).D_op (t, a) *
      (K l ⊗ₖ (1 : CMatrix (highCoherentGadget S).Tag)) * (highCoherentGadget S).E) y x = _
  have h1 : ∀ (y : Fin D) (w : Fin D) (t' : (highCoherentGadget S).Tag),
      ((highCoherentGadget S).D_op (t, a) *
        (K l ⊗ₖ (1 : CMatrix (highCoherentGadget S).Tag))) y (w, t') =
      if t = t' then
        match t, a with
        | Sum.inl _, Sum.inr () => K l y w
        | Sum.inr _, Sum.inl idx => (highFlagDecodeKraus S idx * K l) y w
        | _, _ => 0
      else 0 := by
    intro y w t'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases ht : t = t'
    · subst ht
      rw [if_pos rfl, Finset.sum_comm, Finset.sum_eq_single t]
      · cases t with
        | inl i =>
          cases a with
          | inl idx => simp [highCoherentGadget]
          | inr u =>
            cases u
            rw [Finset.sum_eq_single y]
            · simp only [highCoherentGadget, ↓reduceIte, Matrix.of_apply, Matrix.kroneckerMap_apply,
                one_mul]
              have h1 : (1 : CMatrix (highCoherentGadget S).Tag) (Sum.inl i) (Sum.inl i) = 1 :=
                Matrix.one_apply_eq _
              rw [h1, mul_one]
            · intro z _ hz; simp [highCoherentGadget, hz.symm]
            · intro h; exact absurd (Finset.mem_univ y) h
        | inr hu =>
          cases a with
          | inr u => cases u; simp [highCoherentGadget]
          | inl idx =>
            simp only [highCoherentGadget, ↓reduceIte, Matrix.of_apply, Matrix.mul_apply,
              Matrix.kroneckerMap_apply]
            refine Finset.sum_congr rfl fun z _ => ?_
            have h1 : (1 : CMatrix (highCoherentGadget S).Tag) (Sum.inr hu) (Sum.inr hu) = 1 :=
              Matrix.one_apply_eq _
            rw [h1, mul_one]
      · intro t'' _ ht''; exact Finset.sum_eq_zero fun _ _ => by
          simp [Matrix.kroneckerMap_apply, ht'']
      · intro h; exact absurd (Finset.mem_univ t) h
    · rw [if_neg ht]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t'' _ => ?_
      by_cases h1 : t = t''
      · subst h1; simp [Matrix.kroneckerMap_apply, ht]
      · simp [highCoherentGadget]
        exact fun h => absurd h h1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_eq_single t]
  · cases t with
    | inl i =>
      fin_cases i <;> cases a with
      | inl idx => simp
      | inr u => cases u; simp [highCoherentGadget, Matrix.mul_apply]
    | inr hu =>
      cases a with
      | inr u => cases u; simp
      | inl idx => simp [highCoherentGadget, Matrix.mul_apply]
  · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [ht'.symm]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- Mark probability of `boxA2` on the dummy input `|0, 0, 0⟩`. -/
theorem boxA2_mark_trace_zero (S : TC.Sectors k D) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    (S.pathProj .bot *
      MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))
        (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1)).trace = (p : ℂ) := by
  have hmp := LC.boxA2_markProj S hp.1 hτ H Y θ
  have hbot : ∀ l : LC.Lab2 k, S.pathProj .bot * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
      Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1 =
      if l.isMark then TC.krausOf (LC.boxA2 S p τ H Y θ) l *
        Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1 else 0 := by
    intro l
    ext x y
    simp only [Matrix.mul_apply, Matrix.single_apply, S.pathProj_apply]
    by_cases hy : S.lvl .zero 0 0 = y
    · subst hy
      rw [Finset.sum_eq_single (S.lvl .zero 0 0)]
      · rw [Finset.sum_eq_single x]
        · simp only [true_and, ↓reduceIte, mul_one]
          cases l with
          | ord f u v =>
            simp only [LC.Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply]
            by_cases hx : S.path x = some .bot
            · rw [if_pos hx, one_mul]
              rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (l := LC.Lab2.ord f u v) rfl]
              rcases S.lvl_or_unusedLvl x with ⟨px, hx', ux, rfl⟩ | ⟨a, rfl⟩
              · rw [S.path_lvl] at hx
                injection hx with hpx
                subst hpx
                simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl]
              · simp [S.path_unusedLvl] at hx
            · simp [hx]
          | mark f u v =>
            simp only [LC.Lab2.isMark, ↓reduceIte]
            have hrhs : (TC.krausOf (LC.boxA2 S p τ H Y θ) (LC.Lab2.mark f u v) *
                Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) (1 : ℂ)) x (S.lvl .zero 0 0) =
                TC.krausOf (LC.boxA2 S p τ H Y θ) (LC.Lab2.mark f u v) x (S.lvl .zero 0 0) := by
              rw [Matrix.mul_apply, Finset.sum_eq_single (S.lvl .zero 0 0)]
              · simp
              · intro z _ hz; simp [hz.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hrhs]
            by_cases hx : S.path x = some .bot
            · rw [if_pos hx, one_mul]
            · rw [if_neg hx, zero_mul]
              rw [LC.krausOf_boxA2_mark]
              have hbr : ∀ u' v', LC.branchA2 S p θ (LC.Lab2.mark f u' v') x (S.lvl .zero 0 0) = 0 := by
                intro u' v'
                rcases S.lvl_or_unusedLvl x with ⟨px, hx', ux, rfl⟩ | ⟨a, rfl⟩
                · have hpx : px ≠ .bot := fun h => hx (by rw [h, S.path_lvl])
                  simp [LC.branchA2, LC.flipWire, TC.Sectors.coreOp_apply_lvl_lvl, hpx.symm]
                · simp [LC.branchA2, LC.flipWire]
              simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, hbr]
          | bot =>
            simp only [LC.Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply]
            rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (l := LC.Lab2.bot) rfl]
            simp only [LC.branchA2, S.pathProj_apply]
            by_cases hx : x = S.lvl .zero 0 0
            · subst hx; simp [S.path_lvl]
            · simp [hx]
          | unused =>
            simp only [LC.Lab2.isMark, Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply]
            rw [LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (l := LC.Lab2.unused) rfl]
            simp only [LC.branchA2, S.unusedProj_apply]
            by_cases hx : x = S.lvl .zero 0 0
            · subst hx; simp [S.path_lvl]
            · simp [hx]
        · intro z _ hz; simp [hz.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hy, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      split_ifs
      · rw [Matrix.mul_apply]
        exact (Finset.sum_eq_zero fun z _ => by simp [hy]).symm
      · rfl
  rw [TC.ofKraus_apply, Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ l : LC.Lab2 k,
      (S.pathProj .bot * (TC.krausOf (LC.boxA2 S p τ H Y θ) l *
        Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1 *
        (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ)).trace =
      (if l.isMark then
        ((TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ * TC.krausOf (LC.boxA2 S p τ H Y θ) l)
          (S.lvl .zero 0 0) (S.lvl .zero 0 0) else 0) := by
    intro l
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hbot l]
    split_ifs
    · rw [Matrix.trace_mul_cycle, Matrix.trace_mul_single]
      simp
    · simp
  simp_rw [hterm]
  have hmp' := congrFun (congrFun hmp (S.lvl .zero 0 0)) (S.lvl .zero 0 0)
  simp only [LC.markProj, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, S.pathProj_apply, S.path_lvl,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type] at hmp'
  have hsimpl : ∀ x : Fin D, ∑ l : LC.Lab2 k,
      (∑ l' : LC.Lab2 k, star (LC.boxA2 S p τ H Y θ (x, l') (S.lvl .zero 0 0)) *
        Matrix.diagonal (fun b : LC.Lab2 k => if b.isMark then (1 : ℂ) else 0) l' l) *
        LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) =
      ∑ l : LC.Lab2 k, if l.isMark then
        star (LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0)) *
          LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) else 0 := by
    intro x
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single l]
    · by_cases hm : l.isMark <;> simp [hm]
    · intro l' _ hl'; simp [hl']
    · intro h; exact absurd (Finset.mem_univ l) h
  have hsimpl2 : ∀ x : Fin D,
      (∑ l : LC.Lab2 k, (∑ l' : LC.Lab2 k,
        star (LC.boxA2 S p τ H Y θ (x, l') (S.lvl .zero 0 0)) *
          (if x = x then 1 else 0) *
          Matrix.diagonal (fun b : LC.Lab2 k => if b.isMark then (1 : ℂ) else 0) l' l) *
        LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0)) =
      ∑ l : LC.Lab2 k, if l.isMark then
        star (LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0)) *
          LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) else 0 := by
    intro x
    simpa only [↓reduceIte, mul_one] using hsimpl x
  have hmp'' : ∑ x : Fin D, ∑ l : LC.Lab2 k,
      (if l.isMark then
        star (LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0)) *
          LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) else 0) = (p : ℂ) := by
    have hinner : ∀ x : Fin D, ∑ l : LC.Lab2 k,
        (∑ y : Fin D, ∑ l' : LC.Lab2 k,
          star (LC.boxA2 S p τ H Y θ (y, l') (S.lvl .zero 0 0)) *
            ((if y = x then 1 else 0) *
              Matrix.diagonal (fun b : LC.Lab2 k => if b.isMark then (1 : ℂ) else 0) l' l)) *
          LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) =
        ∑ l : LC.Lab2 k, if l.isMark then
          star (LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0)) *
            LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) else 0 := by
      intro x
      have hx' : ∀ l : LC.Lab2 k,
          ∑ y : Fin D, ∑ l' : LC.Lab2 k,
            star (LC.boxA2 S p τ H Y θ (y, l') (S.lvl .zero 0 0)) *
              ((if y = x then 1 else 0) *
                Matrix.diagonal (fun b : LC.Lab2 k => if b.isMark then (1 : ℂ) else 0) l' l) =
          ∑ l' : LC.Lab2 k, star (LC.boxA2 S p τ H Y θ (x, l') (S.lvl .zero 0 0)) *
            Matrix.diagonal (fun b : LC.Lab2 k => if b.isMark then (1 : ℂ) else 0) l' l := by
        intro l
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; exact Finset.sum_eq_zero fun _ _ => by simp [hy]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [hx']
      exact hsimpl x
    rw [Finset.sum_congr rfl (fun x _ => hinner x)] at hmp'
    simpa using hmp'
  rw [Finset.sum_comm] at hmp''
  have hrhs : ∀ l : LC.Lab2 k,
      (if l.isMark = true then
        ∑ x : Fin D, star (LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0)) *
          LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) else 0) =
      ∑ x : Fin D, if l.isMark = true then
        star (LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0)) *
          LC.boxA2 S p τ H Y θ (x, l) (S.lvl .zero 0 0) else 0 := by
    intro l; split_ifs <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, TC.krausOf_apply]
  simp_rw [hrhs]
  exact hmp''

/-- Wrapping `LC.boxA2 S p τ H Y θ` with `highCoherentGadget S` realizes `highActiveBoxA` (for `p ≠ 0`). -/
theorem highCoherentGadget_wrapIso_map (S : TC.Sectors k D) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    MatrixMap.ofKraus (TC.krausOf
        ((highCoherentGadget S).wrapIso (LC.boxA2 S p τ H Y θ))) =
      (highActiveBoxA S p hp τ hτ H Y θ).map := by
  refine LinearMap.ext fun X => ?_
  rw [CoherentGadget.krausOf_wrapIso, TC.ofKraus_apply, Fintype.sum_prod_type]
  have hinner_l : ∀ l : LC.Lab2 k,
      ∑ ta : (highCoherentGadget S).Anc,
        (highCoherentGadget S).wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (l, ta) * X *
          ((highCoherentGadget S).wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (l, ta))ᴴ =
      (TC.krausOf (LC.boxA2 S p τ H Y θ) l * liveProj S * X *
          (TC.krausOf (LC.boxA2 S p τ H Y θ) l * liveProj S)ᴴ +
        TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj * X *
          (TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj)ᴴ) +
        ∑ hu : Fin 2 × TC.Dat k, ∑ idx : (Fin 2 × TC.Dat k) × Fin D,
          highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
            Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) * X *
            (highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
              Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ))ᴴ := by
    intro l
    change ∑ ta : (highCoherentGadget S).Tag × (((Fin 2 × TC.Dat k) × Fin D) ⊕ Unit),
      (highCoherentGadget S).wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (l, ta) * X *
        ((highCoherentGadget S).wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (l, ta))ᴴ = _
    rw [Fintype.sum_prod_type]
    trans ∑ t : (highCoherentGadget S).Tag, ∑ a : ((Fin 2 × TC.Dat k) × Fin D) ⊕ Unit,
      (match t, a with
        | Sum.inl 0, Sum.inr () => TC.krausOf (LC.boxA2 S p τ H Y θ) l * liveProj S
        | Sum.inl 1, Sum.inr () => TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj
        | Sum.inr (h, u), Sum.inl idx =>
            highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
              Matrix.single (S.lvl .zero 0 0) (S.lvl .bot h u) (1 : ℂ)
        | _, _ => 0) * X *
      (match t, a with
        | Sum.inl 0, Sum.inr () => TC.krausOf (LC.boxA2 S p τ H Y θ) l * liveProj S
        | Sum.inl 1, Sum.inr () => TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj
        | Sum.inr (h, u), Sum.inl idx =>
            highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
              Matrix.single (S.lvl .zero 0 0) (S.lvl .bot h u) (1 : ℂ)
        | _, _ => 0)ᴴ
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
      have hwa := highCoherentGadget_wrapKraus_apply S (TC.krausOf (LC.boxA2 S p τ H Y θ)) l t a
      exact congrArg (fun M => M * X * Mᴴ) hwa
    change ∑ t : Fin 2 ⊕ (Fin 2 × TC.Dat k), _ = _
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp_rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, Matrix.zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  simp_rw [hinner_l, Finset.sum_add_distrib]
  have hL : ∑ l : LC.Lab2 k,
      TC.krausOf (LC.boxA2 S p τ H Y θ) l * liveProj S * X *
        (TC.krausOf (LC.boxA2 S p τ H Y θ) l * liveProj S)ᴴ =
      MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) (liveProj S * X * liveProj S) := by
    rw [TC.ofKraus_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.conjTranspose_mul, conjTranspose_liveProj, Matrix.mul_assoc]
  have hU : ∑ l : LC.Lab2 k,
      TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj * X *
        (TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj)ᴴ =
      S.unusedProj * X * S.unusedProj := by
    have hterm : ∀ l : LC.Lab2 k,
        TC.krausOf (LC.boxA2 S p τ H Y θ) l * S.unusedProj =
        if l = .unused then S.unusedProj else 0 := by
      intro l
      cases l with
      | unused =>
        rw [if_pos rfl, LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (l := .unused) rfl]
        simp [LC.branchA2, TC.Sectors.unusedProj_mul_unusedProj]
      | bot =>
        rw [if_neg (by simp), LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (l := .bot) rfl]
        simp [LC.branchA2]
      | ord f u v =>
        rw [if_neg (by simp), LC.krausOf_boxA2_of_isMark_eq_false S p τ H Y θ (l := .ord f u v) rfl]
        ext x y
        simp only [LC.branchA2, LC.flipWire, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
          S.unusedProj_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : S.path z = none
        · rcases S.lvl_or_unusedLvl z with ⟨pz, hz', uz, rfl⟩ | ⟨a, rfl⟩
          · simp [S.path_lvl] at hz
          · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
        · simp [hz]
      | mark f u v =>
        rw [if_neg (by simp), LC.krausOf_boxA2_mark]
        have hbr : ∀ u' v', LC.branchA2 S p θ (.mark f u' v') * S.unusedProj = 0 := by
          intro u' v'
          ext x y
          simp only [LC.branchA2, LC.flipWire, Matrix.mul_apply, Matrix.smul_apply,
            S.unusedProj_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hz : S.path z = none
          · rcases S.lvl_or_unusedLvl z with ⟨pz, hz', uz, rfl⟩ | ⟨a, rfl⟩
            · simp [S.path_lvl] at hz
            · simp [TC.Sectors.coreOp_apply_unusedLvl_right]
          · simp [hz]
        simp [Matrix.add_mul, Matrix.sum_mul, hbr]
    simp_rw [hterm]
    rw [Finset.sum_eq_single LC.Lab2.unused]
    · simp [TC.Sectors.conjTranspose_unusedProj]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : ∑ l : LC.Lab2 k, ∑ hu : Fin 2 × TC.Dat k, ∑ idx : (Fin 2 × TC.Dat k) × Fin D,
      highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
        Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) * X *
        (highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
          Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ))ᴴ =
      incoming S (highPolicy p hp) X := by
    have htr_elem : ∀ hu : Fin 2 × TC.Dat k,
        Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) * X *
          (Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ))ᴴ =
        X (S.lvl .bot hu.1 hu.2) (S.lvl .bot hu.1 hu.2) •
          Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) (1 : ℂ) := by
      intro ⟨h, u⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_single, star_one, Matrix.single_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (S.lvl .bot h u)]
      · rw [Finset.sum_eq_single (S.lvl .bot h u)]
        · by_cases hi : S.lvl .zero 0 0 = i <;> by_cases hj : S.lvl .zero 0 0 = j <;>
            simp [hi, hj]
        · intro z _ hz; simp [hz.symm]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · intro z _ hz; simp [hz.symm]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    have hrearr : ∀ (l : LC.Lab2 k) (hu : Fin 2 × TC.Dat k) (idx : (Fin 2 × TC.Dat k) × Fin D),
        highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
          Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) * X *
          (highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
            Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ))ᴴ =
        X (S.lvl .bot hu.1 hu.2) (S.lvl .bot hu.1 hu.2) •
          (highFlagDecodeKraus S idx *
            (TC.krausOf (LC.boxA2 S p τ H Y θ) l *
              Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) (1 : ℂ) *
              (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ) *
            (highFlagDecodeKraus S idx)ᴴ) := by
      intro l hu idx
      calc highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
            Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) * X *
            (highFlagDecodeKraus S idx * TC.krausOf (LC.boxA2 S p τ H Y θ) l *
              Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ))ᴴ
          = highFlagDecodeKraus S idx *
              (TC.krausOf (LC.boxA2 S p τ H Y θ) l *
                (Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ) * X *
                  (Matrix.single (S.lvl .zero 0 0) (S.lvl .bot hu.1 hu.2) (1 : ℂ))ᴴ) *
                (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ) *
              (highFlagDecodeKraus S idx)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [htr_elem hu]; simp only [Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hrearr]
    rw [Finset.sum_comm]
    have hinner : ∀ hu : Fin 2 × TC.Dat k,
        ∑ l : LC.Lab2 k, ∑ idx : (Fin 2 × TC.Dat k) × Fin D,
          X (S.lvl .bot hu.1 hu.2) (S.lvl .bot hu.1 hu.2) •
            (highFlagDecodeKraus S idx *
              (TC.krausOf (LC.boxA2 S p τ H Y θ) l *
                Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) (1 : ℂ) *
                (TC.krausOf (LC.boxA2 S p τ H Y θ) l)ᴴ) *
              (highFlagDecodeKraus S idx)ᴴ) =
        X (S.lvl .bot hu.1 hu.2) (S.lvl .bot hu.1 hu.2) •
          ((highFlagDecode S).map (MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))
            (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1))) := by
      intro hu
      simp_rw [← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      change _ = MatrixMap.ofKraus (highFlagDecodeKraus S) _
      rw [TC.ofKraus_apply, TC.ofKraus_apply]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [hinner, ← Finset.sum_smul]
    have htr1 : (MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))
        (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1)).trace = 1 := by
      have h := (oldHighA S hp hτ H Y θ).tracePreserving
        (Matrix.single (S.lvl .zero 0 0) (S.lvl .zero 0 0) 1)
      rw [Matrix.trace_single_eq_same] at h
      simpa [oldHighA, TC.krausChannel_map] using h
    rw [highFlagDecode_map_apply, boxA2_mark_trace_zero S hp hτ H Y θ, htr1, smul_smul]
    have htr_bot : ∑ hu : Fin 2 × TC.Dat k, X (S.lvl .bot hu.1 hu.2) (S.lvl .bot hu.1 hu.2) =
        (S.pathProj .bot * X * S.pathProj .bot).trace := by
      rw [Matrix.trace]
      have hdiag : ∀ x : Fin D, (S.pathProj .bot * X * S.pathProj .bot) x x =
          if S.path x = some .bot then X x x else 0 := by
        intro x
        rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · rw [Matrix.mul_apply, Finset.sum_eq_single x]
          · by_cases hx : S.path x = some .bot <;> simp [S.pathProj_apply, hx]
          · intro z _ hz; simp [S.pathProj_apply, hz.symm]
          · intro h; exact absurd (Finset.mem_univ x) h
        · intro z _ hz; simp [S.pathProj_apply, hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      simp_rw [Matrix.diag_apply, hdiag]
      rw [S.sum_eq]
      simp only [S.path_lvl, S.path_unusedLvl]
      have h0 : ∑ a : Fin (D - 6 * 2 ^ k), (if (none : Option TC.Path) = some TC.Path.bot then
          X (S.unusedLvl a) (S.unusedLvl a) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp
      rw [h0, add_zero]
      rw [Finset.sum_eq_single TC.Path.bot]
      · simp [Fintype.sum_prod_type]
      · intro px _ hpx
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hpx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr_bot, highPolicy, if_neg hp0]
    simp only [incoming, div_eq_mul_inv, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hL, hU, hB]
  have hreal := (highActiveBoxA_realizes S p hp τ hτ H Y θ).2 X
  rw [hreal]
  dsimp only [liveProj]
  abel

theorem highCoherentGadget_wrapIso_isMixedUnitary (S : TC.Sectors k D) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf
      ((highCoherentGadget S).wrapIso (LC.boxA2 S p τ H Y θ)))) := by
  rw [highCoherentGadget_wrapIso_map S hp hp0 hτ H Y θ]
  exact highActiveBoxA_isMixedUnitary S p hp τ hτ H Y θ

/-- The wrapped high family `fam2` (at `p ≠ 0`) lies in `MixedPair`. -/
theorem wrapFamily_fam2_in_mixedPair (S : TC.Sectors k D) {p τ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : p ≠ 0) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) :
    FamilyIn (CoherentGadget.wrapFamily (highCoherentGadget S) (CoherentGadget.id D)
      (LC.fam2 S p τ H Y hp hτ)) MixedPair := by
  intro θ
  change TD.IsMixedUnitary (krausChannel _ _).map ∧ TD.IsMixedUnitary (krausChannel _ _).map
  rw [TC.krausChannel_map, TC.krausChannel_map]
  refine ⟨highCoherentGadget_wrapIso_isMixedUnitary S hp hp0 hτ H Y θ, ?_⟩
  have hid : MatrixMap.ofKraus (TC.krausOf
      ((CoherentGadget.id D).wrapIso (LC.boxB2 S θ))) =
      MatrixMap.ofKraus (TC.krausOf (LC.boxB2 S θ)) := by
    refine LinearMap.ext fun ρ => ?_
    rw [CoherentGadget.krausOf_wrapIso, TC.ofKraus_apply, TC.ofKraus_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    change ∑ a : Unit, _ = _
    rw [Fintype.sum_unique]
    have hK : (CoherentGadget.id D).wrapKraus (TC.krausOf (LC.boxB2 S θ)) (l, ()) =
        TC.krausOf (LC.boxB2 S θ) l := by
      ext x y
      change (Matrix.of (fun y (p : Fin D × Unit) => if y = p.1 then (1 : ℂ) else 0) *
        (TC.krausOf (LC.boxB2 S θ) l ⊗ₖ (1 : CMatrix Unit)) *
        Matrix.of (fun (p : Fin D × Unit) x => if p.1 = x then (1 : ℂ) else 0)) x y = _
      simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [hK]
  change TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf
    ((CoherentGadget.id D).wrapIso (LC.boxB2 S θ))))
  rw [hid]
  exact boxB2_isMixedUnitary S θ

end ConcreteGadgetMaps

/-! ## Section 5: Protocol transformations (`postComposeProtocol`, `bypassProtocol`, `wrapProtocol`) -/

section ProtocolTransforms

variable {D : ℕ}

/-- Compose the `post` isometry of a protocol `P` with an output channel Kraus family `K`. -/
def postComposeProtocol (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1) : Protocol D where
  L := P.L
  pattern := P.pattern
  Mem := P.Mem
  Junk := P.Junk × Aux
  pre := P.pre
  pre_iso := P.pre_iso
  mid := P.mid
  mid_unitary := P.mid_unitary
  post := Matrix.of fun p xm => ∑ o' : ControlTarget D, K p.2.2 p.1 o' * P.post (o', p.2.1) xm
  post_iso := by
    let V : Matrix (ControlTarget D × P.Junk × Aux) (ControlTarget D × P.Junk) ℂ :=
      Matrix.of fun p q => if p.2.1 = q.2 then K p.2.2 p.1 q.1 else 0
    have hV : Vᴴ * V = 1 := by
      ext ⟨o₁, j₁⟩ ⟨o₂, j₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have h1 : ∀ o : ControlTarget D,
          ∑ ja : P.Junk × Aux, Vᴴ (o₁, j₁) (o, ja) * V (o, ja) (o₂, j₂) =
          if j₁ = j₂ then ∑ a : Aux, star (K a o o₁) * K a o o₂ else 0 := by
        intro o
        rw [Fintype.sum_prod_type]
        simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply]
        rw [Finset.sum_eq_single j₁]
        · by_cases hj : j₁ = j₂
          · subst hj; simp
          · simp [hj]
        · intro j _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      simp_rw [h1]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true]
        rw [Finset.sum_comm]
        have hc := congrFun (congrFun hK o₁) o₂
        simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply] using hc
      · simp [hj]
    have hpost_eq : (Matrix.of fun (p : ControlTarget D × P.Junk × Aux) xm =>
        ∑ o' : ControlTarget D, K p.2.2 p.1 o' * P.post (o', p.2.1) xm) = V * P.post := by
      ext ⟨o, j, a⟩ xm
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [V, Matrix.of_apply]
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hpost_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV,
      Matrix.one_mul, P.post_iso]

theorem postComposeProtocol_kraus (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {I J : Type} (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) (j : P.Junk) (a : Aux) :
    (postComposeProtocol P K hK).kraus A B (e, (j, a)) = K a * P.kraus A B (e, j) := by
  have hpath : ∀ t, (postComposeProtocol P K hK).prefixOp A B e t = P.prefixOp A B e t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      by_cases ht : t < P.L
      · rw [TC.Protocol.prefixOp_succ (postComposeProtocol P K hK) A B e ht,
          TC.Protocol.prefixOp_succ P A B e ht]
        exact congrArg (P.stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) * ·) ih
      · rw [TC.Protocol.prefixOp_succ_of_le (postComposeProtocol P K hK) A B e (not_lt.mp ht),
          TC.Protocol.prefixOp_succ_of_le P A B e (not_lt.mp ht), ih]
  have hpost : TC.krausOf (postComposeProtocol P K hK).post (j, a) =
      K a * TC.krausOf P.post j := by
    ext o' xm
    simp [postComposeProtocol, TC.krausOf_apply, Matrix.mul_apply]
  have hpa : (postComposeProtocol P K hK).pathOp A B e = P.pathOp A B e := hpath P.L
  have hpre : (postComposeProtocol P K hK).pre = P.pre := rfl
  unfold TC.Protocol.kraus
  dsimp only
  rw [hpost, hpa, hpre]
  calc K a * TC.krausOf P.post j * P.pathOp A B e * P.pre
      = K a * (TC.krausOf P.post j * P.pathOp A B e) * P.pre :=
        congrArg (· * P.pre) (Matrix.mul_assoc _ _ _)
    _ = K a * (TC.krausOf P.post j * P.pathOp A B e * P.pre) := Matrix.mul_assoc _ _ _

theorem postComposeProtocol_channel (P : Protocol D) {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (K : Aux → CMatrix (ControlTarget D)) (hK : ∑ a, (K a)ᴴ * K a = 1)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (postComposeProtocol P K hK).channel A B hA hB =
      (krausChannel K hK).comp (P.channel A B hA hB) := by
  apply TC.channel_ext
  apply LinearMap.ext
  intro ρ
  change ((postComposeProtocol P K hK).channel A B hA hB).map ρ =
    (krausChannel K hK).map ((P.channel A B hA hB).map ρ)
  rw [TC.Protocol.channel_kraus, TC.Protocol.channel_kraus,
    TC.krausChannel_map, TC.ofKraus_apply, TC.ofKraus_apply, TC.ofKraus_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ e : Fin P.L → I ⊕ J,
      ∑ ja : P.Junk × Aux,
        (postComposeProtocol P K hK).kraus A B (e, ja) * ρ *
          ((postComposeProtocol P K hK).kraus A B (e, ja))ᴴ =
      ∑ j : P.Junk, ∑ a : Aux,
        K a * P.kraus A B (e, j) * ρ * (K a * P.kraus A B (e, j))ᴴ := by
    intro e
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [postComposeProtocol_kraus]
  trans ∑ e : Fin P.L → I ⊕ J, ∑ j : P.Junk, ∑ a : Aux,
      K a * P.kraus A B (e, j) * ρ * (K a * P.kraus A B (e, j))ᴴ
  · exact Finset.sum_congr rfl fun e _ => h1 e
  have hrearr : ∑ e : Fin P.L → I ⊕ J, ∑ j : P.Junk, ∑ a : Aux,
      K a * P.kraus A B (e, j) * ρ * (K a * P.kraus A B (e, j))ᴴ =
      ∑ a : Aux, K a * (∑ p : (Fin P.L → I ⊕ J) × P.Junk,
        P.kraus A B p * ρ * (P.kraus A B p)ᴴ) * (K a)ᴴ := by
    rw [Fintype.sum_prod_type]
    trans ∑ a : Aux, ∑ e : Fin P.L → I ⊕ J, ∑ j : P.Junk,
        K a * (P.kraus A B (e, j) * ρ * (P.kraus A B (e, j))ᴴ) * (K a)ᴴ
    · trans ∑ e : Fin P.L → I ⊕ J, ∑ a : Aux, ∑ j : P.Junk,
          K a * P.kraus A B (e, j) * ρ * (K a * P.kraus A B (e, j))ᴴ
      · refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun j _ => by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
  exact hrearr

/-- Sector-bypass protocol for High (`S : TC.Sectors k D`): runs `P` on `liveProj S` and
bypasses `S.pathProj .bot + S.unusedProj` as the identity using dummy `|⊥, 0, 0⟩`. -/
def bypassProtocol {k : ℕ} (S : TC.Sectors k D) (P : Protocol D) : Protocol D where
  L := P.L
  pattern := P.pattern
  Mem := P.Mem ⊕ ControlTarget D
  Junk := P.Junk ⊕ (Bool × Fin D)
  pre := Matrix.of fun p inp =>
    match p.2 with
    | Sum.inl m =>
        if S.path inp.2 = some .zero ∨ S.path inp.2 = some .one then P.pre (p.1, m) inp else 0
    | Sum.inr inp' =>
        if ¬ (S.path inp.2 = some .zero ∨ S.path inp.2 = some .one) ∧
            p.1 = S.lvl .bot 0 0 ∧ inp' = inp then 1 else 0
  pre_iso := by
    ext inp₁ inp₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [Finset.sum_add_distrib]
    by_cases h1 : S.path inp₁.2 = some .zero ∨ S.path inp₁.2 = some .one
    · simp only [h1, ↓reduceIte, not_true_eq_false, false_and, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      by_cases h2 : S.path inp₂.2 = some .zero ∨ S.path inp₂.2 = some .one
      · simp only [h2, ↓reduceIte]
        have hpi := congrFun (congrFun P.pre_iso inp₁) inp₂
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hpi
        simpa [Matrix.conjTranspose_apply] using hpi
      · have hne : inp₁ ≠ inp₂ := fun h => h2 (h ▸ h1)
        simp [h2, hne]
    · simp only [h1, ↓reduceIte, not_false_eq_true, true_and, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (S.lvl .bot 0 0)]
      · rw [Finset.sum_eq_single inp₁]
        · by_cases h2 : inp₁ = inp₂
          · subst h2; simp [h1]
          · simp [h2]
        · intro inp' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ inp₁) h
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
  mid j := Matrix.of fun p q =>
    match p.2, q.2 with
    | Sum.inl m₁, Sum.inl m₂ => P.mid j (p.1, m₁) (q.1, m₂)
    | Sum.inr c₁, Sum.inr c₂ => if p.1 = q.1 ∧ c₁ = c₂ then 1 else 0
    | _, _ => 0
  mid_unitary j := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [Finset.sum_add_distrib, Matrix.one_apply, Prod.mk.injEq]
    cases m₁ with
    | inl m₁ =>
      cases m₂ with
      | inl m₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
        have hu := Matrix.mem_unitaryGroup_iff'.mp (P.mid_unitary j)
        rw [Matrix.star_eq_conjTranspose] at hu
        have hpt := congrFun (congrFun hu (x₁, m₁)) (x₂, m₂)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hpt
        simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hpt
      | inr c₂ => simp
    | inr c₁ =>
      cases m₂ with
      | inl m₂ => simp
      | inr c₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, Sum.inr.injEq]
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single c₁]
          · by_cases hx : x₁ = x₂ <;> by_cases hc : c₁ = c₂ <;> simp [hx, hc]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
        · intro h; exact absurd (Finset.mem_univ x₁) h
  post := Matrix.of fun p q =>
    match p.2, q.2 with
    | Sum.inl j, Sum.inl m => P.post (p.1, j) (q.1, m)
    | Sum.inr bd, Sum.inr inp =>
        if p.1 = inp ∧ bd.1 = decide (S.path inp.2 = none) ∧ bd.2 = q.1 then 1 else 0
    | _, _ => 0
  post_iso := by
    ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [Finset.sum_add_distrib, Matrix.one_apply, Prod.mk.injEq]
    cases m₁ with
    | inl m₁ =>
      cases m₂ with
      | inl m₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
        have hpi := congrFun (congrFun P.post_iso (x₁, m₁)) (x₂, m₂)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hpi
        simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hpi
      | inr c₂ => simp
    | inr c₁ =>
      cases m₂ with
      | inl m₂ => simp
      | inr c₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, Sum.inr.injEq]
        rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single (decide (S.path c₁.2 = none), x₁)]
          · by_cases hx : x₁ = x₂ <;> by_cases hc : c₁ = c₂ <;> simp [hx, hc]
          · intro bd _ hbd
            rcases bd with ⟨b, d⟩
            by_cases hb : b = decide (S.path c₁.2 = none)
            · by_cases hd : d = x₁
              · exact absurd (Prod.ext hb hd) hbd
              · simp [hd]
            · simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro o _ ho; exact Finset.sum_eq_zero fun _ _ => by simp [ho]
        · intro h; exact absurd (Finset.mem_univ c₁) h

/-- Ordered product of slot Kraus operators along `e` up to step `t` (for the dummy wire of
`bypassProtocol`). -/
def bypassProdOp (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) : ℕ → CMatrix (Fin D)
  | 0 => 1
  | t + 1 =>
      if ht : t < P.L then
        TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) * bypassProdOp P A B e t
      else
        bypassProdOp P A B e t

theorem bypassProdOp_complete [NeZero D] (P : Protocol D) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∀ t ≤ P.L, ∀ (l₀ : I ⊕ J), ∑ e : Fin t → I ⊕ J,
      (bypassProdOp P A B (fun s => if h : s.1 < t then e ⟨s.1, h⟩ else l₀) t)ᴴ *
      bypassProdOp P A B (fun s => if h : s.1 < t then e ⟨s.1, h⟩ else l₀) t = 1 := by
  intro t ht l₀
  induction t with
  | zero =>
    simp [bypassProdOp]
  | succ t ih =>
    have hlt : t < P.L := Nat.lt_of_succ_le ht
    have hslot : ∀ b : Bool, ∑ l : I ⊕ J,
        (TC.Protocol.boxKraus A B b l)ᴴ * TC.Protocol.boxKraus A B b l = 1 := by
      intro b
      rw [Fintype.sum_sum_type]
      cases b
      · simpa [TC.Protocol.boxKraus] using hA
      · simpa [TC.Protocol.boxKraus] using hB
    rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (t + 1) => I ⊕ J)).symm
      _ (fun p : (I ⊕ J) × (Fin t → I ⊕ J) =>
        let e' : Fin P.L → I ⊕ J := fun s =>
          if h : s.1 < t + 1 then Fin.snoc (α := fun _ => I ⊕ J) p.2 p.1 ⟨s.1, h⟩ else l₀
        (bypassProdOp P A B e' (t + 1))ᴴ * bypassProdOp P A B e' (t + 1))
      (fun e => by
        have hs : Fin.snoc (α := fun _ => I ⊕ J) (Fin.init e) (e (Fin.last t)) = e :=
          Fin.snoc_init_self e
        simp [Fin.snocEquiv, hs])]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (l : I ⊕ J) (prev : Fin t → I ⊕ J),
        bypassProdOp P A B (fun s => if h : s.1 < t + 1 then
          Fin.snoc (α := fun _ => I ⊕ J) prev l ⟨s.1, h⟩ else l₀) (t + 1) =
        TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l *
          bypassProdOp P A B (fun s => if h : s.1 < t then prev ⟨s.1, h⟩ else l₀) t := by
      intro l prev
      simp only [bypassProdOp, dif_pos hlt]
      congr 1
      · rw [dif_pos (Nat.lt_succ_self t)]
        change TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩)
            (Fin.snoc (α := fun _ => I ⊕ J) prev l (Fin.last t)) =
          TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l
        rw [Fin.snoc_last]
      · have hcongr : ∀ r ≤ t, ∀ (e₁ e₂ : Fin P.L → I ⊕ J),
            (∀ s : Fin P.L, s.1 < r → e₁ s = e₂ s) →
            bypassProdOp P A B e₁ r = bypassProdOp P A B e₂ r := by
          intro r
          induction r with
          | zero => intros; rfl
          | succ r ihr =>
            intro hr e₁ e₂ heq
            have hrL : r < P.L := lt_of_lt_of_le (Nat.lt_of_succ_le hr) hlt.le
            simp only [bypassProdOp, dif_pos hrL]
            rw [heq ⟨r, hrL⟩ (Nat.lt_succ_self r),
              ihr (Nat.le_of_succ_le hr) e₁ e₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs))]
        refine hcongr t le_rfl _ _ fun s hs => ?_
        have hs1 : s.1 < t + 1 := Nat.lt_succ_of_lt hs
        rw [dif_pos hs1, dif_pos hs]
        exact Fin.snoc_castSucc (α := fun _ => I ⊕ J) l prev ⟨s.1, hs⟩
    simp_rw [hstep, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ prev : Fin t → I ⊕ J,
        ∑ l : I ⊕ J,
          (bypassProdOp P A B (fun s => if h : s.1 < t then prev ⟨s.1, h⟩ else l₀) t)ᴴ *
          ((TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l)ᴴ *
            (TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l *
              bypassProdOp P A B (fun s => if h : s.1 < t then prev ⟨s.1, h⟩ else l₀) t)) =
        (bypassProdOp P A B (fun s => if h : s.1 < t then prev ⟨s.1, h⟩ else l₀) t)ᴴ *
          bypassProdOp P A B (fun s => if h : s.1 < t then prev ⟨s.1, h⟩ else l₀) t := by
      intro prev
      let Q := bypassProdOp P A B (fun s => if h : s.1 < t then prev ⟨s.1, h⟩ else l₀) t
      calc ∑ l : I ⊕ J, Qᴴ * ((TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l)ᴴ *
              (TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l * Q))
          = ∑ l : I ⊕ J, Qᴴ * (((TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l)ᴴ *
              TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l) * Q) := by
                simp only [Matrix.mul_assoc]
        _ = Qᴴ * ((∑ l : I ⊕ J, (TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l)ᴴ *
              TC.Protocol.boxKraus A B (P.pattern ⟨t, hlt⟩) l) * Q) := by
                rw [← Matrix.mul_sum, ← Matrix.sum_mul]
        _ = Qᴴ * Q := by rw [hslot, Matrix.one_mul]
    simp_rw [hinner]
    exact ih hlt.le

theorem bypassProtocol_prefixOp {k : ℕ} (S : TC.Sectors k D) (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) (t : ℕ) :
    ∀ (y x : Fin D) (m' m : P.Mem ⊕ ControlTarget D),
      (bypassProtocol S P).prefixOp A B e t (y, m') (x, m) =
        match m', m with
        | Sum.inl m₁, Sum.inl m₂ => P.prefixOp A B e t (y, m₁) (x, m₂)
        | Sum.inr c₁, Sum.inr c₂ => if c₁ = c₂ then bypassProdOp P A B e t y x else 0
        | _, _ => 0 := by
  induction t with
  | zero =>
    intro y x m' m
    simp only [TC.Protocol.prefixOp, bypassProdOp, Matrix.one_apply]
    cases m' with
    | inl m₁ =>
      cases m with
      | inl m₂ =>
        by_cases h1 : y = x
        · by_cases h2 : m₁ = m₂
          · subst h1; subst h2; simp
          · simp [h1, h2]
            intro h; exact h2 (Sum.inl.inj h)
        · simp [h1]
      | inr c₂ => simp
    | inr c₁ =>
      cases m with
      | inl m₂ => simp
      | inr c₂ =>
        by_cases hc : c₁ = c₂
        · by_cases hx : y = x
          · subst hc; subst hx; simp
          · simp [hc, hx]
        · by_cases hx : y = x
          · simp [hc, hx]
            intro h; exact hc (Sum.inr.inj h)
          · simp [hc, hx]
  | succ t ih =>
    intro y x m' m
    by_cases ht : t < P.L
    · rw [TC.Protocol.prefixOp_succ (bypassProtocol S P) A B e ht,
        TC.Protocol.prefixOp_succ P A B e ht]
      simp only [bypassProdOp, dif_pos ht]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      change ∑ u : Fin D, ∑ r : P.Mem ⊕ ControlTarget D, _ = _
      simp_rw [Fintype.sum_sum_type]
      have hih_inl : ∀ (u : Fin D) (m₁ : P.Mem),
          (bypassProtocol S P).prefixOp A B e t (u, Sum.inl m₁) (x, m) =
            match m with
            | Sum.inl m₂ => P.prefixOp A B e t (u, m₁) (x, m₂)
            | Sum.inr _ => 0 := fun u m₁ => by cases m <;> exact ih u x (Sum.inl m₁) _
      have hih_inr : ∀ (u : Fin D) (c₁ : ControlTarget D),
          (bypassProtocol S P).prefixOp A B e t (u, Sum.inr c₁) (x, m) =
            match m with
            | Sum.inl _ => 0
            | Sum.inr c₂ => if c₁ = c₂ then bypassProdOp P A B e t u x else 0 := fun u c₁ => by
        cases m <;> exact ih u x (Sum.inr c₁) _
      simp_rw [hih_inl, hih_inr]
      have hstep : ∀ (u : Fin D) (r : P.Mem ⊕ ControlTarget D),
          (bypassProtocol S P).stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, m') (u, r) =
            match m', r with
            | Sum.inl m₁, Sum.inl r₁ => P.stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, m₁) (u, r₁)
            | Sum.inr c₁, Sum.inr c₂ =>
                if c₁ = c₂ then TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) y u else 0
            | _, _ => 0 := by
        intro u r
        rw [TC.Protocol.stepOp, Matrix.mul_apply, Fintype.sum_prod_type]
        have hsk : (bypassProtocol S P).slotKraus A B ⟨t, ht⟩ (e ⟨t, ht⟩) =
            TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) := rfl
        rw [hsk]
        have hcollapse : ∀ v : Fin D,
            ∑ w : P.Mem ⊕ ControlTarget D,
              (bypassProtocol S P).mid ⟨t, ht⟩ (y, m') (v, w) *
                (TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) ⊗ₖ
                  (1 : CMatrix (P.Mem ⊕ ControlTarget D))) (v, w) (u, r) =
            (bypassProtocol S P).mid ⟨t, ht⟩ (y, m') (v, r) *
              TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) v u := by
          intro v
          rw [Finset.sum_eq_single r]
          · simp [Matrix.kroneckerMap_apply]
          · intro w _ hw; simp [Matrix.kroneckerMap_apply, hw]
          · intro h; exact absurd (Finset.mem_univ r) h
        trans ∑ v : Fin D,
            (bypassProtocol S P).mid ⟨t, ht⟩ (y, m') (v, r) *
              TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) v u
        · exact Finset.sum_congr rfl fun v _ => hcollapse v
        cases m' with
        | inl m₁ =>
          cases r with
          | inl r₁ =>
            change ∑ v : Fin D, P.mid ⟨t, ht⟩ (y, m₁) (v, r₁) *
                TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) v u =
              P.stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, m₁) (u, r₁)
            rw [TC.Protocol.stepOp, Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single r₁]
            · simp [Matrix.kroneckerMap_apply, TC.Protocol.slotKraus]
            · intro w _ hw; simp [Matrix.kroneckerMap_apply, hw]
            · intro h; exact absurd (Finset.mem_univ r₁) h
          | inr c₂ =>
            change ∑ v : Fin D, (0 : ℂ) * _ = 0
            simp
        | inr c₁ =>
          cases r with
          | inl r₁ =>
            change ∑ v : Fin D, (0 : ℂ) * _ = 0
            simp
          | inr c₂ =>
            change ∑ v : Fin D, (if y = v ∧ c₁ = c₂ then (1 : ℂ) else 0) *
                TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) v u =
              if c₁ = c₂ then TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) y u else 0
            rw [Finset.sum_eq_single y]
            · by_cases hc : c₁ = c₂ <;> simp [hc]
            · intro v _ hv; simp [hv.symm]
            · intro h; exact absurd (Finset.mem_univ y) h
      cases m' with
      | inl m₁ =>
        cases m with
        | inl m₂ =>
          have hsub_u : ∀ u : Fin D,
              (∑ m' : P.Mem,
                  (bypassProtocol S P).stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, Sum.inl m₁) (u, Sum.inl m') *
                    P.prefixOp A B e t (u, m') (x, m₂)) +
              (∑ c₁ : ControlTarget D,
                  (bypassProtocol S P).stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, Sum.inl m₁) (u, Sum.inr c₁) *
                    (0 : ℂ)) =
              ∑ m' : P.Mem,
                  P.stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, m₁) (u, m') *
                    P.prefixOp A B e t (u, m') (x, m₂) := by
            intro u
            simp only [mul_zero, Finset.sum_const_zero, add_zero]
            exact Finset.sum_congr rfl fun m' _ => congrArg (· * _) (hstep u (Sum.inl m'))
          change ∑ u : Fin D, _ =
            (P.stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) * P.prefixOp A B e t) (y, m₁) (x, m₂)
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun u _ => hsub_u u
        | inr c₂ =>
          change ∑ u : Fin D, _ = (0 : ℂ)
          refine Finset.sum_eq_zero fun u _ => ?_
          simp only [mul_zero, Finset.sum_const_zero, zero_add]
          refine Finset.sum_eq_zero fun c₁ _ => ?_
          have h0 : (bypassProtocol S P).stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, Sum.inl m₁) (u, Sum.inr c₁) = 0 :=
            hstep u (Sum.inr c₁)
          exact (congrArg (· * _) h0).trans (zero_mul _)
      | inr c₁ =>
        cases m with
        | inl m₂ =>
          change ∑ u : Fin D, _ = (0 : ℂ)
          refine Finset.sum_eq_zero fun u _ => ?_
          simp only [mul_zero, Finset.sum_const_zero, add_zero]
          refine Finset.sum_eq_zero fun m' _ => ?_
          have h0 : (bypassProtocol S P).stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, Sum.inr c₁) (u, Sum.inl m') = 0 :=
            hstep u (Sum.inl m')
          exact (congrArg (· * _) h0).trans (zero_mul _)
        | inr c₂ =>
          have hsub_u : ∀ u : Fin D,
              (∑ m' : P.Mem,
                  (bypassProtocol S P).stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, Sum.inr c₁) (u, Sum.inl m') *
                    (0 : ℂ)) +
              (∑ c' : ControlTarget D,
                  (bypassProtocol S P).stepOp A B ⟨t, ht⟩ (e ⟨t, ht⟩) (y, Sum.inr c₁) (u, Sum.inr c') *
                    (if c' = c₂ then bypassProdOp P A B e t u x else 0)) =
              if c₁ = c₂ then
                TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) y u *
                  bypassProdOp P A B e t u x
              else 0 := by
            intro u
            simp only [mul_zero, Finset.sum_const_zero, zero_add]
            rw [Finset.sum_eq_single c₂]
            · rw [hstep u (Sum.inr c₂)]
              by_cases hc : c₁ = c₂ <;> simp [hc]
            · intro c' _ hc'; simp [hc']
            · intro h; exact absurd (Finset.mem_univ c₂) h
          change ∑ u : Fin D, _ = if c₁ = c₂ then
              (TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) *
                bypassProdOp P A B e t) y x else 0
          trans ∑ u : Fin D, if c₁ = c₂ then
              TC.Protocol.boxKraus A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) y u *
                bypassProdOp P A B e t u x else 0
          · exact Finset.sum_congr rfl fun u _ => hsub_u u
          · by_cases hc : c₁ = c₂
            · simp only [hc, ↓reduceIte, Matrix.mul_apply]
            · simp [hc]
    · rw [TC.Protocol.prefixOp_succ_of_le (bypassProtocol S P) A B e (not_lt.mp ht),
        TC.Protocol.prefixOp_succ_of_le P A B e (not_lt.mp ht)]
      simp only [bypassProdOp, dif_neg ht]
      exact ih y x m' m

theorem bypassProtocol_kraus_inl {k : ℕ} (S : TC.Sectors k D) (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) (j : P.Junk) :
    (bypassProtocol S P).kraus A B (e, Sum.inl j) =
      P.kraus A B (e, j) * ((1 : CMatrix (Fin 2)) ⊗ₖ liveProj S) := by
  ext o inp
  have h1 : ∀ (y x : Fin D) (m' : P.Mem) (m : P.Mem),
      (bypassProtocol S P).pathOp A B e (y, Sum.inl m') (x, Sum.inl m) =
        P.pathOp A B e (y, m') (x, m) := fun y x m' m =>
    bypassProtocol_prefixOp S P A B e P.L y x (Sum.inl m') (Sum.inl m)
  have h2 : ∀ (y x : Fin D) (m' : P.Mem) (c : ControlTarget D),
      (bypassProtocol S P).pathOp A B e (y, Sum.inl m') (x, Sum.inr c) = 0 := fun y x m' c =>
    bypassProtocol_prefixOp S P A B e P.L y x (Sum.inl m') (Sum.inr c)
  have hlhs : (bypassProtocol S P).kraus A B (e, Sum.inl j) o inp =
      if S.path inp.2 = some .zero ∨ S.path inp.2 = some .one then P.kraus A B (e, j) o inp else 0 := by
    rw [TC.Protocol.kraus, Matrix.mul_apply, Fintype.sum_prod_type]
    change ∑ x : Fin D, ∑ m : P.Mem ⊕ ControlTarget D,
        (TC.krausOf (bypassProtocol S P).post (Sum.inl j) *
          (bypassProtocol S P).pathOp A B e) o (x, m) *
        (bypassProtocol S P).pre (x, m) inp = _
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have hmul_inl : ∀ (x : Fin D) (m : P.Mem),
        (TC.krausOf (bypassProtocol S P).post (Sum.inl j) *
          (bypassProtocol S P).pathOp A B e) o (x, Sum.inl m) =
        (TC.krausOf P.post j * P.pathOp A B e) o (x, m) := by
      intro x m
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      change ∑ r : P.Mem ⊕ ControlTarget D, _ = _
      rw [Fintype.sum_sum_type]
      have hpost_inl : ∀ m' : P.Mem,
          TC.krausOf (bypassProtocol S P).post (Sum.inl j) o (y, Sum.inl m') = P.post (o, j) (y, m') :=
        fun _ => rfl
      have hpost_inr : ∀ c : ControlTarget D,
          TC.krausOf (bypassProtocol S P).post (Sum.inl j) o (y, Sum.inr c) = 0 := fun _ => rfl
      simp_rw [hpost_inl, hpost_inr, zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun m' _ => by rw [h1, TC.krausOf_apply]
    have hmul_inr : ∀ (x : Fin D) (c : ControlTarget D),
        (TC.krausOf (bypassProtocol S P).post (Sum.inl j) *
          (bypassProtocol S P).pathOp A B e) o (x, Sum.inr c) = 0 := by
      intro x c
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y _ => ?_
      change ∑ r : P.Mem ⊕ ControlTarget D, _ = 0
      rw [Fintype.sum_sum_type]
      have hpost_inl : ∀ m' : P.Mem,
          TC.krausOf (bypassProtocol S P).post (Sum.inl j) o (y, Sum.inl m') = P.post (o, j) (y, m') :=
        fun _ => rfl
      have hpost_inr : ∀ c' : ControlTarget D,
          TC.krausOf (bypassProtocol S P).post (Sum.inl j) o (y, Sum.inr c') = 0 := fun _ => rfl
      simp_rw [hpost_inl, hpost_inr, zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun m' _ => by rw [h2, mul_zero]
    simp_rw [hmul_inl, hmul_inr, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases hlive : S.path inp.2 = some .zero ∨ S.path inp.2 = some .one
    · simp only [hlive, ↓reduceIte, bypassProtocol, Matrix.of_apply]
      rw [TC.Protocol.kraus, Matrix.mul_apply, Fintype.sum_prod_type]
    · simp only [hlive, ↓reduceIte, bypassProtocol, Matrix.of_apply, mul_zero,
        Finset.sum_const_zero]
  have hrhs : (P.kraus A B (e, j) * ((1 : CMatrix (Fin 2)) ⊗ₖ liveProj S)) o inp =
      if S.path inp.2 = some .zero ∨ S.path inp.2 = some .one then P.kraus A B (e, j) o inp else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single inp.1]
    · rw [Finset.sum_eq_single inp.2]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, liveProj_apply]
        by_cases hlive : S.path inp.2 = some .zero ∨ S.path inp.2 = some .one <;> simp [hlive]
      · intro z _ hz; simp [Matrix.kroneckerMap_apply, liveProj_apply, hz]
      · intro h; exact absurd (Finset.mem_univ inp.2) h
    · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply, hc]
    · intro h; exact absurd (Finset.mem_univ inp.1) h
  exact hlhs.trans hrhs.symm

theorem bypassProtocol_kraus_inr {k : ℕ} (S : TC.Sectors k D) (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) (b : Bool) (d : Fin D) :
    (bypassProtocol S P).kraus A B (e, Sum.inr (b, d)) =
      bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
        ((1 : CMatrix (Fin 2)) ⊗ₖ (if b then S.unusedProj else S.pathProj .bot)) := by
  ext o inp
  rw [TC.Protocol.kraus, Matrix.mul_apply, Fintype.sum_prod_type]
  change ∑ x : Fin D, ∑ m : P.Mem ⊕ ControlTarget D,
      (TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) *
        (bypassProtocol S P).pathOp A B e) o (x, m) *
      (bypassProtocol S P).pre (x, m) inp = _
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hpath_inl : ∀ (y x : Fin D) (c : ControlTarget D) (m : P.Mem),
      (bypassProtocol S P).pathOp A B e (y, Sum.inr c) (x, Sum.inl m) = 0 := fun y x c m =>
    bypassProtocol_prefixOp S P A B e P.L y x (Sum.inr c) (Sum.inl m)
  have hpath_inr : ∀ (y x : Fin D) (c₁ c₂ : ControlTarget D),
      (bypassProtocol S P).pathOp A B e (y, Sum.inr c₁) (x, Sum.inr c₂) =
        if c₁ = c₂ then bypassProdOp P A B e P.L y x else 0 := fun y x c₁ c₂ =>
    bypassProtocol_prefixOp S P A B e P.L y x (Sum.inr c₁) (Sum.inr c₂)
  have hmul_inl : ∀ (x : Fin D) (m : P.Mem),
      (TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) *
        (bypassProtocol S P).pathOp A B e) o (x, Sum.inl m) = 0 := by
    intro x m
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun y _ => ?_
    change ∑ r : P.Mem ⊕ ControlTarget D, _ = 0
    rw [Fintype.sum_sum_type]
    have hpost_inl : ∀ m' : P.Mem,
        TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) o (y, Sum.inl m') = 0 := fun _ => rfl
    have hpost_inr : ∀ c : ControlTarget D,
        TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) o (y, Sum.inr c) =
          if o = c ∧ b = decide (S.path c.2 = none) ∧ d = y then 1 else 0 := fun _ => rfl
    simp_rw [hpost_inl, hpost_inr, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun c _ => by rw [hpath_inl, mul_zero]
  have hmul_inr : ∀ (x : Fin D) (c : ControlTarget D),
      (TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) *
        (bypassProtocol S P).pathOp A B e) o (x, Sum.inr c) =
      if o = c ∧ b = decide (S.path c.2 = none) then bypassProdOp P A B e P.L d x else 0 := by
    intro x c
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single d]
    · change ∑ r : P.Mem ⊕ ControlTarget D, _ = _
      rw [Fintype.sum_sum_type]
      have hpost_inl : ∀ m' : P.Mem,
          TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) o (d, Sum.inl m') = 0 := fun _ => rfl
      have hpost_inr : ∀ c' : ControlTarget D,
          TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) o (d, Sum.inr c') =
            if o = c' ∧ b = decide (S.path c'.2 = none) ∧ d = d then 1 else 0 := fun _ => rfl
      simp_rw [hpost_inl, hpost_inr, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single c]
      · rw [hpath_inr]; simp
      · intro c' _ hc'; rw [hpath_inr]; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro y _ hy
      change ∑ r : P.Mem ⊕ ControlTarget D, _ = 0
      rw [Fintype.sum_sum_type]
      have hpost_inl : ∀ m' : P.Mem,
          TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) o (y, Sum.inl m') = 0 := fun _ => rfl
      have hpost_inr : ∀ c' : ControlTarget D,
          TC.krausOf (bypassProtocol S P).post (Sum.inr (b, d)) o (y, Sum.inr c') =
            if o = c' ∧ b = decide (S.path c'.2 = none) ∧ d = y then 1 else 0 := fun _ => rfl
      simp_rw [hpost_inl, hpost_inr, zero_mul, Finset.sum_const_zero, zero_add]
      exact Finset.sum_eq_zero fun c' _ => by simp [hy.symm]
    · intro h; exact absurd (Finset.mem_univ d) h
  have hpre_inr : ∀ (x : Fin D) (c : ControlTarget D),
      (bypassProtocol S P).pre (x, Sum.inr c) inp =
        if ¬(S.path inp.2 = some .zero ∨ S.path inp.2 = some .one) ∧
            x = S.lvl .bot 0 0 ∧ c = inp then 1 else 0 := fun _ _ => rfl
  simp_rw [hmul_inl, hmul_inr, hpre_inr, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single (S.lvl .bot 0 0)]
  · rw [Finset.sum_eq_single inp]
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.one_apply]
      cases b
      · by_cases hbot : S.path inp.2 = some .bot
        · have hnotlive : ¬ (S.path inp.2 = some .zero ∨ S.path inp.2 = some .one) := by
            rw [hbot]; simp
          have hnotnone : S.path inp.2 ≠ none := by rw [hbot]; simp
          by_cases ho : o = inp
          · subst ho
            simp [hbot, TC.Sectors.pathProj_apply]
          · have hr : (if o.1 = inp.1 then (1 : ℂ) else 0) * S.pathProj .bot o.2 inp.2 = 0 := by
              by_cases h1 : o.1 = inp.1
              · by_cases h2 : o.2 = inp.2
                · exact absurd (Prod.ext h1 h2) ho
                · simp only [TC.Sectors.pathProj_apply, h2, false_and, ↓reduceIte, mul_zero]
              · simp only [h1, ↓reduceIte, zero_mul]
            simp only [ho, false_and, ↓reduceIte, zero_mul, Bool.false_eq_true, hr, mul_zero]
        · have hR : S.pathProj .bot o.2 inp.2 = 0 := by
            rw [TC.Sectors.pathProj_apply]
            split_ifs with h
            · exact absurd (h.1 ▸ h.2) hbot
            · rfl
          by_cases hnone : S.path inp.2 = none
          · simp only [hnone, decide_true, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul,
              hR, mul_zero]
          · have hlive : S.path inp.2 = some .zero ∨ S.path inp.2 = some .one := by
              cases hp : S.path inp.2 with
              | none => exact absurd hp hnone
              | some p => cases p <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hp hbot]
            simp only [hlive, not_true_eq_false, false_and, ↓reduceIte, mul_zero,
              Bool.false_eq_true, hR]
      · by_cases hnone : S.path inp.2 = none
        · have hnotlive : ¬ (S.path inp.2 = some .zero ∨ S.path inp.2 = some .one) := by
            rw [hnone]; simp
          by_cases ho : o = inp
          · subst ho
            simp [hnone, TC.Sectors.unusedProj_apply]
          · have hr : (if o.1 = inp.1 then (1 : ℂ) else 0) * S.unusedProj o.2 inp.2 = 0 := by
              by_cases h1 : o.1 = inp.1
              · by_cases h2 : o.2 = inp.2
                · exact absurd (Prod.ext h1 h2) ho
                · simp only [TC.Sectors.unusedProj_apply, h2, false_and, ↓reduceIte, mul_zero]
              · simp only [h1, ↓reduceIte, zero_mul]
            simp only [ho, false_and, ↓reduceIte, zero_mul, hr, mul_zero]
        · have hR : S.unusedProj o.2 inp.2 = 0 := by
            rw [TC.Sectors.unusedProj_apply]
            split_ifs with h
            · exact absurd (h.1 ▸ h.2) hnone
            · rfl
          simp only [hnone, decide_false, Bool.true_eq_false, and_false, ↓reduceIte, zero_mul,
            hR, mul_zero]
    · intro c _ hc; simp only [hc, and_false, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ inp) h
  · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp only [hx, false_and, and_false, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (S.lvl .bot 0 0)) h

theorem bypassProtocol_channel {k : ℕ} [NeZero D] (S : TC.Sectors k D) (P : Protocol D) {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (bypassProtocol S P).channel A B hA hB =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![P.channel A B hA hB,
          Channel.idChannel (ControlTarget D),
          Channel.idChannel (ControlTarget D)] := by
  apply TC.channel_ext
  refine LinearMap.ext fun ρ => ?_
  rw [TC.Protocol.channel_kraus, TC.ofKraus_apply, Fintype.sum_prod_type]
  change ∑ e : Fin P.L → I ⊕ J, ∑ j : P.Junk ⊕ (Bool × Fin D),
    (bypassProtocol S P).kraus A B (e, j) * ρ * ((bypassProtocol S P).kraus A B (e, j))ᴴ = _
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hinl : ∑ e : Fin P.L → I ⊕ J, ∑ j : P.Junk,
      (bypassProtocol S P).kraus A B (e, Sum.inl j) * ρ *
        ((bypassProtocol S P).kraus A B (e, Sum.inl j))ᴴ =
      (P.channel A B hA hB).map
        (((1 : CMatrix (Fin 2)) ⊗ₖ liveProj S) * ρ * ((1 : CMatrix (Fin 2)) ⊗ₖ liveProj S)ᴴ) := by
    rw [TC.Protocol.channel_kraus, TC.ofKraus_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    rw [bypassProtocol_kraus_inl]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum_norm : ∑ e : Fin P.L → I ⊕ J, ∑ d : Fin D,
      bypassProdOp P A B e P.L d (S.lvl .bot 0 0) *
        star (bypassProdOp P A B e P.L d (S.lvl .bot 0 0)) = 1 := by
    haveI : Nonempty I := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 := congrFun (congrFun hA (0 : Fin D)) (0 : Fin D)
      simp at h1
    let l₀ : I ⊕ J := Sum.inl (Classical.arbitrary I)
    have hcomp := bypassProdOp_complete P A B hA hB P.L le_rfl l₀
    have hpt := congrFun (congrFun hcomp (S.lvl .bot 0 0)) (S.lvl .bot 0 0)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, ↓reduceIte] at hpt
    have heq : ∀ e : Fin P.L → I ⊕ J,
        bypassProdOp P A B (fun s => if h : s.1 < P.L then e ⟨s.1, h⟩ else l₀) P.L =
          bypassProdOp P A B e P.L := by
      intro e
      congr 1
      funext s
      simp [s.2]
    simp_rw [heq] at hpt
    simpa only [mul_comm] using hpt
  have hinr : ∑ e : Fin P.L → I ⊕ J, ∑ bd : Bool × Fin D,
      (bypassProtocol S P).kraus A B (e, Sum.inr bd) * ρ *
        ((bypassProtocol S P).kraus A B (e, Sum.inr bd))ᴴ =
      ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) * ρ *
        ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot)ᴴ +
      ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj) * ρ *
        ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj)ᴴ := by
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
      bypassProtocol_kraus_inr]
    have hbot : ∑ e : Fin P.L → I ⊕ J, ∑ d : Fin D,
        (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
          ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot)) * ρ *
        (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
          ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot))ᴴ =
        ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) * ρ *
          ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot)ᴴ := by
      have hterm : ∀ e d,
          (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
            ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot)) * ρ *
          (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
            ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot))ᴴ =
          (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) *
            star (bypassProdOp P A B e P.L d (S.lvl .bot 0 0))) •
          (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) * ρ *
            ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot)ᴴ) := by
        intro e d
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp_rw [hterm, ← Finset.sum_smul, hsum_norm, one_smul]
    have hun : ∑ e : Fin P.L → I ⊕ J, ∑ d : Fin D,
        (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
          ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj)) * ρ *
        (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
          ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj))ᴴ =
        ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj) * ρ *
          ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj)ᴴ := by
      have hterm : ∀ e d,
          (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
            ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj)) * ρ *
          (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) •
            ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj))ᴴ =
          (bypassProdOp P A B e P.L d (S.lvl .bot 0 0) *
            star (bypassProdOp P A B e P.L d (S.lvl .bot 0 0))) •
          (((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj) * ρ *
            ((1 : CMatrix (Fin 2)) ⊗ₖ S.unusedProj)ᴴ) := by
        intro e d
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp_rw [hterm, ← Finset.sum_smul, hsum_norm, one_smul]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hbot, hun, add_comm]
  rw [hinl, hinr]
  change _ = ICO.InstrumentCompression.adaptiveMap (sectorSplitInstr S)
    ![P.channel A B hA hB, Channel.idChannel (ControlTarget D),
      Channel.idChannel (ControlTarget D)] ρ
  rw [ICO.InstrumentCompression.adaptiveMap_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sectorSplitInstr, sectorProj, TC.idChannel_map_apply, add_assoc]

/-! ### Slot-gadget protocol wrapping (`wrapProtocol`) -/

section WrapProtocol

attribute [local instance] Classical.decEq

variable {D : ℕ} (GA GB : CoherentGadget D)

/-- Non-dependent encoder for box `b` (`false` = `GA`, `true` = `GB`) into `Fin D × (GA.Tag ⊕ GB.Tag)`. -/
def encOf (b : Bool) : Matrix (Fin D × (GA.Tag ⊕ GB.Tag)) (Fin D) ℂ :=
  Matrix.of fun p x =>
    match b, p.2 with
    | false, Sum.inl tA => GA.E (p.1, tA) x
    | true, Sum.inr tB => GB.E (p.1, tB) x
    | _, _ => 0

theorem encOf_iso (b : Bool) : (encOf GA GB b)ᴴ * encOf GA GB b = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Matrix.conjTranspose_apply, encOf, Matrix.of_apply]
  cases b
  · simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have h := congrFun (congrFun GA.E_iso x) y
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    simpa [Matrix.conjTranspose_apply] using h
  · simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have h := congrFun (congrFun GB.E_iso x) y
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    simpa [Matrix.conjTranspose_apply] using h

/-- Non-dependent decoder isometry for box `b` from `Fin D × (GA.Tag ⊕ GB.Tag)` into
`Fin D × ((GA.Anc ⊕ GB.Anc) ⊕ (GA.Tag ⊕ GB.Tag))`. -/
def decOf (b : Bool) :
    Matrix (Fin D × ((GA.Anc ⊕ GB.Anc) ⊕ (GA.Tag ⊕ GB.Tag))) (Fin D × (GA.Tag ⊕ GB.Tag)) ℂ :=
  Matrix.of fun p q =>
    match b, p.2, q.2 with
    | false, Sum.inl (Sum.inl aA), Sum.inl tA => GA.D_op aA p.1 (q.1, tA)
    | false, Sum.inr (Sum.inr tB'), Sum.inr tB => if p.1 = q.1 ∧ tB' = tB then 1 else 0
    | true, Sum.inl (Sum.inr aB), Sum.inr tB => GB.D_op aB p.1 (q.1, tB)
    | true, Sum.inr (Sum.inl tA'), Sum.inl tA => if p.1 = q.1 ∧ tA' = tA then 1 else 0
    | _, _, _ => 0

theorem decOf_iso (b : Bool) : (decOf GA GB b)ᴴ * decOf GA GB b = 1 := by
  ext ⟨x₁, t₁⟩ ⟨x₂, t₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Matrix.conjTranspose_apply, decOf, Matrix.of_apply]
  cases b
  · cases t₁ with
    | inl t₁ =>
      cases t₂ with
      | inl t₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply,
          Prod.mk.injEq, Sum.inl.injEq]
        have h := congrFun (congrFun GA.D_complete (x₁, t₁)) (x₂, t₂)
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply, Prod.mk.injEq] at h
        rw [Finset.sum_comm] at h
        exact h
      | inr t₂ => simp
    | inr t₁ =>
      cases t₂ with
      | inl t₂ => simp
      | inr t₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply,
          Prod.mk.injEq, Sum.inr.injEq]
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single t₁]
          · by_cases hx : x₁ = x₂ <;> by_cases ht : t₁ = t₂ <;> simp [hx, ht]
          · intro t _ ht; simp [ht]
          · intro h; exact absurd (Finset.mem_univ t₁) h
        · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
        · intro h; exact absurd (Finset.mem_univ x₁) h
  · cases t₁ with
    | inl t₁ =>
      cases t₂ with
      | inl t₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, Matrix.one_apply,
          Prod.mk.injEq, Sum.inl.injEq]
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single t₁]
          · by_cases hx : x₁ = x₂ <;> by_cases ht : t₁ = t₂ <;> simp [hx, ht]
          · intro t _ ht; simp [ht]
          · intro h; exact absurd (Finset.mem_univ t₁) h
        · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
        · intro h; exact absurd (Finset.mem_univ x₁) h
      | inr t₂ => simp
    | inr t₁ =>
      cases t₂ with
      | inl t₂ => simp
      | inr t₂ =>
        simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, Matrix.one_apply,
          Prod.mk.injEq, Sum.inr.injEq]
        have h := congrFun (congrFun GB.D_complete (x₁, t₁)) (x₂, t₂)
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply, Prod.mk.injEq] at h
        rw [Finset.sum_comm] at h
        exact h

abbrev WrapTag := GA.Tag ⊕ GB.Tag
abbrev WrapAnc := (GA.Anc ⊕ GB.Anc) ⊕ (GA.Tag ⊕ GB.Tag)

/-- Prefix ancilla record: slots `< t` filled by `prev`, slots `≥ t` blank (`none`). -/
def prefixAnc (L t : ℕ) (prev : Fin t → WrapAnc GA GB) : Fin L → Option (WrapAnc GA GB) :=
  fun i => if h : (i : ℕ) < t then some (prev ⟨i, h⟩) else none

theorem prefixAnc_injective {L t : ℕ} (ht : t ≤ L) :
    Function.Injective (prefixAnc GA GB L t) := by
  intro f g hfg
  funext ⟨i, hi⟩
  have h := congrFun hfg ⟨i, lt_of_lt_of_le hi ht⟩
  simp [prefixAnc, hi] at h
  exact h

/-- Memory of `wrapProtocol P GA GB`. -/
abbrev WrapMem (P : Protocol D) :=
  Fin (P.L + 1) × P.Mem × Option (WrapTag GA GB) × (Fin P.L → Option (WrapAnc GA GB))

/-- Junk of `wrapProtocol P GA GB`. -/
abbrev WrapJunk (P : Protocol D) :=
  P.Junk × (Fin (P.L + 1) × Option (WrapTag GA GB) × (Fin P.L → Option (WrapAnc GA GB)))

/-- Input-subspace embedding for slot `j` of `wrapProtocol` (clock `= j`, tag `= some t`,
ancillas `= prefixAnc j prev`). -/
def wrapEmbIn (P : Protocol D) (j : Fin P.L) :
    Matrix (Fin D × WrapMem GA GB P)
      (Fin D × P.Mem × WrapTag GA GB × (Fin j → WrapAnc GA GB)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.1 = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ∧ p.2.2.1 = q.2.1 ∧
        p.2.2.2.1 = some q.2.2.1 ∧ p.2.2.2.2 = prefixAnc GA GB P.L j.1 q.2.2.2 then 1 else 0

/-- Output-subspace embedding for slot `j` of `wrapProtocol` (clock `= j + 1`, tag `= st`,
ancillas `= prefixAnc (j + 1) next`). -/
def wrapEmbOut (P : Protocol D) (j : Fin P.L) :
    Matrix (Fin D × WrapMem GA GB P)
      (Fin D × P.Mem × Option (WrapTag GA GB) × (Fin (j.1 + 1) → WrapAnc GA GB)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.1 = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∧ p.2.2.1 = q.2.1 ∧
        p.2.2.2.1 = q.2.2.1 ∧ p.2.2.2.2 = prefixAnc GA GB P.L (j.1 + 1) q.2.2.2 then 1 else 0

theorem wrapEmbIn_iso (P : Protocol D) (j : Fin P.L) :
    (wrapEmbIn GA GB P j)ᴴ * wrapEmbIn GA GB P j = 1 := by
  ext ⟨x₁, m₁, t₁, prev₁⟩ ⟨x₂, m₂, t₂, prev₂⟩
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (x₁, (⟨j.1, Nat.lt_succ_of_lt j.2⟩, m₁, some t₁,
      prefixAnc GA GB P.L j.1 prev₁))]
  · simp only [wrapEmbIn, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq, Option.some.injEq]
    have hinj : prefixAnc GA GB P.L j.1 prev₁ = prefixAnc GA GB P.L j.1 prev₂ ↔ prev₁ = prev₂ :=
      (prefixAnc_injective GA GB j.2.le).eq_iff
    by_cases h1 : x₁ = x₂ <;> by_cases h2 : m₁ = m₂ <;> by_cases h3 : t₁ = t₂ <;>
      by_cases h4 : prev₁ = prev₂ <;> simp [h1, h2, h3, h4, hinj]
  · intro p _ hp
    simp only [wrapEmbIn, Matrix.conjTranspose_apply, Matrix.of_apply]
    split_ifs with h
    · exfalso
      apply hp
      rcases p with ⟨x, c, m, st, ab⟩
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wrapEmbOut_iso (P : Protocol D) (j : Fin P.L) :
    (wrapEmbOut GA GB P j)ᴴ * wrapEmbOut GA GB P j = 1 := by
  ext ⟨x₁, m₁, st₁, next₁⟩ ⟨x₂, m₂, st₂, next₂⟩
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (x₁, (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, m₁, st₁,
      prefixAnc GA GB P.L (j.1 + 1) next₁))]
  · simp only [wrapEmbOut, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq]
    have hinj : prefixAnc GA GB P.L (j.1 + 1) next₁ = prefixAnc GA GB P.L (j.1 + 1) next₂ ↔
        next₁ = next₂ :=
      (prefixAnc_injective GA GB j.2).eq_iff
    by_cases h1 : x₁ = x₂ <;> by_cases h2 : m₁ = m₂ <;> by_cases h3 : st₁ = st₂ <;>
      by_cases h4 : next₁ = next₂ <;> simp [h1, h2, h3, h4, hinj]
  · intro p _ hp
    simp only [wrapEmbOut, Matrix.conjTranspose_apply, Matrix.of_apply]
    split_ifs with h
    · exfalso
      apply hp
      rcases p with ⟨x, c, m, st, ab⟩
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wrapEmbIn_mul_wrapEmbOut (P : Protocol D) (j : Fin P.L) :
    (wrapEmbIn GA GB P j)ᴴ * wrapEmbOut GA GB P j = 0 := by
  ext q₁ q₂
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [wrapEmbIn, wrapEmbOut, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2
  · exfalso
    have hc : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (P.L + 1)) = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ :=
      h1.2.1.symm.trans h2.2.1
    exact Nat.ne_of_lt (Nat.lt_succ_self j.1) (congrArg Fin.val hc)
  · simp
  · simp
  · simp

/-- Slot-`j` step isometry: `decOf (P.pattern j)` (appending ancilla to `prev`), then `P.mid j`,
then `encOf (P.pattern (j+1))` (if `j + 1 < P.L`, else `st = none`). -/
def wrapStepIso (P : Protocol D) (j : Fin P.L) :
    Matrix (Fin D × P.Mem × Option (WrapTag GA GB) × (Fin (j.1 + 1) → WrapAnc GA GB))
      (Fin D × P.Mem × WrapTag GA GB × (Fin j → WrapAnc GA GB)) ℂ :=
  let stepD : Matrix (Fin D × P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB))
      (Fin D × P.Mem × WrapTag GA GB × (Fin j → WrapAnc GA GB)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ Fin.init p.2.2 = q.2.2.2 then
        decOf GA GB (P.pattern j) (p.1, p.2.2 (Fin.last j.1)) (q.1, q.2.2.1)
      else 0
  let stepM : CMatrix (Fin D × P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB)) :=
    Matrix.of fun p q =>
      if p.2.2 = q.2.2 then P.mid j (p.1, p.2.1) (q.1, q.2.1) else 0
  let stepE : Matrix (Fin D × P.Mem × Option (WrapTag GA GB) × (Fin (j.1 + 1) → WrapAnc GA GB))
      (Fin D × P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ p.2.2.2 = q.2.2 then
        if h : j.1 + 1 < P.L then
          match p.2.2.1 with
          | some t => encOf GA GB (P.pattern ⟨j.1 + 1, h⟩) (p.1, t) q.1
          | none => 0
        else
          if p.2.2.1 = none ∧ p.1 = q.1 then 1 else 0
      else 0
  stepE * stepM * stepD

theorem wrapStepIso_iso (P : Protocol D) (j : Fin P.L) :
    (wrapStepIso GA GB P j)ᴴ * wrapStepIso GA GB P j = 1 := by
  dsimp only [wrapStepIso]
  set stepD : Matrix (Fin D × P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB))
      (Fin D × P.Mem × WrapTag GA GB × (Fin j → WrapAnc GA GB)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ Fin.init p.2.2 = q.2.2.2 then
        decOf GA GB (P.pattern j) (p.1, p.2.2 (Fin.last j.1)) (q.1, q.2.2.1)
      else 0
  set stepM : CMatrix (Fin D × P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB)) :=
    Matrix.of fun p q =>
      if p.2.2 = q.2.2 then P.mid j (p.1, p.2.1) (q.1, q.2.1) else 0
  set stepE : Matrix (Fin D × P.Mem × Option (WrapTag GA GB) × (Fin (j.1 + 1) → WrapAnc GA GB))
      (Fin D × P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ p.2.2.2 = q.2.2 then
        if h : j.1 + 1 < P.L then
          match p.2.2.1 with
          | some t => encOf GA GB (P.pattern ⟨j.1 + 1, h⟩) (p.1, t) q.1
          | none => 0
        else
          if p.2.2.1 = none ∧ p.1 = q.1 then 1 else 0
      else 0
  have hE : stepEᴴ * stepE = 1 := by
    ext ⟨x₁, m₁, next₁⟩ ⟨x₂, m₂, next₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ y : Fin D, ∑ p : P.Mem × Option (WrapTag GA GB) × (Fin (j.1 + 1) → WrapAnc GA GB),
        stepEᴴ (x₁, m₁, next₁) (y, p) * stepE (y, p) (x₂, m₂, next₂) =
        if m₁ = m₂ ∧ next₁ = next₂ then
          if h : j.1 + 1 < P.L then
            ∑ t : WrapTag GA GB,
              star (encOf GA GB (P.pattern ⟨j.1 + 1, h⟩) (y, t) x₁) *
                encOf GA GB (P.pattern ⟨j.1 + 1, h⟩) (y, t) x₂
          else if y = x₁ ∧ y = x₂ then 1 else 0
        else 0 := by
      intro y
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m₁]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single next₁]
        · by_cases hm : m₁ = m₂ <;> by_cases hn : next₁ = next₂
          · subst hm; subst hn
            simp only [stepE, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, and_self]
            by_cases hlt : j.1 + 1 < P.L
            · rw [dif_pos hlt, Fintype.sum_option]
              simp [hlt]
            · rw [dif_neg hlt, Fintype.sum_option]
              simp only [hlt, ↓reduceDIte, ↓reduceIte, true_and, reduceCtorEq, false_and,
                star_zero, zero_mul, Finset.sum_const_zero, add_zero]
              by_cases h1 : y = x₁ <;> by_cases h2 : y = x₂ <;> simp [h1, h2]
          · simp [stepE, hm, hn]
          · simp [stepE, hm, hn]
          · simp [stepE, hm, hn]
        · intro next _ hne
          exact Finset.sum_eq_zero fun _ _ => by simp [stepE, hne]
        · intro h; exact absurd (Finset.mem_univ next₁) h
      · intro m _ hne
        exact Finset.sum_eq_zero fun _ _ => by simp [stepE, hne]
      · intro h; exact absurd (Finset.mem_univ m₁) h
    simp_rw [h1]
    by_cases hmn : m₁ = m₂ ∧ next₁ = next₂
    · rcases hmn with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self, Matrix.one_apply, Prod.mk.injEq, and_true]
      by_cases hlt : j.1 + 1 < P.L
      · simp_rw [dif_pos hlt]
        have he := congrFun (congrFun (encOf_iso GA GB (P.pattern ⟨j.1 + 1, hlt⟩)) x₁) x₂
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at he
        simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using he
      · simp_rw [dif_neg hlt]
        rw [Finset.sum_eq_single x₁]
        · by_cases hx : x₁ = x₂ <;> simp [hx]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ x₁) h
    · simp [hmn]
  have hM : stepMᴴ * stepM = 1 := by
    ext ⟨x₁, m₁, next₁⟩ ⟨x₂, m₂, next₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ y : Fin D, ∑ p : P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB),
        stepMᴴ (x₁, m₁, next₁) (y, p) * stepM (y, p) (x₂, m₂, next₂) =
        if next₁ = next₂ then
          ∑ m : P.Mem, star (P.mid j (y, m) (x₁, m₁)) * P.mid j (y, m) (x₂, m₂)
        else 0 := by
      intro y
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single next₁]
      · by_cases hn : next₁ = next₂
        · subst hn; simp [stepM]
        · simp [stepM, hn]
      · intro next _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [stepM, hne]
      · intro h; exact absurd (Finset.mem_univ next₁) h
    simp_rw [h1]
    by_cases hn : next₁ = next₂
    · subst hn
      simp only [↓reduceIte]
      have hu := Matrix.mem_unitaryGroup_iff'.mp (P.mid_unitary j)
      rw [Matrix.star_eq_conjTranspose] at hu
      have hpt := congrFun (congrFun hu (x₁, m₁)) (x₂, m₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hpt
      simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hpt
    · simp [hn]
  have hD : stepDᴴ * stepD = 1 := by
    ext ⟨x₁, m₁, t₁, prev₁⟩ ⟨x₂, m₂, t₂, prev₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ y : Fin D, ∑ p : P.Mem × (Fin (j.1 + 1) → WrapAnc GA GB),
        stepDᴴ (x₁, m₁, t₁, prev₁) (y, p) * stepD (y, p) (x₂, m₂, t₂, prev₂) =
        if m₁ = m₂ ∧ prev₁ = prev₂ then
          ∑ a : WrapAnc GA GB,
            star (decOf GA GB (P.pattern j) (y, a) (x₁, t₁)) *
              decOf GA GB (P.pattern j) (y, a) (x₂, t₂)
        else 0 := by
      intro y
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m₁]
      · by_cases hm : m₁ = m₂
        · subst hm
          rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (j.1 + 1) => WrapAnc GA GB)).symm
            _ (fun pa : WrapAnc GA GB × (Fin j.1 → WrapAnc GA GB) =>
              stepDᴴ (x₁, m₁, t₁, prev₁) (y, m₁, Fin.snoc pa.2 pa.1) *
                stepD (y, m₁, Fin.snoc pa.2 pa.1) (x₂, m₁, t₂, prev₂))
            (fun next => by simp [Fin.snocEquiv])]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single prev₁]
          · by_cases hp : prev₁ = prev₂
            · subst hp
              simp [stepD]
            · simp [stepD, hp]
          · intro prev _ hne
            exact Finset.sum_eq_zero fun _ _ => by simp [stepD, hne]
          · intro h; exact absurd (Finset.mem_univ prev₁) h
        · simp only [hm, false_and, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ => by simp [stepD, hm]
      · intro m _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [stepD, hne]
      · intro h; exact absurd (Finset.mem_univ m₁) h
    simp_rw [h1]
    by_cases hmp : m₁ = m₂ ∧ prev₁ = prev₂
    · rcases hmp with ⟨rfl, rfl⟩
      simp only [↓reduceIte, and_self]
      have hd := congrFun (congrFun (decOf_iso GA GB (P.pattern j)) (x₁, t₁)) (x₂, t₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hd
      simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hd
    · simp only [hmp, ↓reduceIte, Finset.sum_const_zero]
      rw [Matrix.one_apply]
      split_ifs with h
      · rcases Prod.mk.inj h with ⟨_, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, h''⟩
        rcases Prod.mk.inj h'' with ⟨_, rfl⟩
        exact absurd ⟨rfl, rfl⟩ hmp
      · rfl
  calc (stepE * stepM * stepD)ᴴ * (stepE * stepM * stepD)
      = stepDᴴ * (stepMᴴ * ((stepEᴴ * stepE) * stepM)) * stepD := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = stepDᴴ * (stepMᴴ * stepM) * stepD := by rw [hE, Matrix.one_mul]
    _ = stepDᴴ * stepD := by rw [hM, Matrix.mul_one]
    _ = 1 := hD

/-- The Stinespring-wrapped protocol `wrapProtocol GA GB P`: same `L` and `pattern` as `P`,
wrapping every `false`-slot with `GA` and every `true`-slot with `GB`. -/
def wrapProtocol (GA GB : CoherentGadget D) (P : Protocol D) : Protocol D where
  L := P.L
  pattern := P.pattern
  Mem := WrapMem GA GB P
  Junk := WrapJunk GA GB P
  pre := Matrix.of fun p inp =>
    if p.2.1 = ⟨0, Nat.zero_lt_succ P.L⟩ ∧ p.2.2.2.2 = (fun _ => none) then
      if h0 : 0 < P.L then
        match p.2.2.2.1 with
        | some t => ∑ w : Fin D, encOf GA GB (P.pattern ⟨0, h0⟩) (p.1, t) w * P.pre (w, p.2.2.1) inp
        | none => 0
      else
        if p.2.2.2.1 = none then P.pre (p.1, p.2.2.1) inp else 0
    else 0
  pre_iso := by
    ext inp₁ inp₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ x : Fin D, ∑ mem : WrapMem GA GB P,
        star (if mem.1 = ⟨0, Nat.zero_lt_succ P.L⟩ ∧ mem.2.2.2 = (fun _ => none) then
          if h0 : 0 < P.L then
            match mem.2.2.1 with
            | some t => ∑ w : Fin D, encOf GA GB (P.pattern ⟨0, h0⟩) (x, t) w * P.pre (w, mem.2.1) inp₁
            | none => 0
          else if mem.2.2.1 = none then P.pre (x, mem.2.1) inp₁ else 0
        else 0) *
        (if mem.1 = ⟨0, Nat.zero_lt_succ P.L⟩ ∧ mem.2.2.2 = (fun _ => none) then
          if h0 : 0 < P.L then
            match mem.2.2.1 with
            | some t => ∑ w : Fin D, encOf GA GB (P.pattern ⟨0, h0⟩) (x, t) w * P.pre (w, mem.2.1) inp₂
            | none => 0
          else if mem.2.2.1 = none then P.pre (x, mem.2.1) inp₂ else 0
        else 0) =
        ∑ m : P.Mem,
          if h0 : 0 < P.L then
            ∑ t : WrapTag GA GB,
              star (∑ w : Fin D, encOf GA GB (P.pattern ⟨0, h0⟩) (x, t) w * P.pre (w, m) inp₁) *
                (∑ w : Fin D, encOf GA GB (P.pattern ⟨0, h0⟩) (x, t) w * P.pre (w, m) inp₂)
          else star (P.pre (x, m) inp₁) * P.pre (x, m) inp₂ := by
      intro x
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ P.L⟩]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (fun _ => none)]
        · by_cases h0 : 0 < P.L
          · rw [dif_pos h0, Fintype.sum_option]
            simp [dif_pos h0]
          · rw [dif_neg h0, Fintype.sum_option]
            simp [dif_neg h0]
        · intro ab _ hab; exact Finset.sum_eq_zero fun _ _ => by simp [hab]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have hc' : c ≠ 0 := hc
        exact Finset.sum_eq_zero fun _ _ => by simp [hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    simp_rw [h1]
    by_cases h0 : 0 < P.L
    · simp_rw [dif_pos h0]
      rw [Finset.sum_comm]
      have hm : ∀ m : P.Mem,
          ∑ x : Fin D, ∑ t : WrapTag GA GB,
            star (∑ w : Fin D, encOf GA GB (P.pattern ⟨0, h0⟩) (x, t) w * P.pre (w, m) inp₁) *
              (∑ w : Fin D, encOf GA GB (P.pattern ⟨0, h0⟩) (x, t) w * P.pre (w, m) inp₂) =
          ∑ w : Fin D, star (P.pre (w, m) inp₁) * P.pre (w, m) inp₂ := by
        intro m
        let u₁ : Fin D → ℂ := fun w => P.pre (w, m) inp₁
        let u₂ : Fin D → ℂ := fun w => P.pre (w, m) inp₂
        let E := encOf GA GB (P.pattern ⟨0, h0⟩)
        have hdot : star (E *ᵥ u₁) ⬝ᵥ (E *ᵥ u₂) = star u₁ ⬝ᵥ u₂ := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            encOf_iso GA GB, Matrix.vecMul_one]
        simpa [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, E, u₁, u₂] using hdot
      simp_rw [hm]
      rw [Finset.sum_comm]
      have hpi := congrFun (congrFun P.pre_iso inp₁) inp₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hpi
      simpa [Matrix.conjTranspose_apply] using hpi
    · simp_rw [dif_neg h0]
      have hpi := congrFun (congrFun P.pre_iso inp₁) inp₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hpi
      simpa [Matrix.conjTranspose_apply] using hpi
  mid j := TC.TCCompileAux.blockUnitary (wrapEmbIn GA GB P j) (wrapEmbOut GA GB P j)
    (wrapStepIso GA GB P j)
  mid_unitary j := TC.TCCompileAux.blockUnitary_mem_unitaryGroup
    (wrapEmbIn_iso GA GB P j) (wrapEmbOut_iso GA GB P j)
    (wrapStepIso_iso GA GB P j) (wrapEmbIn_mul_wrapEmbOut GA GB P j)
  post := Matrix.of fun p q =>
    if p.2.2 = (q.2.1, q.2.2.2) then P.post (p.1, p.2.1) (q.1, q.2.2.1) else 0
  post_iso := by
    ext ⟨x₁, c₁, m₁, st₁, ab₁⟩ ⟨x₂, c₂, m₂, st₂, ab₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ o : ControlTarget D,
        ∑ p : WrapJunk GA GB P,
          star (if p.2 = (c₁, st₁, ab₁) then P.post (o, p.1) (x₁, m₁) else 0) *
            (if p.2 = (c₂, st₂, ab₂) then P.post (o, p.1) (x₂, m₂) else 0) =
        if (c₁, st₁, ab₁) = (c₂, st₂, ab₂) then
          ∑ j : P.Junk, star (P.post (o, j) (x₁, m₁)) * P.post (o, j) (x₂, m₂)
        else 0 := by
      intro o
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (c₁, st₁, ab₁)]
      · by_cases h : (c₁, st₁, ab₁) = (c₂, st₂, ab₂)
        · rw [h]; simp
        · simp [h]
      · intro r _ hr; exact Finset.sum_eq_zero fun _ _ => by simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    simp_rw [h1]
    by_cases h : (c₁, st₁, ab₁) = (c₂, st₂, ab₂)
    · rcases Prod.mk.inj h with ⟨rfl, h'⟩
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true]
      have hpi := congrFun (congrFun P.post_iso (x₁, m₁)) (x₂, m₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hpi
      simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using hpi
    · simp only [h, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq]
      split_ifs with heq
      · rcases heq with ⟨_, rfl, _, rfl, rfl⟩
        exact absurd rfl h
      · rfl

/-- Single-slot wrapped Kraus operator matched with recorded ancilla `a`. -/
def wrapStepMatch {I J : Type} (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (b : Bool) (l : I ⊕ J) (a : WrapAnc GA GB) : CMatrix (Fin D) :=
  match b, l, a with
  | false, Sum.inl i, Sum.inl (Sum.inl aA) => GA.wrapKraus A (i, aA)
  | true, Sum.inr j, Sum.inl (Sum.inr aB) => GB.wrapKraus B (j, aB)
  | _, _, _ => 0

theorem decOf_mul_slotKraus_mul_encOf {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (b : Bool) (l : I ⊕ J) (a : WrapAnc GA GB) (z w : Fin D) :
    ∑ y : Fin D, ∑ t : WrapTag GA GB, ∑ u : Fin D,
      decOf GA GB b (z, a) (y, t) * TC.Protocol.boxKraus A B b l y u *
        encOf GA GB b (u, t) w =
      wrapStepMatch GA GB A B b l a z w := by
  cases b
  · cases l with
    | inl i =>
      cases a with
      | inl aAB =>
        cases aAB with
        | inl aA =>
          simp_rw [Fintype.sum_sum_type]
          simp [decOf, encOf, TC.Protocol.boxKraus, wrapStepMatch, Matrix.of_apply,
            mul_zero, Finset.sum_const_zero, add_zero]
          change ∑ y : Fin D, ∑ tA : GA.Tag, ∑ u : Fin D,
              GA.D_op aA z (y, tA) * A i y u * GA.E (u, tA) w =
            (GA.D_op aA * (A i ⊗ₖ (1 : CMatrix GA.Tag)) * GA.E) z w
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          trans ∑ u : Fin D, ∑ tA : GA.Tag, ∑ y : Fin D,
              GA.D_op aA z (y, tA) * A i y u * GA.E (u, tA) w
          · rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := GA.Tag))]
            have hsw : ∀ tA : GA.Tag,
                ∑ y : Fin D, ∑ u : Fin D, GA.D_op aA z (y, tA) * A i y u * GA.E (u, tA) w =
                ∑ u : Fin D, ∑ y : Fin D, GA.D_op aA z (y, tA) * A i y u * GA.E (u, tA) w :=
              fun _ => Finset.sum_comm
            simp_rw [hsw]
            exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun tA _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
            have hinner : ∀ y : Fin D,
                ∑ t' : GA.Tag, GA.D_op aA z (y, t') * (A i ⊗ₖ (1 : CMatrix GA.Tag)) (y, t') (u, tA) =
                GA.D_op aA z (y, tA) * A i y u := by
              intro y
              rw [Finset.sum_eq_single tA]
              · simp [Matrix.kroneckerMap_apply]
              · intro t' _ ht'; simp [Matrix.kroneckerMap_apply, ht']
              · intro h; exact absurd (Finset.mem_univ tA) h
            simp_rw [hinner]
        | inr aB =>
          simp [decOf, encOf, wrapStepMatch]
      | inr tAB =>
        cases tAB <;> simp [decOf, encOf, wrapStepMatch, Fintype.sum_sum_type]
    | inr j =>
      simp [TC.Protocol.boxKraus, wrapStepMatch]
  · cases l with
    | inl i =>
      simp [TC.Protocol.boxKraus, wrapStepMatch]
    | inr j =>
      cases a with
      | inl aAB =>
        cases aAB with
        | inl aA =>
          simp [decOf, encOf, wrapStepMatch]
        | inr aB =>
          simp_rw [Fintype.sum_sum_type]
          simp [decOf, encOf, TC.Protocol.boxKraus, wrapStepMatch, Matrix.of_apply,
            mul_zero, Finset.sum_const_zero, zero_add]
          change ∑ y : Fin D, ∑ tB : GB.Tag, ∑ u : Fin D,
              GB.D_op aB z (y, tB) * B j y u * GB.E (u, tB) w =
            (GB.D_op aB * (B j ⊗ₖ (1 : CMatrix GB.Tag)) * GB.E) z w
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          trans ∑ u : Fin D, ∑ tB : GB.Tag, ∑ y : Fin D,
              GB.D_op aB z (y, tB) * B j y u * GB.E (u, tB) w
          · rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := GB.Tag))]
            have hsw : ∀ tB : GB.Tag,
                ∑ y : Fin D, ∑ u : Fin D, GB.D_op aB z (y, tB) * B j y u * GB.E (u, tB) w =
                ∑ u : Fin D, ∑ y : Fin D, GB.D_op aB z (y, tB) * B j y u * GB.E (u, tB) w :=
              fun _ => Finset.sum_comm
            simp_rw [hsw]
            exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun tB _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
            have hinner : ∀ y : Fin D,
                ∑ t' : GB.Tag, GB.D_op aB z (y, t') * (B j ⊗ₖ (1 : CMatrix GB.Tag)) (y, t') (u, tB) =
                GB.D_op aB z (y, tB) * B j y u := by
              intro y
              rw [Finset.sum_eq_single tB]
              · simp [Matrix.kroneckerMap_apply]
              · intro t' _ ht'; simp [Matrix.kroneckerMap_apply, ht']
              · intro h; exact absurd (Finset.mem_univ tB) h
            simp_rw [hinner]
      | inr tAB =>
        cases tAB <;> simp [decOf, encOf, wrapStepMatch, Fintype.sum_sum_type]

/-- Wrapped prefix history operator on `Fin D × P.Mem ← ControlTarget D` indexed by recorded
ancillas `prev : Fin t → WrapAnc GA GB`. -/
def wrapHistOp (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) :
    (t : ℕ) → (Fin t → WrapAnc GA GB) → Matrix (Fin D × P.Mem) (ControlTarget D) ℂ
  | 0, _ => P.pre
  | t + 1, next =>
      if ht : t < P.L then
        P.mid ⟨t, ht⟩ *
          (wrapStepMatch GA GB A B (P.pattern ⟨t, ht⟩) (e ⟨t, ht⟩) (next (Fin.last t)) ⊗ₖ
            (1 : CMatrix P.Mem)) *
          wrapHistOp P A B e t (Fin.init next)
      else
        wrapHistOp P A B e t (Fin.init next)

/-- Expected state matrix after `t ≤ P.L` steps of `wrapProtocol GA GB P`. -/
def wrapExpected (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) (t : ℕ) (ht : t ≤ P.L) :
    Matrix (Fin D × WrapMem GA GB P) (ControlTarget D) ℂ :=
  Matrix.of fun p inp =>
    ∑ prev : Fin t → WrapAnc GA GB,
      if p.2.1 = ⟨t, Nat.lt_succ_of_le ht⟩ ∧ p.2.2.2.2 = prefixAnc GA GB P.L t prev then
        if hlt : t < P.L then
          match p.2.2.2.1 with
          | some tag => ∑ w : Fin D, encOf GA GB (P.pattern ⟨t, hlt⟩) (p.1, tag) w *
              wrapHistOp GA GB P A B e t prev (w, p.2.2.1) inp
          | none => 0
        else
          if p.2.2.2.1 = none then wrapHistOp GA GB P A B e t prev (p.1, p.2.2.1) inp else 0
      else 0

theorem wrapProtocol_prefixOp_mul_pre (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) :
    ∀ (t : ℕ) (ht : t ≤ P.L),
      (wrapProtocol GA GB P).prefixOp A B e t * (wrapProtocol GA GB P).pre =
        wrapExpected GA GB P A B e t ht := by
  intro t
  induction t with
  | zero =>
    intro ht
    simp only [TC.Protocol.prefixOp, Matrix.one_mul]
    ext ⟨x, c, m, st, ab⟩ inp
    simp only [wrapProtocol, wrapExpected, Matrix.of_apply, Fintype.sum_unique]
    have hpref : prefixAnc GA GB P.L 0 (default : Fin 0 → WrapAnc GA GB) = fun _ => none := by
      funext i; simp [prefixAnc]
    rw [hpref]
    rfl
  | succ t ih =>
    intro ht
    have hlt : t < P.L := Nat.lt_of_succ_le ht
    let j : Fin P.L := ⟨t, hlt⟩
    rw [TC.Protocol.prefixOp_succ (wrapProtocol GA GB P) A B e hlt, Matrix.mul_assoc, ih hlt.le]
    let M_in : Matrix (Fin D × P.Mem × WrapTag GA GB × (Fin t → WrapAnc GA GB))
        (ControlTarget D) ℂ :=
      Matrix.of fun q inp =>
        ∑ w : Fin D, encOf GA GB (P.pattern j) (q.1, q.2.2.1) w *
          wrapHistOp GA GB P A B e t q.2.2.2 (w, q.2.1) inp
    have hexp_eq : wrapExpected GA GB P A B e t hlt.le = wrapEmbIn GA GB P j * M_in := by
      ext ⟨x, c, m, st, ab⟩ inp
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [wrapExpected, wrapEmbIn, M_in, Matrix.of_apply, dif_pos hlt]
      by_cases hc : c = ⟨t, Nat.lt_succ_of_lt hlt⟩
      · subst hc
        cases st with
        | none =>
          simp
        | some tag =>
          rw [Finset.sum_eq_single x]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single tag]
              · refine Finset.sum_congr rfl fun prev _ => ?_
                by_cases hab : ab = prefixAnc GA GB P.L t prev <;> simp [j, hab]
              · intro tag' _ hne
                exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ tag) h
            · intro m' _ hne
              exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ m) h
          · intro x' _ hne
            exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ x) h
      · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero]
        exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [j, hc]).symm
    let S_in : CMatrix (Fin D × P.Mem × WrapTag GA GB × (Fin t → WrapAnc GA GB)) :=
      TC.Protocol.boxKraus A B (P.pattern j) (e j) ⊗ₖ
        (1 : CMatrix (P.Mem × WrapTag GA GB × (Fin t → WrapAnc GA GB)))
    have hcomm_slot :
        (TC.Protocol.boxKraus A B (P.pattern j) (e j) ⊗ₖ (1 : CMatrix (WrapMem GA GB P))) *
          wrapEmbIn GA GB P j =
        wrapEmbIn GA GB P j * S_in := by
      ext ⟨y, c, m, st, ab⟩ ⟨x, m', tag, prev⟩
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, wrapEmbIn, S_in, Matrix.of_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (⟨t, Nat.lt_succ_of_lt hlt⟩, m', some tag,
          prefixAnc GA GB P.L t prev)]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single (m', tag, prev)]
            · by_cases hmem : (c, m, st, ab) =
                  (⟨t, Nat.lt_succ_of_lt hlt⟩, m', some tag, prefixAnc GA GB P.L t prev)
              · rcases Prod.mk.inj hmem with ⟨rfl, h1⟩
                rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                simp
              · simp only [hmem, ↓reduceIte, mul_zero, zero_mul]
                split_ifs with h
                · rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
                  exact absurd rfl hmem
                · simp
            · intro q _ hq; simp [hq]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
          · intro h; exact absurd (Finset.mem_univ y) h
        · intro mem _ hmem
          split_ifs with h1 h2
          · exfalso; apply hmem
            rcases mem with ⟨c', m'', st', ab'⟩
            rcases h2 with ⟨_, h21, h22, h23, h24⟩
            exact Prod.ext h21 (Prod.ext h22 (Prod.ext h23 h24))
          all_goals simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [hu]
      · intro h; exact absurd (Finset.mem_univ x) h
    let midj : CMatrix (Fin D × WrapMem GA GB P) :=
      TC.TCCompileAux.blockUnitary (wrapEmbIn GA GB P j) (wrapEmbOut GA GB P j)
        (wrapStepIso GA GB P j)
    have hmid_mul : midj * wrapEmbIn GA GB P j =
        wrapEmbOut GA GB P j * wrapStepIso GA GB P j :=
      TC.TCCompileAux.blockUnitary_mul (wrapStepIso GA GB P j)
        (wrapEmbIn_iso GA GB P j) (wrapEmbIn_mul_wrapEmbOut GA GB P j)
    have hstep_eq : midj * (TC.Protocol.boxKraus A B (P.pattern j) (e j) ⊗ₖ
          (1 : CMatrix (WrapMem GA GB P))) * wrapExpected GA GB P A B e t hlt.le =
        wrapEmbOut GA GB P j * (wrapStepIso GA GB P j * (S_in * M_in)) := by
      rw [hexp_eq, Matrix.mul_assoc, ← Matrix.mul_assoc _ (wrapEmbIn GA GB P j),
        hcomm_slot, Matrix.mul_assoc, ← Matrix.mul_assoc _ (wrapEmbIn GA GB P j), hmid_mul,
        Matrix.mul_assoc]
    change midj * (TC.Protocol.boxKraus A B (P.pattern j) (e j) ⊗ₖ
          (1 : CMatrix (WrapMem GA GB P))) * wrapExpected GA GB P A B e t hlt.le = _
    rw [hstep_eq]
    let stepD : Matrix (Fin D × P.Mem × (Fin (t + 1) → WrapAnc GA GB))
        (Fin D × P.Mem × WrapTag GA GB × (Fin t → WrapAnc GA GB)) ℂ :=
      Matrix.of fun p q =>
        if p.2.1 = q.2.1 ∧ Fin.init p.2.2 = q.2.2.2 then
          decOf GA GB (P.pattern j) (p.1, p.2.2 (Fin.last t)) (q.1, q.2.2.1)
        else 0
    let stepM : CMatrix (Fin D × P.Mem × (Fin (t + 1) → WrapAnc GA GB)) :=
      Matrix.of fun p q => if p.2.2 = q.2.2 then P.mid j (p.1, p.2.1) (q.1, q.2.1) else 0
    let stepE : Matrix (Fin D × P.Mem × Option (WrapTag GA GB) × (Fin (t + 1) → WrapAnc GA GB))
        (Fin D × P.Mem × (Fin (t + 1) → WrapAnc GA GB)) ℂ :=
      Matrix.of fun p q =>
        if p.2.1 = q.2.1 ∧ p.2.2.2 = q.2.2 then
          if hlt1 : t + 1 < P.L then
            match p.2.2.1 with
            | some tag => encOf GA GB (P.pattern ⟨t + 1, hlt1⟩) (p.1, tag) q.1
            | none => 0
          else if p.2.2.1 = none ∧ p.1 = q.1 then 1 else 0
        else 0
    have hSM_in : ∀ (y : Fin D) (m' : P.Mem) (tag : WrapTag GA GB)
        (prev : Fin t → WrapAnc GA GB) (inp : ControlTarget D),
        (S_in * M_in) (y, m', tag, prev) inp =
          ∑ u : Fin D, ∑ w : Fin D,
            TC.Protocol.boxKraus A B (P.pattern j) (e j) y u *
              encOf GA GB (P.pattern j) (u, tag) w *
              wrapHistOp GA GB P A B e t prev (w, m') inp := by
      intro y m' tag prev inp
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [S_in, M_in, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (m', tag, prev)]
      · simp only [↓reduceIte, mul_one, Finset.mul_sum, mul_assoc]
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstepD_mul : ∀ (v : Fin D) (m' : P.Mem) (next : Fin (t + 1) → WrapAnc GA GB)
        (inp : ControlTarget D),
        (stepD * (S_in * M_in)) (v, m', next) inp =
          ∑ w : Fin D,
            wrapStepMatch GA GB A B (P.pattern j) (e j) (next (Fin.last t)) v w *
              wrapHistOp GA GB P A B e t (Fin.init next) (w, m') inp := by
      intro v m' next inp
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hSM_in]
      simp only [stepD, Matrix.of_apply]
      have h1 : ∀ y : Fin D,
          ∑ m'' : P.Mem, ∑ tag : WrapTag GA GB, ∑ prev : Fin t → WrapAnc GA GB,
            (if m' = m'' ∧ Fin.init next = prev then
              decOf GA GB (P.pattern j) (v, next (Fin.last t)) (y, tag) else 0) *
            (∑ u : Fin D, ∑ w : Fin D,
              TC.Protocol.boxKraus A B (P.pattern j) (e j) y u *
                encOf GA GB (P.pattern j) (u, tag) w *
                wrapHistOp GA GB P A B e t prev (w, m'') inp) =
          ∑ tag : WrapTag GA GB, ∑ u : Fin D, ∑ w : Fin D,
            decOf GA GB (P.pattern j) (v, next (Fin.last t)) (y, tag) *
              TC.Protocol.boxKraus A B (P.pattern j) (e j) y u *
              encOf GA GB (P.pattern j) (u, tag) w *
              wrapHistOp GA GB P A B e t (Fin.init next) (w, m') inp := by
        intro y
        rw [Finset.sum_eq_single m']
        · refine Finset.sum_congr rfl fun tag _ => ?_
          rw [Finset.sum_eq_single (Fin.init next)]
          · simp only [↓reduceIte, and_self, Finset.mul_sum, mul_assoc]
          · intro prev _ hprev; simp [hprev.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m'' _ hm''; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hm''.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      simp_rw [← decOf_mul_slotKraus_mul_encOf GA GB A B (P.pattern j) (e j) (next (Fin.last t))]
      simp_rw [Finset.sum_mul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun tag _ => ?_
      rw [Finset.sum_comm]
    have hstepM_mul : ∀ (z : Fin D) (m : P.Mem) (next : Fin (t + 1) → WrapAnc GA GB)
        (inp : ControlTarget D),
        (stepM * (stepD * (S_in * M_in))) (z, m, next) inp =
          wrapHistOp GA GB P A B e (t + 1) next (z, m) inp := by
      intro z m next inp
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hstepD_mul]
      simp only [stepM, Matrix.of_apply, wrapHistOp, dif_pos hlt]
      have h1 : ∀ v : Fin D,
          ∑ m' : P.Mem, ∑ next' : Fin (t + 1) → WrapAnc GA GB,
            (if next = next' then P.mid j (z, m) (v, m') else 0) *
            (∑ w : Fin D,
              wrapStepMatch GA GB A B (P.pattern j) (e j) (next' (Fin.last t)) v w *
                wrapHistOp GA GB P A B e t (Fin.init next') (w, m') inp) =
          ∑ m' : P.Mem, ∑ w : Fin D,
            P.mid j (z, m) (v, m') *
              wrapStepMatch GA GB A B (P.pattern j) (e j) (next (Fin.last t)) v w *
              wrapHistOp GA GB P A B e t (Fin.init next) (w, m') inp := by
        intro v
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_eq_single next]
        · simp only [↓reduceIte, Finset.mul_sum, mul_assoc]
        · intro next' _ hnext'; simp [hnext'.symm]
        · intro h; exact absurd (Finset.mem_univ next) h
      simp_rw [h1]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hmid_kron : ∀ (w : Fin D) (m' : P.Mem),
          (P.mid ⟨t, hlt⟩ *
            (wrapStepMatch GA GB A B (P.pattern ⟨t, hlt⟩) (e ⟨t, hlt⟩) (next (Fin.last t)) ⊗ₖ
              (1 : CMatrix P.Mem))) (z, m) (w, m') =
          ∑ v : Fin D, P.mid ⟨t, hlt⟩ (z, m) (v, m') *
            wrapStepMatch GA GB A B (P.pattern ⟨t, hlt⟩) (e ⟨t, hlt⟩) (next (Fin.last t)) v w := by
        intro w m'
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single m']
        · simp [Matrix.kroneckerMap_apply]
        · intro m'' _ hm; simp [Matrix.kroneckerMap_apply, hm]
        · intro h; exact absurd (Finset.mem_univ m') h
      simp_rw [hmid_kron, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := P.Mem))]
      symm
      rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := P.Mem))]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_comm]
    have hSM : ∀ (q : Fin D × P.Mem × Option (WrapTag GA GB) × (Fin (t + 1) → WrapAnc GA GB))
        (inp : ControlTarget D),
        (wrapStepIso GA GB P j * (S_in * M_in)) q inp =
          if hlt1 : t + 1 < P.L then
            match q.2.2.1 with
            | some tag => ∑ w : Fin D, encOf GA GB (P.pattern ⟨t + 1, hlt1⟩) (q.1, tag) w *
                wrapHistOp GA GB P A B e (t + 1) q.2.2.2 (w, q.2.1) inp
            | none => 0
          else
            if q.2.2.1 = none then
              wrapHistOp GA GB P A B e (t + 1) q.2.2.2 (q.1, q.2.1) inp
            else 0 := by
      intro ⟨x, m, st, next⟩ inp
      have hfac : wrapStepIso GA GB P j * (S_in * M_in) =
          stepE * (stepM * (stepD * (S_in * M_in))) := by
        change (stepE * stepM * stepD) * (S_in * M_in) = _
        simp only [Matrix.mul_assoc]
      rw [hfac, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hstepM_mul]
      simp only [stepE, Matrix.of_apply]
      have h1 : ∀ z : Fin D,
          ∑ m' : P.Mem, ∑ next' : Fin (t + 1) → WrapAnc GA GB,
            (if m = m' ∧ next = next' then
              if hlt1 : t + 1 < P.L then
                match st with
                | some tag => encOf GA GB (P.pattern ⟨t + 1, hlt1⟩) (x, tag) z
                | none => 0
              else if st = none ∧ x = z then 1 else 0
            else 0) * wrapHistOp GA GB P A B e (t + 1) next' (z, m') inp =
          (if hlt1 : t + 1 < P.L then
            match st with
            | some tag => encOf GA GB (P.pattern ⟨t + 1, hlt1⟩) (x, tag) z
            | none => 0
          else if st = none ∧ x = z then 1 else 0) *
            wrapHistOp GA GB P A B e (t + 1) next (z, m) inp := by
        intro z
        rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single next]
          · simp
          · intro next' _ hnext'; simp [hnext'.symm]
          · intro h; exact absurd (Finset.mem_univ next) h
        · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ => by simp [hm'.symm]
        · intro h; exact absurd (Finset.mem_univ m) h
      simp_rw [h1]
      by_cases hlt1 : t + 1 < P.L
      · simp_rw [dif_pos hlt1]
        cases st <;> simp
      · simp_rw [dif_neg hlt1]
        by_cases hst : st = none
        · subst hst
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hz; simp [hz.symm]
          · intro h; exact absurd (Finset.mem_univ x) h
        · simp [hst]
    ext ⟨x, c, m, st, ab⟩ inp
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [wrapExpected, wrapEmbOut, Matrix.of_apply]
    by_cases hc : c = ⟨t + 1, Nat.lt_succ_of_le ht⟩
    · subst hc
      rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single st]
          · refine Finset.sum_congr rfl fun next _ => ?_
            by_cases hab : ab = prefixAnc GA GB P.L (t + 1) next
            · simp only [j, hab, ↓reduceIte, true_and, one_mul]
              exact hSM (x, m, st, next) inp
            · simp [j, hab]
          · intro st' _ hst'; exact Finset.sum_eq_zero fun _ _ => by simp [hst'.symm]
          · intro h; exact absurd (Finset.mem_univ st) h
        · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ => by simp [hm'.symm]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [j, hc]

/-- Project wrapped slot labels `(I × GA.Anc) ⊕ (J × GB.Anc)` to raw slot labels `I ⊕ J`. -/
def projWrapEnv {L : ℕ} {I J : Type} (e' : Fin L → (I × GA.Anc) ⊕ (J × GB.Anc)) : Fin L → I ⊕ J :=
  fun s => Sum.map Prod.fst Prod.fst (e' s)

/-- Extract the recorded `WrapAnc` sequence from wrapped slot labels. -/
def ancWrapEnv {L : ℕ} {I J : Type} (e' : Fin L → (I × GA.Anc) ⊕ (J × GB.Anc)) :
    Fin L → WrapAnc GA GB :=
  fun s => match e' s with
    | Sum.inl (_, aA) => Sum.inl (Sum.inl aA)
    | Sum.inr (_, aB) => Sum.inl (Sum.inr aB)

theorem wrapHistOp_eq_prefixOp (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e' : Fin P.L → (I × GA.Anc) ⊕ (J × GB.Anc)) :
    ∀ (t : ℕ) (ht : t ≤ P.L),
      wrapHistOp GA GB P A B (projWrapEnv GA GB e') t
        (fun s : Fin t => ancWrapEnv GA GB e' ⟨s.1, lt_of_lt_of_le s.2 ht⟩) =
        P.prefixOp (GA.wrapKraus A) (GB.wrapKraus B) e' t * P.pre := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [wrapHistOp, TC.Protocol.prefixOp]
  | succ t ih =>
    intro ht
    have hlt : t < P.L := Nat.lt_of_succ_le ht
    simp only [wrapHistOp, dif_pos hlt]
    rw [TC.Protocol.prefixOp_succ P (GA.wrapKraus A) (GB.wrapKraus B) e' hlt, Matrix.mul_assoc]
    have hinit : Fin.init (fun s : Fin (t + 1) => ancWrapEnv GA GB e' ⟨s.1, lt_of_lt_of_le s.2 ht⟩) =
        fun s : Fin t => ancWrapEnv GA GB e' ⟨s.1, lt_of_lt_of_le s.2 hlt.le⟩ := by
      funext s; rfl
    rw [hinit, ih hlt.le]
    have hmatch :
        wrapStepMatch GA GB A B (P.pattern ⟨t, hlt⟩)
          (projWrapEnv GA GB e' ⟨t, hlt⟩) (ancWrapEnv GA GB e' ⟨t, hlt⟩) =
        TC.Protocol.boxKraus (GA.wrapKraus A) (GB.wrapKraus B) (P.pattern ⟨t, hlt⟩) (e' ⟨t, hlt⟩) := by
      cases h : P.pattern ⟨t, hlt⟩ <;> cases he : e' ⟨t, hlt⟩ <;>
        simp [wrapStepMatch, projWrapEnv, ancWrapEnv, TC.Protocol.boxKraus, he]
    simp only [Fin.val_last, hmatch, TC.Protocol.stepOp, TC.Protocol.slotKraus, Matrix.mul_assoc]

theorem wrapProtocol_kraus (P : Protocol D) {I J : Type}
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (e : Fin P.L → I ⊕ J) (j : P.Junk) (c : Fin (P.L + 1))
    (st : Option (WrapTag GA GB)) (ab : Fin P.L → Option (WrapAnc GA GB)) :
    (wrapProtocol GA GB P).kraus A B (e, (j, (c, st, ab))) =
      if c = ⟨P.L, Nat.lt_succ_self P.L⟩ then
        if st = none then
          ∑ prev : Fin P.L → WrapAnc GA GB,
            if ab = prefixAnc GA GB P.L P.L prev then
              TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev
            else 0
        else 0
      else 0 := by
  dsimp only [TC.Protocol.kraus]
  change TC.krausOf (wrapProtocol GA GB P).post (j, (c, st, ab)) *
    (wrapProtocol GA GB P).prefixOp A B e P.L * (wrapProtocol GA GB P).pre = _
  rw [Matrix.mul_assoc, wrapProtocol_prefixOp_mul_pre GA GB P A B e P.L le_rfl]
  ext o inp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [wrapProtocol, wrapExpected, TC.krausOf_apply, Matrix.of_apply, lt_irrefl, ↓reduceDIte]
  have h1 : ∀ x : Fin D,
      ∑ mem : WrapMem GA GB P,
        (if (c, st, ab) = (mem.1, mem.2.2.1, mem.2.2.2) then P.post (o, j) (x, mem.2.1) else 0) *
        (∑ prev : Fin P.L → WrapAnc GA GB,
          if mem.1 = ⟨P.L, Nat.lt_succ_self P.L⟩ ∧ mem.2.2.2 = prefixAnc GA GB P.L P.L prev then
            if mem.2.2.1 = none then wrapHistOp GA GB P A B e P.L prev (x, mem.2.1) inp else 0
          else 0) =
      if c = ⟨P.L, Nat.lt_succ_self P.L⟩ then
        if st = none then
          ∑ prev : Fin P.L → WrapAnc GA GB,
            if ab = prefixAnc GA GB P.L P.L prev then
              ∑ m : P.Mem, P.post (o, j) (x, m) * wrapHistOp GA GB P A B e P.L prev (x, m) inp
            else 0
        else 0
      else 0 := by
    intro x
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ m : P.Mem,
          ∑ r : Option (WrapTag GA GB) × (Fin P.L → Option (WrapAnc GA GB)),
            (if (c, st, ab) = (c, r.1, r.2) then P.post (o, j) (x, m) else 0) *
            (∑ prev : Fin P.L → WrapAnc GA GB,
              if c = ⟨P.L, Nat.lt_succ_self P.L⟩ ∧ r.2 = prefixAnc GA GB P.L P.L prev then
                if r.1 = none then wrapHistOp GA GB P A B e P.L prev (x, m) inp else 0
              else 0) =
          if c = ⟨P.L, Nat.lt_succ_self P.L⟩ then
            if st = none then
              ∑ prev : Fin P.L → WrapAnc GA GB,
                if ab = prefixAnc GA GB P.L P.L prev then
                  P.post (o, j) (x, m) * wrapHistOp GA GB P A B e P.L prev (x, m) inp
                else 0
            else 0
          else 0 := by
        intro m
        rw [Finset.sum_eq_single (st, ab)]
        · by_cases hc : c = ⟨P.L, Nat.lt_succ_self P.L⟩
          · by_cases hst : st = none
            · simp only [hc, hst, ↓reduceIte, true_and, Finset.mul_sum]
              refine Finset.sum_congr rfl fun prev _ => ?_
              by_cases hab : ab = prefixAnc GA GB P.L P.L prev <;> simp [hab]
            · simp [hc, hst]
          · simp [hc]
        · intro r _ hr
          have hne : (c, st, ab) ≠ (c, r.1, r.2) := by
            intro heq; apply hr
            rcases r with ⟨r1, r2⟩
            rcases Prod.mk.inj heq with ⟨_, h'⟩
            rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
            rfl
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ (st, ab)) h
      simp_rw [hinner]
      by_cases hc : c = ⟨P.L, Nat.lt_succ_self P.L⟩
      · by_cases hst : st = none
        · simp only [hc, hst, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun prev _ => ?_
          by_cases hab : ab = prefixAnc GA GB P.L P.L prev <;> simp [hab]
        · simp [hc, hst]
      · simp [hc]
    · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [hc'.symm]
    · intro h; exact absurd (Finset.mem_univ c) h
  trans ∑ x : Fin D,
      if c = ⟨P.L, Nat.lt_succ_self P.L⟩ then
        if st = none then
          ∑ prev : Fin P.L → WrapAnc GA GB,
            if ab = prefixAnc GA GB P.L P.L prev then
              ∑ m : P.Mem, P.post (o, j) (x, m) * wrapHistOp GA GB P A B e P.L prev (x, m) inp
            else 0
        else 0
      else 0
  · exact Finset.sum_congr rfl fun x _ => h1 x
  by_cases hc : c = ⟨P.L, Nat.lt_succ_self P.L⟩
  · by_cases hst : st = none
    · simp only [hc, hst, ↓reduceIte, Matrix.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun prev _ => ?_
      by_cases hab : ab = prefixAnc GA GB P.L P.L prev
      · simp only [hab, ↓reduceIte]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rfl
      · simp [hab]
    · simp [hc, hst]
  · simp [hc]

theorem wrapProtocol_channel (P : Protocol D) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : I → CMatrix (Fin D)) (B : J → CMatrix (Fin D))
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    (wrapProtocol GA GB P).channel A B hA hB =
      P.channel (GA.wrapKraus A) (GB.wrapKraus B)
        (GA.wrapKraus_complete A hA) (GB.wrapKraus_complete B hB) := by
  apply TC.channel_ext
  refine LinearMap.ext fun ρ => ?_
  rw [TC.Protocol.channel_kraus, TC.Protocol.channel_kraus, TC.ofKraus_apply, TC.ofKraus_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- Collapse (c, st, ab) to (⟨P.L, _⟩, none, prefixAnc P.L P.L prev)
  have hcollapse : ∀ (e : Fin P.L → I ⊕ J) (j : P.Junk),
      ∑ r : Fin (P.L + 1) × Option (WrapTag GA GB) × (Fin P.L → Option (WrapAnc GA GB)),
        (wrapProtocol GA GB P).kraus A B (e, (j, r)) * ρ *
          ((wrapProtocol GA GB P).kraus A B (e, (j, r)))ᴴ =
      ∑ prev : Fin P.L → WrapAnc GA GB,
        (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev) * ρ *
          (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev)ᴴ := by
    intro e j
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨P.L, Nat.lt_succ_self P.L⟩]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single none]
      · have hterm : ∀ ab : Fin P.L → Option (WrapAnc GA GB),
            (wrapProtocol GA GB P).kraus A B (e, (j, (⟨P.L, Nat.lt_succ_self P.L⟩, none, ab))) =
              ∑ prev : Fin P.L → WrapAnc GA GB,
                if ab = prefixAnc GA GB P.L P.L prev then
                  TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev
                else 0 := fun ab => by
          rw [wrapProtocol_kraus]; simp
        simp_rw [hterm]
        have hbij : ∀ ab : Fin P.L → Option (WrapAnc GA GB),
            (∑ prev : Fin P.L → WrapAnc GA GB,
              if ab = prefixAnc GA GB P.L P.L prev then
                TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev
              else 0) * ρ *
            (∑ prev : Fin P.L → WrapAnc GA GB,
              if ab = prefixAnc GA GB P.L P.L prev then
                TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev
              else 0)ᴴ =
            ∑ prev : Fin P.L → WrapAnc GA GB,
              if ab = prefixAnc GA GB P.L P.L prev then
                (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev) * ρ *
                  (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev)ᴴ
              else 0 := by
          intro ab
          by_cases h : ∃ prev, ab = prefixAnc GA GB P.L P.L prev
          · rcases h with ⟨prev₀, rfl⟩
            have huniq : ∀ prev, prefixAnc GA GB P.L P.L prev₀ = prefixAnc GA GB P.L P.L prev ↔
                prev = prev₀ := fun prev => by
              rw [eq_comm, (prefixAnc_injective GA GB le_rfl).eq_iff]
            simp_rw [huniq]
            simp
          · push Not at h
            simp [h]
        simp_rw [hbij]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun prev _ => ?_
        rw [Finset.sum_eq_single (prefixAnc GA GB P.L P.L prev)]
        · simp
        · intro ab _ hab; simp [hab]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro st _ hst
        exact Finset.sum_eq_zero fun ab _ => by
          rw [wrapProtocol_kraus GA GB P A B e j ⟨P.L, Nat.lt_succ_self P.L⟩ st ab]
          simp [hst]
      · intro h; exact absurd (Finset.mem_univ none) h
    · intro c _ hc
      exact Finset.sum_eq_zero fun ⟨st, ab⟩ _ => by
        rw [wrapProtocol_kraus GA GB P A B e j c st ab]
        simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlhs :
      ∑ e : Fin P.L → I ⊕ J, ∑ j' : WrapJunk GA GB P,
        (wrapProtocol GA GB P).kraus A B (e, j') * ρ *
          ((wrapProtocol GA GB P).kraus A B (e, j'))ᴴ =
      ∑ j : P.Junk, ∑ e : Fin P.L → I ⊕ J, ∑ prev : Fin P.L → WrapAnc GA GB,
        (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev) * ρ *
          (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev)ᴴ := by
    change ∑ e : Fin P.L → I ⊕ J,
        ∑ j' : P.Junk × (Fin (P.L + 1) × Option (WrapTag GA GB) × (Fin P.L → Option (WrapAnc GA GB))),
        (wrapProtocol GA GB P).kraus A B (e, j') * ρ *
          ((wrapProtocol GA GB P).kraus A B (e, j'))ᴴ = _
    trans ∑ e : Fin P.L → I ⊕ J, ∑ j : P.Junk,
        ∑ r : Fin (P.L + 1) × Option (WrapTag GA GB) × (Fin P.L → Option (WrapAnc GA GB)),
          (wrapProtocol GA GB P).kraus A B (e, (j, r)) * ρ *
            ((wrapProtocol GA GB P).kraus A B (e, (j, r)))ᴴ
    · exact Finset.sum_congr rfl fun e _ => Fintype.sum_prod_type _
    · simp_rw [hcollapse]
      exact Finset.sum_comm
  change ∑ e : Fin P.L → I ⊕ J, ∑ j' : WrapJunk GA GB P,
    (wrapProtocol GA GB P).kraus A B (e, j') * ρ *
      ((wrapProtocol GA GB P).kraus A B (e, j'))ᴴ = _
  rw [hlhs]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin P.L → (I × GA.Anc) ⊕ (J × GB.Anc)))
    (t := Finset.univ (α := P.Junk))]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Only matching (e, prev) pairs contribute; they are in bijection with e' matching P.pattern
  have hzero_of_unmatched : ∀ (e : Fin P.L → I ⊕ J) (prev : Fin P.L → WrapAnc GA GB),
      (∃ s : Fin P.L, wrapStepMatch GA GB A B (P.pattern s) (e s) (prev s) = 0) →
      wrapHistOp GA GB P A B e P.L prev = 0 := by
    intro e prev ⟨s, hs⟩
    have hgen : ∀ (t : ℕ) (ht : t ≤ P.L), s.1 < t →
        wrapHistOp GA GB P A B e t (fun u : Fin t => prev ⟨u.1, lt_of_lt_of_le u.2 ht⟩) = 0 := by
      intro t
      induction t with
      | zero => intro _ h; omega
      | succ t ih =>
        intro ht hlt
        have htL : t < P.L := Nat.lt_of_succ_le ht
        simp only [wrapHistOp, dif_pos htL]
        by_cases heq : s.1 = t
        · have hs_eq : s = ⟨t, htL⟩ := Fin.ext heq
          subst hs_eq
          simp [hs]
        · have hlt' : s.1 < t := by omega
          have hinit : Fin.init (fun u : Fin (t + 1) => prev ⟨u.1, lt_of_lt_of_le u.2 ht⟩) =
              fun u : Fin t => prev ⟨u.1, lt_of_lt_of_le u.2 htL.le⟩ := by
            funext u; rfl
          rw [hinit, ih htL.le hlt', Matrix.mul_zero]
    have hfull := hgen P.L le_rfl s.2
    have hfun : (fun u : Fin P.L => prev ⟨u.1, lt_of_lt_of_le u.2 le_rfl⟩) = prev := by
      funext u; rfl
    rwa [hfun] at hfull
  have hzero_rhs : ∀ (e' : Fin P.L → (I × GA.Anc) ⊕ (J × GB.Anc)),
      (∃ s : Fin P.L, TC.Protocol.boxKraus (GA.wrapKraus A) (GB.wrapKraus B)
        (P.pattern s) (e' s) = 0) →
      P.pathOp (GA.wrapKraus A) (GB.wrapKraus B) e' = 0 := by
    intro e' ⟨s, hs⟩
    have hgen : ∀ (t : ℕ), s.1 < t →
        P.prefixOp (GA.wrapKraus A) (GB.wrapKraus B) e' t = 0 := by
      intro t
      induction t with
      | zero => intro h; omega
      | succ t ih =>
        intro hlt
        by_cases htL : t < P.L
        · rw [TC.Protocol.prefixOp_succ P (GA.wrapKraus A) (GB.wrapKraus B) e' htL]
          by_cases heq : s.1 = t
          · have hs_eq : s = ⟨t, htL⟩ := Fin.ext heq
            subst hs_eq
            simp [TC.Protocol.stepOp, TC.Protocol.slotKraus, hs]
          · rw [ih (by omega), Matrix.mul_zero]
        · rw [TC.Protocol.prefixOp_succ_of_le P (GA.wrapKraus A) (GB.wrapKraus B) e'
              (not_lt.mp htL)]
          exact ih (by omega)
    exact hgen P.L s.2
  -- Bijection on valid slots: for each s, valid (e s, prev s) corresponds to valid e' s
  let validPair (e : Fin P.L → I ⊕ J) (prev : Fin P.L → WrapAnc GA GB) : Prop :=
    ∀ s : Fin P.L,
      (P.pattern s = false ∧ (∃ i, e s = Sum.inl i) ∧ (∃ aA, prev s = Sum.inl (Sum.inl aA))) ∨
      (P.pattern s = true ∧ (∃ j', e s = Sum.inr j') ∧ (∃ aB, prev s = Sum.inl (Sum.inr aB)))
  let validWrap (e' : Fin P.L → (I × GA.Anc) ⊕ (J × GB.Anc)) : Prop :=
    ∀ s : Fin P.L,
      (P.pattern s = false ∧ ∃ ia, e' s = Sum.inl ia) ∨
      (P.pattern s = true ∧ ∃ jb, e' s = Sum.inr jb)
  have h_not_validPair : ∀ e prev, ¬ validPair e prev →
      wrapHistOp GA GB P A B e P.L prev = 0 := by
    intro e prev hnv
    apply hzero_of_unmatched
    unfold validPair at hnv
    push Not at hnv
    rcases hnv with ⟨s, hs1, hs2⟩
    refine ⟨s, ?_⟩
    cases hp : P.pattern s <;> cases he : e s <;> cases ha : prev s
    · rename_i aAB; cases aAB with
      | inl aA => exfalso; exact hs1 hp ⟨_, he⟩ aA ha
      | inr aB => rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rename_i aAB; cases aAB with
      | inl aA => rfl
      | inr aB => exfalso; exact hs2 hp ⟨_, he⟩ aB ha
    · rfl
  have h_not_validWrap : ∀ e', ¬ validWrap e' →
      P.kraus (GA.wrapKraus A) (GB.wrapKraus B) (e', j) = 0 := by
    intro e' hnv
    have hp0 : P.pathOp (GA.wrapKraus A) (GB.wrapKraus B) e' = 0 := by
      apply hzero_rhs
      unfold validWrap at hnv
      push Not at hnv
      rcases hnv with ⟨s, hs1, hs2⟩
      refine ⟨s, ?_⟩
      cases hp : P.pattern s <;> cases he : e' s
      · exfalso; exact hs1 hp _ he
      · rfl
      · rfl
      · exfalso; exact hs2 hp _ he
    simp [TC.Protocol.kraus, hp0]
  have hL_prod :
      ∑ e : Fin P.L → I ⊕ J, ∑ prev : Fin P.L → WrapAnc GA GB,
        (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev) * ρ *
          (TC.krausOf P.post j * wrapHistOp GA GB P A B e P.L prev)ᴴ =
      ∑ ep : (Fin P.L → I ⊕ J) × (Fin P.L → WrapAnc GA GB),
        (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2) * ρ *
          (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2)ᴴ :=
    (Fintype.sum_prod_type (fun ep : (Fin P.L → I ⊕ J) × (Fin P.L → WrapAnc GA GB) =>
      (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2) * ρ *
        (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2)ᴴ)).symm
  rw [hL_prod]
  have hL_filt :
      ∑ ep : (Fin P.L → I ⊕ J) × (Fin P.L → WrapAnc GA GB),
        (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2) * ρ *
          (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2)ᴴ =
      ∑ ep ∈ Finset.univ.filter
          (fun ep : (Fin P.L → I ⊕ J) × (Fin P.L → WrapAnc GA GB) => validPair ep.1 ep.2),
        (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2) * ρ *
          (TC.krausOf P.post j * wrapHistOp GA GB P A B ep.1 P.L ep.2)ᴴ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ep _ => ?_
    by_cases h : validPair ep.1 ep.2
    · simp [h]
    · simp [h, h_not_validPair ep.1 ep.2 h]
  have hR_filt :
      ∑ e' : Fin P.L → (I × GA.Anc) ⊕ (J × GB.Anc),
        P.kraus (GA.wrapKraus A) (GB.wrapKraus B) (e', j) * ρ *
          (P.kraus (GA.wrapKraus A) (GB.wrapKraus B) (e', j))ᴴ =
      ∑ e' ∈ Finset.univ.filter validWrap,
        P.kraus (GA.wrapKraus A) (GB.wrapKraus B) (e', j) * ρ *
          (P.kraus (GA.wrapKraus A) (GB.wrapKraus B) (e', j))ᴴ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e' _ => ?_
    by_cases h : validWrap e'
    · rw [if_pos h]
    · rw [if_neg h, h_not_validWrap e' h]
      simp
  rw [hL_filt, hR_filt]
  symm
  refine Finset.sum_bij (fun e' _ => (projWrapEnv GA GB e', ancWrapEnv GA GB e')) ?_ ?_ ?_ ?_
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
    intro s
    rcases he' s with ⟨hp, ⟨i, aA⟩, he⟩ | ⟨hp, ⟨j', aB⟩, he⟩
    · left; exact ⟨hp, ⟨i, by simp [projWrapEnv, he]⟩, ⟨aA, by simp [ancWrapEnv, he]⟩⟩
    · right; exact ⟨hp, ⟨j', by simp [projWrapEnv, he]⟩, ⟨aB, by simp [ancWrapEnv, he]⟩⟩
  · intro e₁ _ e₂ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    funext s
    have hs1 := congrFun h1 s
    have hs2 := congrFun h2 s
    cases h₁ : e₁ s <;> cases h₂ : e₂ s <;>
      simp [projWrapEnv, ancWrapEnv, h₁, h₂] at hs1 hs2
    · exact congrArg Sum.inl (Prod.ext hs1 hs2)
    · exact congrArg Sum.inr (Prod.ext hs1 hs2)
  · intro ⟨e, prev⟩ hep
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hep
    have hex : ∀ s : Fin P.L, ∃ x : (I × GA.Anc) ⊕ (J × GB.Anc),
        ((P.pattern s = false ∧ ∃ ia, x = Sum.inl ia) ∨
         (P.pattern s = true ∧ ∃ jb, x = Sum.inr jb)) ∧
        Sum.map Prod.fst Prod.fst x = e s ∧
        (match x with | Sum.inl (_, aA) => Sum.inl (Sum.inl aA)
                      | Sum.inr (_, aB) => Sum.inl (Sum.inr aB)) = prev s := by
      intro s
      rcases hep s with ⟨hp, ⟨i, hi⟩, ⟨aA, haA⟩⟩ | ⟨hp, ⟨j', hj'⟩, ⟨aB, haB⟩⟩
      · exact ⟨Sum.inl (i, aA), Or.inl ⟨hp, (i, aA), rfl⟩, hi.symm, haA.symm⟩
      · exact ⟨Sum.inr (j', aB), Or.inr ⟨hp, (j', aB), rfl⟩, hj'.symm, haB.symm⟩
    let e' : Fin P.L → (I × GA.Anc) ⊕ (J × GB.Anc) := fun s => Classical.choose (hex s)
    refine ⟨e', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro s
      exact (Classical.choose_spec (hex s)).1
    · ext s
      · exact (Classical.choose_spec (hex s)).2.1
      · exact (Classical.choose_spec (hex s)).2.2
  · intro e' _
    have hhist := wrapHistOp_eq_prefixOp GA GB P A B e' P.L le_rfl
    have hfun : (fun s : Fin P.L => ancWrapEnv GA GB e' ⟨s.1, lt_of_lt_of_le s.2 le_rfl⟩) =
        ancWrapEnv GA GB e' := by funext s; rfl
    rw [hfun] at hhist
    have hkraus : P.kraus (GA.wrapKraus A) (GB.wrapKraus B) (e', j) =
        TC.krausOf P.post j * wrapHistOp GA GB P A B (projWrapEnv GA GB e') P.L (ancWrapEnv GA GB e') := by
      rw [hhist, TC.Protocol.kraus, TC.Protocol.pathOp, Matrix.mul_assoc]
    rw [hkraus]

end WrapProtocol

end ProtocolTransforms

end

end Indefinite.V2
