import Indefinite.LAppReserve
import Indefinite.LAppOutputNorms

/-!
# Protocol derivative maps and the finite Bell-pair supply

Shared definitions for the U, V and G bounds of the sampling appendix.
The counter-sector isometry is restricted to inputs with an available pair.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp

noncomputable section

/-! ### Exact mirrors of `LCWeights` layouts, box derivatives, coefficients, and `𝒟_U, 𝒟_V, 𝒟_G` -/

section LCWeightsMirrors

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- Reference data lens `R` on `LC.Ref k` (definitionally `LC.wtRefDataLens k`). -/
def uvRefDataLens (k : ℕ) : TC.Lens (LC.Ref k) (TC.Dat k) :=
  ((TC.Lens.whole : TC.Lens (TC.Dat k) (TC.Dat k)).fst (β := Fin 2)).snd (α := Fin 2)

/-- Output data lens `F` on `(Fin 2 × Fin D) × Junk` (definitionally `LC.wtOutDataLens S`). -/
def uvOutDataLens {Junk : Type*} (S : TC.Sectors k D) :
    TC.Lens ((Fin 2 × Fin D) × Junk) (TC.Dat k) :=
  (S.lens.snd (α := Fin 2)).fst (β := Junk)

/-- Canonical register layout on `LC.Ref k × TC.Env L (Lab2 k ⊕ Lab2 k)` (definitionally
`LC.wtRefEnvRegs L k`). -/
def uvRefEnvRegs (L k : ℕ) :
    TC.Regs (LC.Ref k × TC.Env L (LC.Lab2 k ⊕ LC.Lab2 k)) L k :=
  TC.Regs.refEnv (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd

/-- Derivative of `LC.boxA2 S p 0 0 0` along `LC.uFlow2 H` at `t = 0` (verbatim `LC.dVA_u`). -/
def derivDVA_u (S : TC.Sectors k D) (p : ℝ) (H : LC.PIdx k) (θ : LC.Theta2 k) :
    Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
  (LC.rotGen S .zero (LC.gate2 θ.U) (LC.pauli H) ⊗ₖ (1 : CMatrix (LC.Lab2 k))) *
    LC.boxA2 S p 0 0 0 θ

/-- Derivative of `LC.boxB2 S` along `LC.vFlow2 H` at `t = 0` (verbatim `LC.dVB_v`). -/
def derivDVB_v (S : TC.Sectors k D) (H : LC.PIdx k) (θ : LC.Theta2 k) :
    Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
  (LC.rotGen S .zero (LC.gate2 θ.V) (LC.pauli H) ⊗ₖ (1 : CMatrix (LC.Lab2 k))) * LC.boxB2 S θ

/-- Derivative of `LC.boxA2 S p 0 0 0` along `LC.gFlow2 L` at `t = 0` (verbatim `LC.dVA_g`). -/
def derivDVA_g (S : TC.Sectors k D) (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) :
    Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
  -((LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ ⊗ₖ
      (1 : CMatrix (LC.Lab2 k)))) * LC.boxA2 S p 0 0 0 θ

/-- Derivative of `LC.boxB2 S` along `LC.gFlow2 L` at `t = 0` (verbatim `LC.dVB_g`). -/
def derivDVB_g (S : TC.Sectors k D) (L : LC.PIdx k) (θ : LC.Theta2 k) :
    Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
  LC.boxB2 S θ * LC.rotGen S .one (fun h => (LC.gate2 θ.G h)ᴴ) (LC.pauli L)ᵀ

section ProtocolMirrors

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- Canonical register layout on `LC.OmegaOut P (LC.Ref k) (Lab2 k) (Lab2 k)` (definitionally
`LC.wtOutRegs P S`). -/
def uvOutRegs :
    TC.Regs (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) P.L k :=
  TC.Regs.cfg (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
    TC.Lens.Lawful.whole.fst.snd

/-- `∂_{U, H} v_second(θ)` at `τ = 0` (matches `LC.WeightData.dvU H θ`). -/
def derivDvU (p : ℝ) (H : LC.PIdx k) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ i : Fin P.L,
    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u S p H θ) 0 i))
      (LC.basisInput S true)

/-- `∂_{V, H} v_first(θ)` at `τ = 0` (matches `LC.WeightData.dvV H θ`). -/
def derivDvV (p : ℝ) (H : LC.PIdx k) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ i : Fin P.L,
    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.insAt P i (LC.slotOp P (LC.Ref k) 0 (derivDVB_v S H θ) i))
      (LC.basisInput S false)

/-- `∂_{G, L} v_first(θ)` at `τ = 0` (matches `LC.WeightData.dvG L θ`). -/
def derivDvG (p : ℝ) (L : LC.PIdx k) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ i : Fin P.L,
    LC.runWith P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
      (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_g S p L θ) (derivDVB_g S L θ) i))
      (LC.basisInput S false)

/-- Slot coefficient `B^U_{H t}` of the `U`-variation in order `second` with sampled weights at
`A` and regime-2 transferred weights at `B` (matches `LC.WeightData.BU H t`). -/
def derivBU (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) (t : Fin P.L) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := uvRefEnvRegs P.L k
  if P.pattern t = true then
    ∑ r : SampleSeq P.L des,
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r
  else 0

/-- Summed `U`-variation coefficient `B^U_H = ∑_t B^U_{H t}` (matches `LC.WeightData.BUsum H`). -/
def derivBUsum (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ t : Fin P.L, derivBU P des a θ_val H t

/-- Slot coefficient `B^V_{H t}` of the `V`-variation in order `first` with sampled weights at
`A` and regime-2 transferred weights at `B` (matches `LC.WeightData.BV H t`). -/
def derivBV (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) (t : Fin P.L) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := uvRefEnvRegs P.L k
  if P.pattern t = true then
    ∑ r : SampleSeq P.L des,
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              Ji ℛ des P.pattern a s r .ref *
              transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r
                (LC.pauli H)ᵀ *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r
  else 0

/-- Summed `V`-variation coefficient `B^V_H = ∑_t B^V_{H t}` (matches `LC.WeightData.BVsum H`). -/
def derivBVsum (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ t : Fin P.L, derivBV P des a θ_val H t

/-- Slot coefficient `B^G_{L s}` of the subtracted `G`-variation in order `first` with sampled
weights at `A` (matches `LC.WeightData.BG L s`). -/
def derivBG (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) (s : Fin P.L) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := uvRefEnvRegs P.L k
  if P.pattern s = false then
    ∑ r : SampleSeq P.L des,
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        ((-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • ((2 : ℂ) •
          (envRegOpRE s (if r s = none then ordProj k else 0) *
            envRegOpRE s (ordSignOp k) *
            Ji ℛ des P.pattern a s r .ref *
            ℛ.op1 (.slotOut s) (Ds des P.pattern a s r (LC.pauli L))))) *
        devOutRef (LC.Ref k) P.L des r
  else 0

/-- Summed `G`-variation coefficient `B^G_L = ∑_s B^G_{L s}` (matches `LC.WeightData.BGsum L`). -/
def derivBGsum (des : Design (TC.Dat k)) (a : ℝ) (L : LC.PIdx k) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  ∑ s : Fin P.L, derivBG P des a L s

/-- Weighted `U`-derivative `𝒟_U v_second(θ) = ∑_{H ≠ I} B^U_H ∂_{U, H} v_second(θ)` (matches
`LC.WeightData.DU θ`). -/
def derivDU (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
    LC.lift P (derivBUsum P des a θ_val H) *ᵥ derivDvU P S p H θ

/-- Weighted `V`-derivative `∑_{H ≠ I} B^V_H ∂_{V, H} v_first(θ)` (matches `LC.WeightData.DV θ`). -/
def derivDV (des : Design (TC.Dat k)) (a θ_val p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
    LC.lift P (derivBVsum P des a θ_val H) *ᵥ derivDvV P S p H θ

/-- Weighted subtracted `G`-derivative `∑_L B^G_L ∂_{G, L} v_first(θ)` (matches
`LC.WeightData.DG θ`). -/
def derivDG (des : Design (TC.Dat k)) (a p : ℝ) (θ : LC.Theta2 k) :
    LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  ∑ L : LC.PIdx k, LC.lift P (derivBGsum P des a L) *ᵥ derivDvG P S p L θ

/-- Linear map sending `M : CMatrix (TC.Dat k)` to the `U`-variation operator
`𝒲ᴴ (∑_{t : B, r t = none} 2 y_t o_t J_t(R) L_t(M)) 𝒲` (matches `LAppOutputNorms.coeffSecond`
at `M = (4^k)⁻¹ • (LC.pauli H)ᵀ`). -/
def derivUMap (des : Design (TC.Dat k)) (a θ_val : ℝ) :
    CMatrix (TC.Dat k) →ₗ[ℂ] CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) where
  toFun M :=
    ∑ r : SampleSeq P.L des,
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • (envRegOpRE t (ordSignOp k) *
            envRegOpRE t (ordPairOp true 1) *
            transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
            LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a M t r)) *
        devOutRef (LC.Ref k) P.L des r
  map_add' M N := by
    have hLt : ∀ (t : Fin P.L) (r : SampleSeq P.L des),
        LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a (M + N) t r =
          LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a M t r +
          LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a N t r := by
      intro t r
      dsimp only [LtRef, Ui, calibU]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_add, Matrix.add_mul, smul_add, TC.Regs.op1_add, Matrix.mul_add,
        Matrix.add_mul, smul_add]
    simp_rw [hLt, Matrix.mul_add, smul_add, Finset.sum_add_distrib, Matrix.mul_add,
      Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z M := by
    have hLt : ∀ (t : Fin P.L) (r : SampleSeq P.L des),
        LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a (z • M) t r =
          z • LtRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a M t r := by
      intro t r
      dsimp only [LtRef, Ui, calibU]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ z, TC.Regs.op1_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_comm (2 : ℂ) z]
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, Finset.smul_sum]
    refine congrArg (fun K => (devOutRef (LC.Ref k) P.L des r)ᴴ * K *
      devOutRef (LC.Ref k) P.L des r) (Finset.sum_congr rfl fun t _ => ?_)
    rw [hLt t r, Matrix.mul_smul, smul_comm (2 : ℂ) z]

set_option maxHeartbeats 1200000 in
/-- On `derivDvU` (where every slot `j` carries only labels of side `P.pattern j`), `derivBUsum H`
agrees with `derivUMap ((4^k)⁻¹ • (LC.pauli H)ᵀ)` and with `LAppOutputNorms.coeffSecond`. -/
theorem derivBUsum_mulVec_eq_derivUMap_of_side {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k)
    (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hv_side : ∀ (j : Fin P.L) (ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
      v ω ≠ 0 →
      match ω.2.2 j with
      | none => True
      | some (Sum.inl _) => P.pattern j = false
      | some (Sum.inr _) => P.pattern j = true) :
    LC.lift P (derivBUsum P des a θ_val H) *ᵥ v =
      LC.lift P (derivUMap P des a θ_val (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ)) *ᵥ v := by
  let ℛ := uvRefEnvRegs P.L k
  have hdvU_side := hv_side
  have hordPair_diag : ∀ b : Bool,
      ordPairOp (k := k) b 1 = Matrix.diagonal (fun c =>
        match ordPart c with | some (b', _, _, _) => if b' = b then (1 : ℂ) else 0 | none => 0) := by
    intro b; ext c₁ c₂
    simp only [ordPairOp, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h12 : c₁ = c₂
    · subst h12; rw [if_pos rfl]
      cases ordPart c₁ with
      | none => rfl
      | some p => rcases p with ⟨b', f', u', v'⟩; simp
    · rw [if_neg h12]
      cases hd1 : ordPart c₁ with
      | none => rfl
      | some p1 =>
        cases hd2 : ordPart c₂ with
        | none => rfl
        | some p2 =>
          rcases p1 with ⟨b1, f1, u1, v1⟩; rcases p2 with ⟨b2, f2, u2, v2⟩
          dsimp only
          split_ifs with hcond
          · rcases hcond with ⟨hb1, hb2, hf⟩
            have huv : (u1, v1) ≠ (u2, v2) := fun heq => h12 <| by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              have hinj : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∀ b f u v,
                  ordPart c = some (b, f, u, v) →
                  c = some (if b then Sum.inr (LC.Lab2.ord f u v) else Sum.inl (LC.Lab2.ord f u v)) := by
                intro c b f u v hc; cases c with
                | none => simp [ordPart] at hc
                | some x => cases x with
                  | inl a => cases a <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
                  | inr a => cases a <;> simp [ordPart] at hc; rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rfl
              rw [hinj c₁ _ _ _ _ hd1, hinj c₂ _ _ _ _ hd2, hb1, hb2, hf]
            exact Matrix.one_apply_ne huv
          · rfl
  have henv_diag : ∀ (j : Fin P.L) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d) =
        Matrix.diagonal (fun p : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) => d (p.2 j)) := by
    intro j d; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr; simp only [if_true, one_mul]
      by_cases he : e₁ = e₂
      · subst he; simp
      · rw [if_neg (fun h => he (congrArg Prod.snd h))]
        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
        · have hjne : e₁ j ≠ e₂ j := fun hj => he <| funext fun t => by
            by_cases ht : t = j
            · subst ht; exact hj
            · have := congrFun hu t; simpa [ht] using this
          rw [if_pos hu, if_neg hjne]
        · rw [if_neg hu]
    · simp [hrr]
  have hpi_eq_env : ∀ (F : TC.Lens (LC.Lab2 k ⊕ LC.Lab2 k) (TC.Dat k))
      (j : Fin P.L) (A : CMatrix (TC.Dat k)),
      ((TC.Lens.pi j F.option).snd (α := LC.Ref k)).op A =
        envRegOpRE (R := LC.Ref k) j (F.option.op A) := fun F j A => by
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [TC.Lens.op_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr; simp only [↓reduceIte, one_mul]
      by_cases hu : Function.update e₁ j none = Function.update e₂ j none
      · rw [if_pos hu]
        have hset : ∀ v, (Function.update e₁ j (F.option.set (e₁ j) v) = e₂) ↔
            F.option.set (e₁ j) v = e₂ j := fun v =>
          ⟨fun h => by simpa using congrFun h j, fun h => funext fun t => by
            by_cases ht : t = j
            · subst ht; simpa using h
            · simpa [ht] using congrFun hu t⟩
        simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi, TC.Lens.option] at *
        cases h1 : (e₁ j).bind F.get <;> cases h2 : (e₂ j).bind F.get <;>
          simp only [Option.elim_none]
        rename_i v₁ v₂
        simp only [Prod.mk.injEq, true_and, hset v₂]
        rfl
      · rw [if_neg hu]
        simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi, TC.Lens.option]
        cases h1 : (e₁ j).bind F.get <;> cases h2 : (e₂ j).bind F.get <;>
          simp only [Option.elim_none]
        rename_i v₁ v₂
        simp only [Prod.mk.injEq, true_and]
        rw [if_neg]
        · rfl
        · intro hset; apply hu; funext t; by_cases ht : t = j
          · subst ht; simp
          · simpa [ht] using congrFun hset t
    · simp only [hrr, ↓reduceIte, zero_mul]
      simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi, TC.Lens.option]
      cases h1 : (e₁ j).bind F.get <;> cases h2 : (e₂ j).bind F.get <;>
        simp only [Option.elim_none, Prod.mk.injEq, hrr, false_and, ↓reduceIte]
  have hslotIn_eq_env : ∀ (j : Fin P.L) (A : CMatrix (TC.Dat k)),
      ℛ.op1 (.slotIn j) A = envRegOpRE (R := LC.Ref k) j
        ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) := fun j A =>
    hpi_eq_env (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)) j A
  have hslotOut_eq_env : ∀ (j : Fin P.L) (A : CMatrix (TC.Dat k)),
      ℛ.op1 (.slotOut j) A = envRegOpRE (R := LC.Ref k) j
        ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.op A) := fun j A =>
    hpi_eq_env (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)) j A
  have henv_mul : ∀ (j : Fin P.L) (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      envRegOpRE (R := LC.Ref k) j A * envRegOpRE (R := LC.Ref k) j B = envRegOpRE (R := LC.Ref k) j (A * B) := by
    intro j A B; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hrr : r₁ = r₂
    · subst hrr
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp only [if_true, one_mul]
        by_cases hu : Function.update e₁ j none = Function.update e₂ j none
        · rw [if_pos hu]
          have hf : ∑ e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
              (if Function.update e₁ j none = Function.update e j none then A (e₁ j) (e j) else 0) *
                (if Function.update e j none = Function.update e₂ j none then B (e j) (e₂ j) else 0) =
              ∑ e ∈ Finset.univ.filter (fun e : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
                Function.update e₁ j none = Function.update e j none), A (e₁ j) (e j) * B (e j) (e₂ j) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ => ?_
            by_cases h1 : Function.update e₁ j none = Function.update e j none
            · rw [if_pos h1, if_pos (h1.symm.trans hu), if_pos h1]
            · rw [if_neg h1, zero_mul, if_neg h1]
          rw [hf]; symm
          refine Finset.sum_bij (fun l _ => Function.update e₁ j l) ?_ ?_ ?_ ?_
          · intro l _; simp
          · intro l₁ _ l₂ _ h; simpa using congrFun h j
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            refine ⟨e j, Finset.mem_univ _, funext fun t => by
              by_cases ht : t = j
              · subst ht; simp
              · simpa [ht] using congrFun he t⟩
          · intro l _; simp
        · rw [if_neg hu]; refine Finset.sum_eq_zero fun e _ => ?_
          by_cases h1 : Function.update e₁ j none = Function.update e j none
          · rw [if_pos h1, if_neg (fun h2 => hu (h1.trans h2)), mul_zero]
          · rw [if_neg h1, zero_mul]
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Fintype.sum_prod_type, if_neg hrr, zero_mul]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : r₁ = x
      · subst h1; simp [hrr]
      · simp [h1]
  have henv_comm : ∀ {j₁ j₂ : Fin P.L}, j₁ ≠ j₂ →
      ∀ (A B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (envRegOpRE (R := LC.Ref k) j₁ A) (envRegOpRE (R := LC.Ref k) j₂ B) := fun {j₁ j₂} hne A B => by
    have hside : ∀ (a b : Fin P.L), a ≠ b → ∀ (X Y : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)))
        (r₁ r₂ : LC.Ref k) (e₁ e₂ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
        (envRegOpRE (R := LC.Ref k) a X * envRegOpRE (R := LC.Ref k) b Y) (r₁, e₁) (r₂, e₂) =
          if r₁ = r₂ ∧ ∀ t, t ≠ a → t ≠ b → e₁ t = e₂ t then X (e₁ a) (e₂ a) * Y (e₁ b) (e₂ b) else 0 := by
      intro a b hab X Y r₁ r₂ e₁ e₂
      simp only [Matrix.mul_apply, envRegOpRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hrr : r₁ = r₂
      · subst hrr
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · simp only [true_and, ↓reduceIte, one_mul]
          by_cases ht : ∀ t, t ≠ a → t ≠ b → e₁ t = e₂ t
          · rw [if_pos ht, Finset.sum_eq_single (Function.update e₁ a (e₂ a))]
            · have h1 : Function.update e₁ a none = Function.update (Function.update e₁ a (e₂ a)) a none := by
                funext t; by_cases h : t = a <;> simp [h]
              have h2 : Function.update (Function.update e₁ a (e₂ a)) b none = Function.update e₂ b none := by
                funext t; by_cases ha : t = a
                · subst ha; simp [hab]
                · by_cases hb : t = b
                  · subst hb; simp
                  · simp [ha, hb, ht t ha hb]
              simp only [h1, h2, ↓reduceIte, Function.update_of_ne hab.symm, Function.update_self]
            · intro e _ hne_e
              by_cases h1 : Function.update e₁ a none = Function.update e a none
              · by_cases h2 : Function.update e b none = Function.update e₂ b none
                · exfalso; apply hne_e; funext t
                  by_cases ha : t = a
                  · subst ha; have := congrFun h2 t; simpa [hab] using this
                  · have := congrFun h1 t; simpa [ha] using this.symm
                · rw [if_neg h2, mul_zero]
              · rw [if_neg h1, zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg ht]; push Not at ht; obtain ⟨t, ha, hb, hnt⟩ := ht
            refine Finset.sum_eq_zero fun e _ => ?_
            by_cases h1 : Function.update e₁ a none = Function.update e a none
            · have h1t : e₁ t = e t := by simpa [ha] using congrFun h1 t
              have h2_neg : Function.update e b none ≠ Function.update e₂ b none := fun h2 =>
                hnt (h1t.trans (by simpa [hb] using congrFun h2 t))
              rw [if_neg h2_neg, mul_zero]
            · rw [if_neg h1, zero_mul]
        · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg (fun h => hrr h.1), Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ => ?_
        by_cases h1 : r₁ = x
        · subst h1; simp [hrr]
        · simp [h1]
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    rw [hside j₁ j₂ hne, hside j₂ j₁ hne.symm]
    by_cases h : r₁ = r₂ ∧ ∀ t, t ≠ j₁ → t ≠ j₂ → e₁ t = e₂ t
    · rw [if_pos h, if_pos ⟨h.1, fun t h2 h1 => h.2 t h1 h2⟩, mul_comm]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, fun t h1 h2 => h'.2 t h2 h1⟩)]
  have hcomm_diag_op1 : ∀ (g : Bool → Fin 2 → ℂ) (j : Fin P.L) (a : TC.Addr P.L) (M : CMatrix (TC.Dat k)),
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c =>
        match ordPart c with | some (b, f, _, _) => g b f | none => 0)) (ℛ.op1 a M) := by
    intro g j a M
    let d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun c =>
      match ordPart c with | some (b, f, _, _) => g b f | none => 0
    cases a with
    | ref =>
      rw [henv_diag]; ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, TC.Regs.op1_apply]
      change d (e₁ j) * (((TC.refEnvLens (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) .ref).link (r₁, e₁) (r₂, e₂)).elim 0 _) =
        (((TC.refEnvLens (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) .ref).link (r₁, e₁) (r₂, e₂)).elim 0 _) * d (e₂ j)
      simp only [TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
      cases (uvRefDataLens k).get r₁ <;> cases (uvRefDataLens k).get r₂ <;> simp only [Option.elim_none, mul_zero, zero_mul]
      split_ifs with h
      · rw [(Prod.mk.inj h).2, mul_comm]
      · simp
    | out =>
      have hout : ∀ x y, (ℛ.lens .out).link x y = none := fun _ _ => rfl
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, TC.Regs.op1_apply, hout, Option.elim_none, mul_zero, zero_mul,
        Finset.sum_const_zero]
    | slotIn j' =>
      rw [hslotIn_eq_env j' M]
      by_cases hjj : j = j'
      · subst hjj; show _ * _ = _ * _; rw [henv_mul, henv_mul]; congr 1
        have hkeep : ∀ (l₁ l₂ : LC.Lab2 k), (LC.Lab2.uField.link l₁ l₂).isSome →
            (match l₁ with | .ord f _ _ => some f | _ => none) =
            (match l₂ with | .ord f _ _ => some f | _ => none) := by
          intro l₁ l₂ hl
          cases l₁ <;> cases l₂ <;> simp [TC.Lens.link, LC.Lab2.uField] at hl ⊢
          all_goals exact hl.1
        have hsum_link : ∀ (l₁ l₂ : LC.Lab2 k ⊕ LC.Lab2 k),
            ((TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some l₁) (some l₂)).isSome →
            d (some l₁) = d (some l₂) := fun l₁ l₂ hl => by
          cases l₁ with
          | inl a₁ => cases l₂ with
            | inl a₂ =>
              have hf := hkeep a₁ a₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum] using hl)
              clear hl
              cases a₁ <;> cases a₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g false) hf
            | inr b₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inl] at hl
              cases h1 : LC.Lab2.uField.get a₁ <;> cases h2 : LC.Lab2.uField.get b₂ <;> rw [h1, h2] at hl <;> cases hl
          | inr b₁ => cases l₂ with
            | inl a₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inr] at hl
              cases h1 : LC.Lab2.uField.get b₁ <;> cases h2 : LC.Lab2.uField.get a₂ <;> rw [h1, h2] at hl <;> cases hl
            | inr b₂ =>
              have hf := hkeep b₁ b₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.inField, TC.Lens.sum] using hl)
              clear hl
              cases b₁ <;> cases b₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g true) hf
        ext c₁ c₂
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
        cases c₁ with
        | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
        | some s₁ => cases c₂ with
          | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
          | some s₂ =>
            rw [TC.Lens.op_apply]
            cases hl : (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some s₁) (some s₂) with
            | none => simp
            | some p =>
              have hds : d (some s₁) = d (some s₂) := hsum_link s₁ s₂ (by simp [hl])
              change d (some s₁) * M p.1 p.2 = M p.1 p.2 * d (some s₂)
              rw [hds, mul_comm]
      · exact henv_comm hjj _ _
    | slotOut j' =>
      rw [hslotOut_eq_env j' M]
      by_cases hjj : j = j'
      · subst hjj; show _ * _ = _ * _; rw [henv_mul, henv_mul]; congr 1
        have hkeep : ∀ (l₁ l₂ : LC.Lab2 k), (LC.Lab2.vField.link l₁ l₂).isSome →
            (match l₁ with | .ord f _ _ => some f | _ => none) =
            (match l₂ with | .ord f _ _ => some f | _ => none) := by
          intro l₁ l₂ hl
          cases l₁ <;> cases l₂ <;> simp [TC.Lens.link, LC.Lab2.vField] at hl ⊢
          all_goals exact hl.1
        have hsum_link : ∀ (l₁ l₂ : LC.Lab2 k ⊕ LC.Lab2 k),
            ((TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some l₁) (some l₂)).isSome →
            d (some l₁) = d (some l₂) := fun l₁ l₂ hl => by
          cases l₁ with
          | inl a₁ => cases l₂ with
            | inl a₂ =>
              have hf := hkeep a₁ a₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum] using hl)
              clear hl
              cases a₁ <;> cases a₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g false) hf
            | inr b₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inl] at hl
              cases h1 : LC.Lab2.vField.get a₁ <;> cases h2 : LC.Lab2.vField.get b₂ <;> rw [h1, h2] at hl <;> cases hl
          | inr b₁ => cases l₂ with
            | inl a₂ =>
              simp only [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum,
                Option.bind_some, Sum.elim_inl, Sum.elim_inr, Option.map_some,
                Sum.map_inr] at hl
              cases h1 : LC.Lab2.vField.get b₁ <;> cases h2 : LC.Lab2.vField.get a₂ <;> rw [h1, h2] at hl <;> cases hl
            | inr b₂ =>
              have hf := hkeep b₁ b₂ (by simpa [TC.Lens.link, TC.Lens.option, TC.HasData.outField, TC.Lens.sum] using hl)
              clear hl
              cases b₁ <;> cases b₂ <;> simp [d, ordPart] at hf ⊢
              exact congrArg (g true) hf
        ext c₁ c₂
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
        cases c₁ with
        | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
        | some s₁ => cases c₂ with
          | none => simp [TC.Lens.op_apply, TC.Lens.link, TC.Lens.option]
          | some s₂ =>
            rw [TC.Lens.op_apply]
            cases hl : (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option.link (some s₁) (some s₂) with
            | none => simp
            | some p =>
              have hds : d (some s₁) = d (some s₂) := hsum_link s₁ s₂ (by simp [hl])
              change d (some s₁) * M p.1 p.2 = M p.1 p.2 * d (some s₂)
              rw [hds, mul_comm]
      · exact henv_comm hjj _ _
  have hcomm_diag_devOut : ∀ (d : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ) (j : Fin P.L)
      (r : SampleSeq P.L des), r j = none →
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal d)) (devOutRef (LC.Ref k) P.L des r) := by
    intro d j r hrj
    rw [henv_diag]
    ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, devOutRef, Matrix.kroneckerMap_apply,
      Matrix.of_apply]
    by_cases hj : e₁ j = e₂ j
    · rw [hj, mul_comm]
    · have h0 : ∏ t : Fin P.L, regKraus des (r t) (e₁ t) (e₂ t) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hrj, regKraus, Matrix.diagonal_apply_ne _ hj])
      simp [h0]
  have hordProj_eq_diag : ordProj k = Matrix.diagonal (fun c =>
      match ordPart c with | some (_, _, _, _) => (1 : ℂ) | none => 0) := by
    unfold ordProj; congr 1; funext c; cases ordPart c <;> simp
  have hordSign_eq_diag : ordSignOp k = Matrix.diagonal (fun c =>
      match ordPart c with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) := by
    ext c₁ c₂
    simp only [ordSignOp, Matrix.diagonal_apply]
    by_cases h : c₁ = c₂
    · subst h; simp only [↓reduceIte]; cases ordPart c₁ with | none => rfl | some x => rfl
    · simp [h]
  have hcomm_diag_diag : ∀ (j₁ j₂ : Fin P.L) (d₁ d₂ : Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
      Commute (envRegOpRE (R := LC.Ref k) j₁ (Matrix.diagonal d₁))
        (envRegOpRE (R := LC.Ref k) j₂ (Matrix.diagonal d₂)) := fun j₁ j₂ d₁ d₂ => by
    rw [henv_diag, henv_diag]; show _ * _ = _ * _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext p; ring
  have hcomm_diag_transJ : ∀ (g : Bool → Fin 2 → ℂ) (j t : Fin P.L) (r : SampleSeq P.L des),
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c : Option (LC.Lab2 k ⊕ LC.Lab2 k) =>
        match ordPart c with | some (b, f, _, _) => g b f | none => 0))
        (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r) := by
    intro g j t r
    let E := envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c : Option (LC.Lab2 k ⊕ LC.Lab2 k) =>
      match ordPart c with | some (b, f, _, _) => g b f | none => 0)
    change Commute E (transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ.op2 .ref (.slotIn t) 1)
    refine Commute.mul_right ?_ ?_
    · exact (commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
        (E := E) (fun A => hcomm_diag_op1 g j (.slotIn t) A)
        (fun a _ A => hcomm_diag_op1 g j a A) θ_val).2.2.2
        (fun A => hcomm_diag_op1 g j .ref A)
    · rw [ℛ.op2_one (by simp : TC.Addr.ref ≠ .slotIn t)]
      exact (hcomm_diag_op1 g j .ref 1).mul_right (hcomm_diag_op1 g j (.slotIn t) 1)
  have hcomm_diag_Est : ∀ (g : Bool → Fin 2 → ℂ) (j s t : Fin P.L) (r : SampleSeq P.L des),
      s ≠ t →
      Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c =>
        match ordPart c with | some (b, f, _, _) => g b f | none => 0))
        (EstSample ℛ des P.pattern a s t r) := by
    intro g j s t r hst
    rw [EstSample_eq_pauli_sum ℛ des P.pattern a hst r]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun M _ => ?_) _
    exact (hcomm_diag_op1 g j (.slotOut s) _).mul_right (hcomm_diag_op1 g j (.slotOut t) _)
  have hlift_mul : ∀ (X Y : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (X * Y) = liftRE P X * liftRE P Y := fun X Y => by
    simp [liftRE, ← Matrix.mul_kronecker_mul]
  have hord_eq : ∀ (j : Fin P.L) (r : SampleSeq P.L des), r j = none →
      liftRE P (envRegOpRE j (ordProj k) * devOutRef (LC.Ref k) P.L des r) *ᵥ v =
      liftRE P (envRegOpRE j (ordPairOp (P.pattern j) 1) * devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
    intro j r hrj
    rw [hordProj_eq_diag, hordPair_diag (P.pattern j),
      (hcomm_diag_devOut _ j r hrj).eq, (hcomm_diag_devOut _ j r hrj).eq,
      hlift_mul, hlift_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1; ext ω
    simp only [henv_diag, liftRE_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hne : v ω' = 0
    · simp [hne]
    · by_cases heq : ω.2 = ω'.2
      · have hs := hdvU_side j ω' hne
        have hd_eq : (match ordPart (ω'.2.2 j) with | some (_, _, _, _) => (1 : ℂ) | none => 0) =
            (match ordPart (ω'.2.2 j) with | some (b', _, _, _) => if b' = P.pattern j then 1 else 0 | none => 0) := by
          cases hc : ω'.2.2 j with
          | none => rfl
          | some l =>
            rw [hc] at hs
            cases l with
            | inl a => cases a <;> simp [ordPart, hs]
            | inr b => cases b <;> simp [ordPart, hs]
        simp only [heq, ite_mul, zero_mul, hd_eq]
      · simp [heq]
  have hcomm_op1_envRegOpRE_ne : ∀ (a : TC.Addr P.L) (s : Fin P.L)
      (A : CMatrix (TC.Dat k)) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      a ≠ .slotIn s → a ≠ .slotOut s →
      Commute (ℛ.op1 a A) (envRegOpRE (R := LC.Ref k) s M) := fun a s A M h1 h2 => by
    cases a with
    | ref =>
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, TC.Regs.op1_apply, envRegOpRE, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.of_apply]
      have hlink : ∀ x y : LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (ℛ.lens .ref).link x y = if x.2 = y.2 then (uvRefDataLens k).link x.1 y.1 else none := fun x y => by
        change (TC.refEnvLens (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (uvRefDataLens k) .ref).link x y = _
        simp only [TC.refEnvLens, TC.Lens.fst, TC.Lens.link]
        cases (uvRefDataLens k).get x.1 <;> cases (uvRefDataLens k).get y.1 <;>
          by_cases he : x.2 = y.2 <;> simp [he, Prod.ext_iff]
      rw [Finset.sum_eq_single (r₂, e₁)]
      · rw [Finset.sum_eq_single (r₁, e₂)]
        · simp [hlink, mul_comm]
        · intro x _ hx; simp only [hlink]
          by_cases hre : r₁ = x.1
          · have hne : x.2 ≠ e₂ := fun he => hx (Prod.ext hre.symm he)
            simp [hne]
          · simp [hre]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; simp only [hlink]
        by_cases hre : x.1 = r₂
        · have hne : e₁ ≠ x.2 := fun he => hx (Prod.ext hre he.symm)
          simp [hne]
        · simp [hre]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | out =>
      have hout : ∀ x y, (ℛ.lens .out).link x y = none := fun _ _ => rfl
      ext ⟨r₁, e₁⟩ ⟨r₂, e₂⟩
      simp only [Matrix.mul_apply, TC.Regs.op1_apply, hout, Option.elim_none, mul_zero, zero_mul,
        Finset.sum_const_zero]
    | slotIn j =>
      rw [hslotIn_eq_env j A]; exact henv_comm (fun he => h1 (by rw [he])) _ _
    | slotOut j =>
      rw [hslotOut_eq_env j A]; exact henv_comm (fun he => h2 (by rw [he])) _ _
  have hcomm_transJ_A : ∀ (t s : Fin P.L) (r : SampleSeq P.L des),
      P.pattern t = true → P.pattern s = false →
      ∀ (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r)
          (envRegOpRE s M) := fun t s r ht hs M => by
    have hnot : TC.Addr.slotIn s ∉ priorRegsB P des r t := fun hmem => by
      rw [priorRegsB, mem_priorRegs] at hmem
      obtain ⟨j, hj, _, heq⟩ := hmem
      have hjt : P.pattern j = true := (Finset.mem_filter.mp hj).2.1
      have hjs : j = s := by injection heq
      rw [hjs, hs] at hjt; cases hjt
    have hst : s ≠ t := fun heq => by rw [heq, ht] at hs; cases hs
    have hne_in : ∀ a ∈ priorRegsB P des r t, a ≠ .slotIn s ∧ a ≠ .slotOut s := fun a ha => by
      rw [priorRegsB, mem_priorRegs] at ha
      obtain ⟨j, hj, _, rfl⟩ := ha
      have hjt : P.pattern j = true := (Finset.mem_filter.mp hj).2.1
      exact ⟨(fun he => by cases he; rw [hs] at hjt; cases hjt), by simp⟩
    change Commute (transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ.op2 .ref (.slotIn t) 1) (envRegOpRE s M)
    refine Commute.mul_left ?_ ?_
    · exact ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
        (E := envRegOpRE s M)
        (fun A => (hcomm_op1_envRegOpRE_ne (.slotIn t) s A M
          (fun he => by cases he; exact hst rfl) (by simp)).symm)
        (fun a ha A => (hcomm_op1_envRegOpRE_ne a s A M (hne_in a ha).1 (hne_in a ha).2).symm)
        θ_val).2.2.2
        (fun A => (hcomm_op1_envRegOpRE_ne .ref s A M (by simp) (by simp)).symm)).symm
    · rw [ℛ.op2_one (by simp : TC.Addr.ref ≠ .slotIn t)]
      exact (hcomm_op1_envRegOpRE_ne .ref s 1 M (by simp) (by simp)).mul_left
        (hcomm_op1_envRegOpRE_ne (.slotIn t) s 1 M (fun he => by cases he; exact hst rfl) (by simp))
  have hcomm_transJ_op1A : ∀ (t s : Fin P.L) (r : SampleSeq P.L des),
      P.pattern t = true → P.pattern s = false →
      ∀ (M : CMatrix (TC.Dat k)),
        Commute (transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r)
          (ℛ.op1 (.slotIn s) M) := fun t s r ht hs M => by
    have hnot : TC.Addr.slotIn s ∉ priorRegsB P des r t := fun hmem => by
      rw [priorRegsB, mem_priorRegs] at hmem
      obtain ⟨j, hj, _, heq⟩ := hmem
      have hjt : P.pattern j = true := (Finset.mem_filter.mp hj).2.1
      have hjs : j = s := by injection heq
      rw [hjs, hs] at hjt; cases hjt
    have hst : s ≠ t := fun heq => by rw [heq, ht] at hs; cases hs
    have hne_in : TC.Addr.slotIn s ≠ .slotIn t := fun he => by cases he; exact hst rfl
    have hne_ref : TC.Addr.slotIn s ≠ .ref := by simp
    change Commute (transJ ℛ .ref (.slotIn t) (priorRegsB P des r t) θ_val * ℛ.op2 .ref (.slotIn t) 1) (ℛ.op1 (.slotIn s) M)
    refine Commute.mul_left ?_ ?_
    · exact ((commute_trans_of_commute_op1 ℛ (D := .ref) (Y := .slotIn t) (P := priorRegsB P des r t)
        (E := ℛ.op1 (.slotIn s) M)
        (fun A => ℛ.op1_commute hne_in M A)
        (fun a ha A => ℛ.op1_commute (fun (heq : TC.Addr.slotIn s = a) => hnot (heq ▸ ha)) M A)
        θ_val).2.2.2
        (fun A => ℛ.op1_commute hne_ref M A)).symm
    · rw [ℛ.op2_one (by simp : TC.Addr.ref ≠ .slotIn t)]
      exact (ℛ.op1_commute hne_ref.symm 1 M).mul_left (ℛ.op1_commute hne_in.symm 1 M)
  have hUi_smul : ∀ (s : Fin P.L) (r : SampleSeq P.L des) (z : ℂ) (M : CMatrix (TC.Dat k)),
      Ui des P.pattern a s r (z • M) = z • Ui des P.pattern a s r M := fun s r z M => by
    simp only [Ui, calibU, Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_comm]
  have hlift_sum : ∀ {ι : Type} (S' : Finset ι)
      (F : ι → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (∑ i ∈ S', F i) = ∑ i ∈ S', liftRE P (F i) := fun S' F => by
    ext p q
    simp [liftRE, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hlift_smul : ∀ (z : ℂ) (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      liftRE P (z • X) = z • liftRE P X := fun z X => by
    ext p q
    simp [liftRE, Matrix.kroneckerMap_apply, mul_left_comm]
  have hstep : ∀ (t s : Fin P.L) (r : SampleSeq P.L des),
      P.pattern t = true → P.pattern s = false → (s : ℕ) < t → r t = none → r s = none →
      liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
          ((4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
          devOutRef (LC.Ref k) P.L des r) *ᵥ v =
      liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
          ((2 : ℂ) • (envRegOpRE t (ordSignOp k) * envRegOpRE t (ordPairOp true 1) *
            transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
            ((2 : ℂ) • (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp false 1) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ)) *
              EstSample ℛ des P.pattern a s t r)))) *
          devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
    intro t s r ht hs hst hrt hrs
    have hst_ne : s ≠ t := fun h => by subst h; omega
    have hP_to_pair : ∀ (Z : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
        Commute (envRegOpRE s (ordProj k)) Z → Commute (envRegOpRE t (ordProj k)) Z →
        Commute (envRegOpRE s (ordPairOp false 1)) Z → Commute (envRegOpRE t (ordPairOp true 1)) Z →
        liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v =
        liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
      intro Z hs1 ht1 hs2 ht2
      have h1 : envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z * devOutRef (LC.Ref k) P.L des r =
          envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordProj k) * devOutRef (LC.Ref k) P.L des r) := by
        calc envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z * devOutRef (LC.Ref k) P.L des r
            = envRegOpRE s (ordProj k) * (envRegOpRE t (ordProj k) * Z) * devOutRef (LC.Ref k) P.L des r := by
                simp only [Matrix.mul_assoc]
          _ = envRegOpRE s (ordProj k) * (Z * envRegOpRE t (ordProj k)) * devOutRef (LC.Ref k) P.L des r := by
                rw [ht1.eq]
          _ = envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordProj k) * devOutRef (LC.Ref k) P.L des r) := by
                simp only [Matrix.mul_assoc]
      have hmid : liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v =
          liftRE P ((devOutRef (LC.Ref k) P.L des r)ᴴ *
            (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) *
            devOutRef (LC.Ref k) P.L des r) *ᵥ v := by
        let D := devOutRef (LC.Ref k) P.L des r
        have hstep1 : Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) * D =
            (Dᴴ * (envRegOpRE s (ordProj k) * Z)) * (envRegOpRE t (ordProj k) * D) := by
          rw [Matrix.mul_assoc Dᴴ _ D, h1, ← Matrix.mul_assoc Dᴴ _ _]
        have hstep2 : (Dᴴ * (envRegOpRE s (ordProj k) * Z)) * (envRegOpRE t (ordPairOp true 1) * D) =
            Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
          have hmid2 : envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordPairOp true 1) * D) =
              envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z * D := by
            calc envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordPairOp true 1) * D)
                = envRegOpRE s (ordProj k) * (Z * envRegOpRE t (ordPairOp true 1)) * D := by
                    simp only [Matrix.mul_assoc]
              _ = envRegOpRE s (ordProj k) * (envRegOpRE t (ordPairOp true 1) * Z) * D := by
                    rw [ht2.eq]
              _ = envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z * D := by
                    simp only [Matrix.mul_assoc]
          calc (Dᴴ * (envRegOpRE s (ordProj k) * Z)) * (envRegOpRE t (ordPairOp true 1) * D)
              = Dᴴ * (envRegOpRE s (ordProj k) * Z * (envRegOpRE t (ordPairOp true 1) * D)) := by
                  rw [Matrix.mul_assoc Dᴴ]
            _ = Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z * D) := by
                  rw [hmid2]
            _ = Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
                  rw [← Matrix.mul_assoc Dᴴ]
        calc liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z) * D) *ᵥ v
            = liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * Z)) *ᵥ
                (liftRE P (envRegOpRE t (ordProj k) * D) *ᵥ v) := by
                  rw [hstep1, hlift_mul, ← Matrix.mulVec_mulVec]
          _ = liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * Z)) *ᵥ
                (liftRE P (envRegOpRE t (ordPairOp true 1) * D) *ᵥ v) := by
                  rw [hord_eq t r hrt, ht]
          _ = liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D) *ᵥ v := by
                  rw [Matrix.mulVec_mulVec, ← hlift_mul, hstep2]
      rw [hmid]
      have hcomm_st : envRegOpRE (R := LC.Ref k) s (ordProj k) * envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) =
          envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) * envRegOpRE (R := LC.Ref k) s (ordProj k) := by
        rw [hordProj_eq_diag, hordPair_diag]; exact (hcomm_diag_diag s t _ _).eq
      have hcomm_st2 : envRegOpRE (R := LC.Ref k) s (ordPairOp (k := k) false 1) * envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) =
          envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1) * envRegOpRE (R := LC.Ref k) s (ordPairOp (k := k) false 1) := by
        rw [hordPair_diag, hordPair_diag]; exact (hcomm_diag_diag s t _ _).eq
      let D := devOutRef (LC.Ref k) P.L des r
      have hs1_eq : Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D =
          (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordProj k) * D) := by
        have hmid_s : envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordProj k) * Z * D =
            envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordProj k) * D) := by
          calc envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordProj k) * Z * D
              = envRegOpRE t (ordPairOp true 1) * (envRegOpRE s (ordProj k) * Z) * D := by
                  simp only [Matrix.mul_assoc]
            _ = envRegOpRE t (ordPairOp true 1) * (Z * envRegOpRE s (ordProj k)) * D := by
                  rw [hs1.eq]
            _ = envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordProj k) * D) := by
                  simp only [Matrix.mul_assoc]
        calc Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D
            = Dᴴ * (envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordProj k) * Z * D) := by
                rw [hcomm_st, Matrix.mul_assoc Dᴴ _ D]
          _ = Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordProj k) * D)) := by
                rw [hmid_s]
          _ = (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordProj k) * D) := by
                rw [← Matrix.mul_assoc Dᴴ]
      have hs2_eq : (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordPairOp false 1) * D) =
          Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
        have hmid_s2 : envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordPairOp false 1) * D) =
            envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z * D := by
          calc envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordPairOp false 1) * D)
              = envRegOpRE t (ordPairOp true 1) * (Z * envRegOpRE s (ordPairOp false 1)) * D := by
                  simp only [Matrix.mul_assoc]
            _ = envRegOpRE t (ordPairOp true 1) * (envRegOpRE s (ordPairOp false 1) * Z) * D := by
                  rw [hs2.eq]
            _ = (envRegOpRE t (ordPairOp true 1) * envRegOpRE s (ordPairOp false 1)) * Z * D := by
                  simp only [Matrix.mul_assoc]
            _ = envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z * D := by
                  rw [← hcomm_st2]
        calc (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) * (envRegOpRE s (ordPairOp false 1) * D)
            = Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z * (envRegOpRE s (ordPairOp false 1) * D)) := by
                rw [Matrix.mul_assoc Dᴴ]
          _ = Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z * D) := by
                rw [hmid_s2]
          _ = Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) * D := by
                rw [← Matrix.mul_assoc Dᴴ]
      calc liftRE P (Dᴴ * (envRegOpRE s (ordProj k) * envRegOpRE t (ordPairOp true 1) * Z) * D) *ᵥ v
          = liftRE P (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) *ᵥ
              (liftRE P (envRegOpRE s (ordProj k) * D) *ᵥ v) := by
                rw [hs1_eq, hlift_mul, ← Matrix.mulVec_mulVec]
        _ = liftRE P (Dᴴ * (envRegOpRE t (ordPairOp true 1) * Z)) *ᵥ
              (liftRE P (envRegOpRE s (ordPairOp false 1) * D) *ᵥ v) := by
                rw [hord_eq s r hrs, hs]
        _ = liftRE P (Dᴴ * (envRegOpRE s (ordPairOp false 1) * envRegOpRE t (ordPairOp true 1) * Z) * D) *ᵥ v := by
                rw [Matrix.mulVec_mulVec, ← hlift_mul, hs2_eq]
    let Z := envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
      ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
      transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
      EstSample ℛ des P.pattern a s t r
    have hZ_comm : ∀ (g : Bool → Fin 2 → ℂ) (j : Fin P.L),
        Commute (envRegOpRE (R := LC.Ref k) j (Matrix.diagonal fun c =>
          match ordPart c with | some (b, f, _, _) => g b f | none => 0)) Z := fun g j => by
      dsimp only [Z]
      refine Commute.mul_right ?_ (hcomm_diag_Est g j s t r hst_ne)
      refine Commute.mul_right ?_ (hcomm_diag_transJ g j t r)
      refine Commute.mul_right ?_ (hcomm_diag_op1 g j (.slotIn s) _)
      refine Commute.mul_right ?_ (by rw [hordSign_eq_diag]; exact hcomm_diag_diag j t _ _)
      rw [hordSign_eq_diag]; exact hcomm_diag_diag j s _ _
    have hZ_p := hP_to_pair Z
      (by rw [hordProj_eq_diag]; exact hZ_comm (fun _ _ => 1) s)
      (by rw [hordProj_eq_diag]; exact hZ_comm (fun _ _ => 1) t)
      (by rw [hordPair_diag]; exact hZ_comm (fun b' _ => if b' = false then 1 else 0) s)
      (by rw [hordPair_diag]; exact hZ_comm (fun b' _ => if b' = true then 1 else 0) t)
    rw [Matrix.mul_smul, Matrix.smul_mul, hlift_smul, Matrix.smul_mulVec,
      Matrix.mul_smul, Matrix.smul_mul, hlift_smul, Matrix.smul_mulVec,
      show envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * envRegOpRE s (ordSignOp k) *
          envRegOpRE t (ordSignOp k) * ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
          transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
          EstSample ℛ des P.pattern a s t r =
        envRegOpRE s (ordProj k) * envRegOpRE t (ordProj k) * Z by simp only [Z, Matrix.mul_assoc],
      hZ_p]
    rw [← Matrix.smul_mulVec, ← hlift_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.smul_mulVec, ← hlift_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    simp only [hUi_smul, ℛ.op1_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h4 : (4 ^ k : ℂ)⁻¹ * (4 : ℂ) = 2 * (2 * (4 ^ k : ℂ)⁻¹) := by ring
    rw [h4]
    refine congrArg (fun M => (2 * (2 * (4 ^ k : ℂ)⁻¹)) •
      ((devOutRef (LC.Ref k) P.L des r)ᴴ * M * devOutRef (LC.Ref k) P.L des r)) ?_
    let Ds := envRegOpRE (R := LC.Ref k) s (ordSignOp k)
    let Dt := envRegOpRE (R := LC.Ref k) t (ordSignOp k)
    let Ps := envRegOpRE (R := LC.Ref k) s (ordPairOp (k := k) false 1)
    let Pt := envRegOpRE (R := LC.Ref k) t (ordPairOp (k := k) true 1)
    let Us := ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ)
    let Jt := transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r
    let Es := EstSample ℛ des P.pattern a s t r
    have hDt_Ds : Dt * Ds = Ds * Dt := by dsimp only [Dt, Ds]; rw [hordSign_eq_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hDt_Ps : Dt * Ps = Ps * Dt := by dsimp only [Dt, Ps]; rw [hordSign_eq_diag, hordPair_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hDt_Us : Dt * Us = Us * Dt := by
      dsimp only [Dt, Us]; rw [hordSign_eq_diag]
      exact (hcomm_op1_envRegOpRE_ne (.slotIn s) t _ (ordSignOp k)
        (fun h => hst_ne (by injection h)) (by simp)).eq.symm
    have hPt_Ds : Pt * Ds = Ds * Pt := by dsimp only [Pt, Ds]; rw [hordPair_diag, hordSign_eq_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hPt_Ps : Pt * Ps = Ps * Pt := by dsimp only [Pt, Ps]; rw [hordPair_diag, hordPair_diag]; exact (hcomm_diag_diag t s _ _).eq
    have hPt_Us : Pt * Us = Us * Pt := by
      dsimp only [Pt, Us]; rw [hordPair_diag]
      exact (hcomm_diag_op1 (fun b' _ => if b' = true then 1 else 0) t (.slotIn s) _).eq
    have hJt_Ds : Jt * Ds = Ds * Jt := (hcomm_transJ_A t s r ht hs (ordSignOp k)).eq
    have hJt_Ps : Jt * Ps = Ps * Jt := (hcomm_transJ_A t s r ht hs (ordPairOp false 1)).eq
    have hJt_Us : Jt * Us = Us * Jt := (hcomm_transJ_op1A t s r ht hs _).eq
    have hDs_Ps : Ds * Ps = Ps * Ds := by dsimp only [Ds, Ps]; rw [hordSign_eq_diag, hordPair_diag]; exact (hcomm_diag_diag s s _ _).eq
    have hJt_Dt : Jt * Dt = Dt * Jt := by dsimp only [Jt, Dt]; rw [hordSign_eq_diag]; exact (hcomm_diag_transJ _ t t r).eq.symm
    have hPt_Dt : Pt * Dt = Dt * Pt := by dsimp only [Pt, Dt]; rw [hordPair_diag, hordSign_eq_diag]; exact (hcomm_diag_diag t t _ _).eq
    have hrearr7 : ∀ {R : Type} [Monoid R] (Ps Pt Ds Dt Us Jt Es : R),
        Dt * Ds = Ds * Dt → Dt * Ps = Ps * Dt → Pt * Ps = Ps * Pt →
        Pt * Dt = Dt * Pt → Ds * Ps = Ps * Ds →
        Jt * Ds = Ds * Jt → Jt * Ps = Ps * Jt → Jt * Us = Us * Jt →
        Ps * Pt * (Ds * Dt * Us * Jt * Es) = Dt * Pt * Jt * (Ds * Ps * Us * Es) := by
      intro R _ Ps Pt Ds Dt Us Jt Es h1 h2 h3 h4 h5 h6 h7 h8
      have hJt : Ds * Ps * Us * Jt = Jt * (Ds * Ps * Us) := by
        calc Ds * Ps * Us * Jt = Ds * Ps * (Us * Jt) := by simp only [mul_assoc]
          _ = Ds * Ps * (Jt * Us) := by rw [← h8]
          _ = Ds * (Ps * Jt) * Us := by simp only [mul_assoc]
          _ = Ds * (Jt * Ps) * Us := by rw [← h7]
          _ = (Ds * Jt) * Ps * Us := by simp only [mul_assoc]
          _ = (Jt * Ds) * Ps * Us := by rw [← h6]
          _ = Jt * (Ds * Ps * Us) := by simp only [mul_assoc]
      calc Ps * Pt * (Ds * Dt * Us * Jt * Es)
          = Pt * (Ps * Dt) * Ds * Us * Jt * Es := by
              rw [h3.symm, h1.symm]; simp only [mul_assoc]
        _ = (Pt * Dt) * (Ps * Ds) * Us * Jt * Es := by
              rw [h2.symm]; simp only [mul_assoc]
        _ = Dt * Pt * (Ds * Ps * Us * Jt) * Es := by
              rw [h4, h5.symm]; simp only [mul_assoc]
        _ = Dt * Pt * Jt * (Ds * Ps * Us * Es) := by
              rw [hJt]; simp only [mul_assoc]
    exact hrearr7 Ps Pt Ds Dt Us Jt Es hDt_Ds hDt_Ps hPt_Ps hPt_Dt hDs_Ps hJt_Ds hJt_Ps hJt_Us
  unfold derivBUsum derivBU derivUMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LtRef]
  change LC.lift P (∑ t : Fin P.L, if P.pattern t = true then
      ∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r else 0) *ᵥ v =
    LC.lift P (∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • (envRegOpRE t (ordSignOp k) * envRegOpRE t (ordPairOp true 1) *
            transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
            (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none),
              (2 : ℂ) • (envRegOpRE s (ordSignOp k) * envRegOpRE s (ordPairOp (P.pattern s) 1) *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r ((4 ^ k : ℂ)⁻¹ • (LC.pauli H)ᵀ)) *
                EstSample ℛ des P.pattern a s t r)))) *
        devOutRef (LC.Ref k) P.L des r) *ᵥ v
  show liftRE P _ *ᵥ _ = liftRE P _ *ᵥ _
  have hlhs_swap :
      (∑ t : Fin P.L, if P.pattern t = true then
        ∑ r : SampleSeq P.L des, (devOutRef (LC.Ref k) P.L des r)ᴴ *
          (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
            (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
              (envRegOpRE s (if r s = none then ordProj k else 0) *
                envRegOpRE t (if r t = none then ordProj k else 0) *
                envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
                EstSample ℛ des P.pattern a s t r))) *
          devOutRef (LC.Ref k) P.L des r else 0) =
      ∑ r : SampleSeq P.L des, ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true),
        (devOutRef (LC.Ref k) P.L des r)ᴴ *
          (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
            (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
              (envRegOpRE s (if r s = none then ordProj k else 0) *
                envRegOpRE t (if r t = none then ordProj k else 0) *
                envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
                ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
                transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
                EstSample ℛ des P.pattern a s t r))) *
          devOutRef (LC.Ref k) P.L des r := by
    trans ∑ t : Fin P.L, ∑ r : SampleSeq P.L des, if P.pattern t = true then
      (devOutRef (LC.Ref k) P.L des r)ᴴ *
        (∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (if r t = none then ordProj k else 0) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r))) *
        devOutRef (LC.Ref k) P.L des r else 0
    · refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
  rw [hlhs_swap]
  rw [hlift_sum, hlift_sum, Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hlift_sum, Matrix.sum_mulVec, Finset.sum_filter,
    Finset.sum_filter, Matrix.mul_sum, Matrix.sum_mul, hlift_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : P.pattern t = true
  · rw [if_pos ht]
    by_cases hrt : r t = none
    · rw [if_pos hrt]
      rw [show Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ s < t ∧ r s = none) =
          (Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t)).filter (fun s => r s = none)
          by ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, and_assoc]]
      conv_rhs => rw [Finset.sum_filter]
      rw [if_pos ⟨ht, hrt⟩]
      conv_rhs => rw [Matrix.mul_sum, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
      rw [Matrix.mul_sum, Matrix.sum_mul, hlift_sum, hlift_sum, Matrix.sum_mulVec, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := (Finset.mem_filter.mp hs).2
      by_cases hrs : r s = none
      · rw [if_pos hrs, if_pos hrs, hs'.1]
        exact hstep t s r ht hs'.1 hs'.2 hrt hrs
      · rw [if_neg hrs, if_neg hrs,
          show envRegOpRE (R := LC.Ref k) s (0 : CMatrix _) = 0 by
            ext ⟨q₁, e₁⟩ ⟨q₂, e₂⟩; simp [envRegOpRE]]
        simp only [Matrix.zero_mul, smul_zero, Matrix.mul_zero, liftRE]
    · rw [if_neg hrt]
      have h0 : ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
          (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
            (envRegOpRE s (if r s = none then ordProj k else 0) *
              envRegOpRE t (0 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) *
              envRegOpRE s (ordSignOp k) * envRegOpRE t (ordSignOp k) *
              ℛ.op1 (.slotIn s) (Ui des P.pattern a s r (LC.pauli H)ᵀ) *
              transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r *
              EstSample ℛ des P.pattern a s t r)) = 0 :=
        Finset.sum_eq_zero fun s _ => by
          rw [show envRegOpRE (R := LC.Ref k) t (0 : CMatrix _) = 0 by
            ext ⟨q₁, e₁⟩ ⟨q₂, e₂⟩; simp [envRegOpRE]]
          simp
      rw [h0]
      simp [hrt]
  · rw [if_neg ht, if_neg (fun h => ht h.1)]; simp [liftRE]

set_option maxHeartbeats 1200000 in
/-- On `derivDvU` (where every slot `j` carries only labels of side `P.pattern j`), `derivBUsum H`
agrees with `derivUMap ((4^k)⁻¹ • (LC.pauli H)ᵀ)` and with `LAppOutputNorms.coeffSecond`. -/
theorem derivBUsum_mulVec_derivDvU_eq (des : Design (TC.Dat k)) (a θ_val p : ℝ)
    (H : LC.PIdx k) (θ : LC.Theta2 k) :
    LC.lift P (derivBUsum P des a θ_val H) *ᵥ derivDvU P S p H θ =
      LC.lift P (derivUMap P des a θ_val (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ)) *ᵥ
        derivDvU P S p H θ := by
  refine derivBUsum_mulVec_eq_derivUMap_of_side P des a θ_val H (derivDvU P S p H θ) ?_
  intro j ω hne
  unfold derivDvU at hne
  rw [Finset.sum_apply] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hrun_side : ∀ (t : ℕ) (ω' : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)),
      LC.runHist P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u S p H θ) 0 i))
        (LC.basisInput S true) t ω' ≠ 0 →
      match ω'.2.2 j with
      | none => True
      | some (Sum.inl _) => P.pattern j = false
      | some (Sum.inr _) => P.pattern j = true := by
    intro t
    induction t with
    | zero =>
      intro ω' hω'
      simp [LC.runHist, LC.historyWith_zero, LC.initVec] at hω'
      rw [hω'.1]; simp [TC.Env.blank]
    | succ t ih =>
      intro ω' hω'
      by_cases ht : t < P.L
      · simp only [LC.runHist] at hω'
        rw [LC.historyWith_succ P _ _ ht] at hω'
        obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
          simpa [Matrix.mulVec, dotProduct] using hω')
        have hm : LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ ω' ω₁ ≠ 0 :=
          left_ne_zero_of_mul h1
        have hκm : ω'.2.2 = ω₁.2.2 := by
          simp only [LC.midOp, Matrix.kroneckerMap_apply] at hm
          have h2 : (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ω'.2 ω₁.2 ≠ 0 :=
            right_ne_zero_of_mul hm
          have heq : ω'.2 = ω₁.2 := by
            by_contra hne; exact h2 (Matrix.one_apply_ne hne)
          exact congrArg Prod.snd heq
        obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
          simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
        have hs : LC.insOps P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ)
            (LC.insAt P i (LC.slotOp P (LC.Ref k) (derivDVA_u S p H θ) 0 i)) ⟨t, ht⟩ ω₁ ω₂ ≠ 0 :=
          left_ne_zero_of_mul h2
        have hih := ih ω₂ (right_ne_zero_of_mul h2)
        rw [hκm]
        have hslot_side : ∀ (VA : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ)
            (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ),
            LC.slotOp P (LC.Ref k) VA VB ⟨t, ht⟩ ω₁ ω₂ ≠ 0 →
            match ω₁.2.2 j with
            | none => True
            | some (Sum.inl _) => P.pattern j = false
            | some (Sum.inr _) => P.pattern j = true := by
          intro VA VB hs'
          rw [LC.slotOp_apply] at hs'
          split_ifs at hs' with hsc
          · by_cases hj : j = ⟨t, ht⟩
            · subst hj
              cases hl : ω₁.2.2 ⟨t, ht⟩ with
              | none => simp [hl] at hs'
              | some l =>
                cases l with
                | inl a => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [hl, TC.Protocol.slotKraus, hp'] at hs' ⊢
                | inr b => cases hp' : P.pattern ⟨t, ht⟩ <;> simp [hl, TC.Protocol.slotKraus, hp'] at hs' ⊢
            · have heq : ω₁.2.2 j = ω₂.2.2 j := by
                have := congrFun hsc.2.2 j
                simpa [hj] using this
              rw [heq]; exact hih
          · simp at hs'
        by_cases hti : (⟨t, ht⟩ : Fin P.L) = i
        · subst hti
          simp only [LC.insOps, LC.insAt, if_true] at hs
          exact hslot_side _ _ hs
        · simp only [LC.insOps, LC.insAt, if_neg hti] at hs
          exact hslot_side _ _ hs
      · simp only [LC.runHist] at hω'
        rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)] at hω'
        exact ih ω' hω'
  rw [LC.runWith_def] at hi
  obtain ⟨ω', _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
    simpa [Matrix.mulVec, dotProduct] using hi)
  have hp : LC.postOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ω ω' ≠ 0 := left_ne_zero_of_mul h1
  have hκ : ω.2.2 = ω'.2.2 := by
    simp only [LC.postOp, Matrix.kroneckerMap_apply] at hp
    have h2 : (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) ω.2 ω'.2 ≠ 0 :=
      right_ne_zero_of_mul hp
    have heq : ω.2 = ω'.2 := by
      by_contra hne; exact h2 (Matrix.one_apply_ne hne)
    exact congrArg Prod.snd heq
  rw [hκ]
  exact hrun_side P.L ω' (right_ne_zero_of_mul h1)

theorem derivUMap_pauli_eq_coeffSecond (des : Design (TC.Dat k)) (a θ_val : ℝ) (H : LC.PIdx k) :
    derivUMap P des a θ_val (((4 ^ k : ℂ)⁻¹) • (LC.pauli H)ᵀ) =
      coeffSecond P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des a θ_val H := by
  rw [map_smul]
  rfl

end ProtocolMirrors

end LCWeightsMirrors

/-! ### Counter-remaining Bell-pair supply space and slot operator (for `U_h` and `V_h`) -/

section SupplyModel

variable {k D : ℕ}

/-- Split `n_rem ≥ 1` supply pairs into the next unused pair (index `0`, retained leg first) and
the remaining `n_rem - 1` pairs. -/
def splitFirstEquiv (k n_rem : ℕ) (hn : 1 ≤ n_rem) :
    QIT.TensorPower (TC.Dat k × TC.Dat k) n_rem ≃
      (TC.Dat k × TC.Dat k) × QIT.TensorPower (TC.Dat k × TC.Dat k) (n_rem - 1) where
  toFun w :=
    (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n_rem w ⟨0, hn⟩,
     (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n_rem - 1)).symm fun i =>
       QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n_rem w ⟨i.1 + 1, by omega⟩)
  invFun p :=
    (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n_rem).symm fun t =>
      if ht : (t : ℕ) = 0 then p.1
      else QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n_rem - 1) p.2 ⟨t.1 - 1, by omega⟩
  left_inv w := by
    apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n_rem).injective
    rw [Equiv.apply_symm_apply]
    funext t
    by_cases ht : (t : ℕ) = 0
    · rw [dif_pos ht]
      exact congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n_rem w) (Fin.ext ht.symm)
    · rw [dif_neg ht, Equiv.apply_symm_apply]
      exact congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n_rem w)
        (Fin.ext (show t.1 - 1 + 1 = t.1 by omega))
  right_inv p := by
    apply Prod.ext
    · simp [Equiv.apply_symm_apply]
    · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n_rem - 1)).injective
      rw [Equiv.apply_symm_apply]
      funext i
      rw [Equiv.apply_symm_apply, dif_neg (Nat.succ_ne_zero i.1)]
      congr 1

/-- Counter-indexed remaining-supply ancilla: counter `c_cnt ∈ {0, …, m}` and `2m - c_cnt`
untouched supply pairs (the last `m` pairs are never touched when `c_cnt < m`, forming the
reserve of `LAppReserveA`). -/
abbrev SupRem (k m : ℕ) : Type :=
  Σ c_cnt : Fin (m + 1), QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c_cnt)

instance instDecidableEqSupRem (k m : ℕ) : DecidableEq (SupRem k m) := fun ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ =>
  if h : c₁ = c₂ then
    if hx : h ▸ x₁ = x₂ then isTrue (by subst h; subst hx; rfl)
    else isFalse (by subst h; intro heq; exact hx (eq_of_heq (Sigma.mk.inj heq).2))
  else isFalse (fun heq => h (congrArg Sigma.fst heq))

/-- Replace member `h₀` of a unitary pair `P`. -/
def setPairAt (P : LC.Pair (LC.Bits k)) (h₀ : Fin 2) (U : LC.U (LC.Bits k)) :
    LC.Pair (LC.Bits k) :=
  if h₀ = 0 then (U, P.2) else (P.1, U)

/-- Replace member `h₀` of `θ.U`. -/
def setThetaU (θ : LC.Theta2 k) (h₀ : Fin 2) (U : LC.U (LC.Bits k)) : LC.Theta2 k :=
  ((θ.1.1, setPairAt θ.1.2 h₀ U), θ.2)

/-- Replace member `h₀` of `θ.V`. -/
def setThetaV (θ : LC.Theta2 k) (h₀ : Fin 2) (V : LC.U (LC.Bits k)) : LC.Theta2 k :=
  (θ.1, (setPairAt θ.2.1 h₀ V, θ.2.2))

/-- Non-consuming branch operator of box `A` (`side = false`, omitting `U_{h₀}`) or box `B`
(`side = true`, omitting `V_{h₀}`). -/
def supBranchNonCons (S : TC.Sectors k D) (p : ℝ) (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) :
    LC.Lab2 k → CMatrix (Fin D)
  | .ord f u v =>
      if side = false then
        LC.amp2 k • ((Real.sqrt (1 - p) : ℂ) •
          LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u +
          ∑ h : Fin 2, if h + f ≠ h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.U (h + f) * Matrix.single u v 1)
          else 0)
      else
        LC.amp2 k • (LC.flipWire S .zero .one f 1 1 v u +
          ∑ h : Fin 2, if h + f ≠ h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.V (h + f) * Matrix.single u v 1 * LC.gate2 θ.G h)
          else 0)
  | .mark f u v =>
      if side = false then LC.branchA2 S p θ (.mark f u v) else 0
  | .bot => S.pathProj .bot
  | .unused => S.unusedProj

/-- Consuming branch operator for the return piece with outgoing qubit `h₀` and next supply pair
`(u, w)` (retained leg `u` written to `slotIn`, output leg `w` sent to target). -/
def supBranchCons (S : TC.Sectors k D) (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k)
    (f : Fin 2) (v w : TC.Dat k) : CMatrix (Fin D) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
      (Matrix.single w v 1 * if side then LC.gate2 θ.G (h₀ + f) else 1)

/-- Number of slots calling box `side` in protocol `P`. -/
def countSide {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (side : Bool) : ℕ :=
  if side then P.countB else P.countA

/-- Number of slots `< t` calling box `side` in protocol `P`. -/
def countSideBefore {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (side : Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin P.L => P.pattern j = side ∧ (j : ℕ) < t).card

/-- Protocol slot operator on `LC.Omega P (LC.Ref k × SupRem k m) (Lab2 k) (Lab2 k)` consuming
one pair from the `2m`-pair supply on each return with outgoing qubit `h₀` at box `side`
(and falling back to `U_{h₀} = 1` / `V_{h₀} = 1` on the unreachable sector `c_cnt = m`). -/
def supSlotMatrix {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (S : TC.Sectors k D) (p : ℝ) (side : Bool) (h₀ : Fin 2)
    (θ : LC.Theta2 k) (m : ℕ) (j : Fin P.L) :
    CMatrix (LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) :=
  Matrix.of fun ω' ω =>
    if ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω.2.2 j = none ∧
        Function.update ω'.2.2 j none = Function.update ω.2.2 j none then
      if P.pattern j ≠ side then
        if ω'.2.1.2 = ω.2.1.2 then
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j
            (ω'.1, ω'.2.1.1, ω'.2.2) (ω.1, ω.2.1.1, ω.2.2)
        else 0
      else if hc : (ω.2.1.2.1 : ℕ) < m then
        if ω'.2.1.2 = ω.2.1.2 then
          (ω'.2.2 j).elim 0 fun l =>
            match l with
            | .inl a => if side = false then supBranchNonCons S p false h₀ θ a ω'.1.1 ω.1.1 else 0
            | .inr b => if side = true then supBranchNonCons S p true h₀ θ b ω'.1.1 ω.1.1 else 0
        else if ω'.2.1.2 =
            ⟨⟨ω.2.1.2.1.1 + 1, by omega⟩,
              (by omega : 2 * m - (ω.2.1.2.1 : ℕ) - 1 = 2 * m - (ω.2.1.2.1.1 + 1)) ▸
                (splitFirstEquiv k (2 * m - ω.2.1.2.1) (by omega) ω.2.1.2.2).2⟩ then
          let uw := (splitFirstEquiv k (2 * m - ω.2.1.2.1) (by omega) ω.2.1.2.2).1
          (ω'.2.2 j).elim 0 fun l =>
            match l with
            | .inl (.ord f u v) =>
                if side = false ∧ u = uw.1 then
                  supBranchCons S false h₀ θ f v uw.2 ω'.1.1 ω.1.1
                else 0
            | .inr (.ord f u v) =>
                if side = true ∧ u = uw.1 then
                  supBranchCons S true h₀ θ f v uw.2 ω'.1.1 ω.1.1
                else 0
            | _ => 0
        else 0
      else if ω'.2.1.2 = ω.2.1.2 then
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ 1))
          (LC.boxB2 S (setThetaV θ h₀ 1)) j
          (ω'.1, ω'.2.1.1, ω'.2.2) (ω.1, ω.2.1.1, ω.2.2)
      else 0
    else 0

/-- Embed an initial input `ψ` and a `2m`-pair supply vector `w` into sector `0` of
`In × (LC.Ref k × SupRem k m)`. -/
def supInitVec {In : Type} (m : ℕ) (ψ : In × LC.Ref k → ℂ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ) :
    In × (LC.Ref k × SupRem k m) → ℂ :=
  fun x =>
    if hx : x.2.2.1 = ⟨0, Nat.succ_pos m⟩ then
      ψ (x.1, x.2.1) * w ((by rw [hx]; simp : 2 * m - (x.2.2.1 : ℕ) = 2 * m) ▸ x.2.2.2)
    else 0

/-- Rearrange the codomain of `LAppSupply.supplyIso` to `LC.Omega P (LC.Ref k × SupRem k m)`. -/
def supOmegaEquiv {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (P : TC.Protocol D In Out) (k m : ℕ) :
    (Σ c_cnt : Fin (m + 1),
        LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ×
          QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c_cnt)) ≃
      LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) where
  toFun s := (s.2.1.1, (s.2.1.2.1, ⟨s.1, s.2.2⟩), s.2.1.2.2)
  invFun ω := ⟨ω.2.1.2.1, ((ω.1, ω.2.1.1, ω.2.2), ω.2.1.2.2)⟩
  left_inv s := by rcases s with ⟨c, ⟨⟨x, r, κ⟩, rem⟩⟩; rfl
  right_inv ω := by rcases ω with ⟨x, ⟨r, ⟨c, rem⟩⟩, κ⟩; rfl

/-- Left-multiplying the sector maps `L` in `LAppSupply.supplyIso` commutes out as `M ⊗ 1`. -/
theorem supplyIso_mul_left {c : Type} [Fintype c] [DecidableEq c] {m : ℕ}
    {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (L : (c_cnt : Fin (m + 1)) → Matrix Ω (QIT.TensorPower (c × c) c_cnt) ℂ)
    (M : Matrix Ω' Ω ℂ) (w : QIT.TensorPower (c × c) (2 * m) → ℂ)
    (x : Σ c_cnt : Fin (m + 1), Ω' × QIT.TensorPower (c × c) (2 * m - c_cnt)) :
    (supplyIso (fun c_cnt => M * L c_cnt) *ᵥ w) x =
      ∑ ω : Ω, M x.2.1 ω * (supplyIso L *ᵥ w) ⟨x.1, (ω, x.2.2)⟩ := by
  simp only [Matrix.mulVec, dotProduct, supplyIso_apply, supplyIsoSector, Matrix.of_apply]
  calc ∑ v : QIT.TensorPower (c × c) (2 * m),
        (if unusedPairs x.1 v = x.2.2 then (M * L x.1) x.2.1 (usedPairs x.1 v) else 0) * w v
      = ∑ v : QIT.TensorPower (c × c) (2 * m),
          ∑ ω : Ω, M x.2.1 ω *
            ((if unusedPairs x.1 v = x.2.2 then L x.1 ω (usedPairs x.1 v) else 0) * w v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ω _ => by ring
        · simp
    _ = ∑ ω : Ω, ∑ v : QIT.TensorPower (c × c) (2 * m),
          M x.2.1 ω *
            ((if unusedPairs x.1 v = x.2.2 then L x.1 ω (usedPairs x.1 v) else 0) * w v) :=
        Finset.sum_comm
    _ = ∑ ω : Ω, M x.2.1 ω * ∑ v : QIT.TensorPower (c × c) (2 * m),
          (if unusedPairs x.1 v = x.2.2 then L x.1 ω (usedPairs x.1 v) else 0) * w v :=
        Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm

section SupplyProps

variable {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out)

/- The supply slot is used only on histories whose pre-query counter is < m
at a consuming-side slot. At saturation a consumption from counter m−1 can
overlap a fallback from m. The restricted identity is proved below.
The B variation has its own isometry `supSlotMatrixB'` in `LAppDerivUV`. -/

namespace LAppDerivUVAAux

section SupplyHelpers

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- Prepend a pair `uw` to `n` pairs to get `n + 1` pairs. -/
private def consPair (k n : ℕ) (uw : TC.Dat k × TC.Dat k)
    (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) n) :
    QIT.TensorPower (TC.Dat k × TC.Dat k) (n + 1) :=
  (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n + 1)).symm fun t =>
    if ht : (t : ℕ) = 0 then uw
    else QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n rem ⟨t.1 - 1, by omega⟩

/-- Append a pair `uw` to `n` pairs to get `n + 1` pairs. -/
private def snocPair (k n : ℕ) (used : QIT.TensorPower (TC.Dat k × TC.Dat k) n)
    (uw : TC.Dat k × TC.Dat k) : QIT.TensorPower (TC.Dat k × TC.Dat k) (n + 1) :=
  (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n + 1)).symm fun t =>
    if ht : (t : ℕ) < n then QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n used ⟨t.1, ht⟩
    else uw

/-- Split `n + 1` pairs into the first `n` pairs and the last pair. -/
private def splitLastPairEquiv (k n : ℕ) :
    QIT.TensorPower (TC.Dat k × TC.Dat k) (n + 1) ≃
      QIT.TensorPower (TC.Dat k × TC.Dat k) n × (TC.Dat k × TC.Dat k) where
  toFun v :=
    ((QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n).symm fun i =>
        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n + 1) v ⟨i.1, by omega⟩,
     QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n + 1) v ⟨n, by omega⟩)
  invFun p := snocPair k n p.1 p.2
  left_inv v := by
    apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n + 1)).injective
    funext t
    simp only [snocPair, Equiv.apply_symm_apply]
    split_ifs with ht
    · rfl
    · have htn : t = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := t.2; dsimp; omega)
      rw [htn]
  right_inv p := by
    apply Prod.ext
    · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n).injective
      funext i
      simp only [snocPair, Equiv.apply_symm_apply, dif_pos i.2]
    · simp only [snocPair, Equiv.apply_symm_apply, lt_irrefl, ↓reduceDIte]

private theorem tpVec_snocPair {c : Type} [Fintype c] [DecidableEq c] (v : c × c → ℂ)
    {k n : ℕ} (u : QIT.TensorPower (TC.Dat k × TC.Dat k) n) (uw : TC.Dat k × TC.Dat k)
    (h : c = TC.Dat k) :
    (h ▸ tpVec v (n + 1)) (snocPair k n u uw) =
      (h ▸ tpVec v n) u * (h ▸ v) uw := by
  subst h
  simp only [tpVec_apply, snocPair, Equiv.apply_symm_apply]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · simp

private theorem cast_tpVec_apply {k : ℕ} (v : TC.Dat k × TC.Dat k → ℂ) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) (x : QIT.TensorPower (TC.Dat k × TC.Dat k) n₁) :
    tpVec v n₂ (h ▸ x) = tpVec v n₁ x := by
  subst h; rfl

private theorem splitFirstEquiv_consPair (k n₁ n₂ : ℕ) (h1 : 1 ≤ n₁) (heq : n₁ - 1 = n₂)
    (uw : TC.Dat k × TC.Dat k) (rem' : QIT.TensorPower (TC.Dat k × TC.Dat k) n₂) :
    let rem : QIT.TensorPower (TC.Dat k × TC.Dat k) n₁ := (by omega : n₂ + 1 = n₁) ▸ consPair k n₂ uw rem'
    (splitFirstEquiv k n₁ h1 rem).1 = uw ∧ heq ▸ (splitFirstEquiv k n₁ h1 rem).2 = rem' := by
  have hn : n₁ = n₂ + 1 := by omega
  subst hn
  dsimp only [splitFirstEquiv, consPair, Equiv.coe_fn_mk]
  constructor
  · rw [Equiv.apply_symm_apply]; simp
  · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n₂).injective
    funext i
    rw [Equiv.apply_symm_apply]
    have hcast : ∀ (a b : ℕ) (hab : a = b) (f : Fin a → TC.Dat k × TC.Dat k) (idx : Fin b),
        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) b
          (hab ▸ (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) a).symm f) idx =
        f (idx.cast hab.symm) := by
      rintro _ _ rfl _ _; exact congrFun (Equiv.apply_symm_apply _ _) _
    rw [hcast (n₂ + 1 - 1) n₂ (Nat.add_sub_cancel n₂ 1) _ i]
    simp only [Fin.val_cast, Nat.succ_ne_zero, ↓reduceDIte]
    exact congrArg _ (Fin.ext rfl)

private theorem consPair_splitFirstEquiv_eq (k n₁ n₂ : ℕ) (h1 : 1 ≤ n₁) (heq : n₁ - 1 = n₂)
    (rem : QIT.TensorPower (TC.Dat k × TC.Dat k) n₁) :
    ((by omega : n₂ + 1 = n₁) ▸
      consPair k n₂ (splitFirstEquiv k n₁ h1 rem).1 (heq ▸ (splitFirstEquiv k n₁ h1 rem).2)) = rem := by
  have hn : n₁ = n₂ + 1 := by omega
  subst hn
  apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n₂ + 1)).injective
  funext t
  simp only [consPair, splitFirstEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  rcases t with ⟨tv, htv⟩
  cases tv with
  | zero => simp only [↓reduceDIte]
  | succ tv' =>
    simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have hcast : ∀ (a b : ℕ) (hab : a = b) (f : Fin a → TC.Dat k × TC.Dat k) (idx : Fin b),
        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) b
          (hab ▸ (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) a).symm f) idx =
        f (idx.cast hab.symm) := by
      rintro _ _ rfl _ _; exact congrFun (Equiv.apply_symm_apply _ _) _
    rw [show (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) n₂)
          (heq ▸ (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n₂ + 1 - 1)).symm
            (fun i => QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n₂ + 1) rem ⟨i.val + 1, by omega⟩))
          ⟨tv' + 1 - 1, by omega⟩ =
        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (n₂ + 1) rem ⟨(tv' + 1 - 1) + 1, by omega⟩ from
      hcast (n₂ + 1 - 1) n₂ heq _ ⟨tv' + 1 - 1, by omega⟩]
    exact congrArg _ (Fin.ext (by dsimp))

private theorem nextSupRem_eq_iff (k m : ℕ) (s : SupRem k m) (hc : (s.1 : ℕ) < m)
    (c' : Fin (m + 1)) (rem' : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c')) :
    (⟨c', rem'⟩ : SupRem k m) =
      ⟨⟨s.1.1 + 1, by omega⟩,
        (by omega : 2 * m - (s.1 : ℕ) - 1 = 2 * m - (s.1.1 + 1)) ▸
          (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2⟩ ↔
    ∃ hcs : s.1.1 + 1 = c'.1,
      s.2 = (by omega : (2 * m - c') + 1 = 2 * m - s.1) ▸
        consPair k (2 * m - c') (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1 rem' := by
  constructor
  · intro heq
    have haux : ∀ (c1 : Fin (m + 1)) (r1 : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c1))
        (h : (⟨c1, r1⟩ : SupRem k m) =
          ⟨⟨s.1.1 + 1, by omega⟩,
            (by omega : 2 * m - (s.1 : ℕ) - 1 = 2 * m - (s.1.1 + 1)) ▸
              (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2⟩),
        ∃ hcs : s.1.1 + 1 = c1.1,
          s.2 = (by omega : (2 * m - c1) + 1 = 2 * m - s.1) ▸
            consPair k (2 * m - c1) (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1 r1 := by
      intro c1 r1 h
      have hc1 : c1 = ⟨s.1.1 + 1, by omega⟩ := congrArg Sigma.fst h
      have hback : ∀ (c2 : Fin (m + 1)) (hc2 : c1 = c2) (hcb : c2.1 = s.1.1 + 1)
          (r2 : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c2)),
          r2 = (by omega : 2 * m - (s.1 : ℕ) - 1 = 2 * m - c2) ▸
            (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2 →
          (⟨c1, r1⟩ : SupRem k m) = ⟨c2, r2⟩ →
          ∃ hcs : c2.1 = c1.1,
            s.2 = (by have h1 : c1.1 = s.1.1 + 1 := by rw [hc2, hcb]
                      exact (by omega : (2 * m - c1) + 1 = 2 * m - s.1)) ▸
              consPair k (2 * m - c1) (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1 r1 := by
        intro c2 hc2 hcb r2 hr2 h'
        subst hc2
        have hr : r1 = r2 := eq_of_heq (Sigma.mk.inj h').2
        refine ⟨rfl, ?_⟩
        rw [hr, hr2]
        exact (consPair_splitFirstEquiv_eq k (2 * m - s.1) (2 * m - c1) (by omega) (by omega) s.2).symm
      exact hback _ hc1 rfl _ rfl h
    exact haux c' rem' heq
  · rintro ⟨hcs, hs2⟩
    have hc1 : c' = ⟨s.1.1 + 1, by omega⟩ := Fin.ext hcs.symm
    have haux : ∀ (c1 : Fin (m + 1)) (r1 : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c1))
        (hc' : c1 = ⟨s.1.1 + 1, by omega⟩)
        (hs : s.2 = (by omega : (2 * m - c1) + 1 = 2 * m - s.1) ▸
          consPair k (2 * m - c1) (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1 r1),
        (⟨c1, r1⟩ : SupRem k m) =
          ⟨⟨s.1.1 + 1, by omega⟩,
            (by omega : 2 * m - (s.1 : ℕ) - 1 = 2 * m - (s.1.1 + 1)) ▸
              (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).2⟩ := by
      intro c1 r1 hc' hs
      subst hc'
      have hsp := (splitFirstEquiv_consPair k (2 * m - s.1) (2 * m - (s.1.1 + 1))
        (by omega) (by omega) (splitFirstEquiv k (2 * m - s.1) (by omega) s.2).1 r1).2
      rw [← hs] at hsp
      exact congrArg (Sigma.mk (⟨s.1.1 + 1, by omega⟩ : Fin (m + 1))) hsp.symm
    exact haux c' rem' hc1 hs2

/-- Non-consuming slot operator on `LC.Omega P (LC.Ref k) (Lab2 k) (Lab2 k)`. -/
private def supNonConsOp (P : TC.Protocol D In Out) (S : TC.Sectors k D) (p : ℝ)
    (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) (j : Fin P.L) :
    CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  Matrix.of fun ω' ω =>
    if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j = none ∧
        Function.update ω'.2.2 j none = Function.update ω.2.2 j none then
      (ω'.2.2 j).elim 0 fun l =>
        match l with
        | .inl a => if side = false then supBranchNonCons S p false h₀ θ a ω'.1.1 ω.1.1 else 0
        | .inr b => if side = true then supBranchNonCons S p true h₀ θ b ω'.1.1 ω.1.1 else 0
    else 0

/-- Consuming slot operator on `LC.Omega P (LC.Ref k) (Lab2 k) (Lab2 k)` for supply pair `uw`. -/
private def supConsOp (P : TC.Protocol D In Out) (S : TC.Sectors k D)
    (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) (j : Fin P.L)
    (uw : TC.Dat k × TC.Dat k) :
    CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
  Matrix.of fun ω' ω =>
    if ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j = none ∧
        Function.update ω'.2.2 j none = Function.update ω.2.2 j none then
      (ω'.2.2 j).elim 0 fun l =>
        match l with
        | .inl (.ord f u v) =>
            if side = false ∧ u = uw.1 then supBranchCons S false h₀ θ f v uw.2 ω'.1.1 ω.1.1 else 0
        | .inr (.ord f u v) =>
            if side = true ∧ u = uw.1 then supBranchCons S true h₀ θ f v uw.2 ω'.1.1 ω.1.1 else 0
        | _ => 0
    else 0

set_option maxHeartbeats 800000 in
private theorem supNonCons_add_sum_cons_branch (S : TC.Sectors k D) (p : ℝ)
    (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) (U : LC.U (LC.Bits k)) (l : LC.Lab2 k) :
    supBranchNonCons S p side h₀ θ l +
      (∑ uw : TC.Dat k × TC.Dat k,
        match l with
        | .ord f u v =>
            if u = uw.1 then supplyPair (U : CMatrix (TC.Dat k)) uw •
              supBranchCons S side h₀ θ f v uw.2 else 0
        | _ => 0) =
    if side = false then LC.branchA2 S p (setThetaU θ h₀ U) l
    else LC.branchB2 S (setThetaV θ h₀ U) l := by
  have hamp_eq : ∀ w u : TC.Dat k,
      supplyPair (U : CMatrix (TC.Dat k)) (u, w) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
        LC.amp2 k * (U : CMatrix (TC.Dat k)) w u := fun w u => by
    have hcard : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by simp [TC.Dat]
    simp only [supplyPair, hcard, LC.amp2]
    have hsq : Real.sqrt (2 * (2 : ℝ) ^ k) = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ k) :=
      Real.sqrt_mul (by norm_num) _
    rw [hsq, Complex.ofReal_mul, mul_inv]
    ring
  have hsum_single : ∀ (u v : TC.Dat k) (G : CMatrix (TC.Dat k)),
      ∑ uw : TC.Dat k × TC.Dat k,
        (if u = uw.1 then ((U : CMatrix (TC.Dat k)) uw.2 u) • (Matrix.single uw.2 v 1 * G) else 0) =
      ((U : CMatrix (TC.Dat k)) * Matrix.single u v 1) * G := fun u v G => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [if_true]
      simp_rw [← Matrix.smul_mul]
      rw [← Finset.sum_mul]
      congr 1; ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · simp only [true_and]
        by_cases hb : v = b
        · rw [if_pos hb, Finset.sum_eq_single u]
          · simp [hb]
          · intro x _ hx; simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ u) hm
        · simp [hb]
      · intro w _ hw; simp [hw]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hu')
    · intro hm; exact absurd (Finset.mem_univ u) hm
  have hcore_sum : ∀ (f : Fin 2) (u v : TC.Dat k) (G : CMatrix (TC.Dat k)),
      ∑ uw : TC.Dat k × TC.Dat k,
        (if u = uw.1 then supplyPair (U : CMatrix (TC.Dat k)) uw •
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
              (Matrix.single uw.2 v 1 * G)) else 0) =
      LC.amp2 k • S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
        (((U : CMatrix (TC.Dat k)) * Matrix.single u v 1) * G) := fun f u v G => by
    have hpt : ∀ uw : TC.Dat k × TC.Dat k,
        (if u = uw.1 then supplyPair (U : CMatrix (TC.Dat k)) uw •
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
              (Matrix.single uw.2 v 1 * G)) else 0) =
        LC.amp2 k • S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
          (if u = uw.1 then (U : CMatrix (TC.Dat k)) uw.2 u • (Matrix.single uw.2 v 1 * G) else 0) := fun uw => by
      rcases uw with ⟨u', w⟩
      by_cases h : u = u'
      · subst h
        rw [if_pos rfl, if_pos rfl, smul_smul, hamp_eq w u, ← smul_smul,
          TC.Sectors.coreOp_smul_right]
      · rw [if_neg h, if_neg h]; simp
    simp_rw [hpt, ← Finset.smul_sum]
    congr 1
    have hlin : ∀ (s : Finset (TC.Dat k × TC.Dat k)) (F : TC.Dat k × TC.Dat k → CMatrix (TC.Dat k)),
        ∑ x ∈ s, S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1) (F x) =
        S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1) (∑ x ∈ s, F x) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, TC.Sectors.coreOp_add_right]
    rw [hlin, hsum_single u v G]
  have hgate_set : ∀ (P : LC.Pair (LC.Bits k)) (h : Fin 2),
      LC.gate2 (setPairAt P h₀ U) h = if h = h₀ then (U : CMatrix (TC.Dat k)) else LC.gate2 P h := by
    intro P h; fin_cases h₀ <;> fin_cases h <;> simp [setPairAt, LC.gate2]
  have hh_iff : ∀ (h f : Fin 2), h + f = h₀ ↔ h = h₀ + f := fun h f => by
    fin_cases h <;> fin_cases f <;> fin_cases h₀ <;> decide
  have hsum2 : ∀ (f : Fin 2) (g : Fin 2 → CMatrix (Fin D)),
      (∑ h : Fin 2, if h + f ≠ h₀ then g h else 0) + g (h₀ + f) = ∑ h : Fin 2, g h := by
    intro f g
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases h₀ <;> fin_cases f <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_add, add_zero,
        show (1 : Fin 2) + 1 = 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      abel
  cases l with
  | ord f u v =>
    cases side
    · simp only [supBranchNonCons, supBranchCons, ↓reduceIte, Bool.false_eq_true, Matrix.mul_one]
      have hcs := hcore_sum f u v 1
      simp only [Matrix.mul_one] at hcs
      rw [hcs, LC.branchA2, setThetaU, ← smul_add, add_assoc]
      congr 1; congr 1
      rw [LC.flipWire]
      have h1 : S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
            ((U : CMatrix (TC.Dat k)) * Matrix.single u v 1) =
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single ((h₀ + f) + f) (h₀ + f) 1)
            (LC.gate2 (setPairAt θ.1.2 h₀ U) ((h₀ + f) + f) * Matrix.single u v 1 * 1) := by
        have hh0 : h₀ + f + f = h₀ := by fin_cases h₀ <;> fin_cases f <;> decide
        rw [hh0, hgate_set θ.1.2 h₀, if_pos rfl, Matrix.mul_one]
      rw [h1]
      have hcongr : (∑ h : Fin 2, if h + f ≠ h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.1.2 (h + f) * Matrix.single u v 1) else 0) =
          ∑ h : Fin 2, if h + f ≠ h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 (setPairAt θ.1.2 h₀ U) (h + f) * Matrix.single u v 1 * 1) else 0 :=
        Finset.sum_congr rfl fun h _ => by
          split_ifs with hh
          · rw [hgate_set θ.1.2 (h + f), if_neg hh, Matrix.mul_one]
          · rfl
      rw [hcongr]
      exact hsum2 f (fun h => S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
        (LC.gate2 (setPairAt θ.1.2 h₀ U) (h + f) * Matrix.single u v 1 * 1))
    · simp only [supBranchNonCons, supBranchCons, Bool.true_eq_false, ↓reduceIte]
      rw [hcore_sum f u v (LC.gate2 θ.1.1 (h₀ + f)), LC.branchB2, setThetaV, ← smul_add, add_assoc]
      congr 1; congr 1
      rw [LC.flipWire]
      have h1 : S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
            ((U : CMatrix (TC.Dat k)) * Matrix.single u v 1 * LC.gate2 θ.1.1 (h₀ + f)) =
          S.coreOp (Matrix.single .zero .one 1) (Matrix.single ((h₀ + f) + f) (h₀ + f) 1)
            (LC.gate2 (setPairAt θ.2.1 h₀ U) ((h₀ + f) + f) * Matrix.single u v 1 * LC.gate2 θ.1.1 (h₀ + f)) := by
        have hh0 : h₀ + f + f = h₀ := by fin_cases h₀ <;> fin_cases f <;> decide
        rw [hh0, hgate_set θ.2.1 h₀, if_pos rfl]
      rw [h1]
      have hcongr : (∑ h : Fin 2, if h + f ≠ h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 θ.2.1 (h + f) * Matrix.single u v 1 * LC.gate2 θ.1.1 h) else 0) =
          ∑ h : Fin 2, if h + f ≠ h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
              (LC.gate2 (setPairAt θ.2.1 h₀ U) (h + f) * Matrix.single u v 1 * LC.gate2 θ.1.1 h) else 0 :=
        Finset.sum_congr rfl fun h _ => by
          split_ifs with hh
          · rw [hgate_set θ.2.1 (h + f), if_neg hh]
          · rfl
      rw [hcongr]
      exact hsum2 f (fun h => S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
        (LC.gate2 (setPairAt θ.2.1 h₀ U) (h + f) * Matrix.single u v 1 * LC.gate2 θ.1.1 h))
  | mark f u v =>
    cases side <;> simp [supBranchNonCons, LC.branchA2, LC.branchB2, setThetaU]
  | bot =>
    cases side <;> simp [supBranchNonCons, LC.branchA2, LC.branchB2]
  | unused =>
    cases side <;> simp [supBranchNonCons, LC.branchA2, LC.branchB2]

private theorem supNonConsOp_add_sum_supConsOp (P : TC.Protocol D In Out) (S : TC.Sectors k D)
    (p : ℝ) (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) (U : LC.U (LC.Bits k))
    {j : Fin P.L} (hj : P.pattern j = side) :
    supNonConsOp P S p side h₀ θ j +
      ∑ uw : TC.Dat k × TC.Dat k, supplyPair (U : CMatrix (TC.Dat k)) uw •
        supConsOp P S side h₀ θ j uw =
    if side = false then
      LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ) j
    else
      LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ U)) j := by
  ext ω' ω
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    supNonConsOp, supConsOp, Matrix.of_apply]
  have hcond_iff : (ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j = none ∧
        Function.update ω'.2.2 j none = Function.update ω.2.2 j none) ↔
      (ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ Function.update ω'.2.2 j none = ω.2.2) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, ?_⟩
      rw [h4]; funext t; by_cases ht : t = j
      · subst ht; simp [h3]
      · simp [ht]
    · rintro ⟨h1, h2, h3⟩
      have hnone : ω.2.2 j = none := by rw [← h3]; simp
      refine ⟨h1, h2, hnone, ?_⟩
      rw [h3]; funext t; by_cases ht : t = j
      · subst ht; simp [hnone]
      · simp [ht]
  have hkrausA : ∀ (θ' : LC.Theta2 k) (l : LC.Lab2 k),
      TC.krausOf (LC.boxA2 S p 0 0 0 θ') l = LC.branchA2 S p θ' l := fun θ' l => by
    rw [LC.krausOf_boxA2, LC.biasOp_zero]
    simp [Matrix.one_apply]
  by_cases hc : ω'.1.2 = ω.1.2 ∧ ω'.2.1 = ω.2.1 ∧ ω.2.2 j = none ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos hc]
    simp_rw [if_pos hc]
    have hslot_eq :
        (if side = false then
            LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ) j
          else
            LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ U)) j) ω' ω =
        (ω'.2.2 j).elim 0 fun l =>
          match l with
          | .inl a => if side = false then LC.branchA2 S p (setThetaU θ h₀ U) a ω'.1.1 ω.1.1 else 0
          | .inr b => if side = true then LC.branchB2 S (setThetaV θ h₀ U) b ω'.1.1 ω.1.1 else 0 := by
      cases side <;> simp only [↓reduceIte, Bool.true_eq_false, LC.slotOp_apply,
        if_pos (hcond_iff.mp hc)]
      · cases ω'.2.2 j with
        | none => rfl
        | some l => cases l <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hj, ← TC.krausOf_apply, hkrausA]
      · cases ω'.2.2 j with
        | none => rfl
        | some l => cases l <;> simp [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hj, ← TC.krausOf_apply, LC.krausOf_boxB2]
    rw [hslot_eq]
    cases ω'.2.2 j with
    | none => simp
    | some l =>
      cases l with
      | inl a =>
        cases side
        · have hb := congrFun (congrFun (supNonCons_add_sum_cons_branch S p false h₀ θ U a) ω'.1.1) ω.1.1
          simp only [↓reduceIte, Matrix.add_apply, Matrix.sum_apply, Option.elim_some] at hb ⊢
          rw [← hb]; congr 1; refine Finset.sum_congr rfl fun uw _ => ?_
          cases a with
          | ord f u v => by_cases hu : u = uw.1 <;> simp [hu, Matrix.smul_apply, smul_eq_mul]
          | mark f u v => simp
          | bot => simp
          | unused => simp
        · simp only [Bool.true_eq_false, ↓reduceIte, zero_add, Option.elim_some]
          refine Finset.sum_eq_zero fun uw _ => by cases a <;> simp
      | inr b =>
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Option.elim_some]
          refine Finset.sum_eq_zero fun uw _ => by cases b <;> simp
        · have hb := congrFun (congrFun (supNonCons_add_sum_cons_branch S p true h₀ θ U b) ω'.1.1) ω.1.1
          simp only [Bool.true_eq_false, ↓reduceIte, Matrix.add_apply, Matrix.sum_apply, Option.elim_some] at hb ⊢
          rw [← hb]; congr 1; refine Finset.sum_congr rfl fun uw _ => ?_
          cases b with
          | ord f u v => by_cases hu : u = uw.1 <;> simp [hu, Matrix.smul_apply, smul_eq_mul]
          | mark f u v => simp
          | bot => simp
          | unused => simp
  · rw [if_neg hc]
    simp_rw [if_neg hc, mul_zero, Finset.sum_const_zero, add_zero]
    cases side <;> simp [LC.slotOp_apply, if_neg (mt hcond_iff.mpr hc)]

/-- Every `supSlotMatrix` step only moves from counter `c` to `c` or `c + 1` (and preserves `c` on
non-`side` slots). -/
theorem supSlotMatrix_counter_le (P : TC.Protocol D In Out) (S : TC.Sectors k D) (p : ℝ)
    (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ) (j : Fin P.L)
    (ω' ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (hne : supSlotMatrix P S p side h₀ θ m j ω' ω ≠ 0) :
    (ω'.2.1.2.1 : ℕ) ≤ (ω.2.1.2.1 : ℕ) + (if P.pattern j = side then 1 else 0) := by
  simp only [supSlotMatrix, Matrix.of_apply] at hne
  by_cases h1 : ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω.2.2 j = none ∧
      Function.update ω'.2.2 j none = Function.update ω.2.2 j none
  · rw [if_pos h1] at hne
    by_cases hs : P.pattern j = side
    · rw [if_neg (not_not.mpr hs)] at hne
      rw [if_pos hs]
      by_cases hc : (ω.2.1.2.1 : ℕ) < m
      · rw [dif_pos hc] at hne
        by_cases heq : ω'.2.1.2 = ω.2.1.2
        · rw [heq]; omega
        · rw [if_neg heq] at hne
          split_ifs at hne with hnext
          · have : (ω'.2.1.2.1 : ℕ) = (ω.2.1.2.1 : ℕ) + 1 := congrArg (fun x => x.1.1) hnext
            omega
          · exact absurd rfl hne
      · rw [dif_neg hc] at hne
        split_ifs at hne with heq
        · rw [heq]; omega
        · exact absurd rfl hne
    · rw [if_pos hs] at hne
      rw [if_neg hs]
      split_ifs at hne with heq
      · rw [heq]; omega
      · exact absurd rfl hne
  · rw [if_neg h1] at hne; exact absurd rfl hne

private theorem supSlotMatrix_history_counter_le (P : TC.Protocol D In Out) (S : TC.Sectors k D)
    (p : ℝ) (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ) (ψ : In × LC.Ref k → ℂ)
    (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ)
    (t : ℕ) (ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (hne : LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω ≠ 0) :
    (ω.2.1.2.1 : ℕ) ≤ countSideBefore P side t := by
  induction t generalizing ω with
  | zero =>
    rw [LC.historyWith_zero, LC.initVec] at hne
    split_ifs at hne
    · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hw := right_ne_zero_of_mul hi
      dsimp only [supInitVec] at hw
      split_ifs at hw with h0
      · rw [h0]; simp [countSideBefore]
      · exact absurd rfl hw
    · exact absurd rfl hne
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [LC.historyWith_succ P _ _ ht] at hne
      obtain ⟨ω₁, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        simpa [Matrix.mulVec, dotProduct] using hne)
      have hm : LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ ω ω₁ ≠ 0 :=
        left_ne_zero_of_mul h1
      have hsr : ω.2.1.2 = ω₁.2.1.2 := by
        simp only [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hm
        have h2 : ω.2 = ω₁.2 := by by_contra h; rw [if_neg h, mul_zero] at hm; exact hm rfl
        exact congrArg (fun p => p.1.2) h2
      obtain ⟨ω₂, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        simpa [Matrix.mulVec, dotProduct] using right_ne_zero_of_mul h1)
      have hstep := supSlotMatrix_counter_le P S p side h₀ θ m ⟨t, ht⟩ ω₁ ω₂ (left_ne_zero_of_mul h2)
      have hprev := ih ω₂ (right_ne_zero_of_mul h2)
      have hcnt : countSideBefore P side (t + 1) =
          countSideBefore P side t + if P.pattern ⟨t, ht⟩ = side then 1 else 0 := by
        unfold countSideBefore
        have hfilt : Finset.univ.filter (fun j : Fin P.L => P.pattern j = side ∧ (j : ℕ) < t + 1) =
            (Finset.univ.filter fun j : Fin P.L => P.pattern j = side ∧ (j : ℕ) < t) ∪
            (if P.pattern ⟨t, ht⟩ = side then {⟨t, ht⟩} else ∅) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          split_ifs with hpt
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hj⟩; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
              · exact Or.inl ⟨hp, h⟩
              · exact Or.inr (Fin.ext h)
            · rintro (⟨hp, hj⟩ | rfl)
              · exact ⟨hp, Nat.lt_succ_of_lt hj⟩
              · exact ⟨hpt, Nat.lt_succ_self t⟩
          · simp only [Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨hp, hj⟩
              refine ⟨hp, ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
              · exact h
              · exact absurd ((Fin.ext h : j = ⟨t, ht⟩) ▸ hp) hpt
            · rintro ⟨hp, hj⟩; exact ⟨hp, Nat.lt_succ_of_lt hj⟩
        rw [hfilt, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · split_ifs
          · simp [Finset.disjoint_singleton_right]
          · exact Finset.disjoint_empty_right _
      rw [hsr, hcnt]; omega
    · rw [LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)] at hne
      have hcnt : countSideBefore P side (t + 1) = countSideBefore P side t := by
        unfold countSideBefore; congr 1; ext j
        have hj := j.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun _ => by omega
      rw [hcnt]; exact ih ω hne

/-- `countSideBefore P side t` is strictly less than `countSide P side` whenever `P.pattern ⟨t, ht⟩ = side`. -/
theorem countSideBefore_lt_countSide (P : TC.Protocol D In Out) (side : Bool)
    {t : ℕ} (ht : t < P.L) (hp : P.pattern ⟨t, ht⟩ = side) :
    countSideBefore P side t < countSide P side := by
  have hsub : (Finset.univ.filter fun j : Fin P.L => P.pattern j = side ∧ (j : ℕ) < t) ⊂
      (Finset.univ.filter fun j : Fin P.L => P.pattern j = side) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1,
      fun heq => ?_⟩
    have hm : (⟨t, ht⟩ : Fin P.L) ∈ Finset.univ.filter fun j : Fin P.L => P.pattern j = side :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩
    rw [← heq] at hm; simp at hm
  have hcard_eq : (Finset.univ.filter fun j : Fin P.L => P.pattern j = side).card = countSide P side := by
    cases side <;> rfl
  exact hcard_eq ▸ Finset.card_lt_card hsub

set_option maxHeartbeats 1200000 in
/-- Exact partial isometry of `supSlotMatrix` on all sectors `< m` (and on all sectors for
non-`side` slots). -/
theorem supSlotMatrix_iso_of_lt (P : TC.Protocol D In Out) (S : TC.Sectors k D)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (side : Bool) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)
    (j : Fin P.L) (ω₁ ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (h1 : P.pattern j = side → (ω₁.2.1.2.1 : ℕ) < m)
    (h2 : P.pattern j = side → (ω₂.2.1.2.1 : ℕ) < m) :
    ((supSlotMatrix P S p side h₀ θ m j)ᴴ * supSlotMatrix P S p side h₀ θ m j) ω₁ ω₂ =
      LC.blankProj P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j ω₁ ω₂ := by
  have hA_iso := LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) 0 0 θ
  have hB_iso := LC.boxB2_iso S θ
  by_cases hside : P.pattern j = side
  · have hc1 := h1 hside
    have hc2 := h2 hside
    have hnon_adj_non : ∀ (l : LC.Lab2 k),
        (supBranchNonCons S p side h₀ θ l)ᴴ * supBranchNonCons S p side h₀ θ l =
        match l with
        | .ord f u v =>
            (2 * (2 ^ k : ℂ))⁻¹ •
              (((if side = false then (1 - p : ℂ) else 1) •
                  ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                    (Matrix.single u u 1)) +
               ∑ h : Fin 2, if h + f ≠ h₀ then
                  S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                    (if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                     else Matrix.single v v 1) else 0)
        | .mark f u v =>
            if side = false then
              (2 * (2 ^ k : ℂ))⁻¹ • (p : ℂ) •
                ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                  (Matrix.single u u 1)
            else 0
        | .bot => S.pathProj .bot
        | .unused => S.unusedProj := fun l => by
      have hamp : star (LC.amp2 k) * LC.amp2 k = (2 * (2 ^ k : ℂ))⁻¹ := by
        have hnn : (0 : ℝ) ≤ 2 * 2 ^ k := by positivity
        simp only [LC.amp2, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
          ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]; push_cast; rfl
      have hamp' : LC.amp2 k * star (LC.amp2 k) = (2 * (2 ^ k : ℂ))⁻¹ := by rw [mul_comm, hamp]
      have hct_core : ∀ (y x : TC.Path) (a b : Fin 2) (M : CMatrix (TC.Dat k)),
          (S.coreOp (Matrix.single y x 1) (Matrix.single a b 1) M)ᴴ =
            S.coreOp (Matrix.single x y 1) (Matrix.single b a 1) Mᴴ := fun y x a b M => by
        ext i₁ i₂
        rcases S.lvl_or_unusedLvl i₁ with ⟨p₁, h₁, d₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl i₂ with ⟨p₂, h₂, d₂, rfl⟩ | ⟨j₂, rfl⟩
        · simp only [Matrix.conjTranspose_apply, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
            show (a = h₂ ∧ b = h₁) ↔ (b = h₁ ∧ a = h₂) from and_comm,
            show (y = p₂ ∧ x = p₁) ↔ (x = p₁ ∧ y = p₂) from and_comm]
          split_ifs <;> simp
        · simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply]
      have hsingle_prod : ∀ (a b c d : TC.Dat k),
          Matrix.single b a (1 : ℂ) * Matrix.single c d 1 =
            if a = c then Matrix.single b d 1 else 0 := fun a b c d => by
        by_cases h : a = c
        · subst h; rw [if_pos rfl, Matrix.single_mul_single_same, mul_one]
        · rw [if_neg h, Matrix.single_mul_single_of_ne _ _ _ _ h]
      cases l with
      | ord f u v =>
        cases side
        · simp only [supBranchNonCons, ↓reduceIte, Bool.false_eq_true, Matrix.conjTranspose_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hamp']
          congr 1
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
            Matrix.mul_add]
          have hcross1 : (LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u)ᴴ *
              ∑ h : Fin 2, (if h + f ≠ h₀ then
                S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
                  (LC.gate2 θ.U (h + f) * Matrix.single u v 1) else 0) = 0 := by
            rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_eq_zero fun h₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₂ _ => ?_
            split_ifs
            · rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ .zero),
                TC.Sectors.coreOp_zero_left]
            · rw [Matrix.mul_zero]
          have hcross2 : (∑ h : Fin 2, if h + f ≠ h₀ then
                S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
                  (LC.gate2 θ.U (h + f) * Matrix.single u v 1) else 0)ᴴ *
              LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u = 0 := by
            rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_eq_zero fun h₁ _ => ?_
            split_ifs
            · rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₂ _ => ?_
              rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ .one),
                TC.Sectors.coreOp_zero_left]
            · simp
          simp only [Matrix.smul_mul, Matrix.mul_smul, hcross1, hcross2, smul_zero, add_zero, zero_add,
            smul_smul]
          congr 1
          · have hsq : star (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = (1 - p : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (by linarith [hp.2])]; push_cast; rfl
            rw [mul_comm, hsq]; congr 1
            rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum, Finset.sum_eq_single h]
            · rw [hct_core, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
                Matrix.single_mul_single_same, mul_one]
              congr 1
              simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
                Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.conjTranspose_single, star_one]
              set G := LC.gate2 θ.G (h + f)
              have hG : G * Gᴴ = 1 := LC.gate2_mul_conjTranspose θ.G (h + f)
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc G Gᴴ, hG, Matrix.one_mul,
                Matrix.single_mul_single_same, mul_one]
            · intro h' _ hne
              rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_of_ne _ _ _ _ (fun he => hne (add_right_cancel he).symm),
                TC.Sectors.coreOp_zero_mid]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum, Finset.sum_eq_single h]
            · by_cases hh : h + f ≠ h₀
              · rw [if_pos hh, if_pos hh, hct_core, TC.Sectors.coreOp_mul_coreOp,
                  Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]
                congr 1
                have hU : (LC.gate2 θ.U (h + f))ᴴ * LC.gate2 θ.U (h + f) = 1 :=
                  LC.conjTranspose_gate2_mul θ.U (h + f)
                calc (LC.gate2 θ.U (h + f) * Matrix.single u v 1)ᴴ *
                      (LC.gate2 θ.U (h + f) * Matrix.single u v 1)
                    = Matrix.single v u 1 * ((LC.gate2 θ.U (h + f))ᴴ * LC.gate2 θ.U (h + f)) *
                        Matrix.single u v 1 := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one, Matrix.mul_assoc]
                  _ = Matrix.single v v 1 := by rw [hU, Matrix.mul_one, Matrix.single_mul_single_same, mul_one]
              · simp [hh]
            · intro h' _ hne
              by_cases hh1 : h + f ≠ h₀ <;> by_cases hh2 : h' + f ≠ h₀
              · rw [if_pos hh1, if_pos hh2, hct_core, TC.Sectors.coreOp_mul_coreOp,
                  Matrix.single_mul_single_of_ne _ _ _ _ (fun he => hne (add_right_cancel he).symm),
                  TC.Sectors.coreOp_zero_mid]
              · simp [hh2]
              · simp [hh1]
              · simp [hh1]
            · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [supBranchNonCons, Bool.true_eq_false, ↓reduceIte, one_smul,
            Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hamp']
          congr 1
          rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          have hcross1 : (LC.flipWire S .zero .one f 1 1 v u)ᴴ *
              ∑ h : Fin 2, (if h + f ≠ h₀ then
                S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
                  (LC.gate2 θ.V (h + f) * Matrix.single u v 1 * LC.gate2 θ.G h) else 0) = 0 := by
            rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_eq_zero fun h₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₂ _ => ?_
            split_ifs
            · rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ .zero),
                TC.Sectors.coreOp_zero_left]
            · rw [Matrix.mul_zero]
          have hcross2 : (∑ h : Fin 2, if h + f ≠ h₀ then
                S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f) h 1)
                  (LC.gate2 θ.V (h + f) * Matrix.single u v 1 * LC.gate2 θ.G h) else 0)ᴴ *
              LC.flipWire S .zero .one f 1 1 v u = 0 := by
            rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_eq_zero fun h₁ _ => ?_
            split_ifs
            · rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun h₂ _ => ?_
              rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.zero ≠ .one),
                TC.Sectors.coreOp_zero_left]
            · simp
          rw [hcross1, hcross2, add_zero, zero_add]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum, Finset.sum_eq_single h]
            · rw [hct_core, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
                Matrix.single_mul_single_same, mul_one]
              congr 1
              simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
            · intro h' _ hne
              rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
                Matrix.single_mul_single_of_ne _ _ _ _ (fun he => hne (add_right_cancel he).symm),
                TC.Sectors.coreOp_zero_mid]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum, Finset.sum_eq_single h]
            · by_cases hh : h + f ≠ h₀
              · rw [if_pos hh, if_pos hh, hct_core, TC.Sectors.coreOp_mul_coreOp,
                  Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]
                congr 1
                have hV : (LC.gate2 θ.V (h + f))ᴴ * LC.gate2 θ.V (h + f) = 1 :=
                  LC.conjTranspose_gate2_mul θ.V (h + f)
                calc (LC.gate2 θ.V (h + f) * Matrix.single u v 1 * LC.gate2 θ.G h)ᴴ *
                      (LC.gate2 θ.V (h + f) * Matrix.single u v 1 * LC.gate2 θ.G h)
                    = (LC.gate2 θ.G h)ᴴ * Matrix.single v u 1 *
                        ((LC.gate2 θ.V (h + f))ᴴ * LC.gate2 θ.V (h + f)) *
                        Matrix.single u v 1 * LC.gate2 θ.G h := by
                          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one, Matrix.mul_assoc]
                  _ = (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h := by
                          rw [hV, Matrix.mul_one, Matrix.mul_assoc (LC.gate2 θ.G h)ᴴ,
                            Matrix.single_mul_single_same, mul_one]
              · simp [hh]
            · intro h' _ hne
              by_cases hh1 : h + f ≠ h₀ <;> by_cases hh2 : h' + f ≠ h₀
              · rw [if_pos hh1, if_pos hh2, hct_core, TC.Sectors.coreOp_mul_coreOp,
                  Matrix.single_mul_single_of_ne _ _ _ _ (fun he => hne (add_right_cancel he).symm),
                  TC.Sectors.coreOp_zero_mid]
              · simp [hh2]
              · simp [hh1]
              · simp [hh1]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      | mark f u v =>
        cases side
        · simp only [supBranchNonCons, ↓reduceIte, LC.branchA2, Matrix.conjTranspose_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have hsq : star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hp.1]
          rw [show LC.amp2 k * (Real.sqrt p : ℂ) * star (LC.amp2 k * (Real.sqrt p : ℂ)) =
              (2 * (2 ^ k : ℂ))⁻¹ * (p : ℂ) by
            rw [star_mul, show LC.amp2 k * (Real.sqrt p : ℂ) * (star (Real.sqrt p : ℂ) * star (LC.amp2 k)) =
                (LC.amp2 k * star (LC.amp2 k)) * (star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) by ring,
              hamp', hsq]]
          congr 1; congr 1
          rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single h]
          · rw [hct_core, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
              Matrix.single_mul_single_same, mul_one]
            congr 1
            simp only [Pi.one_apply, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
            set W := LC.gate2 θ.W (h + f)
            have hWg : Wᴴ * W = 1 := LC.conjTranspose_gate2_mul θ.W (h + f)
            have hcalc : (Matrix.single u v (1 : ℂ) * Wᴴ) * (W * Matrix.single v u 1) =
                Matrix.single u u 1 := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hWg, Matrix.one_mul,
                Matrix.single_mul_single_same, mul_one]
            exact hcalc
          · intro h' _ hne
            rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne _ _ _ _ (fun he => hne (add_right_cancel he).symm),
              TC.Sectors.coreOp_zero_mid]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [supBranchNonCons]
      | bot =>
        simp only [supBranchNonCons]
        ext a b
        rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, TC.Sectors.pathProj_apply]
        · by_cases hpa : pa = .bot
          · subst hpa
            rw [Finset.sum_eq_single (S.lvl .bot ha da)]
            · simp
            · intro c _ hc; simp [Ne.symm hc]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hpa]
        · exact Finset.sum_eq_zero fun c _ => by
            rcases S.lvl_or_unusedLvl c with ⟨pc, hc, dc, rfl⟩ | ⟨jc, rfl⟩ <;>
            simp [S.lvl_ne_unusedLvl]
      | unused =>
        simp only [supBranchNonCons]
        ext a b
        rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, TC.Sectors.unusedProj_apply]
        · exact Finset.sum_eq_zero fun c _ => by
            rcases S.lvl_or_unusedLvl c with ⟨pc, hc, dc, rfl⟩ | ⟨jc, rfl⟩ <;>
            simp [S.lvl_ne_unusedLvl]
        · rw [Finset.sum_eq_single (S.unusedLvl ja)]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Complete the `supSlotMatrix_iso_of_lt` proof by expanding the sum over `ω'`.
    have hnon_adj_cons : ∀ (l : LC.Lab2 k) (f : Fin 2) (u v w : TC.Dat k),
        (supBranchNonCons S p side h₀ θ l)ᴴ * supBranchCons S side h₀ θ f v w = 0 := by
      intro l f u v w
      have hct_core : ∀ (y x : TC.Path) (a b : Fin 2) (M : CMatrix (TC.Dat k)),
          (S.coreOp (Matrix.single y x 1) (Matrix.single a b 1) M)ᴴ =
            S.coreOp (Matrix.single x y 1) (Matrix.single b a 1) Mᴴ := fun y x a b M => by
        ext i₁ i₂
        rcases S.lvl_or_unusedLvl i₁ with ⟨p₁, h₁, d₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl i₂ with ⟨p₂, h₂, d₂, rfl⟩ | ⟨j₂, rfl⟩
        · simp only [Matrix.conjTranspose_apply, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
            show (a = h₂ ∧ b = h₁) ↔ (b = h₁ ∧ a = h₂) from and_comm,
            show (y = p₂ ∧ x = p₁) ↔ (x = p₁ ∧ y = p₂) from and_comm]
          split_ifs <;> simp
        · simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply]
      have hbot_mul : S.pathProj .bot * S.coreOp (Matrix.single .zero .one 1)
            (Matrix.single h₀ (h₀ + f) 1)
            (Matrix.single w v 1 * if side then LC.gate2 θ.G (h₀ + f) else 1) = 0 := by
        ext a b
        rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩
        · simp only [Matrix.mul_apply, TC.Sectors.pathProj_apply]
          rw [Finset.sum_eq_single (S.lvl pa ha da)]
          · rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩
            · by_cases hpa : pa = .bot
              · subst hpa; simp [TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
                  (by decide : (TC.Path.zero) ≠ .bot)]
              · simp [hpa]
            · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [Matrix.mul_apply, TC.Sectors.pathProj_apply]
      have hunused_mul : S.unusedProj * S.coreOp (Matrix.single .zero .one 1)
            (Matrix.single h₀ (h₀ + f) 1)
            (Matrix.single w v 1 * if side then LC.gate2 θ.G (h₀ + f) else 1) = 0 := by
        ext a b
        rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
        simp [Matrix.mul_apply, TC.Sectors.unusedProj_apply]
      have hflip_mul : ∀ (f' : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k),
          (LC.flipWire S .zero .one f' R G a b)ᴴ *
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
              (Matrix.single w v 1 * if side then LC.gate2 θ.G (h₀ + f) else 1) = 0 :=
        fun f' R G a b => by
          rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
            Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.one ≠ .zero),
            TC.Sectors.coreOp_zero_left]
      have hret_mul : ∀ (f' : Fin 2) (R G : Fin 2 → CMatrix (TC.Dat k)) (a b : TC.Dat k),
          (∑ h : Fin 2, if h + f' ≠ h₀ then
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f') h 1)
              (R (h + f') * Matrix.single a b 1 * G h) else 0)ᴴ *
            S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
              (Matrix.single w v 1 * if side = true then LC.gate2 θ.G (h₀ + f) else 1) = 0 :=
        fun f' R G a b => by
          rw [Matrix.conjTranspose_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun h _ => ?_
          by_cases hh : h + f' ≠ h₀
          · rw [if_pos hh, hct_core, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne _ _ _ _ hh, TC.Sectors.coreOp_zero_mid]
          · rw [if_neg hh, Matrix.conjTranspose_zero, Matrix.zero_mul]
      cases l with
      | ord f' u' v' =>
        cases side
        · simp only [supBranchNonCons, supBranchCons, ↓reduceIte, Bool.false_eq_true,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.add_mul]
          have h0 : (∑ h : Fin 2, if h + f' ≠ h₀ then
                S.coreOp (Matrix.single .zero .one 1) (Matrix.single (h + f') h 1)
                  (LC.gate2 θ.U (h + f') * Matrix.single u' v' 1) else 0)ᴴ *
              S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
                (Matrix.single w v 1) = 0 := by
            have := hret_mul f' (LC.gate2 θ.U) (fun _ => 1) u' v'
            simp only [Matrix.mul_one, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          have hfm : (LC.flipWire S .zero .one f' (fun h => (LC.gate2 θ.G h)ᴴ) 1 v' u')ᴴ *
              S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
                (Matrix.single w v 1) = 0 := by
            have := hflip_mul f' (fun h => (LC.gate2 θ.G h)ᴴ) 1 v' u'
            simp only [Matrix.mul_one, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          simp only [Matrix.mul_one, h0, hfm, smul_zero, add_zero]
        · simp only [supBranchNonCons, supBranchCons, Bool.true_eq_false, ↓reduceIte,
            one_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.add_mul, zero_add]
          have h0 := hret_mul f' (LC.gate2 θ.V) (LC.gate2 θ.G) u' v'
          have hfm := hflip_mul f' 1 1 v' u'
          simp only [↓reduceIte] at h0 hfm
          rw [h0, hfm, add_zero, smul_zero, smul_zero]
      | mark f' u' v' =>
        cases side
        · simp only [supBranchNonCons, supBranchCons, ↓reduceIte, LC.branchA2,
            Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Bool.false_eq_true, Matrix.mul_one]
          have hm0 : (LC.flipWire S .zero .bot f' (LC.gate2 θ.W) 1 v' u')ᴴ *
              S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1) (Matrix.single w v 1) = 0 := by
            rw [LC.flipWire, Matrix.conjTranspose_sum, Finset.sum_mul]
            refine Finset.sum_eq_zero fun h _ => ?_
            rw [hct_core, TC.Sectors.coreOp_mul_coreOp,
              Matrix.single_mul_single_of_ne _ _ _ _ (by decide : TC.Path.bot ≠ .zero),
              TC.Sectors.coreOp_zero_left]
          rw [hm0, smul_zero, smul_zero, smul_zero]
        · simp [supBranchNonCons]
      | bot =>
        have hbh : (S.pathProj .bot)ᴴ = S.pathProj .bot := by
          ext a b
          rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
          rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
          simp [Matrix.conjTranspose_apply, TC.Sectors.pathProj_apply, eq_comm]
          by_cases hpa : pa = pb <;> simp [hpa]
        have hbm : S.pathProj .bot * S.coreOp (Matrix.single .zero .one 1) (Matrix.single h₀ (h₀ + f) 1)
            (Matrix.single w v 1 * if side = true then LC.gate2 θ.G (h₀ + f) else 1) = 0 := hbot_mul
        simp only [supBranchNonCons, supBranchCons, hbh, Matrix.mul_smul, hbm, smul_zero]
      | unused =>
        have huh : (TC.Sectors.unusedProj S)ᴴ = TC.Sectors.unusedProj S := by
          ext a b
          rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
          rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
          simp [Matrix.conjTranspose_apply, TC.Sectors.unusedProj_apply, eq_comm]
        simp [supBranchNonCons, supBranchCons, huh, hunused_mul]
    have hcons_adj_non : ∀ (l : LC.Lab2 k) (f : Fin 2) (v w : TC.Dat k),
        (supBranchCons S side h₀ θ f v w)ᴴ * supBranchNonCons S p side h₀ θ l = 0 := by
      intro l f v w
      have h := congrArg Matrix.conjTranspose (hnon_adj_cons l f w v w)
      simpa [Matrix.conjTranspose_mul] using h
    have hsum_non_eq : ∑ l : LC.Lab2 k,
        (supBranchNonCons S p side h₀ θ l)ᴴ * supBranchNonCons S p side h₀ θ l =
        S.pathProj .zero + (2 : ℂ)⁻¹ • S.pathProj .one + S.pathProj .bot + S.unusedProj := by
      have huniv : (Finset.univ : Finset (LC.Lab2 k)) =
          ((Finset.univ.image fun q : Fin 2 × TC.Dat k × TC.Dat k => LC.Lab2.ord q.1 q.2.1 q.2.2) ∪
           (Finset.univ.image fun q : Fin 2 × TC.Dat k × TC.Dat k => LC.Lab2.mark q.1 q.2.1 q.2.2)) ∪
          ({LC.Lab2.bot, LC.Lab2.unused} : Finset (LC.Lab2 k)) := by
        ext l; cases l <;> simp
      rw [huniv, Finset.sum_union, Finset.sum_union, Finset.sum_pair (by intro h; cases h)]
      · rw [Finset.sum_image, Finset.sum_image]
        · simp_rw [hnon_adj_non, Fintype.sum_prod_type]
          have hord_sum : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
              (2 * (2 ^ k : ℂ))⁻¹ •
                (((if side = false then (1 - p : ℂ) else 1) •
                    ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                      (Matrix.single u u 1)) +
                 ∑ h : Fin 2, if h + f ≠ h₀ then
                    S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                      (if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                       else Matrix.single v v 1) else 0) =
              (if side = false then (1 - p : ℂ) else 1) • S.pathProj .zero +
                (2 : ℂ)⁻¹ • S.pathProj .one := by
            have hsum_single : ∑ u : TC.Dat k, Matrix.single u u (1 : ℂ) = 1 := by
              ext a b
              rw [Matrix.sum_apply, Finset.sum_eq_single a]
              · simp [Matrix.single_apply, Matrix.one_apply]
              · intro u _ hu; rw [Matrix.single_apply, if_neg]; intro h; exact hu h.1
              · intro hm; exact absurd (Finset.mem_univ a) hm
            have hcore_sum_dat : ∀ (x : TC.Path) (h : Fin 2) (F : TC.Dat k → CMatrix (TC.Dat k)),
                ∑ a : TC.Dat k, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) (F a) =
                S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) (∑ a : TC.Dat k, F a) := by
              intro x h F
              ext i₁ i₂
              rcases S.lvl_or_unusedLvl i₁ with ⟨p₁, h₁, d₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
              rcases S.lvl_or_unusedLvl i₂ with ⟨p₂, h₂, d₂, rfl⟩ | ⟨j₂, rfl⟩ <;>
              simp [Matrix.sum_apply, TC.Sectors.coreOp_apply_lvl_lvl, Finset.mul_sum]
            have hpath_eq : ∀ x : TC.Path,
                ∑ h : Fin 2, S.coreOp (Matrix.single x x 1) (Matrix.single h h 1) 1 = S.pathProj x := by
              intro x; ext a b
              rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
              rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
              simp [Matrix.sum_apply, Fin.sum_univ_two, TC.Sectors.coreOp_apply_lvl_lvl,
                TC.Sectors.pathProj_apply, Matrix.single_apply, Matrix.one_apply]
              by_cases hpa : pa = x <;> by_cases hpb : pb = x
              · subst hpa; subst hpb; fin_cases ha <;> fin_cases hb <;> simp
              · subst hpa; simp [hpb, Ne.symm hpb]
              · subst hpb; simp [hpa, Ne.symm hpa]
              · simp [hpa, hpb, Ne.symm hpa, Ne.symm hpb]
            have hcard_d : (Fintype.card (TC.Dat k) : ℂ) = (2 ^ k : ℂ) := by simp [TC.Dat]
            have h2k_ne : (2 ^ k : ℂ) ≠ 0 := by positivity
            simp_rw [← Finset.smul_sum, Finset.sum_add_distrib]
            rw [smul_add]
            congr 1
            · rw [show (∑ _f : Fin 2, ∑ u : TC.Dat k, ∑ _v : TC.Dat k,
                    (if side = false then (1 - p : ℂ) else 1) •
                      ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                        (Matrix.single u u 1)) =
                  (2 * (2 ^ k : ℂ)) • ((if side = false then (1 - p : ℂ) else 1) • S.pathProj .zero) by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
                rw [Finset.sum_comm]
                rw [show (∑ y : Fin 2, ∑ x : TC.Dat k,
                      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single y y 1) (Matrix.single x x 1)) =
                    S.pathProj .zero from by
                  rw [← hpath_eq .zero]
                  exact Finset.sum_congr rfl fun h _ =>
                    (hcore_sum_dat .zero h (fun u => Matrix.single u u 1)).trans (by rw [hsum_single])]
                rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, hcard_d]
                cases side <;> simp [smul_smul, mul_assoc]]
              rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) h2k_ne), one_smul]
            · rw [show (∑ f : Fin 2, ∑ _u : TC.Dat k, ∑ v : TC.Dat k,
                    ∑ h : Fin 2, if h + f ≠ h₀ then
                      S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                        (if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                         else Matrix.single v v 1) else 0) =
                  (2 ^ k : ℂ) • S.pathProj .one by
                simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum]
                rw [← Nat.cast_smul_eq_nsmul ℂ, hcard_d]
                congr 1
                have hswap : ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ h : Fin 2,
                      (if h + f ≠ h₀ then
                        S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                          (if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                           else Matrix.single v v 1) else 0) =
                    ∑ h : Fin 2, (∑ f : Fin 2, if h + f ≠ h₀ then (1 : ℕ) else 0) •
                      ∑ v : TC.Dat k, S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                        (if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                         else Matrix.single v v 1) := by
                  calc ∑ f : Fin 2, ∑ v : TC.Dat k, ∑ h : Fin 2, _
                      = ∑ f : Fin 2, ∑ h : Fin 2, ∑ v : TC.Dat k, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ h : Fin 2, ∑ f : Fin 2, ∑ v : TC.Dat k, _ := Finset.sum_comm
                    _ = _ := by
                        refine Finset.sum_congr rfl fun h _ => ?_
                        rw [Finset.sum_smul]
                        refine Finset.sum_congr rfl fun f _ => ?_
                        by_cases hh : h + f ≠ h₀ <;> simp [hh]
                rw [hswap]
                have hcnt1 : ∀ h : Fin 2, (∑ f : Fin 2, if h + f ≠ h₀ then (1 : ℕ) else 0) = 1 := by
                  intro h; fin_cases h <;> fin_cases h₀ <;> decide
                have hGv : ∀ h : Fin 2,
                    ∑ v : TC.Dat k, (if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                      else Matrix.single v v 1) = 1 := fun h => by
                  cases side
                  · simp [hsum_single]
                  · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, hsum_single,
                      Matrix.mul_one]
                    exact LC.conjTranspose_gate2_mul θ.G h
                simp_rw [hcnt1, one_smul]
                rw [show (∑ h : Fin 2, ∑ v : TC.Dat k,
                      S.coreOp (Matrix.single .one .one 1) (Matrix.single h h 1)
                        (if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                         else Matrix.single v v 1)) =
                    S.pathProj .one from by
                  rw [← hpath_eq TC.Path.one]
                  exact Finset.sum_congr rfl fun h _ =>
                    (hcore_sum_dat TC.Path.one h (fun v =>
                      if side then (LC.gate2 θ.G h)ᴴ * Matrix.single v v 1 * LC.gate2 θ.G h
                      else Matrix.single v v 1)).trans (by rw [hGv h])]]
              rw [smul_smul, show (2 * (2 ^ k : ℂ))⁻¹ * (2 ^ k : ℂ) = (2 : ℂ)⁻¹ by field_simp]
          have hmark_sum : ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ _v : TC.Dat k,
              (if side = false then
                (2 * (2 ^ k : ℂ))⁻¹ • (p : ℂ) •
                  ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                    (Matrix.single u u 1)
               else 0) =
              (if side = false then (p : ℂ) else 0) • S.pathProj .zero := by
            cases side
            · have hsum_single : ∑ u : TC.Dat k, Matrix.single u u (1 : ℂ) = 1 := by
                ext a b
                rw [Matrix.sum_apply, Finset.sum_eq_single a]
                · simp [Matrix.single_apply, Matrix.one_apply]
                · intro u _ hu; rw [Matrix.single_apply, if_neg]; intro h; exact hu h.1
                · intro hm; exact absurd (Finset.mem_univ a) hm
              have hcore_sum : ∀ (h : Fin 2),
                  ∑ u : TC.Dat k, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                    (Matrix.single u u 1) =
                  S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 := fun h => by
                have hlin : ∀ (s : Finset (TC.Dat k)),
                    ∑ u ∈ s, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                      (Matrix.single u u 1) =
                    S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
                      (∑ u ∈ s, Matrix.single u u 1) := by
                  intro s; induction s using Finset.induction_on with
                  | empty => simp
                  | insert u s hu ih =>
                    rw [Finset.sum_insert hu, Finset.sum_insert hu, ih, TC.Sectors.coreOp_add_right]
                rw [hlin, hsum_single]
              have hpath0 : ∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 =
                  S.pathProj .zero := by
                ext a b
                rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
                rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
                simp [Matrix.sum_apply, Fin.sum_univ_two, TC.Sectors.coreOp_apply_lvl_lvl,
                  TC.Sectors.pathProj_apply, Matrix.single_apply, Matrix.one_apply]
                by_cases hpa : pa = .zero <;> by_cases hpb : pb = .zero
                · subst hpa; subst hpb; fin_cases ha <;> fin_cases hb <;> simp
                · subst hpa; simp [hpb, Ne.symm hpb]
                · subst hpb; simp [hpa, Ne.symm hpa]
                · simp [hpa, hpb, Ne.symm hpa, Ne.symm hpb]
              have hcard_d : (Fintype.card (TC.Dat k) : ℂ) = (2 ^ k : ℂ) := by simp [TC.Dat]
              have h2k_ne : (2 ^ k : ℂ) ≠ 0 := by positivity
              simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                ← Finset.smul_sum]
              rw [Finset.sum_comm]
              simp_rw [hcore_sum, hpath0]
              simp only [← Nat.cast_smul_eq_nsmul ℂ, hcard_d, smul_smul]
              congr 1; push_cast; field_simp
            · simp
          rw [hord_sum, hmark_sum]
          cases side
          · simp only [↓reduceIte, add_assoc]
            calc (1 - (p : ℂ)) • S.pathProj .zero + ((2 : ℂ)⁻¹ • S.pathProj .one +
                  ((p : ℂ) • S.pathProj .zero + (S.pathProj .bot + S.unusedProj)))
                = ((1 - (p : ℂ)) • S.pathProj .zero + (p : ℂ) • S.pathProj .zero) +
                  ((2 : ℂ)⁻¹ • S.pathProj .one + (S.pathProj .bot + S.unusedProj)) := by abel
              _ = S.pathProj .zero + ((2 : ℂ)⁻¹ • S.pathProj .one + (S.pathProj .bot + S.unusedProj)) := by
                  rw [← add_smul, sub_add_cancel, one_smul]
          · simp [add_assoc, add_left_comm, add_comm]
        · intro ⟨f₁, u₁, v₁⟩ _ ⟨f₂, u₂, v₂⟩ _ heq; injection heq with h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3)
        · intro ⟨f₁, u₁, v₁⟩ _ ⟨f₂, u₂, v₂⟩ _ heq; injection heq with h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3)
      · rw [Finset.disjoint_left]; intro l hl1 hl2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hl1 hl2
        obtain ⟨_, rfl⟩ := hl1; obtain ⟨_, h⟩ := hl2; cases h
      · rw [Finset.disjoint_left]; intro l hl1 hl2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hl1 hl2
        rcases hl2 with rfl | rfl <;> rcases hl1 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have hsum_cons_eq : ∀ (w : TC.Dat k),
        ∑ f : Fin 2, ∑ v : TC.Dat k,
          (supBranchCons S side h₀ θ f v w)ᴴ * supBranchCons S side h₀ θ f v w =
        (2 : ℂ)⁻¹ • S.pathProj .one := fun w => by
      have hct_core : ∀ (y x : TC.Path) (a b : Fin 2) (M : CMatrix (TC.Dat k)),
          (S.coreOp (Matrix.single y x 1) (Matrix.single a b 1) M)ᴴ =
            S.coreOp (Matrix.single x y 1) (Matrix.single b a 1) Mᴴ := fun y x a b M => by
        ext i₁ i₂
        rcases S.lvl_or_unusedLvl i₁ with ⟨p₁, h₁, d₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
        rcases S.lvl_or_unusedLvl i₂ with ⟨p₂, h₂, d₂, rfl⟩ | ⟨j₂, rfl⟩
        · simp only [Matrix.conjTranspose_apply, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
            show (a = h₂ ∧ b = h₁) ↔ (b = h₁ ∧ a = h₂) from and_comm,
            show (y = p₂ ∧ x = p₁) ↔ (x = p₁ ∧ y = p₂) from and_comm]
          split_ifs <;> simp
        · simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply]
      have hterm : ∀ (f : Fin 2) (v : TC.Dat k),
          (supBranchCons S side h₀ θ f v w)ᴴ * supBranchCons S side h₀ θ f v w =
          (2 : ℂ)⁻¹ • S.coreOp (Matrix.single .one .one 1) (Matrix.single (h₀ + f) (h₀ + f) 1)
            (if side then (LC.gate2 θ.G (h₀ + f))ᴴ * Matrix.single v v 1 * LC.gate2 θ.G (h₀ + f)
             else Matrix.single v v 1) := fun f v => by
        simp only [supBranchCons, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul]
        have hsq : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
          simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; rfl
        rw [mul_comm, hsq, hct_core, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
          Matrix.single_mul_single_same, mul_one]
        congr 2; cases side
        · simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
        · simp only [↓reduceIte, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
            Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Matrix.single v w 1), Matrix.single_mul_single_same, mul_one]
      simp_rw [hterm, ← Finset.smul_sum]
      congr 1
      have hsum_single : ∑ v : TC.Dat k, Matrix.single v v (1 : ℂ) = 1 := by
        ext a b
        rw [Matrix.sum_apply, Finset.sum_eq_single a]
        · simp [Matrix.single_apply, Matrix.one_apply]
        · intro u _ hu; rw [Matrix.single_apply, if_neg]; intro h; exact hu h.1
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have hGv : ∀ f : Fin 2,
          ∑ v : TC.Dat k,
            (if side then (LC.gate2 θ.G (h₀ + f))ᴴ * Matrix.single v v 1 * LC.gate2 θ.G (h₀ + f)
             else Matrix.single v v 1) = 1 := fun f => by
        cases side
        · simp [hsum_single]
        · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, hsum_single, Matrix.mul_one]
          exact LC.conjTranspose_gate2_mul θ.G (h₀ + f)
      have hlin : ∀ (f : Fin 2) (s : Finset (TC.Dat k)) (F : TC.Dat k → CMatrix (TC.Dat k)),
          ∑ v ∈ s, S.coreOp (Matrix.single .one .one 1) (Matrix.single (h₀ + f) (h₀ + f) 1) (F v) =
          S.coreOp (Matrix.single .one .one 1) (Matrix.single (h₀ + f) (h₀ + f) 1) (∑ v ∈ s, F v) := by
        intro f s F; induction s using Finset.induction_on with
        | empty => simp
        | insert v s hv ih =>
          rw [Finset.sum_insert hv, Finset.sum_insert hv, ih, TC.Sectors.coreOp_add_right]
      simp_rw [hlin, hGv]
      ext a b
      rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
      rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
      simp [Matrix.sum_apply, Fin.sum_univ_two, TC.Sectors.coreOp_apply_lvl_lvl,
        TC.Sectors.pathProj_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hpa : pa = .one <;> by_cases hpb : pb = .one <;> by_cases hda : da = db
      · subst hpa; subst hpb; subst hda; fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp
      · subst hpa; subst hpb; fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp [hda]
      · subst hpa; subst hda; fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp [hpb, Ne.symm hpb]
      · subst hpa; fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp [hpb, Ne.symm hpb, hda]
      · subst hpb; subst hda; fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp [hpa, Ne.symm hpa]
      · subst hpb; fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp [hpa, Ne.symm hpa, hda]
      · subst hda; fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp [hpa, hpb, Ne.symm hpa, Ne.symm hpb]
      · fin_cases h₀ <;> fin_cases ha <;> fin_cases hb <;> simp [hpa, hpb, Ne.symm hpa, Ne.symm hpb, hda]
    rw [Matrix.mul_apply]
    by_cases hbase : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1.1 = ω₂.2.1.1 ∧ ω₁.2.2 = ω₂.2.2 ∧ ω₁.2.2 j = none
    · rcases hbase with ⟨hmem, href, henv, hblank⟩
      let nextSr (sr : SupRem k m) (hc : (sr.1 : ℕ) < m) : SupRem k m :=
        ⟨⟨sr.1.1 + 1, by omega⟩,
          (by omega : 2 * m - (sr.1 : ℕ) - 1 = 2 * m - (sr.1.1 + 1)) ▸
            (splitFirstEquiv k (2 * m - sr.1) (by omega) sr.2).2⟩
      let nonVal (ω' ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) : ℂ :=
        (ω'.2.2 j).elim 0 fun l =>
          match l with
          | .inl a => if side = false then supBranchNonCons S p false h₀ θ a ω'.1.1 ω.1.1 else 0
          | .inr b => if side = true then supBranchNonCons S p true h₀ θ b ω'.1.1 ω.1.1 else 0
      let consVal (uw : TC.Dat k × TC.Dat k)
          (ω' ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) : ℂ :=
        (ω'.2.2 j).elim 0 fun l =>
          match l with
          | .inl (.ord f u v) =>
              if side = false ∧ u = uw.1 then supBranchCons S false h₀ θ f v uw.2 ω'.1.1 ω.1.1 else 0
          | .inr (.ord f u v) =>
              if side = true ∧ u = uw.1 then supBranchCons S true h₀ θ f v uw.2 ω'.1.1 ω.1.1 else 0
          | _ => 0
      let uw₁ := (splitFirstEquiv k (2 * m - ω₁.2.1.2.1) (by omega) ω₁.2.1.2.2).1
      let uw₂ := (splitFirstEquiv k (2 * m - ω₂.2.1.2.1) (by omega) ω₂.2.1.2.2).1
      let A₁ (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) : ℂ :=
        if ω'.2.1.2 = ω₁.2.1.2 then nonVal ω' ω₁ else 0
      let B₁ (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) : ℂ :=
        if ω'.2.1.2 = nextSr ω₁.2.1.2 hc1 then consVal uw₁ ω' ω₁ else 0
      let A₂ (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) : ℂ :=
        if ω'.2.1.2 = ω₂.2.1.2 then nonVal ω' ω₂ else 0
      let B₂ (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) : ℂ :=
        if ω'.2.1.2 = nextSr ω₂.2.1.2 hc2 then consVal uw₂ ω' ω₂ else 0
      have hsup_split : ∀ (ω : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
          (hc : (ω.2.1.2.1 : ℕ) < m)
          (ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)),
          ω.2.2 j = none →
          supSlotMatrix P S p side h₀ θ m j ω' ω =
            if ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧
                Function.update ω'.2.2 j none = Function.update ω.2.2 j none then
              (if ω'.2.1.2 = ω.2.1.2 then nonVal ω' ω else 0) +
              (if ω'.2.1.2 = nextSr ω.2.1.2 hc then
                 consVal (splitFirstEquiv k (2 * m - ω.2.1.2.1) (by omega) ω.2.1.2.2).1 ω' ω else 0)
            else 0 := fun ω hc ω' hb => by
        simp only [supSlotMatrix, Matrix.of_apply, if_neg (not_not.mpr hside), dif_pos hc]
        have hns : nextSr ω.2.1.2 hc ≠ ω.2.1.2 := fun h => by
          have := congrArg (fun z => z.1.1) h; dsimp [nextSr] at this; omega
        by_cases hcond : ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧
            Function.update ω'.2.2 j none = Function.update ω.2.2 j none
        · rw [if_pos ⟨hcond.1, hcond.2.1, hb, hcond.2.2⟩, if_pos hcond]
          by_cases ha : ω'.2.1.2 = ω.2.1.2
          · rw [if_pos ha, if_pos ha, if_neg (fun h => hns (h.symm.trans ha)), add_zero]
          · rw [if_neg ha, if_neg ha, zero_add]
        · rw [if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.2⟩), if_neg hcond]
      let F_supp := Finset.univ.filter fun ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
        ω'.1.2 = ω₁.1.2 ∧ ω'.2.1.1 = ω₁.2.1.1 ∧
        Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none
      have hexpand : ∑ ω', (supSlotMatrix P S p side h₀ θ m j)ᴴ ω₁ ω' *
            supSlotMatrix P S p side h₀ θ m j ω' ω₂ =
          (∑ ω' ∈ F_supp, star (A₁ ω') * A₂ ω') +
          (∑ ω' ∈ F_supp, star (A₁ ω') * B₂ ω') +
          (∑ ω' ∈ F_supp, star (B₁ ω') * A₂ ω') +
          (∑ ω' ∈ F_supp, star (B₁ ω') * B₂ ω') := by
        simp_rw [Matrix.conjTranspose_apply, ← Finset.sum_add_distrib]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [hsup_split ω₁ hc1 ω' hblank, hsup_split ω₂ hc2 ω' (by rw [← henv]; exact hblank)]
        by_cases h1' : ω'.1.2 = ω₁.1.2 ∧ ω'.2.1.1 = ω₁.2.1.1 ∧
            Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none
        · have h2' : ω'.1.2 = ω₂.1.2 ∧ ω'.2.1.1 = ω₂.2.1.1 ∧
              Function.update ω'.2.2 j none = Function.update ω₂.2.2 j none :=
            ⟨h1'.1.trans hmem, h1'.2.1.trans href, by rw [← henv]; exact h1'.2.2⟩
          rw [if_pos h1', if_pos h2', if_pos h1']
          dsimp only [A₁, B₁, A₂, B₂, uw₁, uw₂]
          rw [star_add]; ring
        · rw [if_neg h1', if_neg h1', star_zero, zero_mul]
      rw [hexpand]
      have hsum_d_sr : ∀ (sr : SupRem k m) (f_val : Fin D → Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ),
          ∑ ω' ∈ F_supp.filter (fun ω' => ω'.2.1.2 = sr), f_val ω'.1.1 (ω'.2.2 j) =
          ∑ d : Fin D, ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k), f_val d l := fun sr f_val => by
        rw [← Fintype.sum_prod_type (f := fun dl : Fin D × Option (LC.Lab2 k ⊕ LC.Lab2 k) => f_val dl.1 dl.2)]
        symm
        refine Finset.sum_bij (fun dl _ =>
          ((dl.1, ω₁.1.2), (ω₁.2.1.1, sr), Function.update ω₁.2.2 j dl.2)) ?_ ?_ ?_ ?_
        · intro ⟨d, l⟩ _; simp [F_supp]
        · intro ⟨d1, l1⟩ _ ⟨d2, l2⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          have hl := congrFun heq.2.2 j; simp at hl
          exact Prod.ext heq.1.1 hl
        · intro ω' hmem'
          simp only [F_supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
          refine ⟨(ω'.1.1, ω'.2.2 j), Finset.mem_univ _, ?_⟩
          rcases ω' with ⟨⟨a1, a2⟩, ⟨b1, b2⟩, e⟩; dsimp only at hmem'
          refine Prod.ext (Prod.ext rfl hmem'.1.1.symm) (Prod.ext (Prod.ext hmem'.1.2.1.symm hmem'.2.symm) ?_)
          funext t; by_cases ht : t = j
          · subst ht; simp
          · have := congrFun hmem'.1.2.2 t; simpa [ht] using this.symm
        · intro ⟨d, l⟩ _; simp
      have hopt : ∀ (g : LC.Lab2 k → ℂ),
          ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k),
            l.elim 0 (fun x => match x with | .inl a => if side = false then g a else 0 | .inr b => if side = true then g b else 0) =
          ∑ l : LC.Lab2 k, g l := fun g => by
        rw [Fintype.sum_option, Option.elim_none, zero_add, Fintype.sum_sum_type]
        cases side <;> simp
      have hAB : ∑ ω' ∈ F_supp, star (A₁ ω') * B₂ ω' = 0 := by
        by_cases hcross : ω₁.2.1.2 = nextSr ω₂.2.1.2 hc2
        · let fv : Fin D → Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun d l =>
            l.elim 0 (fun x => match x with
              | .inl (.ord f u v) =>
                  if side = false ∧ u = uw₂.1 then
                    star (supBranchNonCons S p false h₀ θ (.ord f u v) d ω₁.1.1) *
                      supBranchCons S false h₀ θ f v uw₂.2 d ω₂.1.1 else 0
              | .inr (.ord f u v) =>
                  if side = true ∧ u = uw₂.1 then
                    star (supBranchNonCons S p true h₀ θ (.ord f u v) d ω₁.1.1) *
                      supBranchCons S true h₀ θ f v uw₂.2 d ω₂.1.1 else 0
              | _ => 0)
          have hf : ∑ ω' ∈ F_supp, star (A₁ ω') * B₂ ω' =
              ∑ ω' ∈ F_supp.filter (fun ω' => ω'.2.1.2 = ω₁.2.1.2), fv ω'.1.1 (ω'.2.2 j) := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω' _ => ?_
            dsimp only [A₁, B₂, fv]
            by_cases ha : ω'.2.1.2 = ω₁.2.1.2
            · rw [if_pos ha, if_pos ha, if_pos (ha.trans hcross)]
              cases hl : ω'.2.2 j with
              | none => simp [nonVal, consVal, hl]
              | some x => cases x with
                | inl a => cases a <;> cases side <;> simp [nonVal, consVal, hl] <;> split_ifs <;> simp
                | inr b => cases b <;> cases side <;> simp [nonVal, consVal, hl] <;> split_ifs <;> simp
            · rw [if_neg ha, if_neg ha, star_zero, zero_mul]
          rw [hf, hsum_d_sr ω₁.2.1.2 fv, Finset.sum_comm]
          refine Finset.sum_eq_zero fun l _ => ?_
          dsimp only [fv]
          cases l with
          | none => simp
          | some x =>
            cases x with
            | inl a => cases a with
              | ord f u v =>
                cases side
                · by_cases hu : u = uw₂.1
                  · simpa [hu, Matrix.mul_apply, Matrix.conjTranspose_apply] using
                      congrFun (congrFun (hnon_adj_cons (.ord f u v) f u v uw₂.2) ω₁.1.1) ω₂.1.1
                  · simp [hu]
                · simp
              | mark _ _ _ => simp
              | bot => simp
              | unused => simp
            | inr b => cases b with
              | ord f u v =>
                cases side
                · simp
                · by_cases hu : u = uw₂.1
                  · simpa [hu, Matrix.mul_apply, Matrix.conjTranspose_apply] using
                      congrFun (congrFun (hnon_adj_cons (.ord f u v) f u v uw₂.2) ω₁.1.1) ω₂.1.1
                  · simp [hu]
              | mark _ _ _ => simp
              | bot => simp
              | unused => simp
        · refine Finset.sum_eq_zero fun ω' _ => ?_
          dsimp only [A₁, B₂]
          by_cases ha : ω'.2.1.2 = ω₁.2.1.2
          · rw [if_pos ha, if_neg (fun h => hcross (ha.symm.trans h)), mul_zero]
          · rw [if_neg ha, star_zero, zero_mul]
      have hBA : ∑ ω' ∈ F_supp, star (B₁ ω') * A₂ ω' = 0 := by
        by_cases hcross : nextSr ω₁.2.1.2 hc1 = ω₂.2.1.2
        · let fv : Fin D → Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun d l =>
            l.elim 0 (fun x => match x with
              | .inl (.ord f u v) =>
                  if side = false ∧ u = uw₁.1 then
                    star (supBranchCons S false h₀ θ f v uw₁.2 d ω₁.1.1) *
                      supBranchNonCons S p false h₀ θ (.ord f u v) d ω₂.1.1 else 0
              | .inr (.ord f u v) =>
                  if side = true ∧ u = uw₁.1 then
                    star (supBranchCons S true h₀ θ f v uw₁.2 d ω₁.1.1) *
                      supBranchNonCons S p true h₀ θ (.ord f u v) d ω₂.1.1 else 0
              | _ => 0)
          have hf : ∑ ω' ∈ F_supp, star (B₁ ω') * A₂ ω' =
              ∑ ω' ∈ F_supp.filter (fun ω' => ω'.2.1.2 = ω₂.2.1.2), fv ω'.1.1 (ω'.2.2 j) := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω' _ => ?_
            dsimp only [B₁, A₂, fv]
            by_cases ha : ω'.2.1.2 = ω₂.2.1.2
            · rw [if_pos ha, if_pos ha, if_pos (ha.trans hcross.symm)]
              cases hl : ω'.2.2 j with
              | none => simp [nonVal, consVal, hl]
              | some x => cases x with
                | inl a => cases a <;> cases side <;> simp [nonVal, consVal, hl] <;> split_ifs <;> simp
                | inr b => cases b <;> cases side <;> simp [nonVal, consVal, hl] <;> split_ifs <;> simp
            · rw [if_neg ha, if_neg ha, mul_zero]
          rw [hf, hsum_d_sr ω₂.2.1.2 fv, Finset.sum_comm]
          refine Finset.sum_eq_zero fun l _ => ?_
          dsimp only [fv]
          cases l with
          | none => simp
          | some x =>
            cases x with
            | inl a => cases a with
              | ord f u v =>
                cases side
                · by_cases hu : u = uw₁.1
                  · simpa [hu, Matrix.mul_apply, Matrix.conjTranspose_apply] using
                      congrFun (congrFun (hcons_adj_non (.ord f u v) f v uw₁.2) ω₁.1.1) ω₂.1.1
                  · simp [hu]
                · simp
              | mark _ _ _ => simp
              | bot => simp
              | unused => simp
            | inr b => cases b with
              | ord f u v =>
                cases side
                · simp
                · by_cases hu : u = uw₁.1
                  · simpa [hu, Matrix.mul_apply, Matrix.conjTranspose_apply] using
                      congrFun (congrFun (hcons_adj_non (.ord f u v) f v uw₁.2) ω₁.1.1) ω₂.1.1
                  · simp [hu]
              | mark _ _ _ => simp
              | bot => simp
              | unused => simp
        · refine Finset.sum_eq_zero fun ω' _ => ?_
          dsimp only [B₁, A₂]
          by_cases hb : ω'.2.1.2 = nextSr ω₁.2.1.2 hc1
          · rw [if_pos hb, if_neg (fun h => hcross (hb.symm.trans h)), mul_zero]
          · rw [if_neg hb, star_zero, zero_mul]
      rw [hAB, hBA, add_zero, add_zero]
      have hAA : ∑ ω' ∈ F_supp, star (A₁ ω') * A₂ ω' =
          if ω₁.2.1.2 = ω₂.2.1.2 then
            (S.pathProj .zero + (2 : ℂ)⁻¹ • S.pathProj .one + S.pathProj .bot + S.unusedProj) ω₁.1.1 ω₂.1.1
          else 0 := by
        by_cases hsr : ω₁.2.1.2 = ω₂.2.1.2
        · rw [if_pos hsr]
          let fv : Fin D → Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun d l =>
            l.elim 0 (fun x => match x with
              | .inl a => if side = false then
                  star (supBranchNonCons S p false h₀ θ a d ω₁.1.1) *
                    supBranchNonCons S p false h₀ θ a d ω₂.1.1 else 0
              | .inr b => if side = true then
                  star (supBranchNonCons S p true h₀ θ b d ω₁.1.1) *
                    supBranchNonCons S p true h₀ θ b d ω₂.1.1 else 0)
          have hf : ∑ ω' ∈ F_supp, star (A₁ ω') * A₂ ω' =
              ∑ ω' ∈ F_supp.filter (fun ω' => ω'.2.1.2 = ω₁.2.1.2), fv ω'.1.1 (ω'.2.2 j) := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω' _ => ?_
            dsimp only [A₁, A₂, fv]
            by_cases ha : ω'.2.1.2 = ω₁.2.1.2
            · rw [if_pos ha, if_pos ha, if_pos (ha.trans hsr)]
              cases hl : ω'.2.2 j with
              | none => simp [nonVal, hl]
              | some x => cases x <;> cases side <;> simp [nonVal, hl]
            · rw [if_neg ha, if_neg ha, star_zero, zero_mul]
          rw [hf, hsum_d_sr ω₁.2.1.2 fv, Finset.sum_comm, ← hsum_non_eq, Matrix.sum_apply,
            ← hopt (fun l => ((supBranchNonCons S p side h₀ θ l)ᴴ * supBranchNonCons S p side h₀ θ l) ω₁.1.1 ω₂.1.1)]
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [fv]
          cases l with
          | none => simp
          | some x => cases x <;> cases side <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        · rw [if_neg hsr]
          exact Finset.sum_eq_zero fun ω' _ => by
            dsimp only [A₁, A₂]
            by_cases ha : ω'.2.1.2 = ω₁.2.1.2
            · rw [if_pos ha, if_neg (fun h => hsr (ha.symm.trans h)), mul_zero]
            · rw [if_neg ha, star_zero, zero_mul]
      have hcons_adj_cons_ne : ∀ (f : Fin 2) (v w₁ w₂ : TC.Dat k), w₁ ≠ w₂ →
          (supBranchCons S side h₀ θ f v w₁)ᴴ * supBranchCons S side h₀ θ f v w₂ = 0 := by
        intro f v w₁ w₂ hwne
        have hct_core : ∀ (y x : TC.Path) (a b : Fin 2) (M : CMatrix (TC.Dat k)),
            (S.coreOp (Matrix.single y x 1) (Matrix.single a b 1) M)ᴴ =
              S.coreOp (Matrix.single x y 1) (Matrix.single b a 1) Mᴴ := fun y x a b M => by
          ext i₁ i₂
          rcases S.lvl_or_unusedLvl i₁ with ⟨p₁, h₁, d₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
          rcases S.lvl_or_unusedLvl i₂ with ⟨p₂, h₂, d₂, rfl⟩ | ⟨j₂, rfl⟩
          · simp only [Matrix.conjTranspose_apply, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply,
              show (a = h₂ ∧ b = h₁) ↔ (b = h₁ ∧ a = h₂) from and_comm,
              show (y = p₂ ∧ x = p₁) ↔ (x = p₁ ∧ y = p₂) from and_comm]
            split_ifs <;> simp
          · simp [Matrix.conjTranspose_apply]
          · simp [Matrix.conjTranspose_apply]
          · simp [Matrix.conjTranspose_apply]
        simp only [supBranchCons, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          hct_core, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]
        have hmid0 : (Matrix.single w₁ v (1 : ℂ) * if side then LC.gate2 θ.G (h₀ + f) else 1)ᴴ *
            (Matrix.single w₂ v (1 : ℂ) * if side then LC.gate2 θ.G (h₀ + f) else 1) = 0 := by
          cases side
          · simp [Matrix.conjTranspose_single, Matrix.single_mul_single_of_ne _ _ _ _ hwne]
          · simp only [↓reduceIte, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
              Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Matrix.single v w₁ 1),
              Matrix.single_mul_single_of_ne _ _ _ _ hwne, Matrix.zero_mul, Matrix.mul_zero]
        rw [hmid0, TC.Sectors.coreOp_zero_right, smul_zero, smul_zero]
      have hBB : ∑ ω' ∈ F_supp, star (B₁ ω') * B₂ ω' =
          if ω₁.2.1.2 = ω₂.2.1.2 then ((2 : ℂ)⁻¹ • S.pathProj .one) ω₁.1.1 ω₂.1.1 else 0 := by
        by_cases hns : nextSr ω₁.2.1.2 hc1 = nextSr ω₂.2.1.2 hc2
        · let fv : Fin D → Option (LC.Lab2 k ⊕ LC.Lab2 k) → ℂ := fun d l =>
            l.elim 0 (fun x => match x with
              | .inl (.ord f u v) =>
                  if side = false ∧ u = uw₁.1 ∧ u = uw₂.1 then
                    star (supBranchCons S false h₀ θ f v uw₁.2 d ω₁.1.1) *
                      supBranchCons S false h₀ θ f v uw₂.2 d ω₂.1.1 else 0
              | .inr (.ord f u v) =>
                  if side = true ∧ u = uw₁.1 ∧ u = uw₂.1 then
                    star (supBranchCons S true h₀ θ f v uw₁.2 d ω₁.1.1) *
                      supBranchCons S true h₀ θ f v uw₂.2 d ω₂.1.1 else 0
              | _ => 0)
          have hf : ∑ ω' ∈ F_supp, star (B₁ ω') * B₂ ω' =
              ∑ ω' ∈ F_supp.filter (fun ω' => ω'.2.1.2 = nextSr ω₁.2.1.2 hc1), fv ω'.1.1 (ω'.2.2 j) := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω' _ => ?_
            dsimp only [B₁, B₂, fv]
            by_cases hb : ω'.2.1.2 = nextSr ω₁.2.1.2 hc1
            · rw [if_pos hb, if_pos hb, if_pos (hb.trans hns)]
              cases hl : ω'.2.2 j with
              | none => simp [consVal, hl]
              | some x => cases x with
                | inl a => cases a with
                  | ord f u v =>
                    cases side
                    · by_cases hu1 : u = uw₁.1 <;> by_cases hu2 : u = uw₂.1 <;>
                        simp [consVal, hl, hu1, hu2] <;> split_ifs <;> simp
                    · simp [consVal, hl]
                  | mark _ _ _ => cases side <;> simp [consVal, hl]
                  | bot => cases side <;> simp [consVal, hl]
                  | unused => cases side <;> simp [consVal, hl]
                | inr b => cases b with
                  | ord f u v =>
                    cases side
                    · simp [consVal, hl]
                    · by_cases hu1 : u = uw₁.1 <;> by_cases hu2 : u = uw₂.1 <;>
                        simp [consVal, hl, hu1, hu2] <;> split_ifs <;> simp
                  | mark _ _ _ => cases side <;> simp [consVal, hl]
                  | bot => cases side <;> simp [consVal, hl]
                  | unused => cases side <;> simp [consVal, hl]
            · rw [if_neg hb, if_neg hb, star_zero, zero_mul]
          rw [hf, hsum_d_sr (nextSr ω₁.2.1.2 hc1) fv, Finset.sum_comm]
          have hord_sum : ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ d : Fin D, fv d l =
              if uw₁.1 = uw₂.1 then
                ∑ f : Fin 2, ∑ v : TC.Dat k,
                  ((supBranchCons S side h₀ θ f v uw₁.2)ᴴ * supBranchCons S side h₀ θ f v uw₂.2) ω₁.1.1 ω₂.1.1
              else 0 := by
            have h1' : ∑ l : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ d : Fin D, fv d l =
                ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k,
                  if u = uw₁.1 ∧ u = uw₂.1 then
                    ((supBranchCons S side h₀ θ f v uw₁.2)ᴴ * supBranchCons S side h₀ θ f v uw₂.2) ω₁.1.1 ω₂.1.1
                  else 0 := by
              dsimp only [fv]
              simp only [Fintype.sum_option, Option.elim_none, Option.elim_some,
                Finset.sum_const_zero, zero_add, Fintype.sum_sum_type]
              have hside_eq : (∑ a : LC.Lab2 k, ∑ d : Fin D,
                    (match (Sum.inl a : LC.Lab2 k ⊕ LC.Lab2 k) with
                     | .inl (.ord f u v) => if side = false ∧ u = uw₁.1 ∧ u = uw₂.1 then
                         star (supBranchCons S false h₀ θ f v uw₁.2 d ω₁.1.1) *
                           supBranchCons S false h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                     | .inr (.ord f u v) => if side = true ∧ u = uw₁.1 ∧ u = uw₂.1 then
                         star (supBranchCons S true h₀ θ f v uw₁.2 d ω₁.1.1) *
                           supBranchCons S true h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                     | _ => 0)) +
                  (∑ b : LC.Lab2 k, ∑ d : Fin D,
                    (match (Sum.inr b : LC.Lab2 k ⊕ LC.Lab2 k) with
                     | .inl (.ord f u v) => if side = false ∧ u = uw₁.1 ∧ u = uw₂.1 then
                         star (supBranchCons S false h₀ θ f v uw₁.2 d ω₁.1.1) *
                           supBranchCons S false h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                     | .inr (.ord f u v) => if side = true ∧ u = uw₁.1 ∧ u = uw₂.1 then
                         star (supBranchCons S true h₀ θ f v uw₁.2 d ω₁.1.1) *
                           supBranchCons S true h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                     | _ => 0)) =
                  ∑ l : LC.Lab2 k, ∑ d : Fin D,
                    (match l with
                     | .ord f u v => if u = uw₁.1 ∧ u = uw₂.1 then
                         star (supBranchCons S side h₀ θ f v uw₁.2 d ω₁.1.1) *
                           supBranchCons S side h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                     | _ => 0) := by
                have hzero_inl : (∑ a : LC.Lab2 k, ∑ _d : Fin D,
                    (match a with | .ord _ _ _ => (0 : ℂ) | _ => 0)) = 0 :=
                  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun _ _ => by cases a <;> rfl
                cases side
                · trans (∑ a : LC.Lab2 k, ∑ d : Fin D,
                      (match a with
                       | .ord f u v => if u = uw₁.1 ∧ u = uw₂.1 then
                           star (supBranchCons S false h₀ θ f v uw₁.2 d ω₁.1.1) *
                             supBranchCons S false h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                       | _ => 0)) + 0
                  · congr 1
                    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by cases a <;> simp
                    · exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by cases b <;> simp
                  · rw [add_zero]
                · trans 0 + (∑ b : LC.Lab2 k, ∑ d : Fin D,
                      (match b with
                       | .ord f u v => if u = uw₁.1 ∧ u = uw₂.1 then
                           star (supBranchCons S true h₀ θ f v uw₁.2 d ω₁.1.1) *
                             supBranchCons S true h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                       | _ => 0))
                  · congr 1
                    · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => by cases a <;> simp
                    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by cases b <;> simp
                  · rw [zero_add]
              rw [hside_eq]
              have heq_lab : ∀ (g : Fin 2 → TC.Dat k → TC.Dat k → ℂ),
                  ∑ l : LC.Lab2 k, (match l with | .ord f u v => g f u v | _ => 0) =
                  ∑ f : Fin 2, ∑ u : TC.Dat k, ∑ v : TC.Dat k, g f u v := fun g => by
                let S_ord : Finset (LC.Lab2 k) :=
                  Finset.univ.image fun q : Fin 2 × TC.Dat k × TC.Dat k => LC.Lab2.ord q.1 q.2.1 q.2.2
                have hsub : ∑ l : LC.Lab2 k, (match l with | .ord f u v => g f u v | _ => 0) =
                    ∑ l ∈ S_ord, (match l with | .ord f u v => g f u v | _ => 0) := by
                  symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
                  cases l with
                  | ord f u v => exact absurd (Finset.mem_image.2 ⟨(f, u, v), Finset.mem_univ _, rfl⟩) hl
                  | mark _ _ _ => rfl
                  | bot => rfl
                  | unused => rfl
                rw [hsub, Finset.sum_image (by
                  intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
                  injection heq with h1 h2 h3; exact Prod.ext h1 (Prod.ext h2 h3))]
                simp_rw [Fintype.sum_prod_type]
              trans ∑ l : LC.Lab2 k,
                    (match l with
                     | .ord f u v => ∑ d : Fin D, if u = uw₁.1 ∧ u = uw₂.1 then
                         star (supBranchCons S side h₀ θ f v uw₁.2 d ω₁.1.1) *
                           supBranchCons S side h₀ θ f v uw₂.2 d ω₂.1.1 else 0
                     | _ => 0)
              · exact Finset.sum_congr rfl fun l _ => by cases l <;> simp
              rw [heq_lab]
              refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
                Finset.sum_congr rfl fun v _ => ?_
              by_cases hu : u = uw₁.1 ∧ u = uw₂.1
              · simp only [if_pos hu, Matrix.mul_apply, Matrix.conjTranspose_apply]
              · simp [hu]
            rw [h1']
            by_cases huw : uw₁.1 = uw₂.1
            · rw [if_pos huw]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.sum_eq_single uw₁.1]
              · simp [huw]
              · intro u _ hne; exact Finset.sum_eq_zero fun v _ => by simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [if_neg huw]
              exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun u _ =>
                Finset.sum_eq_zero fun v _ => by
                  rw [if_neg]; rintro ⟨h1', h2'⟩; exact huw (h1'.symm.trans h2')
          rw [hord_sum]
          by_cases hsr : ω₁.2.1.2 = ω₂.2.1.2
          · rw [if_pos hsr]
            have huw_eq : uw₁ = uw₂ := by
              have h : ∀ (a b : SupRem k m) (ha : (a.1 : ℕ) < m) (hb : (b.1 : ℕ) < m),
                  a = b → (splitFirstEquiv k (2 * m - a.1) (by omega) a.2).1 =
                    (splitFirstEquiv k (2 * m - b.1) (by omega) b.2).1 := by
                rintro a _ ha hb rfl; rfl
              exact h _ _ hc1 hc2 hsr
            rw [huw_eq, if_pos rfl]
            simpa only [Matrix.sum_apply] using
              congrFun (congrFun (hsum_cons_eq uw₂.2) ω₁.1.1) ω₂.1.1
          · rw [if_neg hsr]
            have hne_uw : uw₁ ≠ uw₂ := by
              have hns_uw_inj : ∀ (a b : SupRem k m) (ha : (a.1 : ℕ) < m) (hb : (b.1 : ℕ) < m),
                  nextSr a ha = nextSr b hb →
                  (splitFirstEquiv k (2 * m - a.1) (by omega) a.2).1 =
                    (splitFirstEquiv k (2 * m - b.1) (by omega) b.2).1 → a = b := by
                rintro ⟨c1, r1⟩ ⟨c2, r2⟩ ha hb hns' huw'
                have hc : c1 = c2 := Fin.ext (by
                  have := congrArg (fun z => z.1.1) hns'; dsimp [nextSr] at this; omega)
                subst hc
                have h2 : (by omega : 2 * m - (c1 : ℕ) - 1 = 2 * m - (c1.1 + 1)) ▸
                    (splitFirstEquiv k (2 * m - c1) (by omega) r1).2 =
                    (by omega : 2 * m - (c1 : ℕ) - 1 = 2 * m - (c1.1 + 1)) ▸
                    (splitFirstEquiv k (2 * m - c1) (by omega) r2).2 :=
                  eq_of_heq (Sigma.mk.inj hns').2
                have hr : (splitFirstEquiv k (2 * m - c1) (by omega) r1).2 =
                    (splitFirstEquiv k (2 * m - c1) (by omega) r2).2 := by
                  have hci : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
                      (x y : QIT.TensorPower (TC.Dat k × TC.Dat k) n₁),
                      (hn ▸ x) = (hn ▸ y) → x = y := by rintro _ _ rfl _ _ hh; exact hh
                  exact hci (by omega : 2 * m - (c1 : ℕ) - 1 = 2 * m - (c1.1 + 1)) _ _ h2
                exact congrArg (Sigma.mk c1)
                  ((splitFirstEquiv k (2 * m - c1) (by omega)).injective (Prod.ext huw' hr))
              exact fun huw => hsr (hns_uw_inj _ _ hc1 hc2 hns huw)
            by_cases hu1 : uw₁.1 = uw₂.1
            · rw [if_pos hu1]
              have hwne : uw₁.2 ≠ uw₂.2 := fun hw => hne_uw (Prod.ext hu1 hw)
              refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun v _ => ?_
              rw [hcons_adj_cons_ne f v _ _ hwne]; rfl
            · rw [if_neg hu1]
        · by_cases hsr : ω₁.2.1.2 = ω₂.2.1.2
          · exfalso; apply hns
            have h : ∀ (a b : SupRem k m) (ha : (a.1 : ℕ) < m) (hb : (b.1 : ℕ) < m),
                a = b → nextSr a ha = nextSr b hb := by rintro a _ ha hb rfl; rfl
            exact h _ _ hc1 hc2 hsr
          · rw [if_neg hsr]
            exact Finset.sum_eq_zero fun ω' _ => by
              dsimp only [B₁, B₂]
              by_cases hb : ω'.2.1.2 = nextSr ω₁.2.1.2 hc1
              · rw [if_pos hb, if_neg (fun h => hns (hb.symm.trans h)), mul_zero]
              · rw [if_neg hb, star_zero, zero_mul]
      rw [hAA, hBB]
      by_cases hsr : ω₁.2.1.2 = ω₂.2.1.2
      · rw [if_pos hsr, if_pos hsr]
        have htot : (S.pathProj .zero + (2 : ℂ)⁻¹ • S.pathProj .one + S.pathProj .bot + S.unusedProj) +
            (2 : ℂ)⁻¹ • S.pathProj .one = 1 := by
          ext a b
          rcases S.lvl_or_unusedLvl a with ⟨pa, ha, da, rfl⟩ | ⟨ja, rfl⟩ <;>
          rcases S.lvl_or_unusedLvl b with ⟨pb, hb, db, rfl⟩ | ⟨jb, rfl⟩ <;>
          simp [TC.Sectors.pathProj_apply, TC.Sectors.unusedProj_apply, Matrix.one_apply]
          cases pa <;> cases pb <;> simp <;> split_ifs <;> norm_num
        rw [← Matrix.add_apply, htot, Matrix.one_apply, LC.blankProj, Matrix.diagonal_apply]
        have heq_iff : ω₁.1.1 = ω₂.1.1 ↔ ω₁ = ω₂ := by
          rcases ω₁ with ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1⟩; rcases ω₂ with ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, c2⟩
          dsimp only at hmem href henv hsr; subst hmem; subst href; subst henv; subst hsr; simp
        simp [heq_iff, hblank]
      · rw [if_neg hsr, if_neg hsr, add_zero,
          LC.blankProj, Matrix.diagonal_apply_ne _ (fun h => hsr (congrArg (fun x => x.2.1.2) h))]
    · have hRHS : LC.blankProj P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j ω₁ ω₂ = 0 := by
        simp only [LC.blankProj, Matrix.diagonal_apply]
        split_ifs with heq hb
        · subst heq; exact absurd ⟨rfl, rfl, rfl, hb⟩ hbase
        · rfl
        · rfl
      rw [hRHS]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      rw [Matrix.conjTranspose_apply]
      by_cases hn1 : supSlotMatrix P S p side h₀ θ m j ω' ω₁ = 0
      · rw [hn1, star_zero, zero_mul]
      · by_cases hn2 : supSlotMatrix P S p side h₀ θ m j ω' ω₂ = 0
        · rw [hn2, mul_zero]
        · exfalso; apply hbase
          simp only [supSlotMatrix, Matrix.of_apply] at hn1 hn2
          have c1 : ω'.1.2 = ω₁.1.2 ∧ ω'.2.1.1 = ω₁.2.1.1 ∧ ω₁.2.2 j = none ∧
              Function.update ω'.2.2 j none = Function.update ω₁.2.2 j none := by
            by_contra h; rw [if_neg h] at hn1; exact hn1 rfl
          have c2 : ω'.1.2 = ω₂.1.2 ∧ ω'.2.1.1 = ω₂.2.1.1 ∧ ω₂.2.2 j = none ∧
              Function.update ω'.2.2 j none = Function.update ω₂.2.2 j none := by
            by_contra h; rw [if_neg h] at hn2; exact hn2 rfl
          refine ⟨c1.1.symm.trans c2.1, c1.2.1.symm.trans c2.2.1, ?_, c1.2.2.1⟩
          funext t; by_cases ht : t = j
          · subst ht; rw [c1.2.2.1, c2.2.2.1]
          · have := congrFun (c1.2.2.2.symm.trans c2.2.2.2) t; simpa [ht] using this
  · -- Non-`side` slot: `supSlotMatrix` preserves `ω.2.1.2` and equals `LC.slotOp`.
    rw [Matrix.mul_apply]
    have hval : ∀ ω' ω, supSlotMatrix P S p side h₀ θ m j ω' ω =
        if ω'.2.1.2 = ω.2.1.2 then
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j
            (ω'.1, ω'.2.1.1, ω'.2.2) (ω.1, ω.2.1.1, ω.2.2)
        else 0 := fun ω' ω => by
      simp only [supSlotMatrix, Matrix.of_apply, if_pos hside]
      by_cases h1' : ω'.1.2 = ω.1.2 ∧ ω'.2.1.1 = ω.2.1.1 ∧ ω.2.2 j = none ∧
          Function.update ω'.2.2 j none = Function.update ω.2.2 j none
      · rw [if_pos h1']
      · rw [if_neg h1']
        split_ifs
        · rw [LC.slotOp_apply, if_neg]
          intro hc; apply h1'
          have hnone : ω.2.2 j = none := by rw [← hc.2.2]; simp
          refine ⟨hc.1, hc.2.1, hnone, ?_⟩
          rw [hc.2.2]; funext t; by_cases ht : t = j
          · subst ht; simp [hnone]
          · simp [ht]
        · rfl
    simp_rw [Matrix.conjTranspose_apply, hval]
    by_cases hsr : ω₁.2.1.2 = ω₂.2.1.2
    · have hiso : (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j)ᴴ *
          LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j =
          LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j :=
        LC.slotOp_adj_mul P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) hA_iso hB_iso j
      have hentry := congrFun (congrFun hiso (ω₁.1, ω₁.2.1.1, ω₁.2.2)) (ω₂.1, ω₂.2.1.1, ω₂.2.2)
      rw [Matrix.mul_apply] at hentry
      calc ∑ ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
            star (if ω'.2.1.2 = ω₁.2.1.2 then LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j
                (ω'.1, ω'.2.1.1, ω'.2.2) (ω₁.1, ω₁.2.1.1, ω₁.2.2) else 0) *
              (if ω'.2.1.2 = ω₂.2.1.2 then LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j
                (ω'.1, ω'.2.1.1, ω'.2.2) (ω₂.1, ω₂.2.1.1, ω₂.2.2) else 0)
          = ∑ ω' ∈ Finset.univ.filter (fun ω' : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
              ω'.2.1.2 = ω₁.2.1.2),
              (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j)ᴴ
                (ω₁.1, ω₁.2.1.1, ω₁.2.2) (ω'.1, ω'.2.1.1, ω'.2.2) *
              LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j
                (ω'.1, ω'.2.1.1, ω'.2.2) (ω₂.1, ω₂.2.1.1, ω₂.2.2) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω' _ => ?_
            by_cases h1' : ω'.2.1.2 = ω₁.2.1.2
            · simp [h1', hsr, Matrix.conjTranspose_apply]
            · simp [h1']
        _ = ∑ y : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j)ᴴ
                (ω₁.1, ω₁.2.1.1, ω₁.2.2) y *
              LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j
                y (ω₂.1, ω₂.2.1.1, ω₂.2.2) := by
            symm
            refine Finset.sum_bij (fun y _ => (y.1, (y.2.1, ω₁.2.1.2), y.2.2)) ?_ ?_ ?_ ?_
            · intro y _; simp
            · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
              simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 (Prod.ext heq.2.1.1 heq.2.2)
            · intro ⟨a, ⟨b1, b2⟩, c⟩ hmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              subst hmem; exact ⟨(a, b1, c), Finset.mem_univ _, rfl⟩
            · intro y _; rfl
        _ = LC.blankProj P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j
              (ω₁.1, ω₁.2.1.1, ω₁.2.2) (ω₂.1, ω₂.2.1.1, ω₂.2.2) := hentry
        _ = LC.blankProj P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j ω₁ ω₂ := by
            simp only [LC.blankProj, Matrix.diagonal_apply]
            have heq_iff : (ω₁.1, ω₁.2.1.1, ω₁.2.2) = (ω₂.1, ω₂.2.1.1, ω₂.2.2) ↔ ω₁ = ω₂ := by
              rcases ω₁ with ⟨a1, ⟨b11, b12⟩, c1⟩; rcases ω₂ with ⟨a2, ⟨b21, b22⟩, c2⟩
              dsimp only at hsr; simp [hsr]
            simp only [heq_iff]
    · rw [LC.blankProj, Matrix.diagonal_apply_ne _ (fun h => hsr (congrArg (fun x => x.2.1.2) h))]
      exact Finset.sum_eq_zero fun ω' _ => by
        by_cases h1' : ω'.2.1.2 = ω₁.2.1.2
        · rw [if_pos h1', if_neg (fun h2' => hsr (h1'.symm.trans h2')), mul_zero]
        · rw [if_neg h1', star_zero, zero_mul]

end SupplyHelpers

end LAppDerivUVAAux

set_option maxHeartbeats 800000 in
/-- **Exact link between `supSlotMatrix` runs and `LAppSupply.supplyIso`**: when
`countSide P side ≤ m`, at every step `t ≤ P.L` there are linear maps `L` (independent of `w` and
of member `h₀` of `U` or `V`) such that the supply history equals `supplyIso L *ᵥ w` (via
`supOmegaEquiv`) and `supplyHist L U = LC.history P ... t` for every `U : U(Bits k)`. -/
theorem exists_supHist_supplyMaps (S : TC.Sectors k D) (p : ℝ) (side : Bool) (h₀ : Fin 2)
    (θ : LC.Theta2 k) {m : ℕ} (hm : countSide P side ≤ m)
    (ψ : In × LC.Ref k → ℂ) (t : ℕ) (ht : t ≤ P.L) :
    ∃ L : (c_cnt : Fin (m + 1)) →
        Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
          (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ,
      (∀ c_cnt : Fin (m + 1), countSideBefore P side t < (c_cnt : ℕ) → L c_cnt = 0) ∧
      (∀ (w : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m) → ℂ) (ω),
        LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω =
          (supplyIso L *ᵥ w) ((supOmegaEquiv P k m).symm ω)) ∧
      (∀ U : LC.U (LC.Bits k),
        supplyHist L (U : Matrix (TC.Dat k) (TC.Dat k) ℂ) =
          if side = false then
            LC.history P (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ) ψ t
          else
            LC.history P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ U)) ψ t) := by
  induction t with
  | zero =>
    let L : (c_cnt : Fin (m + 1)) →
        Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
          (QIT.TensorPower (TC.Dat k × TC.Dat k) c_cnt) ℂ := fun c_cnt =>
      if (c_cnt : ℕ) = 0 then Matrix.of fun ω _ => LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω else 0
    refine ⟨L, ?_, ?_, ?_⟩
    · intro c_cnt hc; dsimp only [L]; rw [if_neg (by omega)]
    · intro w ω
      rcases ω with ⟨x, ⟨r, ⟨c, rem⟩⟩, κ⟩
      simp only [LC.historyWith_zero, LC.initVec, supOmegaEquiv, Equiv.coe_fn_symm_mk,
        Matrix.mulVec, dotProduct, supplyIso_apply, supplyIsoSector, Matrix.of_apply, L]
      by_cases h0 : (c : ℕ) = 0
      · have hc0 : c = ⟨0, Nat.succ_pos m⟩ := Fin.ext h0
        subst hc0
        rw [if_pos rfl]
        have heq_rem : ∀ (v : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m)),
            unusedPairs (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) v = rem ↔ v = rem := fun v => by
          constructor
          · intro h
            apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m)).injective
            funext i
            have := congrFun (congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - 0)) h) i
            simpa [unusedPairs, Equiv.apply_symm_apply] using this
          · intro h; subst h
            apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - 0)).injective
            funext i
            simp [unusedPairs]
        by_cases hκ : κ = TC.Env.blank
        · simp only [hκ, if_true, heq_rem]
          have hRHS_eq : ∑ x_1 : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m),
              (if x_1 = rem then
                Matrix.of (fun (ω : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
                    (_ : QIT.TensorPower (TC.Dat k × TC.Dat k) 0) =>
                  if ω.2.2 = TC.Env.blank then ∑ i, P.pre ω.1 i * ψ (i, ω.2.1) else 0)
                  (x, r, TC.Env.blank) (usedPairs ⟨0, Nat.succ_pos m⟩ x_1)
               else 0) * w x_1 =
              (∑ i, P.pre x i * ψ (i, r)) * w rem := by
            simp_rw [ite_mul, zero_mul]
            simp
          rw [hRHS_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [supInitVec, dite_true]
          ring
        · simp [hκ]
      · simp only [h0, if_false, supInitVec,
          show c ≠ ⟨0, Nat.succ_pos m⟩ from fun hc => h0 (congrArg Fin.val hc),
          dite_false, mul_zero, Finset.sum_const_zero, ite_self, Matrix.zero_apply, zero_mul]
    · intro U
      funext ω
      simp only [supplyHist, Finset.sum_apply, supplyHistPart, L]
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
      · simp only [if_true, Matrix.mulVec, dotProduct, Matrix.of_apply, tpVec_apply]
        have hsum : ∑ u : QIT.TensorPower (TC.Dat k × TC.Dat k) 0,
            LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω * ∏ t : Fin 0, supplyPair (U : CMatrix (TC.Dat k)) (QIT.tensorPowerEquiv 0 u t) =
            LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω := by
          haveI : Unique (QIT.TensorPower (TC.Dat k × TC.Dat k) 0) :=
            Equiv.unique (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) 0)
          simp
        rw [hsum]
        cases side <;> simp [LC.history, LC.historyWith_zero]
      · intro c _ hc; have hne : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h); simp [hne]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
  | succ t ih =>
    obtain ⟨L, hsupp, hiso, hhist⟩ := ih (Nat.le_of_succ_le ht)
    let j : Fin P.L := ⟨t, ht⟩
    let mid : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j
    have hmid_sup : ∀ (x : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
        (v : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
        (LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j *ᵥ v) x =
          ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            mid (x.1, x.2.1.1, x.2.2) ω₁ * v (ω₁.1, (ω₁.2.1, x.2.1.2), ω₁.2.2) := fun x v => by
      rcases x with ⟨x1, ⟨r, sr⟩, κ⟩
      rw [Matrix.mulVec, dotProduct]
      calc ∑ y : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
            LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j (x1, (r, sr), κ) y * v y
          = ∑ y : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
              P.mid j x1 y.1 * (if (r, sr) = y.2.1 ∧ κ = y.2.2 then (1 : ℂ) else 0) * v y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
        _ = ∑ y ∈ Finset.univ.filter (fun y : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
              y.2.1.2 = sr),
              P.mid j x1 y.1 * (if r = y.2.1.1 ∧ κ = y.2.2 then (1 : ℂ) else 0) * v y := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hsr : y.2.1.2 = sr
            · rw [if_pos hsr]
              have hiff : ((r, sr) = y.2.1 ∧ κ = y.2.2) ↔ (r = y.2.1.1 ∧ κ = y.2.2) := by
                simp [Prod.ext_iff, hsr]
              rw [if_congr hiff rfl rfl]
            · rw [if_neg hsr, if_neg (fun h => hsr (congrArg Prod.snd h.1).symm), mul_zero, zero_mul]
        _ = ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              P.mid j x1 ω₁.1 * (if (r, κ) = ω₁.2 then (1 : ℂ) else 0) *
                v (ω₁.1, (ω₁.2.1, sr), ω₁.2.2) := by
            symm
            refine Finset.sum_bij (fun ω₁ _ => (ω₁.1, (ω₁.2.1, sr), ω₁.2.2)) ?_ ?_ ?_ ?_
            · intro ω₁ _; simp
            · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext heq.1 (Prod.ext heq.2.1.1 heq.2.2)
            · intro ⟨a, ⟨b1, b2⟩, c⟩ hmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              subst hmem
              exact ⟨(a, b1, c), Finset.mem_univ _, rfl⟩
            · intro ω₁ _; simp [Prod.ext_iff]
        _ = _ := by
            refine Finset.sum_congr rfl fun ω₁ _ => by
              simp [mid, LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases hside : P.pattern j = side
    · -- Case 2: `P.pattern j = side`.
      have hcnt_lt : countSideBefore P side t < m :=
        lt_of_lt_of_le (LAppDerivUVAAux.countSideBefore_lt_countSide P side ht hside) hm
      have hcnt_succ : countSideBefore P side (t + 1) = countSideBefore P side t + 1 := by
        unfold countSideBefore
        have hfilt : Finset.univ.filter (fun i : Fin P.L => P.pattern i = side ∧ (i : ℕ) < t + 1) =
            insert j (Finset.univ.filter fun i : Fin P.L => P.pattern i = side ∧ (i : ℕ) < t) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j]
          constructor
          · rintro ⟨hi, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
            · exact Or.inr ⟨hi, h⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨hi, hlt⟩)
            · exact ⟨hside, Nat.lt_succ_self t⟩
            · exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
        rw [hfilt, Finset.card_insert_of_notMem (by simp [j])]
      let Nop := LAppDerivUVAAux.supNonConsOp P S p side h₀ θ j
      let Cop := LAppDerivUVAAux.supConsOp P S side h₀ θ j
      let consPart (c' : Fin (m + 1)) :
          Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
            (QIT.TensorPower (TC.Dat k × TC.Dat k) c') ℂ :=
        if hc0 : 0 < c'.1 then
          let c : Fin (m + 1) := ⟨c'.1 - 1, by omega⟩
          Matrix.of fun ω' p =>
            let ps := LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1)
              ((by omega : (c' : ℕ) = (c'.1 - 1) + 1) ▸ p)
            ((mid * Cop ps.2) * L c) ω' ps.1
        else 0
      let L' (c' : Fin (m + 1)) :
          Matrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k))
            (QIT.TensorPower (TC.Dat k × TC.Dat k) c') ℂ :=
        (mid * Nop) * L c' + consPart c'
      refine ⟨L', ?_, ?_, ?_⟩
      · intro c' hc'
        have h1 : countSideBefore P side t < c'.1 := by omega
        have h2 : countSideBefore P side t < c'.1 - 1 := by omega
        dsimp only [L', consPart]
        rw [hsupp c' h1, Matrix.mul_zero, zero_add]
        split_ifs with hc0
        · ext ω' p; simp [hsupp ⟨c'.1 - 1, by omega⟩ h2]
        · rfl
      · intro w ω
        rcases ω with ⟨x, ⟨r, ⟨c', rem'⟩⟩, κ⟩
        rw [LC.historyWith_succ P _ _ ht, hmid_sup]
        simp_rw [Matrix.mulVec, dotProduct]
        have hnon_eq :
            ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              mid (x, r, κ) ω₁ *
                ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                  ω₂.2.1.2 = ⟨c', rem'⟩),
                  supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                    LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
            (supplyIso (fun c => (mid * Nop) * L c) *ᵥ w) ⟨c', ((x, r, κ), rem')⟩ := by
          rw [supplyIso_mul_left]
          have hsub : ∀ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                ω₂.2.1.2 = ⟨c', rem'⟩),
                supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                  LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
              ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                Nop ω₁ ω₂ * (supplyIso L *ᵥ w) ⟨c', (ω₂, rem')⟩ := fun ω₁ => by
            by_cases hcm : (c' : ℕ) < m
            · symm
              refine Finset.sum_bij (fun ω₂ _ => (ω₂.1, (ω₂.2.1, ⟨c', rem'⟩), ω₂.2.2)) ?_ ?_ ?_ ?_
              · intro ω₂ _; simp
              · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext heq.1 (Prod.ext heq.2.1.1 heq.2.2)
              · intro ⟨a, ⟨b1, b2⟩, c⟩ hmem
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                subst hmem; exact ⟨(a, b1, c), Finset.mem_univ _, rfl⟩
              · intro ω₂ _
                rw [hiso w (ω₂.1, (ω₂.2.1, ⟨c', rem'⟩), ω₂.2.2)]
                congr 1
                simp only [supSlotMatrix, Matrix.of_apply, Nop, LAppDerivUVAAux.supNonConsOp,
                  if_neg (not_not.mpr hside), dif_pos hcm, if_true]
            · have hLm : L c' = 0 := hsupp c' (by omega)
              have hzeroR : ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                  Nop ω₁ ω₂ * (supplyIso L *ᵥ w) ⟨c', (ω₂, rem')⟩ = 0 :=
                Finset.sum_eq_zero fun ω₂ _ => by
                  simp [Matrix.mulVec, dotProduct, supplyIso_apply, supplyIsoSector, hLm]
              have hzeroL : ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                    ω₂.2.1.2 = ⟨c', rem'⟩),
                  supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                    LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ = 0 :=
                Finset.sum_eq_zero fun ω₂ hmem => by
                  have hsr := (Finset.mem_filter.mp hmem).2
                  rw [hiso w ω₂]
                  have heq_c : ((supOmegaEquiv P k m).symm ω₂).1 = c' := by
                    simp [supOmegaEquiv, hsr]
                  refine mul_eq_zero_of_right _ ?_
                  rw [Matrix.mulVec, dotProduct]
                  refine Finset.sum_eq_zero fun v _ => ?_
                  have hzero_sec : ∀ (s : Σ c : Fin (m + 1),
                        LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) ×
                          QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m - c)),
                      s.1 = c' → supplyIsoSector L s.1 s.2 v = 0 := by
                    rintro ⟨c1, p1⟩ hc1; dsimp only at hc1; subst hc1; simp [supplyIsoSector, hLm]
                  rw [supplyIso_apply, hzero_sec _ heq_c, zero_mul]
              rw [hzeroL, hzeroR]
          simp_rw [hsub, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω₂ _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω₁ _ => by ring
        have hcons_eq :
            ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              mid (x, r, κ) ω₁ *
                ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                  ω₂.2.1.2 ≠ ⟨c', rem'⟩),
                  supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                    LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
            (supplyIso consPart *ᵥ w) ⟨c', ((x, r, κ), rem')⟩ := by
          by_cases hc0 : 0 < c'.1
          · let c : Fin (m + 1) := ⟨c'.1 - 1, by omega⟩
            have hcm : (c : ℕ) < m := by have := c'.2; dsimp [c]; omega
            have hrem_eq : (2 * m - (c' : ℕ)) + 1 = 2 * m - (c : ℕ) := by
              have := c'.2; dsimp [c]; omega
            have hcc'_eq : (c' : ℕ) = (c'.1 - 1) + 1 := by omega
            have hc_lt_2m : c.1 < 2 * m := by omega
            have hLHS : ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                  mid (x, r, κ) ω₁ *
                    ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                      ω₂.2.1.2 ≠ ⟨c', rem'⟩),
                      supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                        LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
                ∑ uw : TC.Dat k × TC.Dat k,
                  ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                    (mid * Cop uw) (x, r, κ) ω₂ *
                      (supplyIso L *ᵥ w) ⟨c, (ω₂, hrem_eq ▸
                        LAppDerivUVAAux.consPair k (2 * m - c') uw rem')⟩ := by
              have hterm : ∀ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                  ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                    ω₂.2.1.2 ≠ ⟨c', rem'⟩),
                    supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                      LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
                  ∑ uw : TC.Dat k × TC.Dat k,
                    ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                      Cop uw ω₁ ω₂ *
                        (supplyIso L *ᵥ w) ⟨c, (ω₂, hrem_eq ▸
                          LAppDerivUVAAux.consPair k (2 * m - c') uw rem')⟩ := fun ω₁ => by
                let f_emb : (TC.Dat k × TC.Dat k) × LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) →
                    LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) := fun ⟨uw, ω₂⟩ =>
                  (ω₂.1, (ω₂.2.1, ⟨c, hrem_eq ▸
                    LAppDerivUVAAux.consPair k (2 * m - c') uw rem'⟩), ω₂.2.2)
                let S_next := Finset.univ.filter fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                  ∃ uw : TC.Dat k × TC.Dat k,
                    ω₂.2.1.2 = ⟨c, hrem_eq ▸
                      LAppDerivUVAAux.consPair k (2 * m - c') uw rem'⟩
                have hrestrict :
                    ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                      ω₂.2.1.2 ≠ ⟨c', rem'⟩),
                      supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                        LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
                    ∑ ω₂ ∈ S_next,
                      supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                        LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ := by
                  symm
                  refine Finset.sum_subset (fun ω₂ hω₂ => ?_) (fun ω₂ hω₂ hnot => ?_)
                  · simp only [S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hω₂ ⊢
                    obtain ⟨uw, huw⟩ := hω₂
                    rw [huw]; intro heq
                    have := congrArg (fun z => z.1.1) heq
                    dsimp only [c] at this; omega
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₂
                    simp only [S_next, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hnot
                    have hM0 : supSlotMatrix P S p side h₀ θ m j
                        (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ = 0 := by
                      simp only [supSlotMatrix, Matrix.of_apply, if_neg (not_not.mpr hside)]
                      by_cases h1 : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1.1 ∧ ω₂.2.2 j = none ∧
                          Function.update ω₁.2.2 j none = Function.update ω₂.2.2 j none
                      · rw [if_pos h1]
                        by_cases hc : (ω₂.2.1.2.1 : ℕ) < m
                        · rw [dif_pos hc, if_neg (Ne.symm hω₂)]
                          by_cases hnext : (⟨c', rem'⟩ : SupRem k m) =
                              ⟨⟨ω₂.2.1.2.1.1 + 1, by omega⟩,
                                (by omega : 2 * m - (ω₂.2.1.2.1 : ℕ) - 1 = 2 * m - (ω₂.2.1.2.1.1 + 1)) ▸
                                  (splitFirstEquiv k (2 * m - ω₂.2.1.2.1) (by omega) ω₂.2.1.2.2).2⟩
                          · obtain ⟨hcs, hs2⟩ := (LAppDerivUVAAux.nextSupRem_eq_iff k m ω₂.2.1.2 hc c' rem').mp hnext
                            have hc_eq : ω₂.2.1.2.1 = c := Fin.ext (by dsimp [c]; omega)
                            exfalso
                            refine hnot (splitFirstEquiv k (2 * m - ω₂.2.1.2.1) (by omega) ω₂.2.1.2.2).1 ?_
                            exact Sigma.ext hc_eq (by
                              set uw0 := (splitFirstEquiv k (2 * m - ω₂.2.1.2.1) (by omega) ω₂.2.1.2.2).1
                              have hgen : ∀ (a b : Fin (m + 1)) (hab : a = b)
                                  (ha : (2 * m - c') + 1 = 2 * m - a)
                                  (hb : (2 * m - c') + 1 = 2 * m - b),
                                  HEq (ha ▸ LAppDerivUVAAux.consPair k (2 * m - c') uw0 rem')
                                      (hb ▸ LAppDerivUVAAux.consPair k (2 * m - c') uw0 rem') := by
                                rintro _ _ rfl _ _; rfl
                              rw [hs2]; exact hgen ω₂.2.1.2.1 c hc_eq _ _)
                          · rw [if_neg hnext]
                        · rw [dif_neg hc, if_neg (Ne.symm hω₂)]
                      · rw [if_neg h1]
                    rw [hM0, zero_mul]
                rw [hrestrict]; symm
                rw [← Fintype.sum_prod_type (f := fun q : (TC.Dat k × TC.Dat k) × LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) =>
                  Cop q.1 ω₁ q.2 * (supplyIso L *ᵥ w) ⟨c, (q.2, hrem_eq ▸ LAppDerivUVAAux.consPair k (2 * m - c') q.1 rem')⟩)]
                refine Finset.sum_bij (fun q _ => f_emb q) ?_ ?_ ?_ ?_
                · intro ⟨uw, ω₂⟩ _
                  simp only [f_emb, S_next, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨uw, rfl⟩
                · intro ⟨uw₁, ωa⟩ _ ⟨uw₂, ωb⟩ _ heq
                  simp only [f_emb, Prod.mk.injEq] at heq
                  have hrem : hrem_eq ▸
                      LAppDerivUVAAux.consPair k (2 * m - c') uw₁ rem' =
                      hrem_eq ▸
                      LAppDerivUVAAux.consPair k (2 * m - c') uw₂ rem' :=
                    eq_of_heq (Sigma.mk.inj heq.2.1.2).2
                  have hsp1 := (LAppDerivUVAAux.splitFirstEquiv_consPair k (2 * m - c) (2 * m - c')
                    (by omega) (by omega) uw₁ rem').1
                  have hsp2 := (LAppDerivUVAAux.splitFirstEquiv_consPair k (2 * m - c) (2 * m - c')
                    (by omega) (by omega) uw₂ rem').1
                  have huw : uw₁ = uw₂ := by rw [← hsp1, hrem, hsp2]
                  exact Prod.ext huw (Prod.ext heq.1 (Prod.ext heq.2.1.1 heq.2.2))
                · intro ⟨a, ⟨b1, b2⟩, e⟩ hmem
                  simp only [S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                  obtain ⟨uw, huw⟩ := hmem
                  refine ⟨(uw, (a, b1, e)), Finset.mem_univ _, ?_⟩
                  dsimp only [f_emb] at huw ⊢
                  rw [huw]
                · intro ⟨uw, ω₂⟩ _
                  rw [hiso w (f_emb (uw, ω₂))]
                  simp only [f_emb, supOmegaEquiv, Equiv.coe_fn_symm_mk]
                  congr 1
                  have hsp := LAppDerivUVAAux.splitFirstEquiv_consPair k (2 * m - c) (2 * m - c')
                    (by omega) (by omega) uw rem'
                  have hne_sr : (⟨c', rem'⟩ : SupRem k m) ≠
                      ⟨c, hrem_eq ▸
                        LAppDerivUVAAux.consPair k (2 * m - c') uw rem'⟩ := fun h => by
                    have := congrArg (fun z => z.1.1) h; dsimp [c] at this; omega
                  have htarget : (⟨c', rem'⟩ : SupRem k m) =
                      ⟨⟨c.1 + 1, by omega⟩,
                        (by omega : 2 * m - (c : ℕ) - 1 = 2 * m - (c.1 + 1)) ▸
                          (splitFirstEquiv k (2 * m - c) (by omega)
                            (hrem_eq ▸
                              LAppDerivUVAAux.consPair k (2 * m - c') uw rem')).2⟩ := by
                    refine (LAppDerivUVAAux.nextSupRem_eq_iff k m
                      ⟨c, hrem_eq ▸ LAppDerivUVAAux.consPair k (2 * m - c') uw rem'⟩
                      (by omega) c' rem').2 ⟨by dsimp [c]; omega, ?_⟩
                    rw [hsp.1]
                  simp only [supSlotMatrix, Matrix.of_apply, if_neg (not_not.mpr hside),
                    dif_pos hcm, if_neg hne_sr, if_pos htarget, hsp.1, Cop,
                    LAppDerivUVAAux.supConsOp]
              simp_rw [hterm, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun uw _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω₂ _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω₁ _ => by ring
            have hRHS : (supplyIso consPart *ᵥ w) ⟨c', ((x, r, κ), rem')⟩ =
                ∑ uw : TC.Dat k × TC.Dat k,
                  ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                    (mid * Cop uw) (x, r, κ) ω₂ *
                      (supplyIso L *ᵥ w) ⟨c, (ω₂, hrem_eq ▸
                        LAppDerivUVAAux.consPair k (2 * m - c') uw rem')⟩ := by
              rw [Matrix.mulVec, dotProduct]
              simp only [supplyIso_apply, supplyIsoSector, Matrix.of_apply, consPart, dif_pos hc0]
              have heq_u : ∀ (v : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m)),
                  unusedPairs c' v = rem' →
                  let uw := QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m) v ⟨c.1, hc_lt_2m⟩
                  unusedPairs c v = hrem_eq ▸
                    LAppDerivUVAAux.consPair k (2 * m - c') uw rem' ∧
                  LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1)
                    (hcc'_eq ▸ usedPairs c' v) =
                    (usedPairs c v, uw) := fun v hv => by
                dsimp only
                constructor
                · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c)).injective
                  funext i
                  have hcast : ∀ (a b : ℕ) (hab : a = b) (q : QIT.TensorPower (TC.Dat k × TC.Dat k) a) (idx : Fin b),
                      QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) b (hab ▸ q) idx =
                      QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) a q (idx.cast hab.symm) := by
                    intro a b hab q idx; subst hab; rfl
                  rw [hcast ((2 * m - (c' : ℕ)) + 1) (2 * m - (c : ℕ)) hrem_eq _ i]
                  simp only [unusedPairs, LAppDerivUVAAux.consPair, Equiv.apply_symm_apply, Fin.val_cast]
                  split_ifs with hi
                  · exact congrArg _ (Fin.ext (by dsimp [c]; omega))
                  · have := congrFun (congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c')) hv)
                      ⟨i.1 - 1, by have := i.2; dsimp [c] at *; omega⟩
                    simp only [unusedPairs, Equiv.apply_symm_apply] at this
                    rw [← this]; exact congrArg _ (Fin.ext (by dsimp [c]; omega))
                · apply Prod.ext
                  · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) c).injective
                    funext i
                    have hcast : ∀ (a b : ℕ) (hab : a = b) (q : QIT.TensorPower (TC.Dat k × TC.Dat k) a) (idx : Fin b),
                        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) b (hab ▸ q) idx =
                        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) a q (idx.cast hab.symm) := by
                      intro a b hab q idx; subst hab; rfl
                    simp only [LAppDerivUVAAux.splitLastPairEquiv, usedPairs, Equiv.coe_fn_mk]
                    rw [Equiv.apply_symm_apply, hcast (c' : ℕ) ((c'.1 - 1) + 1) hcc'_eq _ _]
                    simp only [Equiv.apply_symm_apply, Fin.val_cast]
                  · have hcast : ∀ (a b : ℕ) (hab : a = b) (q : QIT.TensorPower (TC.Dat k × TC.Dat k) a) (idx : Fin b),
                        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) b (hab ▸ q) idx =
                        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) a q (idx.cast hab.symm) := by
                      intro a b hab q idx; subst hab; rfl
                    simp only [LAppDerivUVAAux.splitLastPairEquiv, usedPairs, Equiv.coe_fn_mk]
                    rw [hcast (c' : ℕ) ((c'.1 - 1) + 1) hcc'_eq _ _]
                    simp only [Equiv.apply_symm_apply, Fin.val_cast]
                    rfl
              have hiff_rem : ∀ (uw : TC.Dat k × TC.Dat k)
                  (v : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m)),
                  unusedPairs c v = hrem_eq ▸
                    LAppDerivUVAAux.consPair k (2 * m - c') uw rem' ↔
                  unusedPairs c' v = rem' ∧
                    QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m) v ⟨c.1, hc_lt_2m⟩ = uw := by
                intro uw v; constructor
                · intro h
                  have hcast : ∀ (a b : ℕ) (hab : a = b) (q : QIT.TensorPower (TC.Dat k × TC.Dat k) a) (idx : Fin b),
                      QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) b (hab ▸ q) idx =
                      QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) a q (idx.cast hab.symm) := by
                    intro a b hab q idx; subst hab; rfl
                  constructor
                  · apply (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c')).injective
                    funext i
                    have hi := congrFun (congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c)) h)
                      ⟨i.1 + 1, by have := i.2; omega⟩
                    rw [hcast ((2 * m - (c' : ℕ)) + 1) (2 * m - (c : ℕ)) hrem_eq _ _] at hi
                    simp only [unusedPairs, LAppDerivUVAAux.consPair, Equiv.apply_symm_apply,
                      Fin.val_cast, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hi ⊢
                    rw [← hi]; exact congrArg _ (Fin.ext (by dsimp [c]; omega))
                  · have h0 := congrFun (congrArg (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m - c)) h)
                      ⟨0, by omega⟩
                    rw [hcast ((2 * m - (c' : ℕ)) + 1) (2 * m - (c : ℕ)) hrem_eq _ _] at h0
                    simpa [unusedPairs, LAppDerivUVAAux.consPair, Equiv.apply_symm_apply] using h0
                · rintro ⟨hr, huw⟩
                  rw [← huw]; exact (heq_u v hr).1
              symm
              calc ∑ uw : TC.Dat k × TC.Dat k, ∑ ω₂,
                    (mid * Cop uw) (x, r, κ) ω₂ *
                      (supplyIso L *ᵥ w) ⟨c, (ω₂, hrem_eq ▸
                        LAppDerivUVAAux.consPair k (2 * m - c') uw rem')⟩
                  = ∑ uw : TC.Dat k × TC.Dat k, ∑ v : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m),
                      (if unusedPairs c' v = rem' ∧
                          QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m) v ⟨c.1, hc_lt_2m⟩ = uw
                       then ((mid * Cop uw) * L c) (x, r, κ) (usedPairs c v) * w v else 0) := by
                    refine Finset.sum_congr rfl fun uw _ => ?_
                    simp only [Matrix.mulVec, dotProduct, supplyIso_apply, supplyIsoSector,
                      Matrix.of_apply, hiff_rem uw, Finset.mul_sum]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    by_cases hv : unusedPairs c' v = rem' ∧
                        QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m) v ⟨c.1, hc_lt_2m⟩ = uw
                    · simp only [if_pos hv, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
                    · simp [hv]
                _ = ∑ v : QIT.TensorPower (TC.Dat k × TC.Dat k) (2 * m),
                      (if unusedPairs c' v = rem' then
                        ((mid * Cop (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1)
                            (hcc'_eq ▸ usedPairs c' v)).2) * L c)
                          (x, r, κ)
                          (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1)
                            (hcc'_eq ▸ usedPairs c' v)).1 * w v
                       else 0) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    by_cases hv : unusedPairs c' v = rem'
                    · rw [if_pos hv, Finset.sum_eq_single
                        (QIT.tensorPowerEquiv (a := TC.Dat k × TC.Dat k) (2 * m) v ⟨c.1, hc_lt_2m⟩)]
                      · simp only [hv, and_self, if_true]
                        rw [(heq_u v hv).2]
                      · intro uw _ hne; simp [hne.symm]
                      · intro hm'; exact absurd (Finset.mem_univ _) hm'
                    · rw [if_neg hv]; exact Finset.sum_eq_zero fun uw _ => by simp [hv]
                _ = _ := by
                    refine Finset.sum_congr rfl fun v _ => by
                      show (if unusedPairs c' v = rem' then _ else 0) = _
                      by_cases h : unusedPairs c' v = rem'
                      · simp only [h, if_true]
                        rfl
                      · simp only [h, if_false, zero_mul]
            rw [hLHS, hRHS]
          · have hc'0 : c'.1 = 0 := by omega
            have hzeroL : ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                mid (x, r, κ) ω₁ *
                  ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                    ω₂.2.1.2 ≠ ⟨c', rem'⟩),
                    supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                      LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ = 0 :=
              Finset.sum_eq_zero fun ω₁ _ => mul_eq_zero_of_right _ <|
                Finset.sum_eq_zero fun ω₂ hmem => by
                  have hne := (Finset.mem_filter.mp hmem).2
                  have hM0 : supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ = 0 := by
                    simp only [supSlotMatrix, Matrix.of_apply, if_neg (not_not.mpr hside)]
                    by_cases h1 : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1.1 ∧ ω₂.2.2 j = none ∧
                        Function.update ω₁.2.2 j none = Function.update ω₂.2.2 j none
                    · rw [if_pos h1]
                      by_cases hc : (ω₂.2.1.2.1 : ℕ) < m
                      · rw [dif_pos hc, if_neg (Ne.symm hne), if_neg]
                        intro hnext
                        have hval : c'.1 = ω₂.2.1.2.1.1 + 1 := congrArg (fun z => z.1.1) hnext
                        omega
                      · rw [dif_neg hc, if_neg (Ne.symm hne)]
                    · rw [if_neg h1]
                  rw [hM0, zero_mul]
            have hzeroR : (supplyIso consPart *ᵥ w) ⟨c', ((x, r, κ), rem')⟩ = 0 := by
              rw [Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun v _ => ?_
              rw [supplyIso_apply, supplyIsoSector]
              dsimp only [consPart]
              rw [dif_neg hc0]; simp
            rw [hzeroL, hzeroR]
        -- Combine non-consuming and consuming parts.
        have hsplit_sum :
            ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              mid (x, r, κ) ω₁ *
                ∑ ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
                  supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, ⟨c', rem'⟩), ω₁.2.2) ω₂ *
                    LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
            (supplyIso (fun c => (mid * Nop) * L c) *ᵥ w) ⟨c', ((x, r, κ), rem')⟩ +
            (supplyIso consPart *ᵥ w) ⟨c', ((x, r, κ), rem')⟩ := by
          rw [← hnon_eq, ← hcons_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω₁ _ => ?_
          rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
        rw [hsplit_sum]
        simp only [supOmegaEquiv, Equiv.coe_fn_symm_mk, Matrix.mulVec, dotProduct,
          supplyIso_apply, supplyIsoSector, Matrix.of_apply, L', Matrix.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      · intro U
        funext ω'
        have hU_eq : ∀ c' : Fin (m + 1),
            (consPart c' *ᵥ tpVec (supplyPair (U : CMatrix (TC.Dat k))) c') ω' =
              if hc0 : 0 < c'.1 then
                ((mid * ∑ uw : TC.Dat k × TC.Dat k, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw) *ᵥ
                  supplyHistPart L ⟨c'.1 - 1, by omega⟩ (U : CMatrix (TC.Dat k))) ω'
              else 0 := fun c' => by
          by_cases hc0 : 0 < c'.1
          · rw [dif_pos hc0]
            simp only [consPart, dif_pos hc0, Matrix.mulVec, dotProduct, Matrix.of_apply]
            have hheq : (c' : ℕ) = (c'.1 - 1) + 1 := by omega
            have htp : ∀ (a b : ℕ) (hab : a = b) (p : QIT.TensorPower (TC.Dat k × TC.Dat k) a),
                tpVec (supplyPair (U : CMatrix (TC.Dat k))) b (hab ▸ p) =
                tpVec (supplyPair (U : CMatrix (TC.Dat k))) a p := by
              intro a b hab p; subst hab; rfl
            calc ∑ q : QIT.TensorPower (TC.Dat k × TC.Dat k) c',
                  ((mid * Cop (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1) (hheq ▸ q)).2) *
                    L ⟨c'.1 - 1, by omega⟩) ω'
                    (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1) (hheq ▸ q)).1 *
                  tpVec (supplyPair (U : CMatrix (TC.Dat k))) c' q
                = ∑ q : QIT.TensorPower (TC.Dat k × TC.Dat k) ((c'.1 - 1) + 1),
                    ((mid * Cop (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1) q).2) *
                      L ⟨c'.1 - 1, by omega⟩) ω'
                      (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1) q).1 *
                    tpVec (supplyPair (U : CMatrix (TC.Dat k))) ((c'.1 - 1) + 1) q := by
                  have hsum_cast : ∀ (a b : ℕ) (h : a = b)
                      (f : QIT.TensorPower (TC.Dat k × TC.Dat k) b → ℂ),
                      ∑ q : QIT.TensorPower (TC.Dat k × TC.Dat k) a,
                        f (h ▸ q) * tpVec (supplyPair (U : CMatrix (TC.Dat k))) a q =
                      ∑ q : QIT.TensorPower (TC.Dat k × TC.Dat k) b,
                        f q * tpVec (supplyPair (U : CMatrix (TC.Dat k))) b q := by
                    rintro _ _ rfl _; rfl
                  exact hsum_cast c' ((c'.1 - 1) + 1) hheq (fun q =>
                    ((mid * Cop (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1) q).2) *
                      L ⟨c'.1 - 1, by omega⟩) ω'
                      (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1) q).1)
              _ = ∑ p : QIT.TensorPower (TC.Dat k × TC.Dat k) (c'.1 - 1) × (TC.Dat k × TC.Dat k),
                    ((mid * Cop p.2) * L ⟨c'.1 - 1, by omega⟩) ω' p.1 *
                    (tpVec (supplyPair (U : CMatrix (TC.Dat k))) (c'.1 - 1) p.1 *
                      supplyPair (U : CMatrix (TC.Dat k)) p.2) := by
                  rw [← Equiv.sum_comp (LAppDerivUVAAux.splitLastPairEquiv k (c'.1 - 1)).symm]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Equiv.apply_symm_apply]
                  congr 1
                  exact LAppDerivUVAAux.tpVec_snocPair (supplyPair (U : CMatrix (TC.Dat k))) p.1 p.2 rfl
              _ = _ := by
                  rw [Fintype.sum_prod_type, Finset.sum_comm]
                  dsimp only [supplyHistPart]
                  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
                    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                  calc ∑ uw : TC.Dat k × TC.Dat k, ∑ u : QIT.TensorPower (TC.Dat k × TC.Dat k) (c'.1 - 1),
                        (∑ ω₂, (mid * Cop uw) ω' ω₂ * L ⟨c'.1 - 1, by omega⟩ ω₂ u) *
                          (tpVec (supplyPair (U : CMatrix (TC.Dat k))) (c'.1 - 1) u *
                            supplyPair (U : CMatrix (TC.Dat k)) uw)
                      = ∑ ω₂, ∑ uw : TC.Dat k × TC.Dat k, ∑ u : QIT.TensorPower (TC.Dat k × TC.Dat k) (c'.1 - 1),
                          ((mid * Cop uw) ω' ω₂ * supplyPair (U : CMatrix (TC.Dat k)) uw) *
                            (L ⟨c'.1 - 1, by omega⟩ ω₂ u *
                              tpVec (supplyPair (U : CMatrix (TC.Dat k))) (c'.1 - 1) u) := by
                        simp_rw [Finset.sum_mul]
                        calc ∑ uw, ∑ u, ∑ ω₂, _
                            = ∑ uw, ∑ ω₂, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                          _ = ∑ ω₂, ∑ uw, ∑ u, _ := Finset.sum_comm
                          _ = _ := Finset.sum_congr rfl fun ω₂ _ => Finset.sum_congr rfl fun uw _ =>
                              Finset.sum_congr rfl fun u _ => by ring
                    _ = _ := by
                        refine Finset.sum_congr rfl fun ω₂ _ => ?_
                        calc ∑ uw, ∑ u, ((mid * Cop uw) ω' ω₂ * supplyPair (U : CMatrix (TC.Dat k)) uw) *
                              (L ⟨c'.1 - 1, by omega⟩ ω₂ u *
                                tpVec (supplyPair (U : CMatrix (TC.Dat k))) (c'.1 - 1) u)
                            = (∑ uw, (mid * Cop uw) ω' ω₂ * supplyPair (U : CMatrix (TC.Dat k)) uw) *
                                ∑ u, L ⟨c'.1 - 1, by omega⟩ ω₂ u *
                                  tpVec (supplyPair (U : CMatrix (TC.Dat k))) (c'.1 - 1) u := by
                                simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
                          _ = _ := by
                                congr 1
                                simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
                                rw [Finset.sum_comm]
                                refine Finset.sum_congr rfl fun ω₁ _ =>
                                  Finset.sum_congr rfl fun uw _ => by ring
          · simp only [consPart, dif_neg hc0, Matrix.zero_mulVec, Pi.zero_apply]
        simp only [supplyHist, Finset.sum_apply, supplyHistPart, L', Matrix.add_mulVec,
          Pi.add_apply, Finset.sum_add_distrib, hU_eq]
        have hsum_c : (∑ c' : Fin (m + 1), if hc0 : 0 < c'.1 then
              ((mid * ∑ uw : TC.Dat k × TC.Dat k, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw) *ᵥ
                supplyHistPart L ⟨c'.1 - 1, by omega⟩ (U : CMatrix (TC.Dat k))) ω' else 0) =
            ∑ c : Fin (m + 1),
              ((mid * ∑ uw : TC.Dat k × TC.Dat k, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw) *ᵥ
                supplyHistPart L c (U : CMatrix (TC.Dat k))) ω' := by
          let g (c : Fin (m + 1)) :=
            ((mid * ∑ uw : TC.Dat k × TC.Dat k, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw) *ᵥ
              supplyHistPart L c (U : CMatrix (TC.Dat k))) ω'
          calc ∑ c' : Fin (m + 1), (if hc0 : 0 < c'.1 then g ⟨c'.1 - 1, by omega⟩ else 0)
              = ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => (c : ℕ) < m), g c := by
                rw [show (∑ c' : Fin (m + 1), if hc0 : 0 < c'.1 then g ⟨c'.1 - 1, by omega⟩ else 0) =
                    ∑ c' ∈ Finset.univ.filter (fun c' : Fin (m + 1) => 0 < c'.1),
                      g ⟨c'.1 - 1, by omega⟩ by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c' _ => by split_ifs <;> rfl]
                refine Finset.sum_bij (fun c' hc' => ⟨c'.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
                · intro c' hc'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢; omega
                · intro c₁ h1 c₂ h2 heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
                · intro c hc
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                  exact ⟨⟨c.1 + 1, by omega⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos c.1⟩,
                    Fin.ext (by dsimp)⟩
                · intro c' _; rfl
            _ = ∑ c : Fin (m + 1), g c := by
                refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
                have hLc : L c = 0 := hsupp c (by omega)
                simp [g, supplyHistPart, hLc]
        dsimp only [supplyHistPart] at hsum_c
        rw [hsum_c, ← Finset.sum_add_distrib]
        have hcomb := LAppDerivUVAAux.supNonConsOp_add_sum_supConsOp P S p side h₀ θ U hside
        have hstep := congrFun (hhist U)
        cases side
        · simp only [↓reduceIte] at hcomb ⊢
          rw [LC.history, LC.historyWith_succ P _ _ ht]
          have : ∑ c : Fin (m + 1),
              (((mid * Nop) * L c) *ᵥ tpVec (supplyPair (U : CMatrix (TC.Dat k))) c +
               (mid * ∑ uw, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw) *ᵥ
                 (L c *ᵥ tpVec (supplyPair (U : CMatrix (TC.Dat k))) c)) ω' =
              ((mid * (Nop + ∑ uw, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw)) *ᵥ
                supplyHist L (U : CMatrix (TC.Dat k))) ω' := by
            simp only [supplyHist, supplyHistPart, Matrix.mulVec_sum, Finset.sum_apply,
              Matrix.mul_add, Matrix.add_mul, Pi.add_apply, Matrix.mulVec_mulVec]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Matrix.add_mulVec, Pi.add_apply]
          simp_rw [← Pi.add_apply]
          rw [this, hcomb, hhist U]
          simp only [if_true, LC.history, Matrix.mulVec_mulVec]
          exact congrArg (fun q : Fin P.L =>
            ((LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) q *
              LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ) q) *ᵥ
              LC.historyWith P (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ)) ψ t) ω')
            (Fin.ext rfl)
        · simp only [Bool.true_eq_false, ↓reduceIte] at hcomb ⊢
          rw [LC.history, LC.historyWith_succ P _ _ ht]
          have : ∑ c : Fin (m + 1),
              (((mid * Nop) * L c) *ᵥ tpVec (supplyPair (U : CMatrix (TC.Dat k))) c +
               (mid * ∑ uw, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw) *ᵥ
                 (L c *ᵥ tpVec (supplyPair (U : CMatrix (TC.Dat k))) c)) ω' =
              ((mid * (Nop + ∑ uw, supplyPair (U : CMatrix (TC.Dat k)) uw • Cop uw)) *ᵥ
                supplyHist L (U : CMatrix (TC.Dat k))) ω' := by
            simp only [supplyHist, supplyHistPart, Matrix.mulVec_sum, Finset.sum_apply,
              Matrix.mul_add, Matrix.add_mul, Pi.add_apply, Matrix.mulVec_mulVec]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Matrix.add_mulVec, Pi.add_apply]
          simp_rw [← Pi.add_apply]
          rw [this, hcomb, hhist U]
          simp only [Bool.true_eq_false, if_false, LC.history, Matrix.mulVec_mulVec]
          exact congrArg (fun q : Fin P.L =>
            ((LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) q *
              LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ U)) q) *ᵥ
              LC.historyWith P (LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ U))) ψ t) ω')
            (Fin.ext rfl)
    · -- Case 1: `P.pattern j ≠ side`.
      let slot : CMatrix (LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
        LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) j
      let L' (c_cnt : Fin (m + 1)) := (mid * slot) * L c_cnt
      refine ⟨L', ?_, ?_, ?_⟩
      · intro c_cnt hc'
        have hcnt_eq : countSideBefore P side (t + 1) = countSideBefore P side t := by
          unfold countSideBefore; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hi, hlt⟩
            refine ⟨hi, ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
            · exact h
            · exact absurd ((Fin.ext h : i = j) ▸ hi) hside
          · rintro ⟨hi, hlt⟩; exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
        rw [hcnt_eq] at hc'
        dsimp only [L']; rw [hsupp c_cnt hc', Matrix.mul_zero]
      · intro w ω
        rcases ω with ⟨x, ⟨r, sr⟩, κ⟩
        rw [LC.historyWith_succ P _ _ ht, hmid_sup]
        simp only [supOmegaEquiv, Equiv.coe_fn_symm_mk]
        rw [supplyIso_mul_left]
        have hstep_slot : ∀ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            ∑ ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
              supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, sr), ω₁.2.2) ω₂ *
                LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ =
            ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
              slot ω₁ ω₂ * (supplyIso L *ᵥ w) ⟨sr.1, (ω₂, sr.2)⟩ := fun ω₁ => by
          calc ∑ ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k),
                supSlotMatrix P S p side h₀ θ m j (ω₁.1, (ω₁.2.1, sr), ω₁.2.2) ω₂ *
                  LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂
              = ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) =>
                  ω₂.2.1.2 = sr),
                  slot ω₁ (ω₂.1, ω₂.2.1.1, ω₂.2.2) *
                    LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t ω₂ := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun ω₂ _ => ?_
                simp only [supSlotMatrix, Matrix.of_apply, if_pos hside]
                by_cases hsr : ω₂.2.1.2 = sr
                · rw [if_pos hsr]
                  have hcond_iff : (ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1.1 ∧ ω₂.2.2 j = none ∧
                        Function.update ω₁.2.2 j none = Function.update ω₂.2.2 j none) ↔
                      (ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1.1 ∧ Function.update ω₁.2.2 j none = ω₂.2.2) := by
                    constructor
                    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, h2, ?_⟩
                      rw [h4]; funext i; by_cases hi : i = j
                      · subst hi; simp [h3]
                      · simp [hi]
                    · rintro ⟨h1, h2, h3⟩
                      have hnone : ω₂.2.2 j = none := by rw [← h3]; simp
                      refine ⟨h1, h2, hnone, ?_⟩
                      rw [h3]; funext i; by_cases hi : i = j
                      · subst hi; simp [hnone]
                      · simp [hi]
                  by_cases hc : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1.1 ∧ ω₂.2.2 j = none ∧
                      Function.update ω₁.2.2 j none = Function.update ω₂.2.2 j none
                  · rw [if_pos hc, if_pos hsr.symm]
                  · rw [if_neg hc]; dsimp only [slot]
                    rw [LC.slotOp_apply, if_neg (mt hcond_iff.mpr hc), zero_mul]
                · rw [if_neg hsr]
                  by_cases hc : ω₁.1.2 = ω₂.1.2 ∧ ω₁.2.1 = ω₂.2.1.1 ∧ ω₂.2.2 j = none ∧
                      Function.update ω₁.2.2 j none = Function.update ω₂.2.2 j none
                  · rw [if_pos hc, if_neg (Ne.symm hsr), zero_mul]
                  · rw [if_neg hc, zero_mul]
            _ = ∑ ω₂ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
                  slot ω₁ ω₂ * (supplyIso L *ᵥ w) ⟨sr.1, (ω₂, sr.2)⟩ := by
                symm
                refine Finset.sum_bij (fun ω₂ _ => (ω₂.1, (ω₂.2.1, sr), ω₂.2.2)) ?_ ?_ ?_ ?_
                · intro ω₂ _; simp
                · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
                  simp only [Prod.mk.injEq] at heq
                  exact Prod.ext heq.1 (Prod.ext heq.2.1.1 heq.2.2)
                · intro ⟨a, ⟨b1, b2⟩, c⟩ hmem
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                  subst hmem; exact ⟨(a, b1, c), Finset.mem_univ _, rfl⟩
                · intro ω₂ _
                  rw [hiso w (ω₂.1, (ω₂.2.1, sr), ω₂.2.2)]
                  simp [supOmegaEquiv]
        have hsum_step : ∑ ω₁ : LC.Omega P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
            mid (x, r, κ) ω₁ *
              (supSlotMatrix P S p side h₀ θ m j *ᵥ
                LC.historyWith P (supSlotMatrix P S p side h₀ θ m) (supInitVec m ψ w) t)
                (ω₁.1, (ω₁.2.1, sr), ω₁.2.2) =
            ∑ ω₁, mid (x, r, κ) ω₁ * ∑ ω₂, slot ω₁ ω₂ * (supplyIso L *ᵥ w) ⟨sr.1, (ω₂, sr.2)⟩ :=
          Finset.sum_congr rfl fun ω₁ _ => by rw [Matrix.mulVec, dotProduct, hstep_slot ω₁]
        rw [hsum_step]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω₁ _ => by ring
      · intro U
        funext ω
        have hslot_eq : slot =
            if side = false then
              LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U)) (LC.boxB2 S θ) j
            else
              LC.slotOp P (LC.Ref k) (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S (setThetaV θ h₀ U)) j := by
          ext ω₁ ω₂
          cases side
          · have hpt : P.pattern j = true := by cases h : P.pattern j; exact absurd h hside; rfl
            have hsk : ∀ l, P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j l =
                P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 (setThetaU θ h₀ U))) (TC.krausOf (LC.boxB2 S θ)) j l :=
              fun l => by cases l <;> simp [TC.Protocol.slotKraus, hpt]
            simp only [slot, ↓reduceIte, LC.slotOp_apply]
            split_ifs
            · cases ω₁.2.2 j <;> simp [hsk]
            · rfl
          · have hpf : P.pattern j = false := by cases h : P.pattern j; rfl; exact absurd h hside
            have hsk : ∀ l, P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ)) j l =
                P.slotKraus (TC.krausOf (LC.boxA2 S p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S (setThetaV θ h₀ U))) j l :=
              fun l => by cases l <;> simp [TC.Protocol.slotKraus, hpf]
            simp only [slot, Bool.true_eq_false, ↓reduceIte, LC.slotOp_apply]
            split_ifs
            · cases ω₁.2.2 j <;> simp [hsk]
            · rfl
        have hsum_L : supplyHist L' (U : CMatrix (TC.Dat k)) =
            (mid * slot) *ᵥ supplyHist L (U : CMatrix (TC.Dat k)) := by
          simp only [supplyHist, supplyHistPart, L', Matrix.mulVec_sum, Matrix.mulVec_mulVec]
        rw [hsum_L, hhist U, hslot_eq]
        cases side <;>
          (simp only [↓reduceIte, Bool.true_eq_false, LC.history, LC.historyWith_succ P _ _ ht,
             mid, Matrix.mulVec_mulVec]
           exact congrArg (fun q : Fin P.L =>
             ((LC.midOp P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) q *
               LC.slotOp P (LC.Ref k) _ _ q) *ᵥ _) ω) (Fin.ext rfl))

end SupplyProps

end SupplyModel

end

end Indefinite.LApp
