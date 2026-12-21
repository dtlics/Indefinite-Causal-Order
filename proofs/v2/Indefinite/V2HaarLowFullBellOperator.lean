import Indefinite.V2HaarLowFull

/-!
# The Bell expression on the wrapped output space

`liftLowBell` selects path zero and acts on the data, reference and
record registers. Both returned controls are retained. Every slot
ancilla is a spectator. The final equality is an operator identity
for arbitrary input coefficients, before taking any expectation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.V2

open LApp

noncomputable section

variable {k D : ℕ} (S : TC.Sectors k D) (P : Protocol D)

/-- The actual output space, including the ancilla in the two slot labels. -/
abbrev WrappedLowOut (P : Protocol D) (k : ℕ) (A : Type) :=
  LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (TC.Dat k) × A) (LC.Lab1 k (TC.Dat k) × A)

/-- The projector on path zero times a Bell-layout matrix, extended by
the identity on the returned control and all slot ancillas. -/
def liftLowBell {A : Type} [DecidableEq A] (M : CMatrix (PsiCfg P k (TC.Dat k))) :
    CMatrix (WrappedLowOut P k A) :=
  Matrix.of fun x y =>
    match S.e x.1.1.2, S.e y.1.1.2 with
    | .inl (p, h, u), .inl (q, g, v) =>
      if (TC.Path.zero = p ∧ TC.Path.zero = q) ∧ x.1.1.1 = y.1.1.1 ∧ ancEnv x.2.2 = ancEnv y.2.2 then
        M (((u, h), x.1.2), x.2.1, projEnv x.2.2) (((v, g), y.1.2), y.2.1, projEnv y.2.2)
      else 0
    | _, _ => 0

theorem liftLowBell_sum {A ι : Type} [DecidableEq A] [Fintype ι]
    (M : ι → CMatrix (PsiCfg P k (TC.Dat k))) :
    liftLowBell S P (A := A) (∑ i, M i) = ∑ i, liftLowBell S P (M i) := by
  ext x y
  rcases hx : S.e x.1.1.2 with ⟨p, h, u⟩ | i <;>
    rcases hy : S.e y.1.1.2 with ⟨q, g, v⟩ | j <;>
    simp only [liftLowBell, Matrix.of_apply, Matrix.sum_apply, hx, hy, Finset.sum_const_zero]
  split_ifs <;> simp

private theorem indicator_eq (p c a h z : Prop) [Decidable p] [Decidable c]
    [Decidable a] [Decidable h] [Decidable z] (x y : ℂ) :
    (if p ∧ c ∧ a then (if h ∧ z then x * y else 0) else 0) =
    (if c ∧ z then (if p then 1 else 0) * ((if h then 1 else 0) * x) *
      (if a then y else 0) else 0) := by
  by_cases hp : p <;> by_cases hc : c <;> by_cases ha : a <;>
    by_cases hh : h <;> by_cases hz : z <;> simp only [hp, hc, ha, hh, hz,
      and_true, and_false, if_true, if_false,
      mul_zero, zero_mul, one_mul]

namespace BellTransfer

/-- Entrywise formula for `(psiRegs P k κ).op1 .out A`. -/
private theorem psiRegs_op1_out_apply {D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) {k : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : CMatrix (TC.Dat k))
    (ω₁ ω₂ : PsiCfg P k κ) :
    (psiRegs P k κ).op1 .out A ω₁ ω₂ =
      if ω₁.1.1.2 = ω₂.1.1.2 ∧ ω₁.1.2 = ω₂.1.2 ∧ ω₁.2 = ω₂.2 then
        A ω₁.1.1.1 ω₂.1.1.1
      else 0 := by
  rcases ω₁ with ⟨⟨⟨d₁, h₁⟩, z₁⟩, q₁⟩
  rcases ω₂ with ⟨⟨⟨d₂, h₂⟩, z₂⟩, q₂⟩
  have hlaw := (psiRegs P k κ).lawful .out
  rw [TC.Regs.op1, TC.Lens.op_apply]
  have hget : ∀ (d : TC.Dat k) (h : Fin 2) (z : P.Junk) (q : LC.Ref k × LowEnv P k κ),
      ((psiRegs P k κ).lens .out).get (((d, h), z), q) = some d := fun _ _ _ _ => rfl
  have hset : ∀ (d d' : TC.Dat k) (h : Fin 2) (z : P.Junk) (q : LC.Ref k × LowEnv P k κ),
      ((psiRegs P k κ).lens .out).set (((d, h), z), q) d' = (((d', h), z), q) :=
    fun _ _ _ _ _ => rfl
  by_cases hh : h₁ = h₂ ∧ z₁ = z₂ ∧ q₁ = q₂
  · rcases hh with ⟨rfl, rfl, rfl⟩
    have hlk : ((psiRegs P k κ).lens .out).link (((d₁, h₁), z₁), q₁) (((d₂, h₁), z₁), q₁) =
        some (d₁, d₂) :=
      (TC.Lens.link_eq_some_iff hlaw).mpr ⟨hget d₁ h₁ z₁ q₁, hset d₁ d₂ h₁ z₁ q₁⟩
    simp [hlk]
  · have hlk : ((psiRegs P k κ).lens .out).link (((d₁, h₁), z₁), q₁) (((d₂, h₂), z₂), q₂) =
        none := by
      cases h : ((psiRegs P k κ).lens .out).link (((d₁, h₁), z₁), q₁) (((d₂, h₂), z₂), q₂) with
      | none => rfl
      | some p =>
        exfalso; apply hh
        have hs := ((TC.Lens.link_eq_some_iff hlaw).mp h).2
        rw [hset] at hs
        have h1 := congrArg (fun ω => ω.1.1.2) hs
        have h2 := congrArg (fun ω => ω.1.2) hs
        have h3 := congrArg (fun ω => ω.2) hs
        exact ⟨h1, h2, h3⟩
    simp [hlk, hh]

private theorem data_term_apply (A : CMatrix (TC.Dat k))
    (B : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k)))
    (ω₁ ω₂ : PsiCfg P k (TC.Dat k)) :
    ((psiRegs P k (TC.Dat k)).op1 .out A *
        ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ B)) ω₁ ω₂ =
    if ω₁.1.1.2 = ω₂.1.1.2 ∧ ω₁.1.2 = ω₂.1.2 then
      A ω₁.1.1.1 ω₂.1.1.1 * B ω₁.2 ω₂.2
    else 0 := by
  revert ω₁ ω₂
  rintro ⟨⟨⟨d₁, h₁⟩, z₁⟩, q₁⟩ ⟨⟨⟨d₂, h₂⟩, z₂⟩, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ((d₂, h₂), z₂)]
  · rw [Finset.sum_eq_single q₁]
    · simp only [psiRegs_op1_out_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ↓reduceIte, one_mul, and_true]
      split_ifs <;> simp
    · intro q _ hq; simp [psiRegs_op1_out_apply, hq.symm]
    · intro h; exact absurd (Finset.mem_univ q₁) h
  · intro p _ hp; refine Finset.sum_eq_zero fun q _ => ?_
    simp [Matrix.kroneckerMap_apply, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem full_term_apply {A : Type} [Fintype A] [DecidableEq A]
    (H : LC.PIdx k) (B : CMatrix (LC.Ref k × TC.Env P.L
      ((LC.Lab1 k (TC.Dat k) × A) ⊕ (LC.Lab1 k (TC.Dat k) × A))))
    (ω₁ ω₂ : WrappedLowOut P k A) :
    (LC.outRefOp P (LC.Lab1 k (TC.Dat k) × A) (LC.Lab1 k (TC.Dat k) × A)
      (LowFull.lowGen S H) * LC.lift P B) ω₁ ω₂ =
    if ω₁.1.1.1 = ω₂.1.1.1 ∧ ω₁.1.2 = ω₂.1.2 then
      S.coreOp (Matrix.single .zero .zero 1) 1 (LC.pauli H) ω₁.1.1.2 ω₂.1.1.2 * B ω₁.2 ω₂.2
    else 0 := by
  unfold LowFull.lowGen LowFull.lowGenOut
  revert ω₁ ω₂
  rintro ⟨⟨⟨c₁, x₁⟩, z₁⟩, r₁, e₁⟩ ⟨⟨⟨c₂, x₂⟩, z₂⟩, r₂, e₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ((c₂, x₂), z₂)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single e₁]
      · simp only [LC.outRefOp_apply, LC.lift_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, ↓reduceIte, mul_one]
        by_cases hc : c₁ = c₂ <;> by_cases hz : z₁ = z₂ <;> simp [hc, hz]
      · intro e _ he; simp [LC.outRefOp_apply, he.symm]
      · intro h; exact absurd (Finset.mem_univ e₁) h
    · intro r _ hr; refine Finset.sum_eq_zero fun e _ => ?_
      simp [LC.outRefOp_apply, Matrix.kroneckerMap_apply, hr.symm]
    · intro h; exact absurd (Finset.mem_univ r₁) h
  · intro p _ hp; refine Finset.sum_eq_zero fun q _ => ?_
    simp [LC.lift_apply, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

end BellTransfer

/-- A single Pauli coefficient lifts exactly on the entire output. -/
theorem liftLowBell_term {A : Type} [Fintype A] [DecidableEq A]
    (H : LC.PIdx k) (B : CMatrix (LC.Ref k × LowEnv P k (TC.Dat k))) :
    liftLowBell S P (A := A)
      ((psiRegs P k (TC.Dat k)).op1 .out (LC.pauli H) *
        ((1 : CMatrix ((TC.Dat k × Fin 2) × P.Junk)) ⊗ₖ B)) =
    LC.outRefOp P (LC.Lab1 k (TC.Dat k) × A) (LC.Lab1 k (TC.Dat k) × A)
      (LowFull.lowGen S H) * LC.lift P (pullbackTest (AncA := A) (AncB := A) B) := by
  ext ω ω'
  rw [BellTransfer.full_term_apply]
  rcases ω with ⟨⟨⟨c, x⟩, z⟩, r, e⟩
  rcases ω' with ⟨⟨⟨c', x'⟩, z'⟩, r', e'⟩
  rcases S.lvl_or_unusedLvl x with ⟨p, h, u, rfl⟩ | ⟨i, rfl⟩
  · rcases S.lvl_or_unusedLvl x' with ⟨p', h', u', rfl⟩ | ⟨i', rfl⟩
    · simp only [liftLowBell, Matrix.of_apply, TC.Sectors.e_lvl, BellTransfer.data_term_apply,
        pullbackTest, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, Matrix.one_apply]
      exact indicator_eq (TC.Path.zero = p ∧ TC.Path.zero = p') (c = c') (ancEnv e = ancEnv e') (h = h') (z = z') _ _
    · simp only [liftLowBell, Matrix.of_apply, TC.Sectors.e_lvl, TC.Sectors.e_unusedLvl,
        TC.Sectors.coreOp_apply_unusedLvl_right, zero_mul, ite_self]
  · simp only [liftLowBell, Matrix.of_apply, TC.Sectors.e_unusedLvl,
      TC.Sectors.coreOp_apply_unusedLvl_left, zero_mul, ite_self]

/-- Operator form of the centered Bell expansion on the wrapped protocol. -/
theorem liftLowBell_Mlow {A : Type} [Fintype A] [DecidableEq A]
    (π : Bool) (θ lam : ℝ) (D₀ E₀ : CMatrix (TC.Dat k)) :
    liftLowBell S P (A := A) (Mlow P k (TC.Dat k) π θ lam D₀ E₀) =
    ∑ H : {H : LC.PIdx k // H ≠ 0},
      LC.outRefOp P (LC.Lab1 k (TC.Dat k) × A) (LC.Lab1 k (TC.Dat k) × A)
        (LowFull.lowGen S H.1) * LC.lift P
          (pullbackTest (AncA := A) (AncB := A) (MlowBH P k (TC.Dat k) π θ lam D₀ E₀ H.1)) := by
  rw [Mlow_eq_pauli_sum, liftLowBell_sum]
  exact Finset.sum_congr rfl fun _ _ => liftLowBell_term S P _ _

end

end Indefinite.V2
