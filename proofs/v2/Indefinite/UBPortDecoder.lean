import Indefinite.UBPortDecoderA

/-!
# The port decoder with environments: eq. `upper-port` and eq. `port-projection` (`UBPortDecoder`)

Upper-bound track, wave 2.  The decoded labels `Z_C`, `√G_C`, the polar decoder `U_C` (UB A2.1–A2.3)
and the late-input loss (UB L6) are in `UBPortDecoderA` (imported here; consumers import this file
only).  This file adds the Stinespring isometry `V_C` of one call, the junk map `Λ_C`, the
environment permutation and the decoder `U_C^ℰ = Perm ∘ (U_C ⊗ 1_ℰ)` (UB D6, A2.4), with
eq. `upper-port` (A2.5) and eq. `port-projection` (A3).

**Plan.**  Tier C outline, Part 5.5, row `UBPortDecoder` ("polar decoder
`U_C = inl∘R(G⁺)^{1/2} + inr∘Π_ker`; isometry; port projection (FLAG-20, FLAG-23)"; imports
`UBPortProgram`).  Source plan upper-bound outline, §5.2, module 8 (`decoderEnv`, `junkMap`,
`stine`, `upper_port`, `stine_junk_decoder`, `port_projection`), with D6 of §1.1, A2.4, A2.5 and
A3 of §2.1, and FLAG-8, FLAG-20, FLAG-23 of §2.14.

**Paper.**  Section 4.1 (`sections/ports.tex`), eq. `upper-port`: `U_C √G_C T_C = Λ_C V_C` and
`T_C† G_C T_C = I`, where "`Λ_C` appends a fixed state of the index and unused ports".
Appendix G.1 (`sections/decoder.tex`, "Selecting one port coherently"): "In identities involving
`V_C` we include the environment permutation in `U_C`.  This proves (upper-port).  The accessible
decoder is known and the permutation cancels in `U_C† F U_C` whenever `F` leaves the index and
environments untouched", and eq. `port-projection`: `Λ_C† U_C Y T_C = V_C E_C[√G_C Y]` for `Y`
acting on the target, the retained halves and any external registers.

## Conventions

* `V_C = stine C : Matrix (Fin d × I) (Fin d) ℂ`, `V_C |t⟩ = ∑_i C_i |t⟩ ⊗ |i⟩`.  It has the same
  body as `TC.stine` of `TCKraus` (which this module may not import), so the two agree by `rfl`.
* The output of `U_C^ℰ` and of `Λ_C` is `(Fin d × Z_C) × (I × (Fin k' → I))`, the plan's
  `𝒯 ⊗ Z_C ⊗ ℰ_sel ⊗ ℰ'`: target, decoded label, selected environment `e (s z)`, unused
  environments `removeNth (s z) e`.
* `Perm = envPerm d k' I : ((t, z), e) ↦ ((t, z), (e (s z), removeNth (s z) e))` with
  `s = zcSlot` (FLAG-8, FLAG-23), and `U_C^ℰ = P.decoderEnv I` is `U_C ⊗ 1_ℰ` with its rows
  renamed by `Perm`.  The circuit itself never permutes environments; only the analysis does.
* `Λ_C = P.junkMap C : |t, i⟩ ↦ |t⟩ ⊗ |λ_C⟩_{Z_C ℰ'} ⊗ |i⟩`, with `λ_C = P.junkVecZ C`, which is
  `P.junkVec C` on the success labels and `0` on the kernel branch.
* External registers (UB A3) are placed last, as in `progLift` and `expectExt` of
  `UBPortProgramA`: the plan's `lift Y` is `progLift I Y`, and its `expect P (√G * Y)` is
  `P.expectExt ((√G_C ⊗ 1_{𝒳'}) * Y)`.
* `upper_port` and `stine_junk_decoder` hold for every family `C` (A1 needs only
  `irt * rt = 1`); the plan states them with `hC`, which is dropped.  `port_projection` needs
  `∑_i C_i† C_i = 1` (the contraction of the unused ports and environments).

## Contents

* `stine` (`V_C`) with `stine_apply`, `stine_isometry`;
* `PortData.junkVecZ` (`λ_C` on `Z_C`) with `junkVecZ_inl`, `junkVecZ_inr`, `junkVecZ_norm`;
  `PortData.junkMap` (`Λ_C`) with `junkMap_apply`, `junkMap_isometry`;
* `envPerm` (`Perm`), `PortData.decoderEnv` (`U_C^ℰ`) with `decoderEnv_apply`,
  `decoderEnv_isometry` (A2.4);
* **eq. `upper-port`** `upper_port` (A2.5) and its adjoint form `stine_junk_decoder` (A3.1);
* **eq. `port-projection`** `port_projection` (A3, external registers), `port_projection_plain`
  (no external registers) and `junk_decoder_progT` (`Y = 1`: `Λ_C† U_C^ℰ T_C = V_C E_C √G_C`);
* the cancellation of the permutation, `midLift`, `decoderEnv_conj` and
  `decoderEnv_conj_target` (`U_C^ℰ† (F ⊗ 1) U_C^ℰ = U_C† F U_C ⊗ 1_ℰ` when `F` keeps the index).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

variable {d k' : ℕ}

private theorem sum_kron_one_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, (A ⊗ₖ (1 : Matrix p p ℂ)) (i, k) b * f b = ∑ a, A i a * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]

private theorem sum_mul_kron_one {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n m ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, f b * (A ⊗ₖ (1 : Matrix p p ℂ)) b (i, k) = ∑ a, f (a, k) * A a i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hb, mul_zero, mul_zero]

private theorem sum_star_kron_one_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n m ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, star ((A ⊗ₖ (1 : Matrix p p ℂ)) b (i, k)) * f b =
      ∑ a, star (A a i) * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hb, mul_zero, star_zero, zero_mul]

private theorem conjTranspose_mul_mul_apply {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix m l ℂ) (M : Matrix m n ℂ) (B : Matrix n p ℂ) (i : l) (j : p) :
    (Aᴴ * M * B) i j = ∑ a, star (A a i) * ∑ b, M a b * B b j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply]

private theorem sum_comm_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

/-! ### The Stinespring isometry `V_C` of one call -/

/-- **UB D6, the Stinespring matrix** of a Kraus family: `stine K (y, e) x = K e y x`, that is
`V_C |x⟩ = ∑_e K_e |x⟩ ⊗ |e⟩` (the same body as `TC.stine`). -/
def stine {a b E : Type*} (K : E → Matrix b a ℂ) : Matrix (b × E) a ℂ :=
  Matrix.of fun p x => K p.2 p.1 x

@[simp] theorem stine_apply {a b E : Type*} (K : E → Matrix b a ℂ) (y : b) (e : E) (x : a) :
    stine K (y, e) x = K e y x :=
  rfl

/-- `V_C† V_C = ∑_e K_e† K_e = 1` for a complete Kraus family. -/
theorem stine_isometry {a b E : Type*} [DecidableEq a] [Fintype b] [Fintype E]
    {K : E → Matrix b a ℂ} (hK : ∑ e, (K e)ᴴ * K e = 1) : (stine K)ᴴ * stine K = 1 := by
  rw [← hK]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stine_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

namespace PortData

variable (P : PortData d k')

/-! ### The junk vector on `Z_C` and the junk map `Λ_C` (UB D6) -/

/-- **UB D6, the junk vector on `Z_C`**: `λ_C(inl z, e') = P.junkVec C z e'` and
`λ_C(inr _, e') = 0` (the kernel branch carries no amplitude of `Λ_C`). -/
def junkVecZ {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ) (z : ZC d k') (e : Fin k' → I) : ℂ :=
  Sum.elim (fun z' => P.junkVec C z' e) (fun _ => 0) z

@[simp] theorem junkVecZ_inl {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ) (z : PortJunk d k')
    (e : Fin k' → I) : P.junkVecZ C (Sum.inl z) e = P.junkVec C z e :=
  rfl

@[simp] theorem junkVecZ_inr {I : Type*} (C : I → Matrix (Fin d) (Fin d) ℂ)
    (w : (Fin (k' + 1) → Fin d) × (Fin (k' + 1) → Fin d)) (e : Fin k' → I) :
    P.junkVecZ C (Sum.inr w) e = 0 :=
  rfl

/-- **UB A1'** on `Z_C`: `λ_C` is a unit vector. -/
theorem junkVecZ_norm {I : Type*} [Fintype I] {C : I → Matrix (Fin d) (Fin d) ℂ}
    (hC : ∑ i, (C i)ᴴ * C i = 1) :
    ∑ z : ZC d k', ∑ e : Fin k' → I, ‖P.junkVecZ C z e‖ ^ 2 = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [junkVecZ_inl, junkVecZ_inr, norm_zero]
  rw [P.junkVec_norm hC]
  simp

/-- **UB D6, the junk map** `Λ_C : 𝒯 ⊗ ℰ_sel → 𝒯 ⊗ Z_C ⊗ ℰ_sel ⊗ ℰ'`,
`|t, i⟩ ↦ |t⟩ ⊗ |λ_C⟩ ⊗ |i⟩` ("`Λ_C` appends a fixed state of the index and unused ports"):
`Λ_C (((t', z), (i', e')), (t, i)) = δ_{t' t} δ_{i' i} λ_C(z, e')`. -/
def junkMap {I : Type*} [DecidableEq I] (C : I → Matrix (Fin d) (Fin d) ℂ) :
    Matrix ((Fin d × ZC d k') × (I × (Fin k' → I))) (Fin d × I) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1 ∧ p.2.1 = q.2 then P.junkVecZ C p.1.2 p.2.2 else 0

@[simp] theorem junkMap_apply {I : Type*} [DecidableEq I] (C : I → Matrix (Fin d) (Fin d) ℂ)
    (t' : Fin d) (z : ZC d k') (i' : I) (e' : Fin k' → I) (t : Fin d) (i : I) :
    P.junkMap C ((t', z), (i', e')) (t, i) =
      if t' = t ∧ i' = i then P.junkVecZ C z e' else 0 :=
  rfl

/-- `Λ_C† Λ_C = 1` (`λ_C` is a unit vector, `junkVecZ_norm`). -/
theorem junkMap_isometry {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) :
    (P.junkMap C)ᴴ * P.junkMap C = 1 := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type, junkMap_apply]
  rw [Fintype.sum_eq_single t₁]
  · have hi : ∀ z : ZC d k',
        ∑ i' : I, ∑ e' : Fin k' → I,
          star (if t₁ = t₁ ∧ i' = i₁ then P.junkVecZ C z e' else 0) *
            (if t₁ = t₂ ∧ i' = i₂ then P.junkVecZ C z e' else 0) =
        ∑ e' : Fin k' → I,
          star (P.junkVecZ C z e') * (if t₁ = t₂ ∧ i₁ = i₂ then P.junkVecZ C z e' else 0) := by
      intro z
      rw [Fintype.sum_eq_single i₁]
      · simp only [and_self, if_true]
      · intro i' hi
        simp only [hi, and_false, if_false, star_zero, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun z _ => hi z]
    by_cases h : (t₁, i₁) = (t₂, i₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [and_self, if_true]
      have hnorm : ∑ z : ZC d k', ∑ e' : Fin k' → I,
          star (P.junkVecZ C z e') * P.junkVecZ C z e' =
          ((∑ z : ZC d k', ∑ e' : Fin k' → I, ‖P.junkVecZ C z e'‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun e' _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      rw [hnorm, P.junkVecZ_norm hC, Complex.ofReal_one]
    · have hne : ¬ (t₁ = t₂ ∧ i₁ = i₂) := fun ⟨ht, hi⟩ => h (Prod.ext ht hi)
      simp only [hne, h, if_false, mul_zero, Finset.sum_const_zero]
  · intro t' ht
    simp only [ht, false_and, if_false, star_zero, zero_mul, Finset.sum_const_zero]

end PortData

/-! ### The environment permutation and the decoder `U_C^ℰ` (UB D6, A2.4) -/

/-- **UB D6, `Perm`** (FLAG-8): `((t, z), e) ↦ ((t, z), (e (s z), removeNth (s z) e))` with
`s = zcSlot`, a bijection of basis labels (inverse by `Fin.insertNth`, `slotEquiv`). -/
def envPerm (d k' : ℕ) (I : Type*) :
    (Fin d × ZC d k') × (Fin (k' + 1) → I) ≃ (Fin d × ZC d k') × (I × (Fin k' → I)) :=
  Equiv.prodShear (Equiv.refl _) fun p => (slotEquiv I (zcSlot p.2)).symm

@[simp] theorem envPerm_apply (I : Type*) (p : Fin d × ZC d k') (e : Fin (k' + 1) → I) :
    envPerm d k' I (p, e) = (p, (e (zcSlot p.2), (zcSlot p.2).removeNth e)) :=
  rfl

@[simp] theorem envPerm_symm_apply (I : Type*) (p : Fin d × ZC d k') (i : I)
    (e' : Fin k' → I) :
    (envPerm d k' I).symm (p, (i, e')) =
      (p, (Fin.insertNth (zcSlot p.2) i e' : Fin (k' + 1) → I)) :=
  rfl

namespace PortData

variable (P : PortData d k')

/-- **UB D6, A2.4, the decoder with environments** `U_C^ℰ = Perm ∘ (U_C ⊗ 1_ℰ)`, from
`((target × ℐ) × 𝒪) × ℰ` to `(target × Z_C) × (ℰ_sel × ℰ')` ("in identities involving `V_C` we
include the environment permutation in `U_C`"). -/
def decoderEnv (I : Type*) [DecidableEq I] :
    Matrix ((Fin d × ZC d k') × (I × (Fin k' → I)))
      (((Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → I)) ℂ :=
  Matrix.reindex (envPerm d k' I) (Equiv.refl _)
    (P.decoder ⊗ₖ (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ))

/-- `U_C^ℰ (((t', z), (i, e')), (q, e)) = δ_{insertNth (s z) i e', e} U_C ((t', z), q)`. -/
theorem decoderEnv_apply (I : Type*) [DecidableEq I] (p : Fin d × ZC d k') (i : I)
    (e' : Fin k' → I) (q : (Fin d × (Fin (k' + 1) → Fin d)) × (Fin (k' + 1) → Fin d))
    (e : Fin (k' + 1) → I) :
    P.decoderEnv I (p, (i, e')) (q, e) =
      if (Fin.insertNth (zcSlot p.2) i e' : Fin (k' + 1) → I) = e then P.decoder p q else 0 := by
  show P.decoder p q * (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)
      (Fin.insertNth (zcSlot p.2) i e') e = _
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- **UB A2.4**: `U_C^ℰ` is an isometry (`decoder_isometry`; `Perm` is a bijection). -/
theorem decoderEnv_isometry (I : Type*) [Fintype I] [DecidableEq I] :
    (P.decoderEnv I)ᴴ * P.decoderEnv I = 1 := by
  rw [decoderEnv, UBPortDecoderAux.reindex_rows_conjTranspose_mul, conjTranspose_kronecker,
    ← mul_kronecker_mul, P.decoder_isometry, conjTranspose_one, Matrix.one_mul, one_kronecker_one]

/-! ### Eq. `upper-port` (UB A2.5) -/

/-- **Eq. `upper-port`, UB A2.5** (plan: `decoderEnv P I * (√G ⊗ 1) * progT P C = junkMap P C *
stine C`): `U_C^ℰ (√G_C ⊗ 1_{𝒪ℰ}) T_C = Λ_C V_C`.  From `decoder_mul_sqrtGram`
(`U_C (√G_C ⊗ 1) = inl ∘ R_C`) and A1 (`retrieval_progT`): on the success row `(t', inl z)` with
`s = z.1` the permutation turns `C (e s) t' t · λ_C(z, removeNth s e)` into
`Λ_C V_C (((t', inl z), (i, e')), t)`; the kernel rows vanish on both sides.  No completeness of
`C` is needed. -/
theorem upper_port {I : Type*} [Fintype I] [DecidableEq I] (C : I → Matrix (Fin d) (Fin d) ℂ) :
    P.decoderEnv I *
        ((P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
          (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) *
        P.progT C =
      P.junkMap C * stine C := by
  have h1 : P.decoderEnv I *
      ((P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C =
      Matrix.reindex (envPerm d k' I) (Equiv.refl (Fin d))
        ((successEmb d k' ⊗ₖ (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) *
          ((P.retrieval ⊗ₖ (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) *
            P.progT C)) := by
    rw [decoderEnv, UBPortDecoderAux.reindex_rows_mul, ← mul_kronecker_mul,
      P.decoder_mul_sqrtGram, Matrix.one_mul, UBPortDecoderAux.reindex_rows_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  rw [h1]
  ext ⟨⟨t', z⟩, ⟨i, e'⟩⟩ t
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, envPerm_symm_apply, Equiv.refl_symm,
    Equiv.refl_apply, Matrix.mul_apply, sum_kron_one_mul]
  have hrhs : (P.junkMap C * stine C) ((t', z), (i, e')) t = P.junkVecZ C z e' * C i t' t := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single t']
    · rw [Fintype.sum_eq_single i]
      · simp only [junkMap_apply, and_self, if_true, stine_apply]
      · intro i₁ hi
        simp only [junkMap_apply, Ne.symm hi, and_false, if_false, zero_mul]
    · intro t₁ ht
      simp only [junkMap_apply, Ne.symm ht, false_and, if_false, zero_mul, Finset.sum_const_zero]
  rw [hrhs]
  set e : Fin (k' + 1) → I := Fin.insertNth (zcSlot z) i e'
  set M : Matrix (Fin d × PortJunk d k') (Fin d) ℂ :=
    Matrix.of fun p t₀ =>
      ((P.retrieval ⊗ₖ (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C) (p, e) t₀
  have hlhs : ∑ a : Fin d × PortJunk d k',
      successEmb d k' (t', z) a *
        ((P.retrieval ⊗ₖ (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C)
          (a, e) t =
      (successEmb d k' * M) (t', z) t := rfl
  rw [hlhs]
  cases z with
  | inl z₀ =>
    rw [successEmb_mul_apply_inl]
    show ((P.retrieval ⊗ₖ (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C)
        ((t', z₀), e) t = P.junkVecZ C (Sum.inl z₀) e' * C i t' t
    rw [P.retrieval_progT C t' z₀ e t, junkVecZ_inl]
    simp only [e, zcSlot_inl, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    ring
  | inr w =>
    rw [successEmb_mul_apply_inr, junkVecZ_inr, zero_mul]

/-- **UB A3.1** (plan: `(stine C)ᴴ * (junkMap P C)ᴴ * decoderEnv P I = (progT P C)ᴴ * (√G ⊗ 1)`):
`V_C† Λ_C† U_C^ℰ = T_C† (√G_C ⊗ 1_{𝒪ℰ})`, the adjoint of `upper_port` times `U_C^ℰ`, using
`U_C^ℰ† U_C^ℰ = 1` only (Appendix G.1: `V_C† Λ_C† U_C = T_C† R_C† U_C = T_C† √G_C`). -/
theorem stine_junk_decoder {I : Type*} [Fintype I] [DecidableEq I]
    (C : I → Matrix (Fin d) (Fin d) ℂ) :
    (stine C)ᴴ * (P.junkMap C)ᴴ * P.decoderEnv I =
      (P.progT C)ᴴ *
        ((P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
          (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) := by
  have hS : ((P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
      (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ))ᴴ =
      (P.sqrtGram ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ) := by
    simp only [conjTranspose_kronecker, P.sqrtGram_isHermitian.eq, conjTranspose_one]
  have h := congrArg Matrix.conjTranspose (P.upper_port C)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul] at h
  rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, P.decoderEnv_isometry I, Matrix.mul_one, hS]

/-! ### Eq. `port-projection` (UB A3) -/

private theorem insertNth_eq_iff {α : Type*} (s : Fin (k' + 1)) (a : α) (x : Fin k' → α)
    (z : Fin (k' + 1) → α) :
    (Fin.insertNth s a x : Fin (k' + 1) → α) = z ↔ z s = a ∧ x = s.removeNth z := by
  have h := (slotEquiv α s).apply_eq_iff_eq_symm_apply (x := (a, x)) (y := z)
  simp only [slotEquiv_apply, slotEquiv_symm_apply, Prod.mk.injEq] at h
  rw [h, eq_comm (a := a)]

/-- The port-independent retrieval amplitude on slot `s` and unused retained halves `x'`. -/
private def retrAmp (s : Fin (k' + 1)) (x' : Fin k' → Fin d)
    (p : Fin d × (Fin (k' + 1) → Fin d)) : ℂ :=
  portScale k' * ∑ y : Fin k' → Fin d, P.rt' x' y * P.irt (Fin.insertNth s p.1 y) p.2

/-- The port-independent polar-part amplitude `retrAmp * (G⁺)^{1/2}`. -/
private def polarAmp (s : Fin (k' + 1)) (x' : Fin k' → Fin d)
    (p : Fin d × (Fin (k' + 1) → Fin d)) : ℂ :=
  ∑ p₂, P.retrAmp s x' p₂ * cfc TC.invSqrtFn P.gram p₂ p

private theorem polarPart_retrieval_apply (t' : Fin d) (s : Fin (k' + 1)) (x' o' : Fin k' → Fin d)
    (p₁ : Fin d × (Fin (k' + 1) → Fin d)) (o₁ : Fin (k' + 1) → Fin d) :
    TC.polarPart P.retrieval (t', (s, x', o')) (p₁, o₁) =
      if o₁ = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) then P.polarAmp s x' p₁ else 0 := by
  rw [TC.polarPart, P.retrieval_gram, TC.cfc_kronecker_one, Matrix.mul_apply,
    sum_mul_kron_one]
  have hr : ∀ p₂, P.retrieval (t', (s, x', o')) (p₂, o₁) =
      if o₁ = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) then P.retrAmp s x' p₂ else 0 :=
    fun _ => rfl
  simp only [hr]
  by_cases h : o₁ = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d)
  · simp only [h, if_true]
    rfl
  · simp only [h, if_false, zero_mul, Finset.sum_const_zero]

private theorem junkMap_adj_decoderEnv_apply {I : Type*} [Fintype I] [DecidableEq I]
    (C : I → Matrix (Fin d) (Fin d) ℂ) (t' : Fin d) (i : I)
    (p₁ : Fin d × (Fin (k' + 1) → Fin d)) (o₁ : Fin (k' + 1) → Fin d) (e₁ : Fin (k' + 1) → I) :
    ((P.junkMap C)ᴴ * P.decoderEnv I) (t', i) ((p₁, o₁), e₁) =
      ∑ s : Fin (k' + 1), if o₁ s = t' ∧ e₁ s = i then
        ∑ x' : Fin k' → Fin d,
          star (P.junkVec C (s, x', s.removeNth o₁) (s.removeNth e₁)) * P.polarAmp s x' p₁
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type, junkMap_apply]
  rw [Fintype.sum_eq_single t']
  · have hi : ∀ z : ZC d k',
        ∑ i₂ : I, ∑ e' : Fin k' → I,
          star (if t' = t' ∧ i₂ = i then P.junkVecZ C z e' else 0) *
            P.decoderEnv I ((t', z), (i₂, e')) ((p₁, o₁), e₁) =
        ∑ e' : Fin k' → I,
          star (P.junkVecZ C z e') * P.decoderEnv I ((t', z), (i, e')) ((p₁, o₁), e₁) := by
      intro z
      rw [Fintype.sum_eq_single i]
      · simp only [and_self, if_true]
      · intro i₂ hi
        simp only [hi, and_false, if_false, star_zero, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun z _ => hi z]
    rw [Fintype.sum_sum_type]
    simp only [junkVecZ_inl, junkVecZ_inr, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hterm : ∀ x' o' e',
        star (P.junkVec C (s, x', o') e') *
          P.decoderEnv I ((t', Sum.inl (s, x', o')), (i, e')) ((p₁, o₁), e₁) =
        if o₁ s = t' ∧ e₁ s = i then
          if o' = s.removeNth o₁ then
            if e' = s.removeNth e₁ then
              star (P.junkVec C (s, x', o') e') * P.polarAmp s x' p₁
            else 0
          else 0
        else 0 := by
      intro x' o' e'
      rw [P.decoderEnv_apply, zcSlot_inl, P.decoder_apply_inl, P.polarPart_retrieval_apply]
      dsimp only
      have he_iff : (Fin.insertNth s i e' : Fin (k' + 1) → I) = e₁ ↔
          e₁ s = i ∧ e' = s.removeNth e₁ := insertNth_eq_iff s i e' e₁
      have ho_iff : o₁ = (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) ↔
          o₁ s = t' ∧ o' = s.removeNth o₁ := by
        rw [eq_comm, insertNth_eq_iff]
      simp only [he_iff, ho_iff]
      by_cases h1 : o₁ s = t' <;> by_cases h2 : e₁ s = i <;>
        by_cases ho : o' = s.removeNth o₁ <;> by_cases he : e' = s.removeNth e₁ <;>
        simp [h1, h2, ho, he]
    simp only [hterm]
    by_cases h : o₁ s = t' ∧ e₁ s = i
    · simp only [if_pos h]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Fintype.sum_eq_single (s.removeNth o₁)]
      · simp only [if_true]
        rw [Fintype.sum_eq_single (s.removeNth e₁)]
        · rw [if_pos rfl]
        · intro e' he'
          rw [if_neg he']
      · intro o' ho'
        simp only [if_neg ho', Finset.sum_const_zero]
    · simp only [if_neg h, Finset.sum_const_zero]
  · intro t₂ ht
    simp only [ht, false_and, if_false, star_zero, zero_mul, Finset.sum_const_zero]

private theorem progLift_mul_progT_kron_apply {I : Type*} [Fintype I] [DecidableEq I]
    (C : I → Matrix (Fin d) (Fin d) ℂ) {X X' : Type*} [Fintype X] [DecidableEq X]
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ)
    (p₁ : Fin d × (Fin (k' + 1) → Fin d)) (o₁ : Fin (k' + 1) → Fin d) (e₁ : Fin (k' + 1) → I)
    (ξ' : X') (t : Fin d) (ξ : X) :
    (progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ))) (((p₁, o₁), e₁), ξ') (t, ξ) =
      ∑ x₂, Y (p₁, ξ') ((t, x₂), ξ) * progCalls P.rt C x₂ o₁ e₁ := by
  obtain ⟨t₁, x₁⟩ := p₁
  rw [Matrix.mul_apply, sum_mul_kron_one, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single t]
  · refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Fintype.sum_eq_single o₁]
    · rw [Fintype.sum_eq_single e₁]
      · simp only [progLift_apply, and_self, if_true, progT_apply]
      · intro e₂ he
        simp only [progLift_apply, Ne.symm he, and_false, if_false, zero_mul]
    · intro o₂ ho
      simp only [progLift_apply, Ne.symm ho, false_and, if_false, zero_mul, Finset.sum_const_zero]
  · intro t₂ ht
    refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun o₂ _ =>
      Finset.sum_eq_zero fun e₂ _ => ?_
    rw [progT_apply, if_neg ht, mul_zero]

private theorem sum_contract_port {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1)
    (s : Fin (k' + 1)) (t' : Fin d) (i : I) (x' : Fin k' → Fin d) (x₂ : Fin (k' + 1) → Fin d) :
    ∑ o₁ : Fin (k' + 1) → Fin d, ∑ e₁ : Fin (k' + 1) → I,
      (if o₁ s = t' ∧ e₁ s = i then
        star (P.junkVec C (s, x', s.removeNth o₁) (s.removeNth e₁)) *
          progCalls P.rt C x₂ o₁ e₁
       else 0) =
    ∑ t₀ : Fin d, C i t' t₀ *
      (star (portScale k') * ∑ w' : Fin k' → Fin d,
        star (P.rt' x' w') * P.rt x₂ (Fin.insertNth s t₀ w')) := by
  rw [sum_insertNth s, Fintype.sum_eq_single t']
  · have hi : ∀ o' : Fin k' → Fin d,
        ∑ e₁ : Fin (k' + 1) → I,
          (if (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) s = t' ∧ e₁ s = i then
            star (P.junkVec C (s, x', s.removeNth (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d))
              (s.removeNth e₁)) *
              progCalls P.rt C x₂ (Fin.insertNth s t' o' : Fin (k' + 1) → Fin d) e₁
           else 0) =
        ∑ e' : Fin k' → I,
          star (P.junkVec C (s, x', o') e') *
            progCalls P.rt C x₂ (Fin.insertNth s t' o') (Fin.insertNth s i e') := by
      intro o'
      rw [sum_insertNth s, Fintype.sum_eq_single i]
      · simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth, and_self, if_true]
      · intro b hb
        simp only [Fin.insertNth_apply_same, hb, and_false, if_false, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun o' _ => hi o']
    calc ∑ o' : Fin k' → Fin d, ∑ e' : Fin k' → I,
          star (P.junkVec C (s, x', o') e') *
            progCalls P.rt C x₂ (Fin.insertNth s t' o') (Fin.insertNth s i e')
        = ∑ o' : Fin k' → Fin d, ∑ e' : Fin k' → I, ∑ t₀ : Fin d, ∑ w' : Fin k' → Fin d,
            (C i t' t₀ * star (portScale k') * P.rt x₂ (Fin.insertNth s t₀ w')) *
              (star (progCalls P.rt' C x' o' e') * prodOp (fun r => C (e' r)) o' w') := by
          refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun e' _ => ?_
          have hj : P.junkVec C (s, x', o') e' = portScale k' * progCalls P.rt' C x' o' e' := rfl
          have hp : progCalls P.rt C x₂ (Fin.insertNth s t' o') (Fin.insertNth s i e') =
              ∑ w, prodOp (fun r => C ((Fin.insertNth s i e' : Fin (k' + 1) → I) r))
                (Fin.insertNth s t' o') w * P.rt x₂ w := rfl
          rw [hj, star_mul', hp, sum_insertNth s, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₀ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          have hprod : prodOp (fun r => C ((Fin.insertNth s i e' : Fin (k' + 1) → I) r))
              (Fin.insertNth s t' o') (Fin.insertNth s t₀ w') =
              C i t' t₀ * prodOp (fun r => C (e' r)) o' w' := by
            rw [prodOp_apply_insertNth]
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rw [hprod]
          ring
      _ = ∑ t₀ : Fin d, ∑ w' : Fin k' → Fin d, ∑ o' : Fin k' → Fin d, ∑ e' : Fin k' → I,
            (C i t' t₀ * star (portScale k') * P.rt x₂ (Fin.insertNth s t₀ w')) *
              (star (progCalls P.rt' C x' o' e') * prodOp (fun r => C (e' r)) o' w') := by
          rw [sum_comm_three]
          exact Finset.sum_congr rfl fun t₀ _ => sum_comm_three _
      _ = ∑ t₀ : Fin d, ∑ w' : Fin k' → Fin d,
            (C i t' t₀ * star (portScale k') * P.rt x₂ (Fin.insertNth s t₀ w')) *
              star (P.rt' x' w') := by
          refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun w' _ => ?_
          simp only [← Finset.mul_sum]
          rw [sum_star_progCalls_mul_prodOp P.rt' hC x' w']
      _ = _ := by
          refine Finset.sum_congr rfl fun t₀ _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          ring
  · intro a ha
    simp only [Fin.insertNth_apply_same, ha, false_and, if_false, Finset.sum_const_zero]

/-- **Eq. `port-projection`, UB A3** (FLAG-20; plan: `(junkMap P C ⊗ 1)ᴴ * (decoderEnv P I ⊗ 1) *
lift Y * (progT P C ⊗ 1) = (stine C ⊗ 1) * expect P (√G * Y)`): for `Y` acting on the target, the
retained halves and external registers `𝒳 → 𝒳'` (as the identity on `𝒪` and `ℰ`),
`Λ_C† U_C^ℰ Y T_C = V_C E_C[√G_C Y]`.  The kernel branch is removed by `Λ_C†`; contracting the
unused ports and environments uses `∑_i C_i† C_i = 1` and leaves `V_C` times an operator `K'`
(the factorization through `V_C`, the formal content of the paper's `ran V_C` argument), and
`K' = V_C† V_C K' = T_C† (√G_C Y) T_C = E_C[√G_C Y]` by `stine_junk_decoder` and A0
(`progT_expectExt`). -/
theorem port_projection {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1)
    {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (Y : Matrix ((Fin d × (Fin (k' + 1) → Fin d)) × X') ((Fin d × (Fin (k' + 1) → Fin d)) × X) ℂ) :
    (P.junkMap C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * (P.decoderEnv I ⊗ₖ (1 : Matrix X' X' ℂ)) *
        progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ)) =
      (stine C ⊗ₖ (1 : Matrix X' X' ℂ)) *
        P.expectExt ((P.sqrtGram ⊗ₖ (1 : Matrix X' X' ℂ)) * Y) := by
  let K' : Matrix (Fin d × X') (Fin d × X) ℂ :=
    Matrix.of fun q₁ q₂ =>
      ∑ s : Fin (k' + 1), ∑ p₁ : Fin d × (Fin (k' + 1) → Fin d),
        ∑ x₂ : Fin (k' + 1) → Fin d, ∑ x' : Fin k' → Fin d,
          P.polarAmp s x' p₁ * Y (p₁, q₁.2) ((q₂.1, x₂), q₂.2) *
            (star (portScale k') * ∑ w' : Fin k' → Fin d,
              star (P.rt' x' w') * P.rt x₂ (Fin.insertNth s q₁.1 w'))
  have hfac : (P.junkMap C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * (P.decoderEnv I ⊗ₖ (1 : Matrix X' X' ℂ)) *
      progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ)) =
      (stine C ⊗ₖ (1 : Matrix X' X' ℂ)) * K' := by
    have hlhs_eq : (P.junkMap C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ *
        (P.decoderEnv I ⊗ₖ (1 : Matrix X' X' ℂ)) * progLift I Y *
        (P.progT C ⊗ₖ (1 : Matrix X X ℂ)) =
        (((P.junkMap C)ᴴ * P.decoderEnv I) ⊗ₖ (1 : Matrix X' X' ℂ)) *
          (progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ))) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_assoc]
    rw [hlhs_eq]
    ext ⟨⟨t', i⟩, ξ'⟩ ⟨t, ξ⟩
    rw [Matrix.mul_apply, sum_kron_one_mul, Matrix.mul_apply, sum_kron_one_mul]
    simp only [stine_apply, K', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc ∑ p₁, ∑ o₁, ∑ e₁,
            ((P.junkMap C)ᴴ * P.decoderEnv I) (t', i) ((p₁, o₁), e₁) *
              (progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ))) (((p₁, o₁), e₁), ξ') (t, ξ)
        = ∑ p₁, ∑ o₁, ∑ e₁, ∑ s : Fin (k' + 1), ∑ x₂ : Fin (k' + 1) → Fin d, ∑ x' : Fin k' → Fin d,
            P.polarAmp s x' p₁ * Y (p₁, ξ') ((t, x₂), ξ) *
              (if o₁ s = t' ∧ e₁ s = i then
                star (P.junkVec C (s, x', s.removeNth o₁) (s.removeNth e₁)) *
                  progCalls P.rt C x₂ o₁ e₁
               else 0) := by
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun o₁ _ =>
            Finset.sum_congr rfl fun e₁ _ => ?_
          rw [P.junkMap_adj_decoderEnv_apply C t' i p₁ o₁ e₁,
            P.progLift_mul_progT_kron_apply C Y p₁ o₁ e₁ ξ' t ξ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h : o₁ s = t' ∧ e₁ s = i
          · rw [if_pos h, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [if_pos h]
            ring
          · rw [if_neg h, zero_mul]
            refine (Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun x' _ => ?_).symm
            rw [if_neg h, mul_zero]
      _ = ∑ s : Fin (k' + 1), ∑ p₁, ∑ x₂ : Fin (k' + 1) → Fin d, ∑ x' : Fin k' → Fin d,
            P.polarAmp s x' p₁ * Y (p₁, ξ') ((t, x₂), ξ) *
              ∑ o₁, ∑ e₁, (if o₁ s = t' ∧ e₁ s = i then
                star (P.junkVec C (s, x', s.removeNth o₁) (s.removeNth e₁)) *
                  progCalls P.rt C x₂ o₁ e₁
               else 0) := by
          trans ∑ p₁, ∑ s : Fin (k' + 1), ∑ o₁, ∑ e₁, ∑ x₂ : Fin (k' + 1) → Fin d,
              ∑ x' : Fin k' → Fin d,
                P.polarAmp s x' p₁ * Y (p₁, ξ') ((t, x₂), ξ) *
                  (if o₁ s = t' ∧ e₁ s = i then
                    star (P.junkVec C (s, x', s.removeNth o₁) (s.removeNth e₁)) *
                      progCalls P.rt C x₂ o₁ e₁
                   else 0)
          · exact Finset.sum_congr rfl fun p₁ _ => sum_comm_three _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p₁ _ => ?_
          rw [sum_comm_three]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [sum_comm_three]
          refine Finset.sum_congr rfl fun x' _ => ?_
          simp only [← Finset.mul_sum]
      _ = ∑ s : Fin (k' + 1), ∑ p₁, ∑ x₂ : Fin (k' + 1) → Fin d, ∑ x' : Fin k' → Fin d,
            ∑ t₀ : Fin d, C i t' t₀ *
              (P.polarAmp s x' p₁ * Y (p₁, ξ') ((t, x₂), ξ) *
                (star (portScale k') * ∑ w' : Fin k' → Fin d,
                  star (P.rt' x' w') * P.rt x₂ (Fin.insertNth s t₀ w'))) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p₁ _ =>
            Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [P.sum_contract_port hC s t' i x' x₂, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₀ _ => ?_
          ring
      _ = ∑ t₀ : Fin d, C i t' t₀ *
            ∑ s : Fin (k' + 1), ∑ p₁, ∑ x₂ : Fin (k' + 1) → Fin d, ∑ x' : Fin k' → Fin d,
              P.polarAmp s x' p₁ * Y (p₁, ξ') ((t, x₂), ξ) *
                (star (portScale k') * ∑ w' : Fin k' → Fin d,
                  star (P.rt' x' w') * P.rt x₂ (Fin.insertNth s t₀ w')) := by
          trans ∑ s : Fin (k' + 1), ∑ p₁, ∑ t₀ : Fin d,
              ∑ x₂ : Fin (k' + 1) → Fin d, ∑ x' : Fin k' → Fin d,
                C i t' t₀ *
                  (P.polarAmp s x' p₁ * Y (p₁, ξ') ((t, x₂), ξ) *
                    (star (portScale k') * ∑ w' : Fin k' → Fin d,
                      star (P.rt' x' w') * P.rt x₂ (Fin.insertNth s t₀ w')))
          · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p₁ _ =>
              sum_comm_three _
          rw [sum_comm_three]
          refine Finset.sum_congr rfl fun t₀ _ => ?_
          simp only [← Finset.mul_sum]
  have hK' : K' = P.expectExt ((P.sqrtGram ⊗ₖ (1 : Matrix X' X' ℂ)) * Y) := by
    have hV : (stine C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * (stine C ⊗ₖ (1 : Matrix X' X' ℂ)) = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, stine_isometry hC,
        Matrix.one_mul, one_kronecker_one]
    have hK'_eq : K' = (stine C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ *
        ((P.junkMap C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * (P.decoderEnv I ⊗ₖ (1 : Matrix X' X' ℂ)) *
          progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ))) := by
      rw [hfac, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [hK'_eq]
    have hW : (stine C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * (P.junkMap C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ *
        (P.decoderEnv I ⊗ₖ (1 : Matrix X' X' ℂ)) =
        (P.progT C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ *
          progLift I (P.sqrtGram ⊗ₖ (1 : Matrix X' X' ℂ)) := by
      rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
        conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.one_mul, P.stine_junk_decoder C, progLift_kronecker_one, ← mul_kronecker_mul,
        Matrix.one_mul]
    calc (stine C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ *
          ((P.junkMap C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * (P.decoderEnv I ⊗ₖ (1 : Matrix X' X' ℂ)) *
            progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ)))
        = ((stine C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ * (P.junkMap C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ *
            (P.decoderEnv I ⊗ₖ (1 : Matrix X' X' ℂ))) *
            progLift I Y * (P.progT C ⊗ₖ (1 : Matrix X X ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = (P.progT C ⊗ₖ (1 : Matrix X' X' ℂ))ᴴ *
            (progLift I (P.sqrtGram ⊗ₖ (1 : Matrix X' X' ℂ)) * progLift I Y) *
            (P.progT C ⊗ₖ (1 : Matrix X X ℂ)) := by
          rw [hW]
          simp only [Matrix.mul_assoc]
      _ = P.expectExt ((P.sqrtGram ⊗ₖ (1 : Matrix X' X' ℂ)) * Y) := by
          rw [progLift_mul, P.progT_expectExt hC]
  rw [hfac, hK']

/-- **Eq. `port-projection` without external registers** (UB §2.10, one-`A` route 0 with
`Y = A_i ⊗ 1_ℐ`): `Λ_C† U_C^ℰ (Y ⊗ 1_{𝒪ℰ}) T_C = V_C E_C[√G_C Y]`. -/
theorem port_projection_plain {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1)
    (Y : Matrix (Fin d × (Fin (k' + 1) → Fin d)) (Fin d × (Fin (k' + 1) → Fin d)) ℂ) :
    (P.junkMap C)ᴴ * P.decoderEnv I *
        ((Y ⊗ₖ (1 : Matrix (Fin (k' + 1) → Fin d) (Fin (k' + 1) → Fin d) ℂ)) ⊗ₖ
          (1 : Matrix (Fin (k' + 1) → I) (Fin (k' + 1) → I) ℂ)) * P.progT C =
      stine C * P.expect (P.sqrtGram * Y) := by
  have h := P.port_projection hC (Y ⊗ₖ (1 : Matrix Unit Unit ℂ))
  rw [progLift_kronecker_one, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul] at h
  simp only [Matrix.one_mul] at h
  rw [P.expectExt_kronecker, ← mul_kronecker_mul, Matrix.one_mul] at h
  ext p q
  have hpq := congrFun (congrFun h (p, ())) (q, ())
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one] using hpq

/-- **`Y = 1`** (Section 4.1, "Projecting onto that state gives `V_C E_C √G_C`"):
`Λ_C† U_C^ℰ T_C = V_C E_C √G_C`. -/
theorem junk_decoder_progT {I : Type*} [Fintype I] [DecidableEq I]
    {C : I → Matrix (Fin d) (Fin d) ℂ} (hC : ∑ i, (C i)ᴴ * C i = 1) :
    (P.junkMap C)ᴴ * P.decoderEnv I * P.progT C = stine C * P.expect P.sqrtGram := by
  have h := P.port_projection_plain hC 1
  rwa [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at h

end PortData

/-! ### The permutation cancels (Appendix G.1) -/

/-- An operator `K` from `α ⊗ 𝒳` to `α' ⊗ 𝒳'`, extended by the identity on a register `E` placed
between them: `midLift E K (((a', ε'), ξ'), ((a, ε), ξ)) = δ_{ε' ε} K ((a', ξ'), (a, ξ))`. -/
def midLift (E : Type*) [DecidableEq E] {α α' X X' : Type*} (K : Matrix (α' × X') (α × X) ℂ) :
    Matrix ((α' × E) × X') ((α × E) × X) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 then K (p.1.1, p.2) (q.1.1, q.2) else 0

@[simp] theorem midLift_apply (E : Type*) [DecidableEq E] {α α' X X' : Type*}
    (K : Matrix (α' × X') (α × X) ℂ) (a' : α') (ε' : E) (ξ' : X') (a : α) (ε : E) (ξ : X) :
    midLift E K ((a', ε'), ξ') ((a, ε), ξ) = if ε' = ε then K (a', ξ') (a, ξ) else 0 :=
  rfl

namespace PortData

variable (P : PortData d k')

/-- **The permutation cancels** (Appendix G.1: "the permutation cancels in `U_C† F U_C` whenever
`F` leaves the index and environments untouched"; UB Lemma 11 (iv)): for `F` on
`(target × Z_C) ⊗ 𝒳` whose entries vanish unless both labels have the same saved index,
`(U_C^ℰ ⊗ 1)† (F ⊗ 1_{ℰ_sel ℰ'}) (U_C^ℰ ⊗ 1) = (U_C ⊗ 1)† F (U_C ⊗ 1) ⊗ 1_ℰ`. -/
theorem decoderEnv_conj (I : Type*) [Fintype I] [DecidableEq I] {X : Type*} [Fintype X]
    [DecidableEq X] (F : Matrix ((Fin d × ZC d k') × X) ((Fin d × ZC d k') × X) ℂ)
    (hF : ∀ p q, F p q ≠ 0 → zcSlot p.1.2 = zcSlot q.1.2) :
    (P.decoderEnv I ⊗ₖ (1 : Matrix X X ℂ))ᴴ * midLift (I × (Fin k' → I)) F *
        (P.decoderEnv I ⊗ₖ (1 : Matrix X X ℂ)) =
      midLift (Fin (k' + 1) → I)
        ((P.decoder ⊗ₖ (1 : Matrix X X ℂ))ᴴ * F * (P.decoder ⊗ₖ (1 : Matrix X X ℂ))) := by
  ext ⟨⟨q₁, e₁⟩, ξ₁⟩ ⟨⟨q₂, e₂⟩, ξ₂⟩
  rw [conjTranspose_mul_mul_apply, sum_star_kron_one_mul,
    midLift_apply, conjTranspose_mul_mul_apply, sum_star_kron_one_mul]
  simp only [sum_mul_kron_one]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p₁ : Fin d × ZC d k',
      ∑ ε₁ : I × (Fin k' → I), star (P.decoderEnv I (p₁, ε₁) (q₁, e₁)) *
        ∑ b : (Fin d × ZC d k') × (I × (Fin k' → I)),
          midLift (I × (Fin k' → I)) F ((p₁, ε₁), ξ₁) (b, ξ₂) * P.decoderEnv I b (q₂, e₂) =
      ∑ p₂ : Fin d × ZC d k', F (p₁, ξ₁) (p₂, ξ₂) *
        ∑ ε₁ : I × (Fin k' → I),
          star (P.decoderEnv I (p₁, ε₁) (q₁, e₁)) * P.decoderEnv I (p₂, ε₁) (q₂, e₂) := by
    intro p₁
    calc _ = ∑ ε₁ : I × (Fin k' → I), ∑ p₂ : Fin d × ZC d k',
            F (p₁, ξ₁) (p₂, ξ₂) *
              (star (P.decoderEnv I (p₁, ε₁) (q₁, e₁)) * P.decoderEnv I (p₂, ε₁) (q₂, e₂)) := by
          refine Finset.sum_congr rfl fun ε₁ _ => ?_
          rw [Fintype.sum_prod_type]
          have hε : ∀ p₂ : Fin d × ZC d k',
              ∑ ε₂ : I × (Fin k' → I),
                midLift (I × (Fin k' → I)) F ((p₁, ε₁), ξ₁) ((p₂, ε₂), ξ₂) *
                  P.decoderEnv I (p₂, ε₂) (q₂, e₂) =
                F (p₁, ξ₁) (p₂, ξ₂) * P.decoderEnv I (p₂, ε₁) (q₂, e₂) := by
            intro p₂
            rw [Fintype.sum_eq_single ε₁]
            · simp only [midLift_apply, if_true]
            · intro ε₂ hne
              simp only [midLift_apply, Ne.symm hne, if_false, zero_mul]
          simp only [hε, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          ring
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p₂ _ => (Finset.mul_sum _ _ _).symm
  simp only [hinner]
  have hslot : ∀ p₁ p₂ : Fin d × ZC d k',
      F (p₁, ξ₁) (p₂, ξ₂) *
        ∑ ε₁ : I × (Fin k' → I),
          star (P.decoderEnv I (p₁, ε₁) (q₁, e₁)) * P.decoderEnv I (p₂, ε₁) (q₂, e₂) =
      if e₁ = e₂ then star (P.decoder p₁ q₁) * (F (p₁, ξ₁) (p₂, ξ₂) * P.decoder p₂ q₂) else 0 := by
    intro p₁ p₂
    by_cases h0 : F (p₁, ξ₁) (p₂, ξ₂) = 0
    · simp [h0]
    · have hs : zcSlot p₁.2 = zcSlot p₂.2 := hF (p₁, ξ₁) (p₂, ξ₂) h0
      have hsum : ∑ ε₁ : I × (Fin k' → I),
          star (P.decoderEnv I (p₁, ε₁) (q₁, e₁)) * P.decoderEnv I (p₂, ε₁) (q₂, e₂) =
          if e₁ = e₂ then star (P.decoder p₁ q₁) * P.decoder p₂ q₂ else 0 := by
        have hrew : ∀ ε₁ : I × (Fin k' → I),
            star (P.decoderEnv I (p₁, ε₁) (q₁, e₁)) * P.decoderEnv I (p₂, ε₁) (q₂, e₂) =
            star (if slotEquiv I (zcSlot p₁.2) ε₁ = e₁ then P.decoder p₁ q₁ else 0) *
              (if slotEquiv I (zcSlot p₁.2) ε₁ = e₂ then P.decoder p₂ q₂ else 0) := by
          rintro ⟨i, e'⟩
          rw [P.decoderEnv_apply, P.decoderEnv_apply, ← hs]
          rfl
        simp only [hrew]
        rw [Fintype.sum_equiv (slotEquiv I (zcSlot p₁.2)) _
          (fun e => star (if e = e₁ then P.decoder p₁ q₁ else 0) *
            (if e = e₂ then P.decoder p₂ q₂ else 0)) (fun _ => rfl)]
        rw [Fintype.sum_eq_single e₁]
        · by_cases he : e₁ = e₂ <;> simp [he]
        · intro e he
          simp [he]
      rw [hsum]
      by_cases he : e₁ = e₂
      · simp only [he, if_true]
        ring
      · simp only [he, if_false, mul_zero]
  simp only [hslot]
  by_cases he : e₁ = e₂
  · simp only [he, if_true, Finset.mul_sum]
  · simp only [he, if_false, Finset.sum_const_zero]

/-- **The permutation cancels for operators on the target and external registers** (UB Lemma 11
(iv): `X(F) = U^ℰ† (F ⊗ 1) U^ℰ = U† (F ⊗ 1) U` for `F` on `𝒯 ⊗ 𝒳`). -/
theorem decoderEnv_conj_target (I : Type*) [Fintype I] [DecidableEq I] {X : Type*} [Fintype X]
    [DecidableEq X] (F : Matrix (Fin d × X) (Fin d × X) ℂ) :
    (P.decoderEnv I ⊗ₖ (1 : Matrix X X ℂ))ᴴ * midLift (I × (Fin k' → I)) (midLift (ZC d k') F) *
        (P.decoderEnv I ⊗ₖ (1 : Matrix X X ℂ)) =
      midLift (Fin (k' + 1) → I)
        ((P.decoder ⊗ₖ (1 : Matrix X X ℂ))ᴴ * midLift (ZC d k') F *
          (P.decoder ⊗ₖ (1 : Matrix X X ℂ))) :=
  P.decoderEnv_conj I _ fun p q h => by
    have hpq : p.1.2 = q.1.2 := by
      by_contra hne
      exact h (if_neg hne)
    exact congrArg zcSlot hpq

end PortData

end

end Indefinite.UB
