import Indefinite.UBBellProgram

/-!
# Lemma 11, part A: the operators of the `A` side (`UBCrossingA`)

Upper-bound track, wave 2 (milestone M4, together with `UBCrossing`).  Paper: Lemma 11
(`lem:upper-crossing`) in Appendix G.3 (`app:two-programs`, `sections/decoder.tex`) and the
operators of Sections 4.2–4.3 (`sections/ports.tex`: "the last batch encodes it by `J = √G_A T`",
`X = U†DU`, `S = JT†`, `W = Λ_A†U`).  Plans: Tier C outline Part 3.6 and the Part 5.5 row
`UBCrossing` (this file is the self-contained first part of that module; consumers import
`UBCrossing`, which imports this file); upper-bound outline §5.2 module 10 and §2.2 (S5, C1, S8,
Lemma 11 (i)–(ii), E6, E7, FLAG-11).

## Setting

The Bell port data `bellData d m'` with `m = m' + 1` ports (`UBBellProgram`) and a Kraus family
`A : I → Matrix (Fin d) (Fin d) ℂ`; completeness `hA : ∑ i, (A i)ᴴ * A i = 1` is assumed exactly
where it is needed.  Register types: `AReg0 d m' = (target × ℐ) × 𝒪` (the accessible registers of
one `A` program) and `AReg d m' I = AReg0 d m' × ℰ` (with the environments).  The operators of
UB §2.2:
* `crossT m' A = T = T_A`, `crossJ m' A = J = (√G ⊗ 1) T`, `crossJhat d m' = Ĵ = (√G ⊗ 1) T̂`;
* `crossW m' A = W = Λ_A† U_A^ℰ` and `stine A = V = V_A` (`UBPortDecoder`);
* `crossP m' A = P = J J†` (and `Q = 1 − P`), `crossS m' A = S = J T†`;
* `crossXacc m' F = U_A† (F ⊗ 1) U_A` (the accessible decoder, as the circuit applies it) and
  `crossX m' I F = X(F) = U_A^ℰ† (F ⊗ 1) U_A^ℰ` (with environments, as in `TwoProg`), for `F` on
  the decoded target and external registers `𝒳` ("registers disjoint from the `A` program").

`γ` is `bellGamma d m'` and `a_A = d²/m` is written `(d : ℝ) ^ 2 / ((m' : ℝ) + 1)`.

## Contents

* S5, C1, S8: `crossT_isometry`, `crossJ_isometry`, `crossJhat_isometry`, `crossJ_apply_env`
  (`J` is `Ĵ` followed by the calls), `decoderEnv_mul_crossJ` (`U J = Λ V`), `W_adj_stine`
  (`W† V = J`), `crossW_mul_crossJ` (`W J = V`), `norm_crossW_le`, `crossP_isHermitian`,
  `crossP_mul_self`, `Q_W_adj` (`Q W† = W† (1 − V V†)`).
* Lemma 11 (i), (ii): `lemma11_i`, `conjTranspose_crossT_mul_crossJ`, `lemma11_ii` (FLAG-11: the
  bound `(d² − 1)/m` is slightly stronger than the paper's `a_A`), `norm_Q_crossT_le`.
* E6, E7: `S_split` (`S P = γ P`, `‖S Q‖ ≤ √a_A`).
* The algebra of `X(F)`: `crossXacc_*`, `crossX_*`, `crossX_eq_midLift` ("the permutation
  cancels"), `crossX_mul_crossJ` (`X(F) J = W† F V`, the first step of Lemma 11 (iv)),
  `crossJ_kronecker_mul_conjTranspose`, and helpers on `midLift` in `UBCrossingAux`.

Lemma 11 (iii), (iv), the main computation and the bundled `lemma11` are in `UBCrossing`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace Indefinite.UB

noncomputable section

/-! ### Register types -/

/-- The accessible registers of one `A` program, `(target × ℐ) × 𝒪`: the target, the `m`
retained halves `ℐ` and the `m` ports `𝒪` (`m = m' + 1`).  The output space of `Ĵ` and the input
space of the decoder `U_A`. -/
abbrev AReg0 (d m' : ℕ) : Type :=
  (Fin d × (Fin (m' + 1) → Fin d)) × (Fin (m' + 1) → Fin d)

/-- The registers of one `A` program with its environments, `((target × ℐ) × 𝒪) × ℰ`: the output
space of `T` and `J`, the space of `P`, `Q` and `S`, and the input space of `U_A^ℰ`. -/
abbrev AReg (d m' : ℕ) (I : Type*) :=
  AReg0 d m' × (Fin (m' + 1) → I)

/-! ### Instances and helpers on `midLift` -/

namespace UBCrossingAux

/-! The structural search for `DecidableEq` through these nested products exceeds
`synthInstance.maxSize` as soon as one more factor is added (for instance
`DecidableEq (Fin d × ZC d m')`, or `DecidableEq (AReg d m' I × 𝒳)`, needed by
`1 : Matrix (AReg d m' I × 𝒳) _ ℂ` and by the operator norm).  These instances are available to
every module importing `UBCrossing`. -/

/-- `DecidableEq` of the accessible registers of an `A` program in one step. -/
instance instDecidableEqAReg0 (d m' : ℕ) : DecidableEq (AReg0 d m') :=
  inferInstanceAs (DecidableEq ((Fin d × (Fin (m' + 1) → Fin d)) × (Fin (m' + 1) → Fin d)))

/-- `DecidableEq` of the registers of an `A` program with its environments in one step. -/
instance instDecidableEqAReg (d m' : ℕ) (I : Type*) [DecidableEq I] :
    DecidableEq (AReg d m' I) :=
  inferInstanceAs (DecidableEq (AReg0 d m' × (Fin (m' + 1) → I)))

/-- `DecidableEq` of the output `target × Z_A` of the decoder `U_A` in one step. -/
instance instDecidableEqTargetZC (d m' : ℕ) : DecidableEq (Fin d × ZC d m') :=
  haveI : DecidableEq (ZC d m') := inferInstance
  inferInstance

/-- `DecidableEq` of the output `(target × Z_A) × (ℰ_sel × ℰ')` of `U_A^ℰ` and `Λ_A`. -/
instance instDecidableEqADec (d m' : ℕ) (I : Type*) [DecidableEq I] :
    DecidableEq ((Fin d × ZC d m') × (I × (Fin m' → I))) :=
  inferInstance

theorem sum_kron_one_mul {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, (A ⊗ₖ (1 : Matrix p p ℂ)) (i, k) b * f b = ∑ a, A i a * f (a, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]

theorem sum_mul_kron_one {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n m ℂ) (i : m) (k : p) (f : n × p → ℂ) :
    ∑ b : n × p, f b * (A ⊗ₖ (1 : Matrix p p ℂ)) b (i, k) = ∑ a, f (a, k) * A a i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single k]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro b hb
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne hb, mul_zero, mul_zero]

theorem sum_comm_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

/-- Reorder `(α × X) × E` as `(α × E) × X` (the layout of `midLift`). -/
private def midLiftEquiv (α E X : Type*) : (α × X) × E ≃ (α × E) × X where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem midLiftEquiv_symm_apply (α E X : Type*) (a : α) (ε : E) (ξ : X) :
    (midLiftEquiv α E X).symm ((a, ε), ξ) = ((a, ξ), ε) :=
  rfl

private theorem midLift_eq_reindex (E : Type*) [DecidableEq E] {α α' X X' : Type*}
    (K : Matrix (α' × X') (α × X) ℂ) :
    midLift E K =
      Matrix.reindex (midLiftEquiv α' E X') (midLiftEquiv α E X) (K ⊗ₖ (1 : Matrix E E ℂ)) := by
  ext ⟨⟨a', ε'⟩, ξ'⟩ ⟨⟨a, ε⟩, ξ⟩
  simp only [midLift_apply, Matrix.reindex_apply, Matrix.submatrix_apply, midLiftEquiv_symm_apply,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem midLift_one_kronecker (E : Type*) [DecidableEq E] {α X Y : Type*}
    [DecidableEq α] (K : Matrix X Y ℂ) :
    midLift E ((1 : Matrix α α ℂ) ⊗ₖ K) = (1 : Matrix (α × E) (α × E) ℂ) ⊗ₖ K := by
  ext ⟨⟨a', ε'⟩, ξ'⟩ ⟨⟨a, ε⟩, ξ⟩
  simp only [midLift_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a' = a <;> by_cases he : ε' = ε <;> simp [ha, he]

/-- `(midLift E K)† = midLift E K†`. -/
theorem midLift_conjTranspose (E : Type*) [DecidableEq E] {α α' X X' : Type*}
    (K : Matrix (α' × X') (α × X) ℂ) : (midLift E K)ᴴ = midLift E Kᴴ := by
  rw [midLift_eq_reindex, midLift_eq_reindex, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- `midLift E` is multiplicative. -/
theorem midLift_mul (E : Type*) [Fintype E] [DecidableEq E] {α α' α'' X X' X'' : Type*}
    [Fintype α'] [Fintype X'] (K : Matrix (α'' × X'') (α' × X') ℂ)
    (L : Matrix (α' × X') (α × X) ℂ) :
    midLift E (K * L) = midLift E K * midLift E L := by
  rw [midLift_eq_reindex, midLift_eq_reindex, midLift_eq_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- `midLift E 1 = 1`. -/
theorem midLift_one (E : Type*) [DecidableEq E] {α X : Type*} [DecidableEq α] [DecidableEq X] :
    midLift E (1 : Matrix (α × X) (α × X) ℂ) = 1 := by
  rw [midLift_eq_reindex, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

/-- `midLift E 0 = 0`. -/
theorem midLift_zero (E : Type*) [DecidableEq E] {α α' X X' : Type*} :
    midLift E (0 : Matrix (α' × X') (α × X) ℂ) = 0 := by
  ext ⟨⟨a', ε'⟩, ξ'⟩ ⟨⟨a, ε⟩, ξ⟩
  simp

/-- `midLift E` is additive. -/
theorem midLift_add (E : Type*) [DecidableEq E] {α α' X X' : Type*}
    (K L : Matrix (α' × X') (α × X) ℂ) : midLift E (K + L) = midLift E K + midLift E L := by
  ext ⟨⟨a', ε'⟩, ξ'⟩ ⟨⟨a, ε⟩, ξ⟩
  simp only [midLift_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `midLift E` is `ℂ`-homogeneous. -/
theorem midLift_smul (E : Type*) [DecidableEq E] {α α' X X' : Type*} (c : ℂ)
    (K : Matrix (α' × X') (α × X) ℂ) : midLift E (c • K) = c • midLift E K := by
  ext ⟨⟨a', ε'⟩, ξ'⟩ ⟨⟨a, ε⟩, ξ⟩
  simp only [midLift_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-- `‖midLift E K‖ ≤ ‖K‖`: `midLift E K` is `K ⊗ 1_E` with its tensor factors reordered (a
reindexing, `TC.norm_reindex`, `TC.norm_kronecker_one_le`). -/
theorem norm_midLift_le (E : Type*) [Fintype E] [DecidableEq E] {α α' X X' : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] (K : Matrix (α' × X') (α × X) ℂ) :
    ‖midLift E K‖ ≤ ‖K‖ := by
  rw [midLift_eq_reindex, TC.norm_reindex]
  exact TC.norm_kronecker_one_le K

end UBCrossingAux

/-! ### The operators of the `A` side (UB §2.2) -/

section Operators

variable {d : ℕ} [NeZero d]

/-- **UB §2.2, `T`** (Section 4.2, S3: "the first batch `T` leaves the target free"): the Bell
port program of `m = m' + 1` ports followed by its `m` calls to `A`, keeping the environments,
`T = T_A : 𝒯 → ((𝒯 × ℐ) × 𝒪) × ℰ`. -/
def crossT (m' : ℕ) {I : Type*} (A : I → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (AReg d m' I) (Fin d) ℂ :=
  (bellData d m').progT A

/-- **UB D8, `J = (√G_A ⊗ 1_{𝒪ℰ}) T`** (Section 4.2: "the last batch encodes it by
`J = √G_A T`"): the encoding second `A` program. -/
def crossJ (m' : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (A : I → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (AReg d m' I) (Fin d) ℂ :=
  (((bellData d m').sqrtGram ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
      (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ)) * crossT m' A

/-- **UB §2.2, `W = Λ_A† U_A^ℰ`** (Section 4.2: "write `W = Λ_A† U`"): the decoder with
environments followed by the
projection onto the junk state of `Λ_A`, from `((𝒯 × ℐ) × 𝒪) × ℰ` to `𝒯 × ℰ_sel`. -/
def crossW (m' : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (A : I → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × I) (AReg d m' I) ℂ :=
  ((bellData d m').junkMap A)ᴴ * (bellData d m').decoderEnv I

/-- **Lemma 11, `P = J J†`**, the projection onto the subspace encoded by `J` (an orthogonal
projection when `A` is complete: `crossP_isHermitian`, `crossP_mul_self`). -/
def crossP (m' : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (A : I → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (AReg d m' I) (AReg d m' I) ℂ :=
  crossJ m' A * (crossJ m' A)ᴴ

/-- **UB §2.2, `S = J T†`** (Section 4.2): the change of batches. -/
def crossS (m' : ℕ) {I : Type*} [Fintype I] [DecidableEq I] (A : I → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (AReg d m' I) (AReg d m' I) ℂ :=
  crossJ m' A * (crossT m' A)ᴴ

/-- **The accessible conjugation `U_A† (F ⊗ 1) U_A`** (UB §2.9: `X₁ = U_Aᴴ (D ⊗ 1) U_A` acting on
`(t, ℐ¹, O¹, ℐ^B)` in the circuit): for `F` on the decoded target and external registers `𝒳`,
the decoder `U_A` (without environments) on `(target × ℐ) × 𝒪`, then `F` on `(target, 𝒳)` as the
identity on `Z_A`, then `U_A†`. -/
def crossXacc (m' : ℕ) {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) : Matrix (AReg0 d m' × 𝒳) (AReg0 d m' × 𝒳) ℂ :=
  ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ * midLift (ZC d m') F *
    ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))

/-- **Lemma 11, `X(F) = U^ℰ† (F ⊗ 1) U^ℰ`** (UB §2.2 (iv), Section 4.2 `X = U† D U`): for `F` on
the decoded target and external registers `𝒳` (registers disjoint from `ℐ_A, 𝒪_A, ℰ_A, Z_A`),
the decoder with environments `U_A^ℰ`, then `F` as the identity on `Z_A` and on the selected and
unused environments, then `U_A^ℰ†`.  The permutation of the environments cancels:
`crossX_eq_midLift`. -/
def crossX (m' : ℕ) (I : Type*) [Fintype I] [DecidableEq I] {𝒳 : Type*} [Fintype 𝒳]
    [DecidableEq 𝒳] (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    Matrix (AReg d m' I × 𝒳) (AReg d m' I × 𝒳) ℂ :=
  ((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ *
      midLift (I × (Fin m' → I)) (midLift (ZC d m') F) *
    ((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))

end Operators

/-- **S5, `Ĵ = (√G_A ⊗ 1_𝒪) T̂_A`** ("the same reasoning implements `J`: `Ĵ := √G_A T̂_A` is a
known isometry and `J = V_A^{⊗m} Ĵ`"): the encoding program before its calls, a known isometry
(`crossJhat_isometry`); `J` is `Ĵ` followed by the calls (`crossJ_apply_env`). -/
def crossJhat (d m' : ℕ) [NeZero d] : Matrix (AReg0 d m') (Fin d) ℂ :=
  ((bellData d m').sqrtGram ⊗ₖ (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) *
    (bellData d m').progHat

/-! ### S5, C1, S8: isometries and the lower route -/

section Identities

variable {d : ℕ} [NeZero d] (m' : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
  {A : I → Matrix (Fin d) (Fin d) ℂ}

/-- `T` is an isometry (`progT_isometry`, UB A0). -/
theorem crossT_isometry (hA : ∑ i, (A i)ᴴ * A i = 1) : (crossT m' A)ᴴ * crossT m' A = 1 :=
  (bellData d m').progT_isometry hA

/-- **C1**: `J` is an isometry, `J† J = T† (G ⊗ 1) T = 1` (`progT_gram`, UB A1'). -/
theorem crossJ_isometry (hA : ∑ i, (A i)ᴴ * A i = 1) : (crossJ m' A)ᴴ * crossJ m' A = 1 := by
  have hS : (((bellData d m').sqrtGram ⊗ₖ
          (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ))ᴴ *
      (((bellData d m').sqrtGram ⊗ₖ
          (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ)) =
      ((bellData d m').gram ⊗ₖ
          (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, (bellData d m').sqrtGram_isHermitian.eq,
      conjTranspose_one, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      (bellData d m').sqrtGram_mul_self, Matrix.mul_one, Matrix.mul_one]
  rw [crossJ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (crossT m' A), hS,
    ← Matrix.mul_assoc]
  exact (bellData d m').progT_gram hA

variable (d) in
/-- **S5**: `Ĵ` is a known isometry, `Ĵ† Ĵ = T̂† (G ⊗ 1) T̂ = 1` (`progHat_gram`, UB A0, A1'). -/
theorem crossJhat_isometry : (crossJhat d m')ᴴ * crossJhat d m' = 1 := by
  have hS : ((bellData d m').sqrtGram ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ))ᴴ *
      ((bellData d m').sqrtGram ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) =
      (bellData d m').gram ⊗ₖ (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ) := by
    rw [conjTranspose_kronecker, (bellData d m').sqrtGram_isHermitian.eq, conjTranspose_one,
      ← mul_kronecker_mul, (bellData d m').sqrtGram_mul_self, Matrix.mul_one]
  rw [crossJhat, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (bellData d m').progHat, hS, ← Matrix.mul_assoc]
  exact (bellData d m').progHat_gram

variable (A) in
/-- **S5, `J = V_A^{⊗m} Ĵ`**: the slice of `J` at the environments `e` is `Ĵ` followed by the
calls `⊗_s A_{e s}` on the ports (the calls act on `𝒪` only and commute with `√G` on `𝒯ℐ`;
`progT_apply_env`). -/
theorem crossJ_apply_env (q : AReg0 d m') (e : Fin (m' + 1) → I) (t : Fin d) :
    crossJ m' A (q, e) t =
      (((1 : Matrix (Fin d × (Fin (m' + 1) → Fin d)) (Fin d × (Fin (m' + 1) → Fin d)) ℂ) ⊗ₖ
          prodOp fun s => A (e s)) * crossJhat d m') q t := by
  have hcomm : ((bellData d m').sqrtGram ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) *
      ((1 : Matrix (Fin d × (Fin (m' + 1) → Fin d)) (Fin d × (Fin (m' + 1) → Fin d)) ℂ) ⊗ₖ
        prodOp fun s => A (e s)) =
      ((1 : Matrix (Fin d × (Fin (m' + 1) → Fin d)) (Fin d × (Fin (m' + 1) → Fin d)) ℂ) ⊗ₖ
        prodOp fun s => A (e s)) *
      ((bellData d m').sqrtGram ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [crossJ, crossT, Matrix.mul_apply, UBCrossingAux.sum_kron_one_mul]
  calc ∑ a, ((bellData d m').sqrtGram ⊗ₖ
          (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) q a *
          (bellData d m').progT A (a, e) t
      = (((bellData d m').sqrtGram ⊗ₖ
            (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) *
          (((1 : Matrix (Fin d × (Fin (m' + 1) → Fin d)) (Fin d × (Fin (m' + 1) → Fin d)) ℂ) ⊗ₖ
            prodOp fun s => A (e s)) * (bellData d m').progHat)) q t := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [(bellData d m').progT_apply_env A a e t]
    _ = (((1 : Matrix (Fin d × (Fin (m' + 1) → Fin d)) (Fin d × (Fin (m' + 1) → Fin d)) ℂ) ⊗ₖ
            prodOp fun s => A (e s)) * crossJhat d m') q t := by
        rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, crossJhat]

variable (A) in
/-- **S8, eq. `upper-port`**: `U_A^ℰ J = Λ_A V_A` (`upper_port`; no completeness needed). -/
theorem decoderEnv_mul_crossJ :
    (bellData d m').decoderEnv I * crossJ m' A = (bellData d m').junkMap A * stine A := by
  rw [crossJ, crossT, ← Matrix.mul_assoc]
  exact (bellData d m').upper_port A

variable (A) in
/-- **Lemma 11, proof of (iii), first step**: `W† V = U^ℰ† Λ V = U^ℰ† U^ℰ √G T = J`
(`upper_port`, `decoderEnv_isometry`; no completeness needed). -/
theorem W_adj_stine : (crossW m' A)ᴴ * stine A = crossJ m' A := by
  rw [crossW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← (bellData d m').upper_port A, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (bellData d m').decoderEnv_isometry I, Matrix.one_mul, crossJ, crossT]

/-- **S8, the lower route is exact**: `W J = Λ† U^ℰ J = Λ† Λ V = V` (`Λ† Λ = 1`). -/
theorem crossW_mul_crossJ (hA : ∑ i, (A i)ᴴ * A i = 1) : crossW m' A * crossJ m' A = stine A := by
  rw [crossW, crossJ, crossT, Matrix.mul_assoc, ← Matrix.mul_assoc ((bellData d m').decoderEnv I),
    (bellData d m').upper_port A, ← Matrix.mul_assoc, (bellData d m').junkMap_isometry hA,
    Matrix.one_mul]

/-- `W` is a contraction (`Λ` and `U^ℰ` are isometries). -/
theorem norm_crossW_le (hA : ∑ i, (A i)ᴴ * A i = 1) : ‖crossW m' A‖ ≤ 1 := by
  have h1 := TC.norm_le_one_of_isometry ((bellData d m').junkMap_isometry hA)
  have h2 := TC.norm_le_one_of_isometry ((bellData d m').decoderEnv_isometry I)
  rw [← Matrix.l2_opNorm_conjTranspose ((bellData d m').junkMap A)] at h1
  rw [crossW]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

variable (A) in
/-- `P = J J†` is Hermitian. -/
theorem crossP_isHermitian : (crossP m' A).IsHermitian :=
  isHermitian_mul_conjTranspose_self _

/-- `P` is idempotent (`J† J = 1`). -/
theorem crossP_mul_self (hA : ∑ i, (A i)ᴴ * A i = 1) :
    crossP m' A * crossP m' A = crossP m' A := by
  rw [crossP, Matrix.mul_assoc, ← Matrix.mul_assoc (crossJ m' A)ᴴ, crossJ_isometry m' hA,
    Matrix.one_mul]

/-- **Lemma 11, proof of (iii), step 1**: `P W† = J (W J)† = J V† = W† V V†`, hence
`Q W† = W† (1 − V V†)`. -/
theorem Q_W_adj (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (1 - crossP m' A) * (crossW m' A)ᴴ = (crossW m' A)ᴴ * (1 - stine A * (stine A)ᴴ) := by
  have h1 : crossP m' A * (crossW m' A)ᴴ = crossJ m' A * (stine A)ᴴ := by
    rw [crossP, Matrix.mul_assoc, ← conjTranspose_mul, crossW_mul_crossJ m' hA]
  have h2 : (crossW m' A)ᴴ * (stine A * (stine A)ᴴ) = crossJ m' A * (stine A)ᴴ := by
    rw [← Matrix.mul_assoc, W_adj_stine]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h1, h2]

/-! ### Lemma 11 (i) and (ii) -/

/-- **Lemma 11 (i)**: `J† T = T† (√G ⊗ 1) T = E_A √G = γ · 1` (`progT_sqrtGram_scalar`: A0 and
the unitary invariance of `√G`, UB §2.2 (i)). -/
theorem lemma11_i (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (crossJ m' A)ᴴ * crossT m' A = ((bellGamma d m' : ℝ) : ℂ) • 1 := by
  have hS : (((bellData d m').sqrtGram ⊗ₖ
          (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ))ᴴ =
      ((bellData d m').sqrtGram ⊗ₖ
          (1 : Matrix (Fin (m' + 1) → Fin d) (Fin (m' + 1) → Fin d) ℂ)) ⊗ₖ
        (1 : Matrix (Fin (m' + 1) → I) (Fin (m' + 1) → I) ℂ) := by
    simp only [conjTranspose_kronecker, (bellData d m').sqrtGram_isHermitian.eq, conjTranspose_one]
  rw [crossJ, conjTranspose_mul, hS]
  exact progT_sqrtGram_scalar hA

/-- Lemma 11 (i), adjoint form: `T† J = T† (√G ⊗ 1) T = γ · 1`. -/
theorem conjTranspose_crossT_mul_crossJ (hA : ∑ i, (A i)ᴴ * A i = 1) :
    (crossT m' A)ᴴ * crossJ m' A = ((bellGamma d m' : ℝ) : ℂ) • 1 := by
  rw [crossJ, ← Matrix.mul_assoc]
  exact progT_sqrtGram_scalar hA

/-- **Lemma 11 (ii)** (FLAG-11): `‖Q T‖² = 1 − γ² ≤ (d² − 1)/m`.  Proof (UB §2.2 (ii)):
`(QT)†(QT) = T†T − (J†T)†(J†T) = (1 − γ²) · 1` and `‖(1 − γ²) · 1‖ = 1 − γ²` (`0 ≤ γ ≤ 1`,
`d ≥ 1`); the inequality is `one_sub_gamma_sq_le`. -/
theorem lemma11_ii (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ‖(1 - crossP m' A) * crossT m' A‖ ^ 2 = 1 - bellGamma d m' ^ 2 ∧
      1 - bellGamma d m' ^ 2 ≤ ((d : ℝ) ^ 2 - 1) / ((m' : ℝ) + 1) := by
  refine ⟨?_, one_sub_gamma_sq_le⟩
  have hQ : (1 - crossP m' A)ᴴ = 1 - crossP m' A := by
    rw [conjTranspose_sub, conjTranspose_one, (crossP_isHermitian m' A).eq]
  have hQ2 : (1 - crossP m' A) * (1 - crossP m' A) = 1 - crossP m' A := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      crossP_mul_self m' hA, sub_self, sub_zero]
  have hgram : ((1 - crossP m' A) * crossT m' A)ᴴ * ((1 - crossP m' A) * crossT m' A) =
      (((1 - bellGamma d m' ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    calc ((1 - crossP m' A) * crossT m' A)ᴴ * ((1 - crossP m' A) * crossT m' A)
        = (crossT m' A)ᴴ * ((1 - crossP m' A) * (1 - crossP m' A)) * crossT m' A := by
          rw [conjTranspose_mul, hQ]
          simp only [Matrix.mul_assoc]
      _ = (crossT m' A)ᴴ * crossT m' A -
            ((crossT m' A)ᴴ * crossJ m' A) * ((crossJ m' A)ᴴ * crossT m' A) := by
          rw [hQ2, crossP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin d) (Fin d) ℂ) -
            (((bellGamma d m' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
              (((bellGamma d m' : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
          rw [crossT_isometry m' hA, conjTranspose_crossT_mul_crossJ m' hA, lemma11_i m' hA]
      _ = (((1 - bellGamma d m' ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq,
            Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, sub_smul, one_smul]
  have hnn : 0 ≤ 1 - bellGamma d m' ^ 2 := by
    have h0 : 0 ≤ bellGamma d m' := bellGamma_nonneg
    have h1 : bellGamma d m' ≤ 1 := bellGamma_le_one
    nlinarith
  have hnorm := congrArg norm hgram
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, TC.norm_smul_one_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm
  exact hnorm

/-- Lemma 11 (ii), the form used by `TwoProg` (`hQT`): `‖Q T‖ ≤ √a_A`. -/
theorem norm_Q_crossT_le (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ‖(1 - crossP m' A) * crossT m' A‖ ≤ Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) := by
  obtain ⟨h1, h2⟩ := lemma11_ii m' hA
  refine Real.le_sqrt_of_sq_le ?_
  rw [h1]
  exact h2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-! ### E6, E7: the change of batches -/

/-- **E6, E7** (UB §2.2): `S P = J (T† J) J† = γ P`, and `‖S Q‖ = ‖T† Q‖ = ‖Q T‖ ≤ √a_A`
("Lemma 11 gives `‖QT‖ ≤ √a_A` and `‖SQ‖ = ‖QT‖`"). -/
theorem S_split (hA : ∑ i, (A i)ᴴ * A i = 1) :
    crossS m' A * crossP m' A = ((bellGamma d m' : ℝ) : ℂ) • crossP m' A ∧
      ‖crossS m' A * (1 - crossP m' A)‖ ≤ Real.sqrt ((d : ℝ) ^ 2 / ((m' : ℝ) + 1)) := by
  constructor
  · rw [crossS, crossP, Matrix.mul_assoc, ← Matrix.mul_assoc (crossT m' A)ᴴ,
      conjTranspose_crossT_mul_crossJ m' hA, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  · have hQ : (1 - crossP m' A)ᴴ = 1 - crossP m' A := by
      rw [conjTranspose_sub, conjTranspose_one, (crossP_isHermitian m' A).eq]
    rw [crossS, Matrix.mul_assoc, TC.norm_isometry_mul (crossJ_isometry m' hA), ← hQ,
      ← conjTranspose_mul, Matrix.l2_opNorm_conjTranspose]
    exact norm_Q_crossT_le m' hA

variable (A) in
/-- `P ⊗ 1_𝒳 = (J ⊗ 1)(J ⊗ 1)†`: the projection of `TwoProg` (`J * Jᴴ` with `J = crossJ ⊗ 1_B`). -/
theorem crossJ_kronecker_mul_conjTranspose (𝒳 : Type*) [Fintype 𝒳] [DecidableEq 𝒳] :
    (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ =
      crossP m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, crossP]

end Identities

/-! ### The algebra of `X(F)` -/

section XAccessible

variable {d : ℕ} [NeZero d] (m' : ℕ) {𝒳 𝒴 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] [Fintype 𝒴]
  [DecidableEq 𝒴]

private theorem decoder_kron_mul_one_kron (K : Matrix 𝒳 𝒴 ℂ) :
    ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
        ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K) =
      ((1 : Matrix (Fin d × ZC d m') (Fin d × ZC d m') ℂ) ⊗ₖ K) *
        ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒴 𝒴 ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

private theorem decoder_kron_isometry :
    ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ *
        ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    (bellData d m').decoder_isometry, Matrix.mul_one, Matrix.one_kronecker_one]

/-- `(U† (F ⊗ 1) U)† = U† (F† ⊗ 1) U`. -/
theorem crossXacc_conjTranspose (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    (crossXacc m' F)ᴴ = crossXacc m' Fᴴ := by
  rw [crossXacc, crossXacc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, UBCrossingAux.midLift_conjTranspose, Matrix.mul_assoc]

/-- `U† (F ⊗ 1) U` is Hermitian for Hermitian `F`. -/
theorem crossXacc_isHermitian {F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ} (hF : F.IsHermitian) :
    (crossXacc m' F).IsHermitian := by
  show (crossXacc m' F)ᴴ = crossXacc m' F
  rw [crossXacc_conjTranspose, hF.eq]

/-- `‖U† (F ⊗ 1) U‖ ≤ ‖F‖` (`U` is an isometry, `UBCrossingAux.norm_midLift_le`). -/
theorem norm_crossXacc_le (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    ‖crossXacc m' F‖ ≤ ‖F‖ := by
  have hUn : ‖(bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)‖ ≤ 1 :=
    TC.norm_le_one_of_isometry (decoder_kron_isometry m')
  rw [crossXacc]
  calc ‖((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ * midLift (ZC d m') F *
          ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))‖
      ≤ ‖((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ * midLift (ZC d m') F‖ *
          ‖(bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ‖ * ‖midLift (ZC d m') F‖) * 1 :=
        mul_le_mul (Matrix.l2_opNorm_mul _ _) hUn (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (1 * ‖F‖) * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hUn (UBCrossingAux.norm_midLift_le _ F) (norm_nonneg _) zero_le_one)
          zero_le_one
    _ = ‖F‖ := by ring

/-- `U† (0 ⊗ 1) U = 0`. -/
theorem crossXacc_zero : crossXacc m' (0 : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) = 0 := by
  rw [crossXacc, UBCrossingAux.midLift_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- `U† (1 ⊗ 1) U = U† U = 1` (S6: `f(X₂) U† p(D)² U f(X₂) = f(X₂)(1 + X₂) f(X₂)`). -/
theorem crossXacc_one : crossXacc m' (1 : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) = 1 := by
  rw [crossXacc, UBCrossingAux.midLift_one, Matrix.mul_one, decoder_kron_isometry m']

/-- `F ↦ U† (F ⊗ 1) U` is additive. -/
theorem crossXacc_add (F G : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    crossXacc m' (F + G) = crossXacc m' F + crossXacc m' G := by
  rw [crossXacc, crossXacc, crossXacc, UBCrossingAux.midLift_add, Matrix.mul_add, Matrix.add_mul]

/-- `F ↦ U† (F ⊗ 1) U` commutes with subtraction. -/
theorem crossXacc_sub (F G : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    crossXacc m' (F - G) = crossXacc m' F - crossXacc m' G := by
  rw [crossXacc, crossXacc, crossXacc, sub_eq_add_neg, ← neg_one_smul ℂ G,
    UBCrossingAux.midLift_add, UBCrossingAux.midLift_smul, neg_one_smul, ← sub_eq_add_neg,
    Matrix.mul_sub, Matrix.sub_mul]

/-- `F ↦ U† (F ⊗ 1) U` is `ℂ`-homogeneous. -/
theorem crossXacc_smul (c : ℂ) (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    crossXacc m' (c • F) = c • crossXacc m' F := by
  rw [crossXacc, crossXacc, UBCrossingAux.midLift_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Operators on the external registers pass through** (S4: `E_B X₁ = U† (E_B D) U`): for
`K : 𝒴 → 𝒳` (for instance the `B` program state, or `Π_B`),
`(1 ⊗ K)† U† (F ⊗ 1) U (1 ⊗ K) = U† ((1 ⊗ K)† F (1 ⊗ K) ⊗ 1) U`. -/
theorem crossXacc_conj (K : Matrix 𝒳 𝒴 ℂ) (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)ᴴ * crossXacc m' F *
        ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K) =
      crossXacc m' (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)ᴴ * F *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)) := by
  have hR := decoder_kron_mul_one_kron (d := d) m' K
  have hL : ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)ᴴ *
        ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ =
      ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒴 𝒴 ℂ))ᴴ *
        ((1 : Matrix (Fin d × ZC d m') (Fin d × ZC d m') ℂ) ⊗ₖ K)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hR, Matrix.conjTranspose_mul]
  have hmid : ((1 : Matrix (Fin d × ZC d m') (Fin d × ZC d m') ℂ) ⊗ₖ K)ᴴ *
        midLift (ZC d m') F * ((1 : Matrix (Fin d × ZC d m') (Fin d × ZC d m') ℂ) ⊗ₖ K) =
      midLift (ZC d m') (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)ᴴ * F *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)) := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← UBCrossingAux.midLift_one_kronecker, ← UBCrossingAux.midLift_one_kronecker,
      ← UBCrossingAux.midLift_mul, ← UBCrossingAux.midLift_mul]
  calc ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)ᴴ * crossXacc m' F *
          ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)
      = (((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)ᴴ *
            ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ) *
          midLift (ZC d m') F *
          (((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
            ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)) := by
        simp only [crossXacc, Matrix.mul_assoc]
    _ = ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒴 𝒴 ℂ))ᴴ *
          (((1 : Matrix (Fin d × ZC d m') (Fin d × ZC d m') ℂ) ⊗ₖ K)ᴴ *
            midLift (ZC d m') F *
            ((1 : Matrix (Fin d × ZC d m') (Fin d × ZC d m') ℂ) ⊗ₖ K)) *
          ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒴 𝒴 ℂ)) := by
        rw [hL, hR]
        simp only [Matrix.mul_assoc]
    _ = crossXacc m' (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)ᴴ * F *
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)) := by
        rw [hmid]
        rfl

private theorem crossXacc_mul_one_kronecker (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ)
    (K : Matrix 𝒳 𝒳 ℂ) :
    crossXacc m' F * ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K) =
      crossXacc m' (F * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)) := by
  calc crossXacc m' F * ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)
      = ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ * midLift (ZC d m') F *
          (((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
            ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K)) := by
        simp only [crossXacc, Matrix.mul_assoc]
    _ = ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ *
          (midLift (ZC d m') F * ((1 : Matrix (Fin d × ZC d m') (Fin d × ZC d m') ℂ) ⊗ₖ K)) *
          ((bellData d m').decoder ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) := by
        rw [decoder_kron_mul_one_kron m' K]
        simp only [Matrix.mul_assoc]
    _ = crossXacc m' (F * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)) := by
        rw [← UBCrossingAux.midLift_one_kronecker, ← UBCrossingAux.midLift_mul, crossXacc]

private theorem one_kronecker_mul_crossXacc (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ)
    (K : Matrix 𝒳 𝒳 ℂ) :
    ((1 : Matrix (AReg0 d m') (AReg0 d m') ℂ) ⊗ₖ K) * crossXacc m' F =
      crossXacc m' (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K) * F) := by
  have h := congrArg Matrix.conjTranspose (crossXacc_mul_one_kronecker m' Fᴴ Kᴴ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, crossXacc_conjTranspose,
    Matrix.conjTranspose_conjTranspose, crossXacc_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  exact h

end XAccessible

section XEnv

variable {d : ℕ} [NeZero d] (m' : ℕ) (I : Type*) [Fintype I] [DecidableEq I] {𝒳 : Type*}
  [Fintype 𝒳] [DecidableEq 𝒳]

/-- **The permutation cancels** (Appendix G.1; UB §2.2 (iv)):
`X(F) = U^ℰ† (F ⊗ 1) U^ℰ = U† (F ⊗ 1) U ⊗ 1_ℰ` (`decoderEnv_conj_target`). -/
theorem crossX_eq_midLift (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    crossX m' I F = midLift (Fin (m' + 1) → I) (crossXacc m' F) :=
  (bellData d m').decoderEnv_conj_target I F

/-- `X(F)† = X(F†)`. -/
theorem crossX_conjTranspose (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    (crossX m' I F)ᴴ = crossX m' I Fᴴ := by
  rw [crossX_eq_midLift, crossX_eq_midLift, UBCrossingAux.midLift_conjTranspose,
    crossXacc_conjTranspose]

/-- `X(F)` is Hermitian for Hermitian `F` (`TwoProg.hXh`). -/
theorem crossX_isHermitian {F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ} (hF : F.IsHermitian) :
    (crossX m' I F).IsHermitian := by
  show (crossX m' I F)ᴴ = crossX m' I F
  rw [crossX_conjTranspose, hF.eq]

/-- `‖X(F)‖ ≤ ‖F‖` (`U^ℰ` is an isometry; `TwoProg.hXn`, `hXPin`). -/
theorem norm_crossX_le (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) : ‖crossX m' I F‖ ≤ ‖F‖ := by
  rw [crossX_eq_midLift]
  exact (UBCrossingAux.norm_midLift_le _ _).trans (norm_crossXacc_le m' F)

/-- `X(0) = 0`. -/
theorem crossX_zero : crossX m' I (0 : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) = 0 := by
  rw [crossX_eq_midLift, crossXacc_zero, UBCrossingAux.midLift_zero]

/-- Operators on the external registers pass through on the right:
`X(F) (1 ⊗ K) = X(F (1 ⊗ K))` (`TwoProg`: `X Π = X(D Π)`). -/
theorem crossX_mul_one_kronecker (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) (K : Matrix 𝒳 𝒳 ℂ) :
    crossX m' I F * ((1 : Matrix (AReg d m' I) (AReg d m' I) ℂ) ⊗ₖ K) =
      crossX m' I (F * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K)) := by
  rw [crossX_eq_midLift, crossX_eq_midLift, ← UBCrossingAux.midLift_one_kronecker,
    ← UBCrossingAux.midLift_mul, crossXacc_mul_one_kronecker]

/-- Operators on the external registers pass through on the left:
`(1 ⊗ K) X(F) = X((1 ⊗ K) F)` (`TwoProg`: `Π X Π = X(Π D Π) = 0`). -/
theorem one_kronecker_mul_crossX (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) (K : Matrix 𝒳 𝒳 ℂ) :
    ((1 : Matrix (AReg d m' I) (AReg d m' I) ℂ) ⊗ₖ K) * crossX m' I F =
      crossX m' I (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K) * F) := by
  rw [crossX_eq_midLift, crossX_eq_midLift, ← UBCrossingAux.midLift_one_kronecker,
    ← UBCrossingAux.midLift_mul, one_kronecker_mul_crossXacc]

variable {I} in
private theorem midLift_mul_junkMap_kron (A : I → Matrix (Fin d) (Fin d) ℂ)
    (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    midLift (I × (Fin m' → I)) (midLift (ZC d m') F) *
        ((bellData d m').junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) =
      ((bellData d m').junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * midLift I F := by
  ext ⟨⟨⟨t', z⟩, ⟨i', e'⟩⟩, ξ'⟩ ⟨⟨t, i⟩, ξ⟩
  rw [Matrix.mul_apply, UBCrossingAux.sum_mul_kron_one,
    Matrix.mul_apply, UBCrossingAux.sum_kron_one_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single t]
  · rw [Fintype.sum_eq_single z]
    · rw [Fintype.sum_prod_type, Fintype.sum_eq_single i']
      · rw [Fintype.sum_eq_single e']
        · rw [Fintype.sum_prod_type, Fintype.sum_eq_single t']
          · rw [Fintype.sum_eq_single i']
            · simp only [midLift_apply, PortData.junkMap_apply, and_self, if_true]
              by_cases hi : i' = i
              · simp only [hi, and_self, if_true]
                ring
              · simp only [hi, and_false, if_false, mul_zero]
            · intro i₁ hi₁
              simp only [PortData.junkMap_apply, Ne.symm hi₁, and_false, if_false, zero_mul]
          · intro t₁ ht₁
            refine Finset.sum_eq_zero fun i₁ _ => ?_
            simp only [PortData.junkMap_apply, Ne.symm ht₁, false_and, if_false, zero_mul]
        · intro e₁ he₁
          simp only [midLift_apply, Prod.mk.injEq, Ne.symm he₁, and_false, if_false, zero_mul]
      · intro i₁ hi₁
        refine Finset.sum_eq_zero fun e₁ _ => ?_
        simp only [midLift_apply, Prod.mk.injEq, Ne.symm hi₁, false_and, if_false, zero_mul]
    · intro z₁ hz₁
      refine Finset.sum_eq_zero fun ε₁ _ => ?_
      simp only [midLift_apply, Ne.symm hz₁, if_false, ite_self, zero_mul]
  · intro t₁ ht₁
    refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun ⟨i₁, e₁⟩ _ => ?_
    simp only [PortData.junkMap_apply, ht₁, false_and, if_false, mul_zero]

variable {I} in
/-- **Lemma 11, proof of (iv), step 1**: `X(F) J = U^ℰ† (F ⊗ 1) Λ V = U^ℰ† Λ (F ⊗ 1_{ℰ_sel}) V
= W† (F ⊗ 1_{ℰ_sel}) V` ("`F` commutes with appending `λ`"; `upper_port`, no completeness
needed).  Here `midLift I F` is `F` on `(target, 𝒳)` as the identity on the selected
environment. -/
theorem crossX_mul_crossJ (A : I → Matrix (Fin d) (Fin d) ℂ)
    (F : Matrix (Fin d × 𝒳) (Fin d × 𝒳) ℂ) :
    crossX m' I F * (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) =
      ((crossW m' A)ᴴ ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * midLift I F * (stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) := by
  have h1 : ((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
        (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) =
      ((bellData d m').junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
        (stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      decoderEnv_mul_crossJ m' A]
  have h2 : ((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ *
        ((bellData d m').junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) =
      (crossW m' A)ᴴ ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, crossW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc crossX m' I F * (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))
      = ((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ *
          midLift (I × (Fin m' → I)) (midLift (ZC d m') F) *
          (((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) *
            (crossJ m' A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))) := by
        simp only [crossX, Matrix.mul_assoc]
    _ = ((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ *
          (midLift (I × (Fin m' → I)) (midLift (ZC d m') F) *
            ((bellData d m').junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))) *
          (stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = (((bellData d m').decoderEnv I ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))ᴴ *
            ((bellData d m').junkMap A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ))) *
          midLift I F * (stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) := by
        rw [midLift_mul_junkMap_kron]
        simp only [Matrix.mul_assoc]
    _ = ((crossW m' A)ᴴ ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) * midLift I F *
          (stine A ⊗ₖ (1 : Matrix 𝒳 𝒳 ℂ)) := by
        rw [h2]

end XEnv

end

end Indefinite.UB
