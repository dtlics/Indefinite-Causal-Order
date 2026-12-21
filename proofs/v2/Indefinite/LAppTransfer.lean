import Indefinite.LAppTransferA
import Indefinite.LAppGaussMoments
import Indefinite.LAppSymExt

/-!
# Bell pairs with weights: positivity and the bounds of eq. `(transfer)` (`LAppTransfer`)

**Paper.** Appendix `app:weights`, subsection `app:symbols` ("Bell pairs with weights"),
eq. `(transfer)`: `K^{T_Y} = (I + θ av_Y K)[I + θ(I + S^{T_Y})]⁻¹` and
`0 ⪯ K^{T_Y} ⪯ (1 + θ) I`.  The paper bounds `n S^{T_Y}` (a sum of transpositions) below by
`1 - n` with the content rule of `app:port`, so that "the inverse factor is a positive
contraction; the two positive factors commute because their product is Hermitian".  The plan
replaces the content rule by the Gaussian resolution of subsection `app:gaussian-moments`
(`𝒯(Y) = I + S^{T}`, eq. `(moments)`) and the symmetric extension.

**Plan.** Tier C outline 5.6 (row `LAppTransfer`: imports `LAppGaussMoments`,
`LAppSymExt`, `TCRegisterOps`, `LAppLoewner`; `[L14]`, FL8; the last two through
`LAppTransferA`), lower-bound appendix outline §5.1 (`LAppTransfer`), `[L14]` steps (6)–(7) and
the flag FL8 (`I + S^{T_Y} ⪰ 0`, via `[L16]` and E11).  The register algebra (`Ssum`,
`bellResolvent`, `transferWeight`, `block_identity`, `transfer_formula`, `bell_weight_transfer`)
is in `LAppTransferA`, imported (and re-exported) here; consumers (`LAppPermSpan`,
`LAppWeightsDef`) import this file only.

## Main statements

* `bellSites`, `one_add_partialTransposeA_bellSites_posSemidef`: FL8 on tensor powers,
  `1 + (∑ₜ Φ_{c,t})^{T_c} ⪰ 0` on `ℂ^n ⊗ (ℂ^n)^{⊗m}` for every number `m` of partners;
* `one_add_pt_nonneg` (FL8 on registers, `[L14]` (6)): `0 ⪯ 1 + S^{T_Y}`;
* `transfer_bounds` (`[L14]` (7)): `0 ⪯ K^{T_Y} ⪯ (1 + θ) I`;
* `norm_transferWeight_sub_le`: `‖K^{T_Y} - [1 + θ(1 + S^{T_Y})]⁻¹‖ ≤ θ` (for the comparison of
  `R_s` with `(T H)⁻¹` in `LAppFirstTerm`; an addition to the plan's list).

## Conventions

As in `LAppTransferA`: a layout `ℛ : TC.Regs Ω L k`, center `Y`, partners `P` with `Y ∉ P`,
strength `θ : ℝ` with `0 ≤ θ` acting as `(θ : ℂ) •`, the zero and block conventions of
`TCRegisters` and `TCRegisterOpsA`.  On tensor powers the center and the sites are `ℂ^c`
(`c = TC.Dat k` for registers), in QIT's recursive coordinates `c × QIT.TensorPower c m`.

## Proof notes

* `one_add_partialTransposeA_bellSites_posSemidef`: `bellSites m` is site-permutation invariant,
  and its compression to the symmetric extension is `symBellSum m` (`symExtComp_bellSites`:
  `symExtComp_kronecker_siteSum`; `siteSum`, `tpOneBody` have the same body).  So
  `1 + (bellSites m)^{T_c}` is invariant with compression `1 + (symBellSum m)^{T_c} = 𝒯(Y) ⪰ 0`
  (`one_add_partialTransposeA_symBellSum_posSemidef`), and `posSemidef_symExtComp_iff` (E11)
  transfers the positivity back.
* `one_add_pt_nonneg`: with `P_a = op1 a 1`, prove `Π_A (1 + (S_{A ∪ B})^{T_Y}) Π_A ⪰ 0` for
  disjoint `A, B ⊆ P`, `Π_A = ∏_{j ∈ A} P_j`, by induction on `B`.  Step `B = insert j₀ B'`:
  split with `P_{j₀}` and `1 - P_{j₀}` (they commute with all operators here, and `Φ_{Y j₀}`
  vanishes under `1 - P_{j₀}`).  Base `B = ∅`: list `A` as an injective `p : Fin m → TC.Addr L`;
  the joint field `ℓ = (ℛ.lens Y).pair (sites p)`, where `sites p` is the iterated `Lens.pair`
  of the `ℛ.lens (p t)` valued in `QIT.TensorPower (TC.Dat k) m` (for `m = 0` the always-present
  field valued in `PUnit`), is lawful (`Lens.Lawful.pair`, `Lens.Indep.pair_right`).  `ℓ.op` is a
  non-unital `*`-homomorphism (`Lens.op_mul`, `Lens.op_conjTranspose`), hence positive, and
  `ℓ.op (A ⊗ 1) = (A)_Y ℓ.op 1`, `ℓ.op (1 ⊗ siteOp m t B) = (B)_{p t} ℓ.op 1`
  (`Lens.op_pair_kronecker`), `ℓ.op (X^{T_c}) = (ℓ.op X)^{T_Y}`, so
  `ℓ.op (1 + (bellSites m)^{T_c}) = P_Y Π_A + (S_A)^{T_Y} Π_A` and
  `Π_A (1 + S_A^{T_Y}) Π_A = (1 - P_Y) Π_A + ℓ.op (1 + (bellSites m)^{T_c}) ⪰ 0`.
* `transfer_bounds`: by `transfer_formula`, `K^{T_Y} = M D⁻¹` with `M = 1 + θ av_Y K`,
  `1 ⪯ M ⪯ (1 + θ) 1` (`avAt_bellResolvent_nonneg`, `avAt_bellResolvent_le_one`) and
  `D = 1 + θ(1 + S^{T_Y}) ⪰ 1` (FL8), so `0 ⪯ D⁻¹ ⪯ 1` (`LC.inv_le_of_scalar_le`).  `K^{T_Y}` is
  Hermitian (`ptAt_conjTranspose`), so `M D⁻¹ = (M D⁻¹)ᴴ = D⁻¹ M`; conclude with
  `Commute.mul_nonneg`-type positivity and `mul_le_smul_one_of_commute` (`LAppLoewner`).
* `norm_transferWeight_sub_le`: `K^{T_Y} - D⁻¹ = θ (av_Y K) D⁻¹`, `‖av_Y K‖ ≤ 1` and
  `‖D⁻¹‖ ≤ 1` (`norm_inv_le_of_scalar_le`).
-/

set_option autoImplicit false

namespace Indefinite.LApp

open scoped Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

/-! ### FL8 on tensor powers -/

section Sites

variable {c : Type*} [Fintype c] [DecidableEq c]

/-- **The Bell sum on single sites** `∑ₜ Φ_{c, t} = h⁻¹ ∑_{i,j} |i⟩⟨j| ⊗ ∑ₜ (|i⟩⟨j|)_t` on
`ℂ^c ⊗ (ℂ^c)^{⊗m}` (`h = card c`; the `m` sites are the partners of the center), in QIT's
recursive coordinates.  It is `X` of `LAppSymExt`'s "Use by the consumers" with `Z = ι = c`. -/
def bellSites (m : ℕ) : Matrix (c × QIT.TensorPower c m) (c × QIT.TensorPower c m) ℂ :=
  (Fintype.card c : ℂ)⁻¹ •
    ∑ i : c, ∑ j : c, Matrix.single i j (1 : ℂ) ⊗ₖ siteSum m (Matrix.single i j (1 : ℂ))

theorem sitePermInvariant_bellSites (m : ℕ) : SitePermInvariant (bellSites (c := c) m) :=
  SitePermInvariant.smul _ (SitePermInvariant.sum fun _ _ =>
    SitePermInvariant.sum fun _ _ => sitePermInvariant_kronecker_siteSum _ _)

/-- The compression of the single-site Bell sum to the symmetric extension is the Bell sum
`symBellSum m` of `LAppGaussMoments` (`symExtComp_kronecker_siteSum`). -/
theorem symExtComp_bellSites (m : ℕ) : symExtComp (bellSites (c := c) m) = symBellSum m := by
  unfold bellSites symBellSum
  rw [symExtComp_smul, symExtComp_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symExtComp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact symExtComp_kronecker_siteSum (Matrix.single i j (1 : ℂ)) (Matrix.single i j (1 : ℂ))

/-- **FL8 on tensor powers** (`[L14]` (6)): `1 + (∑ₜ Φ_{c, t})^{T_c} ⪰ 0`, from
`𝒯(Y) = 1 + (symBellSum m)^{T_c} ⪰ 0` on the symmetric extension (`[L16]`) and the transfer of
positivity E11 (`posSemidef_symExtComp_iff`). -/
theorem one_add_partialTransposeA_bellSites_posSemidef (m : ℕ) :
    (1 + QIT.partialTransposeA (bellSites (c := c) m)).PosSemidef := by
  have hinv : SitePermInvariant (1 + QIT.partialTransposeA (bellSites (c := c) m)) :=
    SitePermInvariant.add SitePermInvariant.one (sitePermInvariant_bellSites m).partialTransposeA
  rw [← posSemidef_symExtComp_iff hinv, symExtComp_add, symExtComp_one,
    symExtComp_partialTransposeA, symExtComp_bellSites]
  exact one_add_partialTransposeA_symBellSum_posSemidef m

end Sites

/-! ### FL8 on registers and the bounds of eq. `(transfer)` -/

section Registers

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : TC.Regs Ω L k)
  {Y : TC.Addr L} {P : Finset (TC.Addr L)} {θ : ℝ}

namespace LAppTransferAux

section PresProj

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ} (ℛ : TC.Regs Ω L k)

/-- The presence projector onto configurations carrying every register in `A`. -/
def presProj (A : Finset (TC.Addr L)) : Matrix Ω Ω ℂ :=
  A.toList.foldr (fun a acc => ℛ.op1 a 1 * acc) 1

private theorem op1_one_commute_op1 (a b : TC.Addr L) (M : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    Commute (ℛ.op1 a 1) (ℛ.op1 b M) := by
  by_cases hab : a = b
  · subst hab
    show ℛ.op1 a 1 * ℛ.op1 a M = ℛ.op1 a M * ℛ.op1 a 1
    rw [← ℛ.op1_mul, ← ℛ.op1_mul, Matrix.one_mul, Matrix.mul_one]
  · exact ℛ.op1_commute hab 1 M

private theorem op1_one_mul_self (a : TC.Addr L) : ℛ.op1 a 1 * ℛ.op1 a 1 = ℛ.op1 a 1 := by
  rw [← ℛ.op1_mul, Matrix.one_mul]

private theorem foldr_op1_one_commute_op1 (l : List (TC.Addr L)) (b : TC.Addr L)
    (M : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    Commute (l.foldr (fun a acc => ℛ.op1 a 1 * acc) 1) (ℛ.op1 b M) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons a t ih => exact (op1_one_commute_op1 ℛ a b M).mul_left ih

private theorem foldr_op1_one_perm {l₁ l₂ : List (TC.Addr L)} (h : l₁.Perm l₂) :
    l₁.foldr (fun a acc => ℛ.op1 a 1 * acc) 1 =
      l₂.foldr (fun a acc => ℛ.op1 a 1 * acc) 1 := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih]
  | swap a b t =>
    simp only [List.foldr_cons, ← Matrix.mul_assoc, (op1_one_commute_op1 ℛ b a 1).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem presProj_empty : presProj ℛ ∅ = 1 := by
  simp [presProj]

private theorem presProj_insert {a : TC.Addr L} {A : Finset (TC.Addr L)} (ha : a ∉ A) :
    presProj ℛ (insert a A) = ℛ.op1 a 1 * presProj ℛ A := by
  rw [presProj, presProj, foldr_op1_one_perm ℛ (Finset.toList_insert ha), List.foldr_cons]

theorem presProj_commute_op1 (A : Finset (TC.Addr L)) (b : TC.Addr L)
    (M : Matrix (TC.Dat k) (TC.Dat k) ℂ) :
    Commute (presProj ℛ A) (ℛ.op1 b M) :=
  foldr_op1_one_commute_op1 ℛ A.toList b M

theorem presProj_mul_self (A : Finset (TC.Addr L)) :
    presProj ℛ A * presProj ℛ A = presProj ℛ A := by
  induction A using Finset.induction_on with
  | empty => simp [presProj_empty]
  | insert a s ha ih =>
    rw [presProj_insert ℛ ha, Matrix.mul_assoc,
      ← Matrix.mul_assoc (presProj ℛ s) (ℛ.op1 a 1),
      (presProj_commute_op1 ℛ s a 1).eq, Matrix.mul_assoc (ℛ.op1 a 1), ih,
      ← Matrix.mul_assoc, op1_one_mul_self]

theorem presProj_isHermitian (A : Finset (TC.Addr L)) : (presProj ℛ A).IsHermitian := by
  induction A using Finset.induction_on with
  | empty => simp [presProj_empty, Matrix.IsHermitian]
  | insert a s ha ih =>
    rw [presProj_insert ℛ ha, Matrix.IsHermitian, Matrix.conjTranspose_mul, ih.eq,
      ℛ.op1_conjTranspose, Matrix.conjTranspose_one, (presProj_commute_op1 ℛ s a 1).eq]

theorem presProj_commute_op2 (A : Finset (TC.Addr L)) {a b : TC.Addr L} (hab : a ≠ b)
    (B : Matrix (TC.Dat k × TC.Dat k) (TC.Dat k × TC.Dat k) ℂ) :
    Commute (presProj ℛ A) (ℛ.op2 a b B) := by
  have hunit : ∀ (i : TC.Addr L) (M : Matrix (TC.Dat k) (TC.Dat k) ℂ),
      Commute (ℛ.op1 i 1) (ℛ.op2 a b B) := by
    intro i M
    by_cases hia : i = a
    · subst hia
      show ℛ.op1 i 1 * ℛ.op2 i b B = ℛ.op2 i b B * ℛ.op1 i 1
      rw [ℛ.op1_mul_op2_left hab, ℛ.op2_mul_op1_left hab, Matrix.one_kronecker_one,
        Matrix.one_mul, Matrix.mul_one]
    · by_cases hib : i = b
      · subst hib
        show ℛ.op1 i 1 * ℛ.op2 a i B = ℛ.op2 a i B * ℛ.op1 i 1
        rw [ℛ.op1_mul_op2_right hab, ℛ.op2_mul_op1_right hab, Matrix.one_kronecker_one,
          Matrix.one_mul, Matrix.mul_one]
      · exact ℛ.op1_op2_commute hab hia hib 1 B
  have hfold : ∀ l : List (TC.Addr L),
      Commute (l.foldr (fun i acc => ℛ.op1 i 1 * acc) 1) (ℛ.op2 a b B) := by
    intro l
    induction l with
    | nil => exact Commute.one_left _
    | cons i t ih => exact (hunit i 1).mul_left ih
  exact hfold A.toList

theorem presProj_commute_ptAt_Ssum (A : Finset (TC.Addr L)) {Y : TC.Addr L}
    {S : Finset (TC.Addr L)} (hY : Y ∉ S) :
    Commute (presProj ℛ A) (ℛ.ptAt Y (Ssum ℛ Y S)) := by
  have hM : ∀ M, Commute (presProj ℛ A) (ℛ.op1 Y M) := presProj_commute_op1 ℛ A Y
  show presProj ℛ A * ℛ.ptAt Y (Ssum ℛ Y S) = ℛ.ptAt Y (Ssum ℛ Y S) * presProj ℛ A
  rw [← ℛ.ptAt_mul_left hM, ← ℛ.ptAt_mul_right hM]
  congr 1
  unfold Ssum
  exact (Commute.sum_right _ _ _ fun j hj =>
    presProj_commute_op2 ℛ A (ne_of_mem_of_not_mem hj hY).symm _).eq

/-- The joint field of `m` addresses, valued in `QIT.TensorPower (TC.Dat k) m`. -/
def sitesLens : (m : ℕ) → (Fin m → TC.Addr L) → TC.Lens Ω (QIT.TensorPower (TC.Dat k) m)
  | 0, _ => { get := fun _ => some PUnit.unit, set := fun ω _ => ω }
  | m + 1, p => (ℛ.lens (p 0)).pair (sitesLens m (p ∘ Fin.succ))

omit [Fintype Ω] [DecidableEq Ω] in
theorem sitesLens_lawful : ∀ (m : ℕ) (p : Fin m → TC.Addr L),
    Function.Injective p → (sitesLens ℛ m p).Lawful
  | 0, _, _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => by simp [sitesLens] at h⟩
  | m + 1, p, hp => by
    have hind : ∀ (n : ℕ) (q : Fin n → TC.Addr L) (a : TC.Addr L),
        (∀ t, a ≠ q t) → (ℛ.lens a).Indep (sitesLens ℛ n q) := by
      intro n
      induction n with
      | zero => intro _ _ _; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      | succ n ih =>
        intro q a hne
        exact (ℛ.indep a (q 0) (hne 0)).pair_right (ih (q ∘ Fin.succ) a fun t => hne t.succ)
    have h0 : ∀ t : Fin m, p 0 ≠ p t.succ := fun t heq => Fin.succ_ne_zero t (hp heq).symm
    exact (ℛ.lawful (p 0)).pair (sitesLens_lawful m (p ∘ Fin.succ) (hp.comp (Fin.succ_injective m)))
      (hind m (p ∘ Fin.succ) (p 0) h0)

omit [Fintype Ω] [DecidableEq Ω] in
theorem sitesLens_indep (Y : TC.Addr L) : ∀ (m : ℕ) (p : Fin m → TC.Addr L),
    (∀ t, Y ≠ p t) → (ℛ.lens Y).Indep (sitesLens ℛ m p)
  | 0, _, _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | m + 1, p, hne =>
    (ℛ.indep Y (p 0) (hne 0)).pair_right (sitesLens_indep Y m (p ∘ Fin.succ) fun t => hne t.succ)

private theorem image_univ_fin_succ {α : Type*} [DecidableEq α] {m : ℕ} (p : Fin (m + 1) → α) :
    Finset.univ.image p = insert (p 0) (Finset.univ.image (p ∘ Fin.succ)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

private theorem siteOp_zero_eq {c : Type*} [Fintype c] [DecidableEq c] (m : ℕ)
    (M : Matrix c c ℂ) :
    siteOp (m + 1) 0 M = M ⊗ₖ (1 : Matrix (QIT.TensorPower c m) (QIT.TensorPower c m) ℂ) := by
  ext ⟨x, xs⟩ ⟨y, ys⟩
  rw [siteOp_apply, Matrix.kronecker_apply, Matrix.one_apply]
  have hiff : (∀ s : Fin (m + 1), s ≠ 0 →
      QIT.tensorPowerEquiv (m + 1) (x, xs) s = QIT.tensorPowerEquiv (m + 1) (y, ys) s) ↔
      xs = ys := by
    constructor
    · intro h
      apply (QIT.tensorPowerEquiv (a := c) m).injective
      funext t
      simpa [QIT.tensorPowerEquiv] using h t.succ (Fin.succ_ne_zero t)
    · rintro rfl s hs
      cases s using Fin.cases with
      | zero => exact absurd rfl hs
      | succ t => rfl
  by_cases hxy : xs = ys
  · rw [if_pos (hiff.mpr hxy), if_pos hxy, mul_one]; rfl
  · rw [if_neg (mt hiff.mp hxy), if_neg hxy, mul_zero]

private theorem siteOp_succ_eq {c : Type*} [Fintype c] [DecidableEq c] (m : ℕ) (t : Fin m)
    (M : Matrix c c ℂ) :
    siteOp (m + 1) t.succ M = (1 : Matrix c c ℂ) ⊗ₖ siteOp m t M := by
  ext ⟨x, xs⟩ ⟨y, ys⟩
  rw [siteOp_apply, Matrix.kronecker_apply, Matrix.one_apply, siteOp_apply]
  have hiff : (∀ s : Fin (m + 1), s ≠ t.succ →
      QIT.tensorPowerEquiv (m + 1) (x, xs) s = QIT.tensorPowerEquiv (m + 1) (y, ys) s) ↔
      x = y ∧ ∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m xs s = QIT.tensorPowerEquiv m ys s := by
    constructor
    · intro h
      refine ⟨by simpa [QIT.tensorPowerEquiv] using h 0 (Fin.succ_ne_zero t).symm, fun s hs => ?_⟩
      simpa [QIT.tensorPowerEquiv] using h s.succ fun heq => hs (Fin.succ_injective m heq)
    · rintro ⟨rfl, hs⟩ s hst
      cases s using Fin.cases with
      | zero => rfl
      | succ r =>
        simpa [QIT.tensorPowerEquiv] using hs r fun heq => hst (congrArg Fin.succ heq)
  by_cases hx : x = y
  · by_cases hs : ∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m xs s = QIT.tensorPowerEquiv m ys s
    · rw [if_pos (hiff.mpr ⟨hx, hs⟩), if_pos hx, one_mul, if_pos hs]; rfl
    · rw [if_neg fun h => hs (hiff.mp h).2, if_pos hx, one_mul, if_neg hs]
  · rw [if_neg fun h => hx (hiff.mp h).1, if_neg hx, zero_mul]

private theorem ptA_smul {a b : Type*} (r : ℂ) (X : Matrix (a × b) (a × b) ℂ) :
    QIT.partialTransposeA (r • X) = r • QIT.partialTransposeA X := by
  ext x y
  rfl

private theorem ptA_sum {a b α : Type*} (s : Finset α) (X : α → Matrix (a × b) (a × b) ℂ) :
    QIT.partialTransposeA (∑ i ∈ s, X i) = ∑ i ∈ s, QIT.partialTransposeA (X i) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [QIT.partialTransposeA_apply, Matrix.sum_apply]

private theorem ptA_kronecker {a b : Type*} (M : Matrix a a ℂ) (N : Matrix b b ℂ) :
    QIT.partialTransposeA (M ⊗ₖ N) = Mᵀ ⊗ₖ N := by
  ext x y
  rfl

private theorem sitesLens_op_one : ∀ (m : ℕ) (p : Fin m → TC.Addr L),
    Function.Injective p → (sitesLens ℛ m p).op 1 = presProj ℛ (Finset.univ.image p)
  | 0, p, _ => by
    have hempty : Finset.univ.image p = ∅ := by simp
    rw [hempty, presProj_empty]
    ext ω ω'
    by_cases h : ω = ω' <;> simp [sitesLens, TC.Lens.op_apply, TC.Lens.link, Matrix.one_apply, h]
  | m + 1, p, hp => by
    have hp' : Function.Injective (p ∘ Fin.succ) := hp.comp (Fin.succ_injective m)
    have h0mem : p 0 ∉ Finset.univ.image (p ∘ Fin.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, not_exists]
      intro t heq
      exact Fin.succ_ne_zero t (hp heq)
    have h0ind : ∀ t : Fin m, p 0 ≠ p t.succ := fun t heq => Fin.succ_ne_zero t (hp heq).symm
    have hkron : ((ℛ.lens (p 0)).pair (sitesLens ℛ m (p ∘ Fin.succ))).op
        ((1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
          (1 : Matrix (QIT.TensorPower (TC.Dat k) m) (QIT.TensorPower (TC.Dat k) m) ℂ)) =
        ℛ.op1 (p 0) 1 * (sitesLens ℛ m (p ∘ Fin.succ)).op 1 :=
      TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ m _ hp')
        (sitesLens_indep ℛ (p 0) m _ h0ind) _ _
    have h1 : (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) m) _ ℂ) =
        (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
          (1 : Matrix (QIT.TensorPower (TC.Dat k) m) (QIT.TensorPower (TC.Dat k) m) ℂ) :=
      Matrix.one_kronecker_one.symm
    rw [image_univ_fin_succ, presProj_insert ℛ h0mem, ← sitesLens_op_one m (p ∘ Fin.succ) hp']
    exact (congrArg _ h1).trans hkron

private theorem sitesLens_op_siteOp : ∀ (m : ℕ) (p : Fin m → TC.Addr L),
    Function.Injective p → ∀ (t : Fin m) (M : Matrix (TC.Dat k) (TC.Dat k) ℂ),
      (sitesLens ℛ m p).op (siteOp m t M) =
        ℛ.op1 (p t) M * presProj ℛ (Finset.univ.image p)
  | 0, _, _, t, _ => Fin.elim0 t
  | m + 1, p, hp, t, M => by
    have hp' : Function.Injective (p ∘ Fin.succ) := hp.comp (Fin.succ_injective m)
    have h0mem : p 0 ∉ Finset.univ.image (p ∘ Fin.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, not_exists]
      intro r heq
      exact Fin.succ_ne_zero r (hp heq)
    have h0ind : ∀ r : Fin m, p 0 ≠ p r.succ := fun r heq => Fin.succ_ne_zero r (hp heq).symm
    rw [image_univ_fin_succ, presProj_insert ℛ h0mem]
    cases t using Fin.cases with
    | zero =>
      have hkron : ((ℛ.lens (p 0)).pair (sitesLens ℛ m (p ∘ Fin.succ))).op
          (M ⊗ₖ (1 : Matrix (QIT.TensorPower (TC.Dat k) m) (QIT.TensorPower (TC.Dat k) m) ℂ)) =
          ℛ.op1 (p 0) M * (sitesLens ℛ m (p ∘ Fin.succ)).op 1 :=
        TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ m _ hp')
          (sitesLens_indep ℛ (p 0) m _ h0ind) M 1
      calc (sitesLens ℛ (m + 1) p).op (siteOp (m + 1) 0 M)
          = ℛ.op1 (p 0) M * (sitesLens ℛ m (p ∘ Fin.succ)).op 1 :=
            (congrArg _ (siteOp_zero_eq m M)).trans hkron
        _ = ℛ.op1 (p 0) M * presProj ℛ (Finset.univ.image (p ∘ Fin.succ)) := by
            rw [sitesLens_op_one ℛ m _ hp']
        _ = (ℛ.op1 (p 0) M * ℛ.op1 (p 0) 1) * presProj ℛ (Finset.univ.image (p ∘ Fin.succ)) := by
            rw [← ℛ.op1_mul, Matrix.mul_one]
        _ = ℛ.op1 (p 0) M * (ℛ.op1 (p 0) 1 * presProj ℛ (Finset.univ.image (p ∘ Fin.succ))) :=
            Matrix.mul_assoc _ _ _
    | succ r =>
      have hkron : ((ℛ.lens (p 0)).pair (sitesLens ℛ m (p ∘ Fin.succ))).op
          ((1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ siteOp m r M) =
          ℛ.op1 (p 0) 1 * (sitesLens ℛ m (p ∘ Fin.succ)).op (siteOp m r M) :=
        TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ m _ hp')
          (sitesLens_indep ℛ (p 0) m _ h0ind) 1 (siteOp m r M)
      calc (sitesLens ℛ (m + 1) p).op (siteOp (m + 1) r.succ M)
          = ℛ.op1 (p 0) 1 * (sitesLens ℛ m (p ∘ Fin.succ)).op (siteOp m r M) :=
            (congrArg _ (siteOp_succ_eq m r M)).trans hkron
        _ = ℛ.op1 (p 0) 1 *
              (ℛ.op1 (p r.succ) M * presProj ℛ (Finset.univ.image (p ∘ Fin.succ))) := by
            rw [sitesLens_op_siteOp m (p ∘ Fin.succ) hp' r M]; rfl
        _ = ℛ.op1 (p r.succ) M *
              (ℛ.op1 (p 0) 1 * presProj ℛ (Finset.univ.image (p ∘ Fin.succ))) := by
            rw [← Matrix.mul_assoc, (op1_one_commute_op1 ℛ (p 0) (p r.succ) M).eq,
              Matrix.mul_assoc]

theorem lens_op_posSemidef {V : Type*} [Fintype V] [DecidableEq V] {ℓ : TC.Lens Ω V}
    (hℓ : ℓ.Lawful) {M : Matrix V V ℂ} (hM : M.PosSemidef) : (ℓ.op M).PosSemidef := by
  have hex : ∃ R : Matrix V V ℂ, Rᴴ * R = M :=
    ⟨cfc Real.sqrt M, by rw [TC.cfc_conjTranspose, TC.cfc_sqrt_mul_self hM]⟩
  obtain ⟨R, rfl⟩ := hex
  rw [TC.Lens.op_mul hℓ, ← TC.Lens.op_conjTranspose hℓ]
  exact Matrix.posSemidef_conjTranspose_mul_self (ℓ.op R)

theorem base_case_posSemidef (Y : TC.Addr L) (A : Finset (TC.Addr L)) (hYA : Y ∉ A) :
    (presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y A)) * presProj ℛ A).PosSemidef := by
  let m := A.card
  let e : A ≃ Fin m := A.equivFin
  let p : Fin m → TC.Addr L := fun t => (e.symm t).val
  have hp : Function.Injective p := fun t₁ t₂ h => e.symm.injective (Subtype.ext h)
  have hYp : ∀ t : Fin m, Y ≠ p t := fun t heq => hYA (heq ▸ (e.symm t).property)
  have himg : Finset.univ.image p = A := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
    constructor
    · rintro ⟨t, rfl⟩; exact (e.symm t).property
    · intro ha; exact ⟨e ⟨a, ha⟩, by simp⟩
  let ℓ := (ℛ.lens Y).pair (sitesLens ℛ m p)
  have hℓ : ℓ.Lawful := (ℛ.lawful Y).pair (sitesLens_lawful ℛ m p hp) (sitesLens_indep ℛ Y m p hYp)
  have hind : (ℛ.lens Y).Indep (sitesLens ℛ m p) := sitesLens_indep ℛ Y m p hYp
  have hs : (sitesLens ℛ m p).Lawful := sitesLens_lawful ℛ m p hp
  have hone : ℓ.op 1 = ℛ.op1 Y 1 * presProj ℛ A := by
    rw [show (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) m) _ ℂ) = 1 ⊗ₖ 1 from
      Matrix.one_kronecker_one.symm,
      TC.Lens.op_pair_kronecker (ℛ.lawful Y) hs hind,
      sitesLens_op_one ℛ m p hp, himg]
    rfl
  have hptBell : ℓ.op (QIT.partialTransposeA (bellSites (c := TC.Dat k) m)) =
      ℛ.ptAt Y (Ssum ℛ Y A) * presProj ℛ A := by
    unfold bellSites
    rw [ptA_smul, ptA_sum, TC.Lens.op_smul, TC.Lens.op_sum]
    have hbell : Ssum ℛ Y A = (2 ^ k : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ j : TC.Dat k,
        ℛ.op1 Y (Matrix.single i j 1) * ∑ t : Fin m, ℛ.op1 (p t) (Matrix.single i j 1) := by
      rw [← himg]
      unfold Ssum
      rw [Finset.sum_image fun _ _ _ _ h => hp h]
      calc ∑ t : Fin m, ℛ.bellAt Y (p t)
          = ∑ t : Fin m, (2 ^ k : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ j : TC.Dat k,
              ℛ.op1 Y (Matrix.single i j 1) * ℛ.op1 (p t) (Matrix.single i j 1) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [TC.Regs.bellAt]
            have hbp : LC.bellProj (TC.Dat k) = (2 ^ k : ℂ)⁻¹ •
                ∑ i : TC.Dat k, ∑ j : TC.Dat k,
                  Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
              ext ⟨x1, x2⟩ ⟨y1, y2⟩
              rw [LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat,
                Matrix.smul_apply, smul_eq_mul]
              simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply]
              by_cases hx : x1 = x2
              · by_cases hy : y1 = y2
                · subst hx; subst hy
                  rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x1]
                  · rw [Finset.sum_eq_single y1]
                    · simp
                    · intro b _ hb; simp [hb]
                    · intro h; exact absurd (Finset.mem_univ y1) h
                  · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
                  · intro h; exact absurd (Finset.mem_univ x1) h
                · rw [if_neg fun h => hy h.2]
                  have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
                      (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) *
                        (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
                    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
                      by_cases h1 : a = x1 ∧ b = y1
                      · rw [if_pos h1, one_mul, if_neg fun hh => hy (h1.2.symm.trans hh.2)]
                      · rw [if_neg h1, zero_mul]
                  rw [hz, mul_zero]
              · rw [if_neg fun h => hx h.1]
                have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
                    (if a = x1 ∧ b = y1 then (1 : ℂ) else 0) *
                      (if a = x2 ∧ b = y2 then 1 else 0) = 0 :=
                  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
                    by_cases h1 : a = x1 ∧ b = y1
                    · rw [if_pos h1, one_mul, if_neg fun hh => hx (h1.1.symm.trans hh.1)]
                    · rw [if_neg h1, zero_mul]
                rw [hz, mul_zero]
            rw [hbp, ℛ.op2_smul, ℛ.op2_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ℛ.op2_sum]
            exact Finset.sum_congr rfl fun j _ => (ℛ.op1_mul_op1 (hYp t) _ _).symm
        _ = (2 ^ k : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ j : TC.Dat k,
              ℛ.op1 Y (Matrix.single i j 1) * ∑ t : Fin m, ℛ.op1 (p t) (Matrix.single i j 1) := by
            rw [← Finset.smul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Matrix.mul_sum _ _ _).symm
    rw [hbell, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul,
      TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ptA_sum, TC.Lens.op_sum, map_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ptA_kronecker,
      TC.Lens.op_pair_kronecker (ℛ.lawful Y) hs hind,
      siteSum, TC.Lens.op_sum,
      Finset.sum_congr rfl fun t _ => sitesLens_op_siteOp ℛ m p hp t _,
      himg, ← Finset.sum_mul, ← Matrix.mul_assoc]
    congr 1
    have hcomm : ∀ M : Matrix (TC.Dat k) (TC.Dat k) ℂ,
        Commute (∑ t : Fin m, ℛ.op1 (p t) (Matrix.single i j 1)) (ℛ.op1 Y M) := fun M =>
      Commute.sum_left _ _ _ fun t _ => ℛ.op1_commute (hYp t).symm _ _
    rw [ℛ.ptAt_mul_right hcomm, ℛ.ptAt_op1]
    rfl
  have hQpsd : ((1 - ℛ.op1 Y 1) * presProj ℛ A).PosSemidef := by
    have hQh : (1 - ℛ.op1 Y 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        ℛ.op1_conjTranspose, Matrix.conjTranspose_one]
    have hQQ : (1 - ℛ.op1 Y 1) * (1 - ℛ.op1 Y 1) = (1 - ℛ.op1 Y 1 : Matrix Ω Ω ℂ) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, op1_one_mul_self,
        sub_self, sub_zero]
    have hcomm : Commute (1 - ℛ.op1 Y 1) (presProj ℛ A) :=
      (Commute.one_left _).sub_left (presProj_commute_op1 ℛ A Y 1).symm
    have hmul : ((1 - ℛ.op1 Y 1) * presProj ℛ A)ᴴ * ((1 - ℛ.op1 Y 1) * presProj ℛ A) =
        (1 - ℛ.op1 Y 1) * presProj ℛ A :=
      calc ((1 - ℛ.op1 Y 1) * presProj ℛ A)ᴴ * ((1 - ℛ.op1 Y 1) * presProj ℛ A)
          = presProj ℛ A * (1 - ℛ.op1 Y 1) * ((1 - ℛ.op1 Y 1) * presProj ℛ A) := by
            rw [Matrix.conjTranspose_mul, (presProj_isHermitian ℛ A).eq, hQh.eq]
        _ = presProj ℛ A * ((1 - ℛ.op1 Y 1) * (1 - ℛ.op1 Y 1)) * presProj ℛ A := by
            simp only [Matrix.mul_assoc]
        _ = (1 - ℛ.op1 Y 1) * (presProj ℛ A * presProj ℛ A) := by
            rw [hQQ, hcomm.symm.eq, Matrix.mul_assoc]
        _ = (1 - ℛ.op1 Y 1) * presProj ℛ A := by rw [presProj_mul_self]
    rw [← hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hLpsd : (ℓ.op (1 + QIT.partialTransposeA (bellSites (c := TC.Dat k) m))).PosSemidef :=
    lens_op_posSemidef hℓ (one_add_partialTransposeA_bellSites_posSemidef m)
  have heq : presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y A)) * presProj ℛ A =
      (1 - ℛ.op1 Y 1) * presProj ℛ A +
        ℓ.op (1 + QIT.partialTransposeA (bellSites (c := TC.Dat k) m)) := by
    rw [TC.Lens.op_add, hone, hptBell, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, presProj_mul_self,
      (presProj_commute_ptAt_Ssum ℛ A hYA).eq, Matrix.mul_assoc, presProj_mul_self]
    abel
  rw [heq]
  exact hQpsd.add hLpsd

theorem ind_step_posSemidef (Y : TC.Addr L) : ∀ (B A : Finset (TC.Addr L)),
    Disjoint A B → Y ∉ A → Y ∉ B →
    (presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y (A ∪ B))) * presProj ℛ A).PosSemidef := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro A _ hYA _
    simpa only [Finset.union_empty] using base_case_posSemidef ℛ Y A hYA
  | insert j₀ B' hj₀B ih =>
    intro A hdisj hYA hYB
    have hj₀A : j₀ ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self j₀ B')
    have hYj₀ : Y ≠ j₀ := fun h => hYB (h ▸ Finset.mem_insert_self j₀ B')
    have hYB' : Y ∉ B' := fun h => hYB (Finset.mem_insert_of_mem h)
    have hdisj1 : Disjoint (insert j₀ A) B' := by
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hj₀B hb
      · exact Finset.disjoint_left.mp hdisj ha' (Finset.mem_insert_of_mem hb)
    have hdisj2 : Disjoint A B' := hdisj.mono_right (Finset.subset_insert j₀ B')
    let M := presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y (A ∪ insert j₀ B'))) * presProj ℛ A
    let P := ℛ.op1 j₀ 1
    let Q := 1 - P
    have hPh : P.IsHermitian := ℛ.op1_isHermitian j₀ Matrix.isHermitian_one
    have hQh : Q.IsHermitian := Matrix.isHermitian_one.sub hPh
    have hcomm : Commute P M := by
      have h1 : Commute P (presProj ℛ A) := (presProj_commute_op1 ℛ A j₀ 1).symm
      have h2 : Commute P (ℛ.ptAt Y (Ssum ℛ Y (A ∪ insert j₀ B'))) := by
        have hMY : ∀ X, Commute P (ℛ.op1 Y X) := fun X => ℛ.op1_commute hYj₀.symm 1 X
        show P * ℛ.ptAt Y (Ssum ℛ Y (A ∪ insert j₀ B')) =
          ℛ.ptAt Y (Ssum ℛ Y (A ∪ insert j₀ B')) * P
        rw [← ℛ.ptAt_mul_left hMY, ← ℛ.ptAt_mul_right hMY]
        congr 1
        unfold Ssum
        refine (Commute.sum_right _ _ _ fun a ha => ?_).eq
        have hYa : Y ≠ a := fun h => by
          rcases Finset.mem_union.mp ha with h1 | h2
          · exact hYA (h ▸ h1)
          · exact hYB (h ▸ h2)
        by_cases haj : j₀ = a
        · subst haj
          show ℛ.op1 j₀ 1 * ℛ.bellAt Y j₀ = ℛ.bellAt Y j₀ * ℛ.op1 j₀ 1
          rw [TC.Regs.bellAt, ℛ.op1_mul_op2_right hYa, ℛ.op2_mul_op1_right hYa,
            Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
        · exact ℛ.op1_op2_commute hYa hYj₀.symm haj 1 _
      exact (h1.mul_right ((Commute.one_right P).add_right h2)).mul_right h1
    have hsplit : M = P * M * P + Q * M * Q := by
      have hPP : P * P = P := op1_one_mul_self ℛ j₀
      have hPQ : P * Q = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
      have hQP : Q * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
      have hcommQ : Commute Q M := (Commute.one_left M).sub_left hcomm
      calc M = (P + Q) * M * (P + Q) := by simp [Q]
        _ = (P * M + Q * M) * (P + Q) := by rw [Matrix.add_mul]
        _ = P * M * P + P * M * Q + (Q * M * P + Q * M * Q) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        _ = P * M * P + Q * M * Q := by
            rw [hcomm.eq, Matrix.mul_assoc M P Q, hPQ, Matrix.mul_zero, add_zero,
              hcommQ.eq, Matrix.mul_assoc M Q P, hQP, Matrix.mul_zero, zero_add]
    have hPMP : P * M * P =
        presProj ℛ (insert j₀ A) * (1 + ℛ.ptAt Y (Ssum ℛ Y (insert j₀ A ∪ B'))) *
          presProj ℛ (insert j₀ A) := by
      have hunion : A ∪ insert j₀ B' = insert j₀ A ∪ B' := by
        ext a; simp
      have hPA : P * presProj ℛ A = presProj ℛ (insert j₀ A) := (presProj_insert ℛ hj₀A).symm
      have hAP : presProj ℛ A * P = presProj ℛ (insert j₀ A) :=
        (presProj_commute_op1 ℛ A j₀ 1).eq.trans hPA
      show P * (presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y (A ∪ insert j₀ B'))) * presProj ℛ A) * P = _
      rw [hunion, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hPA, Matrix.mul_assoc _ _ P, hAP]
    have hQMQ : Q * M * Q =
        Q * (presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y (A ∪ B'))) * presProj ℛ A) * Q := by
      have hj₀AB : j₀ ∉ A ∪ B' := by
        simp [hj₀A, hj₀B]
      have hunion : A ∪ insert j₀ B' = insert j₀ (A ∪ B') := by
        ext a; simp
      have hQbell : Q * ℛ.ptAt Y (ℛ.bellAt Y j₀) = 0 := by
        have hMY : ∀ X, Commute Q (ℛ.op1 Y X) := fun X =>
          (Commute.one_left _).sub_left (ℛ.op1_commute hYj₀.symm 1 X)
        rw [← ℛ.ptAt_mul_left hMY]
        have hz : Q * ℛ.bellAt Y j₀ = 0 := by
          rw [TC.Regs.bellAt, Matrix.sub_mul, Matrix.one_mul, ℛ.op1_mul_op2_right hYj₀,
            Matrix.one_kronecker_one, Matrix.one_mul, sub_self]
        rw [hz, map_zero]
      have hQpres : Commute Q (presProj ℛ A) :=
        (Commute.one_left _).sub_left (presProj_commute_op1 ℛ A j₀ 1).symm
      show Q * (presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y (A ∪ insert j₀ B'))) * presProj ℛ A) * Q = _
      rw [hunion, Ssum_insert ℛ hj₀AB, map_add, ← add_assoc, add_comm 1, add_assoc,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
      have hz : Q * (presProj ℛ A * ℛ.ptAt Y (ℛ.bellAt Y j₀) * presProj ℛ A) * Q = 0 := by
        rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQpres.eq, Matrix.mul_assoc _ Q,
          hQbell, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [hz, zero_add]
    have h1 : (P * M * P).PosSemidef := by
      rw [hPMP]
      exact ih (insert j₀ A) hdisj1 (by simp [hYj₀, hYA]) hYB'
    have h2 : (Q * M * Q).PosSemidef := by
      rw [hQMQ]
      have hbase := ih A hdisj2 hYA hYB'
      have h' : Q * (presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y (A ∪ B'))) * presProj ℛ A) * Qᴴ =
          Q * (presProj ℛ A * (1 + ℛ.ptAt Y (Ssum ℛ Y (A ∪ B'))) * presProj ℛ A) * Q := by
        rw [hQh.eq]
      rw [← h']
      exact hbase.mul_mul_conjTranspose_same Q
    change M.PosSemidef
    rw [hsplit]
    exact h1.add h2

end PresProj

end LAppTransferAux

/-- **FL8** (`[L14]` (6), the plan's `one_add_pt_nonneg`): `0 ⪯ 1 + S^{T_Y}` for
`S = ∑_{j ∈ P} Φ_{Y j}`, whichever partners are present. -/
theorem one_add_pt_nonneg (hY : Y ∉ P) : 0 ≤ 1 + ℛ.ptAt Y (Ssum ℛ Y P) := by
  rw [Matrix.nonneg_iff_posSemidef]
  have h := LAppTransferAux.ind_step_posSemidef ℛ Y P ∅ (Finset.disjoint_empty_left P) (by simp) hY
  simpa only [LAppTransferAux.presProj_empty, Matrix.one_mul, Matrix.mul_one,
    Finset.empty_union] using h

/-- The inverse factor of eq. `(transfer)` is the inverse of `D = 1 + θ(1 + S^{T_Y}) ⪰ 1`. -/
theorem one_le_transferDenom (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    (1 : Matrix Ω Ω ℂ) ≤ 1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P)) :=
  le_add_of_nonneg_right
    ((Matrix.nonneg_iff_posSemidef.mp (one_add_pt_nonneg ℛ hY)).smul
      (Complex.zero_le_real.mpr hθ)).nonneg

/-- **The bounds of eq. `(transfer)`** (`[L14]` (7), the plan's `transfer_bounds`):
`0 ⪯ K^{T_Y} ⪯ (1 + θ) I`. -/
theorem transfer_bounds (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    0 ≤ transferWeight ℛ Y P θ ∧
      transferWeight ℛ Y P θ ≤ ((1 + θ : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
  set M : Matrix Ω Ω ℂ := 1 + (θ : ℂ) • ℛ.avAt Y (bellResolvent ℛ Y P θ)
  set D : Matrix Ω Ω ℂ := 1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P))
  have htf : transferWeight ℛ Y P θ = M * D⁻¹ := transfer_formula ℛ hθ hY
  have hθc : (0 : ℂ) ≤ (θ : ℂ) := Complex.zero_le_real.mpr hθ
  have hM0 : 0 ≤ M := by
    refine add_nonneg zero_le_one ?_
    exact ((Matrix.nonneg_iff_posSemidef.mp (avAt_bellResolvent_nonneg ℛ hθ hY)).smul hθc).nonneg
  have hMle : M ≤ ((1 + θ : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    rw [show ((1 + θ : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) = 1 + (θ : ℂ) • 1 by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]]
    refine add_le_add le_rfl ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (avAt_bellResolvent_le_one ℛ hθ hY)).smul hθc
  have hD1 : ((1 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) ≤ D := by
    rw [Complex.ofReal_one, one_smul]
    exact one_le_transferDenom ℛ hθ hY
  have hDi0 : 0 ≤ D⁻¹ := (posDef_of_scalar_le one_pos hD1).inv.posSemidef.nonneg
  have hDile : D⁻¹ ≤ ((1 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) := by
    have h := LC.inv_le_of_scalar_le one_pos hD1
    rwa [inv_one] at h
  have hMh : IsSelfAdjoint M := (Matrix.nonneg_iff_posSemidef.mp hM0).isHermitian
  have hDih : IsSelfAdjoint D⁻¹ := (Matrix.nonneg_iff_posSemidef.mp hDi0).isHermitian
  have hTWh : IsSelfAdjoint (M * D⁻¹) := by
    rw [← htf]
    show (ℛ.ptAt Y (bellResolvent ℛ Y P θ))ᴴ = ℛ.ptAt Y (bellResolvent ℛ Y P θ)
    rw [← ℛ.ptAt_conjTranspose, (bellResolvent_posDef ℛ hθ hY).isHermitian.eq]
  have hcomm : Commute M D⁻¹ := (IsSelfAdjoint.commute_iff hMh hDih).mpr hTWh
  rw [htf]
  refine ⟨Commute.mul_nonneg hM0 hDi0 hcomm, ?_⟩
  have h := mul_le_smul_one_of_commute (by linarith : (0 : ℝ) ≤ 1 + θ) hMle hDi0 hDile hcomm
  rwa [mul_one] at h

open scoped Matrix.Norms.L2Operator in
/-- The transferred weight is within `θ` of the inverse factor:
`‖K^{T_Y} - [1 + θ(1 + S^{T_Y})]⁻¹‖ ≤ θ` (operator norm). -/
theorem norm_transferWeight_sub_le (hθ : 0 ≤ θ) (hY : Y ∉ P) :
    ‖transferWeight ℛ Y P θ - (1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P)))⁻¹‖ ≤ θ := by
  set D : Matrix Ω Ω ℂ := 1 + (θ : ℂ) • (1 + ℛ.ptAt Y (Ssum ℛ Y P))
  have heq : transferWeight ℛ Y P θ - D⁻¹ =
      (θ : ℂ) • (ℛ.avAt Y (bellResolvent ℛ Y P θ) * D⁻¹) := by
    rw [transfer_formula ℛ hθ hY, Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left,
      Matrix.smul_mul]
  have hav : ‖ℛ.avAt Y (bellResolvent ℛ Y P θ)‖ ≤ 1 :=
    (TC.norm_le_norm_of_nonneg_of_le (avAt_bellResolvent_nonneg ℛ hθ hY)
      (avAt_bellResolvent_le_one ℛ hθ hY)).trans TC.norm_one_le
  have hDi : ‖D⁻¹‖ ≤ 1 := by
    have hD1 : ((1 : ℝ) : ℂ) • (1 : Matrix Ω Ω ℂ) ≤ D := by
      rw [Complex.ofReal_one, one_smul]
      exact one_le_transferDenom ℛ hθ hY
    have h := norm_inv_le_of_scalar_le one_pos hD1
    rwa [inv_one] at h
  rw [heq, norm_smul, Complex.norm_of_nonneg hθ]
  calc θ * ‖ℛ.avAt Y (bellResolvent ℛ Y P θ) * D⁻¹‖
      ≤ θ * (‖ℛ.avAt Y (bellResolvent ℛ Y P θ)‖ * ‖D⁻¹‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) hθ
    _ ≤ θ * (1 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hav hDi (norm_nonneg _) zero_le_one) hθ
    _ = θ := by ring

end Registers

end

end Indefinite.LApp
