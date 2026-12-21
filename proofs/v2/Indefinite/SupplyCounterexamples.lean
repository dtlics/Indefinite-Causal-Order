import Indefinite.LAppDerivSupply

/-! # Saturated counters and out-of-budget supply histories

Three finite counterexamples identify the
restrictions needed by the U-derivative proof. They use no derivative estimates. -/

set_option autoImplicit false

open scoped Matrix Kronecker
open Matrix Indefinite Indefinite.LApp

namespace Indefinite.SupplyCounterexamples

/-- Concrete protocol with `L = 1`, `pattern 0 = false`, `D = 6`, `k = 0`. -/
def mkProto1 : TC.Protocol 6 (Fin 2 × Fin 6) (Fin 2 × Fin 6) where
  L := 1
  Mem := Fin 2
  Junk := Fin 2
  pattern := fun _ => false
  pre := Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  pre_iso := by
    ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single d₂]
    · rw [Finset.sum_eq_single c₂]
      · by_cases hc : c₁ = c₂ <;> by_cases hd : d₁ = d₂ <;> simp [hc, hd, eq_comm]
      · intro c _ hc; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro d _ hd; exact Finset.sum_eq_zero fun _ _ => by simp [hd]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  mid := fun _ => 1
  mid_unitary := fun _ => Matrix.mem_unitaryGroup_iff.mpr (by simp)
  post := Matrix.of fun p q => if p.1.2 = q.1 ∧ p.1.1 = q.2 ∧ p.2 = 0 then 1 else 0
  post_iso := by
    ext ⟨d₁, m₁⟩ ⟨d₂, m₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (m₂, d₂)]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · by_cases hd : d₁ = d₂ <;> by_cases hm : m₁ = m₂ <;> simp [hd, hm, eq_comm]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ⟨a, b⟩ _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [show ¬(b = d₂ ∧ a = m₂ ∧ j = 0) from fun h => hne (Prod.ext h.2.1 h.1)]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Concrete sectors for `k = 0`, `D = 6` (`Dat 0` has card `1`, no unused levels). -/
def mkSectors0 : TC.Sectors 0 6 where
  e := {
    toFun := fun i => Sum.inl (
      match i with
      | 0 => (.zero, 0, fun j => Fin.elim0 j)
      | 1 => (.zero, 1, fun j => Fin.elim0 j)
      | 2 => (.one, 0, fun j => Fin.elim0 j)
      | 3 => (.one, 1, fun j => Fin.elim0 j)
      | 4 => (.bot, 0, fun j => Fin.elim0 j)
      | 5 => (.bot, 1, fun j => Fin.elim0 j))
    invFun := fun s => match s with
      | Sum.inl (.zero, 0, _) => 0
      | Sum.inl (.zero, 1, _) => 1
      | Sum.inl (.one, 0, _) => 2
      | Sum.inl (.one, 1, _) => 3
      | Sum.inl (.bot, 0, _) => 4
      | Sum.inl (.bot, 1, _) => 5
      | Sum.inr j => Fin.elim0 j
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := by
      rintro (⟨p, h, d⟩ | j)
      · have hd : d = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        subst hd; cases p <;> fin_cases h <;> rfl
      · exact Fin.elim0 j }

private theorem mkSectors0_fin_eq_lvl (i : Fin 6) :
    i = mkSectors0.lvl
      (match i with | 0 | 1 => .zero | 2 | 3 => .one | 4 | 5 => .bot)
      (match i with | 0 | 2 | 4 => 0 | 1 | 3 | 5 => 1)
      (fun t => t.elim0) := by
  fin_cases i <;> rfl

private theorem mkSectors0_coreOp_fin (P : Matrix TC.Path TC.Path ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (TC.Dat 0) (TC.Dat 0) ℂ) (i j : Fin 6) :
    mkSectors0.coreOp P Q A i j =
      P (match i with | 0 | 1 => .zero | 2 | 3 => .one | 4 | 5 => .bot)
        (match j with | 0 | 1 => .zero | 2 | 3 => .one | 4 | 5 => .bot) *
      Q (match i with | 0 | 2 | 4 => 0 | 1 | 3 | 5 => 1)
        (match j with | 0 | 2 | 4 => 0 | 1 | 3 | 5 => 1) *
      A (fun t => t.elim0) (fun t => t.elim0) := by
  conv_lhs => rw [mkSectors0_fin_eq_lvl i, mkSectors0_fin_eq_lvl j]
  rw [mkSectors0.coreOp_apply_lvl_lvl, mul_assoc]

private theorem mkSectors0_pathProj_fin (x : TC.Path) (i j : Fin 6) :
    mkSectors0.pathProj x i j =
      if i = j ∧ (match i with | 0 | 1 => .zero | 2 | 3 => .one | 4 | 5 => .bot) = x then 1 else 0 := by
  rw [TC.Sectors.pathProj, mkSectors0_coreOp_fin]
  fin_cases i <;> fin_cases j <;> cases x <;> simp

private theorem mkSectors0_unusedProj_fin (i j : Fin 6) :
    mkSectors0.unusedProj i j = 0 := by
  rw [mkSectors0_fin_eq_lvl i, mkSectors0_fin_eq_lvl j, TC.Sectors.unusedProj_apply]
  simp

/-- `supSlotMatrix_iso` is FALSE for `k = 0`, `D = 6`, `m = 1`, `P = mkProto1`, `p = 0`,
`side = false`, `h₀ = 0`, `θ = id`, `j = 0`. -/
theorem not_supSlotMatrix_iso :
    let P := mkProto1
    let S := mkSectors0
    let θ : LC.Theta2 0 :=
      ((((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ)),
        ((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ))),
       (((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ)),
        ((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ))))
    ¬ ((supSlotMatrix P S 0 false 0 θ 1 ⟨0, by decide⟩)ᴴ *
         supSlotMatrix P S 0 false 0 θ 1 ⟨0, by decide⟩ =
       LC.blankProj P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) ⟨0, by decide⟩) := by
  intro P S θ heq
  let d0 : TC.Dat 0 := fun i => Fin.elim0 i
  let r0 : LC.Ref 0 := (0, d0, 0)
  let rem1 : QIT.TensorPower (TC.Dat 0 × TC.Dat 0) 1 :=
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) 1).symm (fun _ => (d0, d0))
  let rem2 : QIT.TensorPower (TC.Dat 0 × TC.Dat 0) 2 :=
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) 2).symm (fun _ => (d0, d0))
  let sr1 : SupRem 0 1 := ⟨⟨1, by decide⟩, rem1⟩
  let sr0 : SupRem 0 1 := ⟨⟨0, by decide⟩, rem2⟩
  let x1 : Fin 6 := S.lvl .one 0 d0
  let x0 : Fin 6 := S.lvl .zero 0 d0
  let j0 : Fin P.L := ⟨0, by decide⟩
  let ω₁ : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) :=
    ((x1, (0 : Fin 2)), (r0, sr1), fun _ => none)
  let ω₂ : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) :=
    ((x1, (0 : Fin 2)), (r0, sr0), fun _ => none)
  let ω' : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) :=
    ((x0, (0 : Fin 2)), (r0, sr1), fun _ => some (Sum.inl (.ord 0 d0 d0)))
  have hRHS : LC.blankProj P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) j0 ω₁ ω₂ = 0 := by
    have hne : ω₁ ≠ ω₂ := by
      intro h
      have hc : ω₁.2.1.2.1 = ω₂.2.1.2.1 := congrArg (fun ω => ω.2.1.2.1) h
      simp [ω₁, ω₂, sr1, sr0] at hc
    simp [LC.blankProj, Matrix.diagonal_apply_ne _ hne]
  have hLHS_entry := congrFun (congrFun heq ω₁) ω₂
  rw [hRHS, Matrix.mul_apply] at hLHS_entry
  have hsplit_eq : (splitFirstEquiv 0 (2 * 1 - (sr0.1 : ℕ)) (by decide) sr0.2) = ((d0, d0), rem1) := by
    apply Prod.ext
    · dsimp only [splitFirstEquiv, sr0, rem2, Equiv.coe_fn_mk]
      simp [Equiv.apply_symm_apply]
    · apply (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) 1).injective
      funext i
      dsimp only [splitFirstEquiv, sr0, rem2, rem1, Equiv.coe_fn_mk]
      simp [Equiv.apply_symm_apply]
  have hsingle : ∀ ω : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0),
      ω ≠ ω' →
      star (supSlotMatrix P S 0 false 0 θ 1 j0 ω ω₁) *
        supSlotMatrix P S 0 false 0 θ 1 j0 ω ω₂ = 0 := by
    intro ω hne
    by_cases h1 : ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = r0 ∧ Function.update ω.2.2 j0 none = (fun _ => none)
    · by_cases hsr : ω.2.1.2 = sr1
      · have hω_neq : ω.2.1.2 ≠ sr0 := by
          rw [hsr]; intro h; have := congrArg Sigma.fst h; simp [sr1, sr0] at this
        have hM2 : supSlotMatrix P S 0 false 0 θ 1 j0 ω ω₂ = 0 := by
          rw [supSlotMatrix, Matrix.of_apply]
          simp only [h1.1, h1.2.1, ω₂, true_and, if_true,
            P, mkProto1, ne_eq, not_true_eq_false, if_false]
          have hupd_c : Function.update ω.2.2 j0 none = Function.update (fun _ => none) j0 none := by
            simpa using h1.2.2
          have htarget : ω.2.1.2 =
              ⟨⟨sr0.1.1 + 1, by decide⟩,
                (by decide : 2 * 1 - (sr0.1 : ℕ) - 1 = 2 * 1 - (sr0.1.1 + 1)) ▸
                  (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).2⟩ := by
            rw [hsr]; dsimp only [sr1]; congr 1
          have huw : (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).1 = (d0, d0) :=
            congrArg Prod.fst hsplit_eq
          simp only [hupd_c, if_true, dif_pos (by decide : (sr0.1 : ℕ) < 1),
            if_neg hω_neq, if_pos htarget, huw]
          cases hl : ω.2.2 j0 with
          | none => simp
          | some l =>
            cases l with
            | inr b => cases b <;> simp only [Option.elim_some, Bool.false_eq_true, false_and, if_false, ite_self]
            | inl a =>
              cases a with
              | mark f u v => simp only [Option.elim_some, ite_self]
              | bot => simp only [Option.elim_some, ite_self]
              | unused => simp only [Option.elim_some, ite_self]
              | ord f u v =>
                have hu : u = d0 := Subsingleton.elim _ _
                have hv : v = d0 := Subsingleton.elim _ _
                subst hu; subst hv
                simp only [Option.elim_some, true_and, if_true, supBranchCons,
                  Bool.false_eq_true, if_false, Matrix.mul_one, Matrix.smul_apply]
                by_cases hxf : ω.1.1 = x0 ∧ f = 0
                · exfalso; apply hne
                  rcases ω with ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c⟩
                  rcases h1 with ⟨h1a, h1b, _⟩
                  rcases hxf with ⟨hxfa, hxfb⟩
                  dsimp only at h1a h1b hsr hl hxfa hxfb
                  subst h1a; subst h1b; subst hsr; subst hxfa; subst hxfb
                  refine Prod.ext rfl (Prod.ext rfl ?_)
                  funext t; fin_cases t; exact hl
                · split_ifs with huc'
                  · rcases not_and_or.mp hxf with hxa | hfa
                    · have hne' : ω.1.1 ≠ (0 : Fin 6) := hxa
                      have hx1 : x1 = (2 : Fin 6) := rfl
                      rw [hx1, mkSectors0_coreOp_fin]
                      generalize hwa : ω.1.1 = wa at hne' ⊢
                      fin_cases f <;> fin_cases wa <;>
                        (try exact absurd rfl hne') <;> simp [Matrix.single_apply]
                    · have hf1 : f = 1 := by fin_cases f <;> simp_all
                      subst hf1
                      have hx1 : x1 = (2 : Fin 6) := rfl
                      rw [hx1, mkSectors0_coreOp_fin]
                      generalize hwa : ω.1.1 = wa
                      fin_cases wa <;> simp [Matrix.single_apply]
                  · exact absurd hupd_c huc'
        rw [hM2, mul_zero]
      · have hM1 : supSlotMatrix P S 0 false 0 θ 1 j0 ω ω₁ = 0 := by
          rw [supSlotMatrix, Matrix.of_apply]
          simp only [h1.1, h1.2.1, ω₁, true_and, if_true,
            P, mkProto1, ne_eq, not_true_eq_false, if_false]
          have hupd_c : Function.update ω.2.2 j0 none = Function.update (fun _ => none) j0 none := by
            simpa using h1.2.2
          simp only [hupd_c, if_true, dif_neg (by decide : ¬ ((sr1.1 : ℕ) < 1)), if_neg hsr, ite_self]
        rw [hM1, star_zero, zero_mul]
    · have hM1 : supSlotMatrix P S 0 false 0 θ 1 j0 ω ω₁ = 0 := by
        rw [supSlotMatrix, Matrix.of_apply]
        simp only [ω₁]
        rw [if_neg]; intro hc; exact h1 ⟨hc.1, hc.2.1, by simpa using hc.2.2.2⟩
      rw [hM1, star_zero, zero_mul]
  simp_rw [Matrix.conjTranspose_apply] at hLHS_entry
  rw [Finset.sum_eq_single ω' (fun ω _ hne => hsingle ω hne)
    (fun hm => absurd (Finset.mem_univ _) hm)] at hLHS_entry
  have hupd_eq : Function.update (fun _ : Fin P.L => some (Sum.inl (LC.Lab2.ord 0 d0 d0) : LC.Lab2 0 ⊕ LC.Lab2 0)) j0 none =
      fun _ => none := by funext t; fin_cases t; simp [j0]
  have hupd_eq2 : Function.update (fun _ : Fin P.L => some (Sum.inl (LC.Lab2.ord 0 d0 d0) : LC.Lab2 0 ⊕ LC.Lab2 0)) j0 none =
      Function.update (fun _ : Fin P.L => (none : Option (LC.Lab2 0 ⊕ LC.Lab2 0))) j0 none := by
    rw [hupd_eq]; simp
  have h1_val : supSlotMatrix P S 0 false 0 θ 1 j0 ω' ω₁ = LC.amp2 0 := by
    rw [supSlotMatrix, Matrix.of_apply]
    simp only [ω', ω₁, P, mkProto1, sr1, true_and, if_true,
      ne_eq, not_true_eq_false, if_false, dif_neg (by decide : ¬ (1 : ℕ) < 1),
      Option.elim_some, Sum.elim_inl, LC.slotOp_apply,
      TC.Protocol.slotKraus, TC.Protocol.boxKraus,
      LC.krausOf_boxA2_of_isMark_eq_false _ _ _ _ _ _ (by rfl : (LC.Lab2.ord 0 d0 d0).isMark = false),
      LC.branchA2, LC.flipWire,
      TC.Sectors.coreOp_apply_lvl_lvl, LC.gate2, setThetaU, setPairAt, θ,
      Matrix.single_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_one, Matrix.one_mul,
      smul_eq_mul]
    rw [if_pos (by convert hupd_eq2 using 1), if_pos (by convert hupd_eq using 1)]
    have hx0 : x0 = (0 : Fin 6) := rfl
    have hx1 : x1 = (2 : Fin 6) := rfl
    simp [hx0, hx1, mkSectors0_coreOp_fin, d0, LC.amp2, S]
  have h2_val : supSlotMatrix P S 0 false 0 θ 1 j0 ω' ω₂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hne : sr1 ≠ sr0 := fun h => by have := congrArg Sigma.fst h; simp [sr1, sr0] at this
    have htarget : sr1 =
        ⟨⟨sr0.1.1 + 1, by decide⟩,
          (by decide : 2 * 1 - (sr0.1 : ℕ) - 1 = 2 * 1 - (sr0.1.1 + 1)) ▸
            (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).2⟩ := by
      dsimp only [sr1]; congr 1
    have huw : (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).1 = (d0, d0) :=
      congrArg Prod.fst hsplit_eq
    rw [supSlotMatrix, Matrix.of_apply]
    simp only [ω', ω₂, P, mkProto1, hupd_eq2, true_and, if_true,
      ne_eq, not_true_eq_false, if_false, hne, htarget, huw, Option.elim_some,
      dif_pos (by simp [sr0] : (sr0.1 : ℕ) < 1), supBranchCons, Matrix.mul_one,
      Matrix.smul_apply, x0, x1, TC.Sectors.coreOp_apply_lvl_lvl, Matrix.single_apply, smul_eq_mul]
    rw [if_pos (by convert hupd_eq2 using 1), if_neg (by
      intro h
      have := congrArg Sigma.fst h
      simp [sr0] at this)]
    simp [d0]
  rw [h1_val, h2_val] at hLHS_entry
  have hnz : star (LC.amp2 0) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
    simp [LC.amp2]
  exact hnz hLHS_entry

/-- Trivial 3-design on the 1-dimensional space `TC.Dat 0`. -/
noncomputable def des0 : Design (TC.Dat 0) where
  K := 1
  w := fun _ => 1
  g := fun _ _ => 1
  w_nonneg := fun _ => zero_le_one
  g_unit := fun _ => by
    simp [dotProduct]
  third_moment := by
    haveI hss_dat : Subsingleton (TC.Dat 0) :=
      ⟨fun a b => funext fun i => Fin.elim0 i⟩
    haveI hss_tp : ∀ n, Subsingleton (QIT.TensorPower (TC.Dat 0) n) := fun n =>
      (QIT.tensorPowerEquiv (a := TC.Dat 0) n).injective.subsingleton
    have hcard : Fintype.card (TC.Dat 0) = 1 := by simp [TC.Dat]
    have hch : Nat.choose (Fintype.card (TC.Dat 0) + 2) 3 = 1 := by rw [hcard]; decide
    rw [hch]
    ext x y
    have hxy : x = y := by
      rcases x with ⟨x1, x2, x3, x0⟩
      rcases y with ⟨y1, y2, y3, y0⟩
      exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
    subst hxy
    simp [Design.tpow, QIT.symmetricProjectionMatrix_apply, QIT.symmetricProjection_apply,
      QIT.tensorPowerBasisDelta, Matrix.vecMulVec_apply,
      show ∀ σ : Equiv.Perm (Fin 3), QIT.permEquiv 3 σ x = x from
        fun σ => Subsingleton.elim _ _]

private theorem sq_inv_sqrt_two :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem star_inv_sqrt_two :
    star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp

/-- On `des0`, `regKraus` multiplies any ordinary label by `(√2)⁻¹` (regardless of outcome `x`),
and acts as `1` on `none`. -/
private theorem des0_kraus_eq_one (k0 : Fin des0.K) : des0.kraus k0 = 1 := by
  ext u v
  haveI hss : Subsingleton (TC.Dat 0) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
  have huv : u = v := Subsingleton.elim _ _
  subst huv
  simp [Design.kraus, des0, Matrix.vecMulVec_apply, Matrix.one_apply, show Fintype.card (TC.Dat 0) = 1 by simp [TC.Dat]]

private theorem regKraus_des0_ord (x : SampleRec des0) (c : Option (LC.Lab2 0 ⊕ LC.Lab2 0))
    (hc : (ordPart c).isSome) :
    ∀ c', regKraus des0 x c' c = if c' = c then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  intro c'
  cases x with
  | none =>
    simp only [regKraus, Matrix.diagonal_apply]
    by_cases h : c' = c
    · subst h; simp [hc]
    · simp [h]
  | some p =>
    rcases p with ⟨ku, kv⟩
    simp only [regKraus, Matrix.of_apply, des0_kraus_eq_one]
    cases h1 : ordPart c with
    | none => simp [h1] at hc
    | some t =>
      rcases t with ⟨s, f, u, v⟩
      cases h2 : ordPart c' with
      | none =>
        have hne : c' ≠ c := fun h => by subst h; rw [h1] at h2; cases h2
        simp [hne]
      | some t' =>
        rcases t' with ⟨s', f', u', v'⟩
        have hiff : c' = c ↔ s' = s ∧ f' = f := by
          constructor
          · rintro rfl; rw [h1] at h2; injection h2 with heq
            exact ⟨(congrArg Prod.fst heq).symm, (congrArg (fun q => q.2.1) heq).symm⟩
          · rintro ⟨rfl, rfl⟩
            have hu : u' = u := Subsingleton.elim _ _
            have hv : v' = v := Subsingleton.elim _ _
            subst hu; subst hv
            cases c with
            | none => simp [ordPart] at h1
            | some l => cases c' with
              | none => simp [ordPart] at h2
              | some l' =>
                cases l <;> cases l' <;> rename_i a b <;> cases a <;> cases b <;>
                  simp_all [ordPart]
        by_cases hsf : s' = s ∧ f' = f
        · dsimp only
          rw [if_pos hsf, if_pos (hiff.mpr hsf)]
          have hu : u' = u := Subsingleton.elim _ _
          have hv : v' = v := Subsingleton.elim _ _
          simp [hu, hv, Matrix.one_apply]
        · dsimp only
          rw [if_neg hsf, if_neg (fun h => hsf (hiff.mp h))]

private theorem postOp_normSq {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    (v : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ) :
    ∑ ω, ‖(LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ v) ω‖ ^ 2 =
      ∑ ω, ‖v ω‖ ^ 2 := by
  have hre : ∀ {α : Type} [Fintype α] (w : α → ℂ), ∑ a, ‖w a‖ ^ 2 = (star w ⬝ᵥ w).re := by
    intro α _ w; rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, hre]; congr 1
  have hiso : (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0))ᴴ *
      LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) = 1 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [LC.postOp, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single b2]
    · simp only [if_true, mul_one]
      have hp := congrFun (congrFun P.post_iso a1) b1
      rw [Matrix.mul_apply] at hp
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply] at hp
      by_cases h2 : a2 = b2
      · subst h2; simpa using hp
      · simp [h2, Ne.symm h2]
    · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc star (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ v) ⬝ᵥ
        (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ v)
      = star v ᵥ* (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0))ᴴ ⬝ᵥ
          (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ v) := by
        rw [Matrix.star_mulVec]
    _ = star v ⬝ᵥ ((LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0))ᴴ *ᵥ
          (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ v)) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
    _ = star v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- Helper to drop `envRegOp j (regKraus des0 x)` on a vector supported on ordinary at `j`
(acts as `(√2)⁻¹`). -/
private theorem envRegOp_des0_mulVec {D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In]
    [Fintype Out] [DecidableEq Out] (P : TC.Protocol D In Out)
    (j : Fin P.L) (x : SampleRec des0)
    (v : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ)
    (hsupp : ∀ ω, v ω ≠ 0 → (ordPart (ω.2.2 j)).isSome) :
    envRegOp (X := Fin D × P.Mem) (R := LC.Ref 0 × SupRem 0 1) j (regKraus des0 x) *ᵥ v =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v := by
  funext ω
  simp only [Matrix.mulVec, dotProduct, envRegOp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : v ω = 0
  · rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    by_cases hv : v ω' = 0
    · rw [hv, mul_zero]
    · by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
          Function.update ω.2.2 j none = Function.update ω'.2.2 j none
      · rw [if_pos h1, regKraus_des0_ord x (ω'.2.2 j) (hsupp ω' hv) (ω.2.2 j)]
        have hne : ω.2.2 j ≠ ω'.2.2 j := fun he => hv (by
          have : ω = ω' := Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => by
            by_cases hq : q = j; subst hq; exact he
            have := congrFun h1.2.2 q; simpa [hq] using this))
          rwa [← this])
        simp [hne]
      · simp [h1]
  · rw [Finset.sum_eq_single ω]
    · simp [regKraus_des0_ord x (ω.2.2 j) (hsupp ω h0)]
    · intro ω' _ hne
      by_cases hv : v ω' = 0
      · simp [hv]
      · by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
            Function.update ω.2.2 j none = Function.update ω'.2.2 j none
        · rw [if_pos h1, regKraus_des0_ord x (ω'.2.2 j) (hsupp ω' hv) (ω.2.2 j)]
          have hnej : ω.2.2 j ≠ ω'.2.2 j := fun he => hne (Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => by
            by_cases hq : q = j; subst hq; exact he
            have := congrFun h1.2.2 q; simpa [hq] using this))).symm
          simp [hnej]
        · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm

set_option maxHeartbeats 800000 in
/-- `L = 2` protocol with `pattern = ![false, false]` that uses `Mem = Fin 2` to tag `h'`
orthogonally so both `h' = 0` and `h' = 1` exhibit the `c = 0` / `c = 1` collision (`5/4 ≠ 1`). -/
noncomputable def mkProto2A : TC.Protocol 6 (Fin 2 × Fin 6) (Fin 2 × Fin 6) where
  L := 2
  Mem := Fin 2
  Junk := Fin 2
  pattern := fun _ => false
  pre := Matrix.of fun p q =>
    if (q.2 = 0 ∧ p.2 = 0) ∨ (q.2 = 1 ∧ p.2 = 1) then
      if p.1 = 2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else if p.1 = 3 then (if q.1 = 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else -((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      else 0
    else if q.2 = 2 ∧ p.2 = q.1 ∧ p.1 = 0 then 1
    else if q.2 = 3 ∧ p.2 = q.1 ∧ p.1 = 1 then 1
    else if q.2 = 4 ∧ p.2 = q.1 ∧ p.1 = 4 then 1
    else if q.2 = 5 ∧ p.2 = q.1 ∧ p.1 = 5 then 1
    else 0
  pre_iso := by
    ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂
    · subst hi
      simp_rw [Fin.sum_univ_six, Fin.sum_univ_two]
      fin_cases i₁ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp [sq_inv_sqrt_two] <;> norm_num
    · rw [if_neg (show ¬ (c₁ = c₂ ∧ i₁ = i₂) from fun h => hi h.2)]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      fin_cases i₁ <;> fin_cases i₂ <;> try exact absurd rfl hi
      all_goals fin_cases x <;> fin_cases m <;> simp
  mid := fun j =>
    if j.1 = 0 then
      Matrix.of fun p q =>
        if p.2 ≠ q.2 then 0
        else if q.1 = 0 then
          if p.1 = 2 ∨ p.1 = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
        else if q.1 = 1 then
          if p.1 = 2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          else if p.1 = 0 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
        else if q.1 = 2 then if p.1 = 3 then 1 else 0
        else if q.1 = 3 then if p.1 = 1 then 1 else 0
        else if p.1 = q.1 then 1 else 0
    else 1
  mid_unitary := fun j => by
    rw [Matrix.mem_unitaryGroup_iff']
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hm : m₁ = m₂
      · subst hm
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_eq_single m₁
          (fun m _ hm' => by simp [hm']) (fun h => absurd (Finset.mem_univ _) h)]
        simp_rw [Fin.sum_univ_six, ite_true, ne_eq, not_true_eq_false, if_false]
        fin_cases x₁ <;> fin_cases x₂ <;> simp [sq_inv_sqrt_two] <;> norm_num
      · rw [if_neg (show ¬ (x₁ = x₂ ∧ m₁ = m₂) from fun h => hm h.2)]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : m = m₁
        · subst h1; simp [hm]
        · simp [h1]
    · simp [hj]
  post := Matrix.of fun p q => if p.1.2 = q.1 ∧ p.1.1 = q.2 ∧ p.2 = 0 then 1 else 0
  post_iso := by
    ext ⟨d₁, m₁⟩ ⟨d₂, m₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (m₂, d₂)]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · by_cases hd : d₁ = d₂ <;> by_cases hm : m₁ = m₂ <;> simp [hd, hm, eq_comm]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ⟨a, b⟩ _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [show ¬(b = d₂ ∧ a = m₂ ∧ j = 0) from fun h => hne (Prod.ext h.2.1 h.1)]
    · intro hm; exact absurd (Finset.mem_univ _) hm

set_option maxHeartbeats 1600000 in
/-- `supA_mass_sum` is FALSE without `P.countA ≤ m`: for `mkProto2A` (`countA = 2`, `m = 1`),
`des0`, `p = 0`, `h₀ = 0`, `θ = id`, the total record mass is `5/4 ≠ 1`. -/
theorem not_supA_mass_sum :
    let P := mkProto2A
    let S := mkSectors0
    let θ : LC.Theta2 0 :=
      ((((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ)),
        ((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ))),
       (((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ)),
        ((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ))))
    let d0 : TC.Dat 0 := fun i => Fin.elim0 i
    let w : QIT.TensorPower (TC.Dat 0 × TC.Dat 0) (2 * 1) → ℂ := fun _ => 1
    let slots := supSlotMatrix P S 0 false 0 θ 1
    let ψ := supInitVec 1 (LC.basisInput S true) w
    ¬ (∑ r : SampleSeq P.L des0,
        ∑ ω, ‖LC.finalWith P (fun j =>
          envRegOp (X := Fin 6 × P.Mem) (R := LC.Ref 0 × SupRem 0 1) j (regKraus des0 (r j)) *
            slots j) ψ ω‖ ^ 2 = 1) := by
  intro P S θ d0 w slots ψ heq
  haveI hss_dat : Subsingleton (TC.Dat 0) :=
    ⟨fun a b => funext fun i => Fin.elim0 i⟩
  haveI hss_pair : ∀ n, Subsingleton (QIT.TensorPower (TC.Dat 0 × TC.Dat 0) n) := fun n =>
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) n).injective.subsingleton
  let rem1 : QIT.TensorPower (TC.Dat 0 × TC.Dat 0) 1 :=
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) 1).symm (fun _ => (d0, d0))
  let rem2 : QIT.TensorPower (TC.Dat 0 × TC.Dat 0) 2 :=
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) 2).symm (fun _ => (d0, d0))
  let sr1 : SupRem 0 1 := ⟨⟨1, by decide⟩, rem1⟩
  let sr0 : SupRem 0 1 := ⟨⟨0, by decide⟩, rem2⟩
  have hsr_cases : ∀ sr : SupRem 0 1, sr = sr0 ∨ sr = sr1 := by
    intro ⟨c, rem⟩
    fin_cases c
    · left; exact congrArg (Sigma.mk (⟨0, by decide⟩ : Fin 2)) (Subsingleton.elim _ _)
    · right; exact congrArg (Sigma.mk (⟨1, by decide⟩ : Fin 2)) (Subsingleton.elim _ _)
  have hsplit_eq : (splitFirstEquiv 0 (2 * 1 - (sr0.1 : ℕ)) (by decide) sr0.2) = ((d0, d0), rem1) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let s0 : Fin P.L := ⟨0, by decide⟩
  let s1 : Fin P.L := ⟨1, by decide⟩
  -- Unsampled history after slots 0 and 1.
  let v0 := LC.historyWith P slots ψ 0
  let h0 := slots s0 *ᵥ v0
  let v1 := LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s0 *ᵥ h0
  let h1 := slots s1 *ᵥ v1
  let v2 := LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s1 *ᵥ h1
  have hmid1_eq : LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s1 = 1 := by
    ext a b
    simp only [LC.midOp, P, mkProto2A, s1, Matrix.kroneckerMap_apply,
      show ¬ (s1.1 = 0) by decide, if_false, Matrix.one_apply]
    change (if a.1 = b.1 then (1 : ℂ) else 0) * (if a.2 = b.2 then 1 else 0) = if a = b then 1 else 0
    by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2
    · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h)), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]
  -- Evaluate `v0, h0, v1, h1` explicitly.
  let q : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hq_sq : q * q = (2 : ℂ)⁻¹ := sq_inv_sqrt_two
  have hq_norm_sq : ‖q‖ ^ 2 = (2 : ℝ)⁻¹ := by
    have : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ = Real.sqrt 2 := by simp [Complex.norm_real]
    simp [q, norm_inv, this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hv0_eq : ∀ ω, v0 ω =
      if (ω.1.1 = 2 ∨ ω.1.1 = 3) ∧ ω.2.1.1 = (0, d0, ω.1.2) ∧
          ω.2.1.2 = sr0 ∧ ω.2.2 = (fun _ => none) then (2 : ℂ)⁻¹ else 0 := by
    intro ⟨⟨x, m⟩, ⟨⟨c, d, h'⟩, sr⟩, κ⟩
    have hd : d = d0 := Subsingleton.elim _ _; subst hd
    have hsr0 : (sr = sr0) ↔ sr.1 = ⟨0, by decide⟩ := by
      rcases hsr_cases sr with rfl | rfl <;> simp [sr0, sr1]
    simp only [v0, LC.historyWith_zero, LC.initVec,
      P, mkProto2A, Matrix.of_apply,
      ψ, supInitVec, LC.basisInput_apply, LC.targetVec_apply, LC.orderCtrl, hsr0]
    change (if κ = fun _ => none then _ else 0) = _
    by_cases hκ : κ = (fun _ => none)
    · rw [if_pos hκ, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 2)]
      · rw [Finset.sum_eq_single (S.lvl .zero h' d0)]
        · have h0_lvl : S.lvl .zero 0 d0 = 0 := rfl
          have h1_lvl : S.lvl .zero 1 d0 = 1 := rfl
          by_cases hcond : c = 0 ∧ sr.1 = ⟨0, by decide⟩
          · rcases hcond with ⟨rfl, hsr'⟩
            rw [dif_pos hsr', if_pos rfl]
            have hw1 : ∀ z, w z = 1 := fun _ => rfl
            have hsrk : sr = sr0 ∧ κ = fun _ => none := ⟨hsr0.mpr hsr', hκ⟩
            simp only [hw1, mul_one, hsrk, and_self, if_true]
            fin_cases h' <;> fin_cases m <;> fin_cases x <;>
              simp [h0_lvl, h1_lvl, LC.basisInput_apply, LC.targetVec_apply,
                LC.orderCtrl, Fintype.card_prod, TC.Dat, Fintype.card_fin,
                Fin.ext_iff, hsr0.mpr hsr', hκ,
                show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ from hq_sq] <;>
              (try norm_num) <;> (try rfl)
          · by_cases hsr' : sr.1 = ⟨0, by decide⟩
            · rw [dif_pos hsr']
              have hc' : c ≠ 0 := fun h0 => hcond ⟨h0, hsr'⟩
              simp [LC.basisInput_apply, hc']
            · rw [dif_neg hsr', mul_zero]
              rw [if_neg (fun h => hsr' (hsr0.mp h.2.2.1))]
        · intro ix _ hix
          by_cases h1 : (1, ix) = ((1 : Fin 2), S.lvl .zero h' d0)
          · exact absurd (Prod.mk.inj h1).2 hix
          · simp [LC.basisInput_apply, LC.targetVec_apply, hix]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro cx _ hcx
        exact Finset.sum_eq_zero fun ix _ => by
          by_cases h1 : (cx, ix) = ((1 : Fin 2), S.lvl .zero h' d0)
          · exact absurd (Prod.mk.inj h1).1 hcx
          · simp [LC.basisInput_apply, LC.orderCtrl, hcx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hκ, if_neg (fun h => hκ h.2.2.2)]
  have hkappa2 : ∀ (κ : TC.Env P.L (LC.Lab2 0 ⊕ LC.Lab2 0)) (l0 l1 : Option (LC.Lab2 0 ⊕ LC.Lab2 0)),
      κ = (fun j => if j.1 = 0 then l0 else l1) ↔ κ s0 = l0 ∧ κ s1 = l1 := by
    intro κ l0 l1; constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0', h1'⟩; funext j; fin_cases j <;> simpa [s0, s1]
  have hh0_eq : ∀ ω, h0 ω =
      if ω.2.1.1 = (0, d0, ω.1.2) ∧ ω.2.2 s1 = none ∧
          (∃ f0 : Fin 2, ω.2.2 s0 = some (.inl (.ord f0 d0 d0))) then
        if (ω.1.1 = 0 ∧ ω.2.1.2 = sr1) ∨ (ω.1.1 = 1 ∧ ω.2.1.2 = sr0) then (2 : ℂ)⁻¹ * q else 0
      else 0 := by
    intro ω
    rw [show h0 ω = ∑ ω', slots s0 ω ω' * v0 ω' from rfl]
    simp_rw [hv0_eq]
    have hsum2 : ∑ ω', slots s0 ω ω' *
          (if (ω'.1.1 = 2 ∨ ω'.1.1 = 3) ∧ ω'.2.1.1 = (0, d0, ω'.1.2) ∧
              ω'.2.1.2 = sr0 ∧ ω'.2.2 = (fun _ => none) then (2 : ℂ)⁻¹ else 0) =
        (slots s0 ω ((2, ω.1.2), ((0, d0, ω.1.2), sr0), fun _ => none) +
         slots s0 ω ((3, ω.1.2), ((0, d0, ω.1.2), sr0), fun _ => none)) * (2 : ℂ)⁻¹ := by
      let a2 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) :=
        ((2, ω.1.2), ((0, d0, ω.1.2), sr0), fun _ => none)
      let a3 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) :=
        ((3, ω.1.2), ((0, d0, ω.1.2), sr0), fun _ => none)
      have hne : a2 ≠ a3 := fun h => by
        have := congrArg (fun z => z.1.1) h; simp [a2, a3] at this
      rw [show ∑ ω', _ = (∑ ω' ∈ ({a2, a3} : Finset _), _) from by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hnot => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hcond : (ω'.1.1 = 2 ∨ ω'.1.1 = 3) ∧ ω'.2.1.1 = (0, d0, ω'.1.2) ∧
              ω'.2.1.2 = sr0 ∧ ω'.2.2 = (fun _ => none)
          · by_cases hm : ω.1.2 = ω'.1.2
            · exfalso; rcases ω' with ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩; dsimp only at hcond hm
              rcases hcond with ⟨hx, hr, hsr, hκ⟩; subst hm hr hsr hκ
              rcases hx with rfl | rfl
              · exact hnot.1 rfl
              · exact hnot.2 rfl
            · rw [if_pos hcond, show slots s0 ω ω' = 0 by
                simp only [slots, supSlotMatrix, Matrix.of_apply]; rw [if_neg]; intro hc; exact hm hc.1, zero_mul]
          · rw [if_neg hcond, mul_zero],
          Finset.sum_pair hne]
      simp only [a2, a3, add_mul, true_or, or_true, and_self, true_and, and_true, if_true]
      split_ifs with h1 h2 <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
    rw [hsum2]
    have hupd_iff : Function.update ω.2.2 s0 none = (fun _ => none) ↔ ω.2.2 s1 = none := by
      constructor
      · intro h; have := congrFun h s1; simpa [s0, s1] using this
      · intro h; funext j; fin_cases j <;> simp [s0, s1, h]
    rcases ω with ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    simp only [slots, supSlotMatrix, Matrix.of_apply, P, mkProto2A, ne_eq, not_true_eq_false,
      if_false, true_and, hupd_iff, dif_pos (by decide : (sr0.1 : ℕ) < 1)]
    by_cases hcond : r = (0, d0, m) ∧ κ s1 = none
    · rcases hcond with ⟨rfl, hκ1⟩
      simp only [true_and, if_true]
      have htarget : sr = ⟨⟨sr0.1.1 + 1, by decide⟩,
          (by decide : 2 * 1 - (sr0.1 : ℕ) - 1 = 2 * 1 - (sr0.1.1 + 1)) ▸
            (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).2⟩ ↔ sr = sr1 := by
        rcases hsr_cases sr with rfl | rfl
        · simp [sr0, sr1]
        · constructor
          · intro _; rfl
          · intro _; dsimp only [sr1]; congr 1
      have huw : (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).1 = (d0, d0) :=
        congrArg Prod.fst hsplit_eq
      rcases hsr_cases sr with rfl | rfl
      · have hne10 : sr0 ≠ sr1 := by intro h; have := congrArg Sigma.fst h; simp [sr0, sr1] at this
        have hupd_eq : Function.update κ s0 none = Function.update (fun _ => none) s0 none := by
          rw [hupd_iff.mpr hκ1]; funext j; by_cases hj : j = s0 <;> simp [hj]
        simp only [if_true, hne10, if_false, or_true, true_or, hupd_eq]
        cases hl : κ s0 with
        | none => simp
        | some lab => cases lab with
          | inr b => simp
          | inl a => cases a with
            | ord f u v =>
              have hu : u = d0 := Subsingleton.elim _ _
              have hv : v = d0 := Subsingleton.elim _ _
              subst hu; subst hv
              fin_cases f <;> fin_cases x <;>
                simp [supBranchNonCons, LC.branchA2, LC.flipWire, LC.gate2, setThetaU, setPairAt,
                  θ, S, mkSectors0_coreOp_fin, Matrix.single_apply, LC.amp2, LC.flowSign,
                  Fin.sum_univ_two, q, hq_sq, hupd_eq, hκ1, hl, d0,
                  show (0 : Fin P.L) = s0 from rfl, show (1 : Fin P.L) = s1 from rfl,
                  show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ from hq_sq] <;>
                (try norm_num) <;> (try ring) <;>
                (try (rw [if_pos ⟨rfl, hupd_eq⟩, if_pos ⟨rfl, hκ1, 0, rfl⟩])) <;>
                (try (rw [if_pos ⟨rfl, hupd_eq⟩, if_pos ⟨rfl, hκ1, 1, rfl⟩])) <;>
                (try (simp [eq_true hupd_eq, eq_true hκ1, Fin.ext_iff]; norm_num))
            | mark _ _ _ => fin_cases x <;> simp [supBranchNonCons, LC.branchA2]
            | bot => fin_cases x <;> simp [supBranchNonCons, S, mkSectors0_pathProj_fin]
            | unused => fin_cases x <;> simp [supBranchNonCons, S, mkSectors0_unusedProj_fin]
      · have hne10 : sr1 ≠ sr0 := by intro h; have := congrArg Sigma.fst h; simp [sr0, sr1] at this
        have hupd_eq : Function.update κ s0 none = Function.update (fun _ => none) s0 none := by
          rw [hupd_iff.mpr hκ1]; funext j; by_cases hj : j = s0 <;> simp [hj]
        simp only [hne10, if_false, htarget, if_true, huw, hupd_eq, true_and, and_self]
        cases hl : κ s0 with
        | none => simp
        | some lab => cases lab with
          | inr b => cases b <;> simp
          | inl a => cases a with
            | ord f u v =>
              have hu : u = d0 := Subsingleton.elim _ _
              have hv : v = d0 := Subsingleton.elim _ _
              subst hu; subst hv
              have h_if_left : ∀ (c : ℂ), (if (0, d0, m) = (0, d0, m) ∧
                  Function.update κ s0 none = Function.update (fun _ => none) s0 none then c else 0) = c :=
                fun c => if_pos ⟨rfl, hupd_eq⟩
              have h_if_right : ∀ (f0 : Fin 2) (c : ℂ),
                  (if (0, d0, m) = (0, d0, m) ∧ κ s1 = none ∧
                    ∃ g : Fin 2, some (Sum.inl (LC.Lab2.ord f0 d0 d0) : LC.Lab2 0 ⊕ LC.Lab2 0) =
                      some (Sum.inl (LC.Lab2.ord g d0 d0)) then c else 0) = c :=
                fun f0 c => if_pos ⟨rfl, hκ1, f0, rfl⟩
              fin_cases f <;> fin_cases x <;>
                simp [supBranchCons, LC.flipWire, LC.gate2, setThetaU, setPairAt, θ,
                  S, mkSectors0_coreOp_fin, Matrix.single_apply, LC.amp2, LC.flowSign,
                  Fin.sum_univ_two, q, hq_sq, hupd_eq, hκ1, hl, d0,
                  show (0 : Fin P.L) = s0 from rfl, show (1 : Fin P.L) = s1 from rfl,
                  show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ from hq_sq] <;>
                (try norm_num) <;> (try ring) <;>
                (try (rw [if_pos ⟨rfl, hupd_eq⟩, if_pos ⟨rfl, hκ1, 0, rfl⟩])) <;>
                (try (rw [if_pos ⟨rfl, hupd_eq⟩, if_pos ⟨rfl, hκ1, 1, rfl⟩])) <;>
                (try norm_num) <;> (try ring)
            | mark _ _ _ => fin_cases x <;> simp
            | bot => fin_cases x <;> simp
            | unused => fin_cases x <;> simp
    · rw [if_neg (by intro h; exact hcond ⟨h.1, by simpa [s0, s1] using congrFun h.2 s1⟩)]
      have hne_rhs : ¬ (r = (0, d0, m) ∧ κ s1 = none ∧ ∃ f0 : Fin 2, κ s0 = some (.inl (.ord f0 d0 d0))) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      have hup0 : Function.update (fun _ : Fin P.L => (none : Option (LC.Lab2 0 ⊕ LC.Lab2 0))) s0 none = fun _ => none := by
        funext j; by_cases hj : j = s0 <;> simp [hj]
      have hne_lhs : ∀ {d₁ d₂ : DecidableEq (Fin P.L)},
          ¬ (r = (0, d0, m) ∧
            @Function.update (Fin P.L) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) d₁ κ s0 none =
            @Function.update (Fin P.L) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) d₂ (fun _ => none) s0 none) := by
        intro d₁ d₂ ⟨hr, hu⟩
        have hs1 := congrFun hu s1
        have hne : s1 ≠ s0 := by intro h; have := congrArg Fin.val h; simp [s0, s1] at this
        have h1 : @Function.update (Fin P.L) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) d₁ κ s0 none s1 = κ s1 :=
          by simp [Function.update_apply, hne]
        have h2 : @Function.update (Fin P.L) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) d₂ (fun _ => none) s0 none s1 = none :=
          by simp [Function.update_apply, hne]
        exact hcond ⟨hr, by rw [← h1, hs1, h2]⟩
      trans (0 : ℂ)
      · rw [zero_add]
        exact mul_eq_zero_of_left (if_neg (@hne_lhs _ _)) _
      · symm; exact if_neg hne_rhs
  have hv1_eq : ∀ (ω : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0)), v1 ω =
      if ω.2.1.1 = (0, d0, ω.1.2) ∧ ω.2.2 s1 = none ∧
          (∃ f0 : Fin 2, ω.2.2 s0 = some (.inl (.ord f0 d0 d0))) then
        if ω.1.1 = 2 then (4 : ℂ)⁻¹
        else if ω.1.1 = 0 ∧ ω.2.1.2 = sr1 then (4 : ℂ)⁻¹
        else if ω.1.1 = 0 ∧ ω.2.1.2 = sr0 then -(4 : ℂ)⁻¹
        else 0
      else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    change (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s0 *ᵥ h0)
      ((x, m), (r, sr), κ) = _
    rw [Matrix.mulVec, dotProduct]
    simp_rw [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hh0_eq]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type, Finset.sum_eq_single (r, sr)]
    · rw [Finset.sum_eq_single κ]
      · simp only [if_true, mul_one]
        by_cases hcond : r = (0, d0, m) ∧ κ s1 = none ∧ ∃ f0 : Fin 2, κ s0 = some (.inl (.ord f0 d0 d0))
        · rcases hcond with ⟨rfl, hκ1, f0, hκ0⟩
          simp only [true_and, if_true, hκ1, hκ0]
          rw [Fintype.sum_prod_type]
          simp only [Fin.sum_univ_six, Fin.sum_univ_two]
          have hκ0_val : κ s0 = some (.inl (.ord f0 d0 d0)) := hκ0
          have hκ1_val : κ s1 = none := hκ1
          have hmid_fn : ∀ (a b : Fin 6) (m₁ m₂ : P.Mem),
              P.mid s0 (a, m₁) (b, m₂) =
                if m₁ ≠ m₂ then 0
                else if b = 0 then if a = 2 ∨ a = 0 then q else 0
                else if b = 1 then if a = 2 then q else if a = 0 then -q else 0
                else if b = 2 then if a = 3 then 1 else 0
                else if b = 3 then if a = 1 then 1 else 0
                else if a = b then 1 else 0 := fun _ _ _ _ => rfl
          have hmem : ∀ a : P.Mem, a = (⟨0, by decide⟩ : P.Mem) ∨ a = (⟨1, by decide⟩ : P.Mem) := fun a => by
            fin_cases a <;> simp
          have hsum_mem : ∀ f : P.Mem → ℂ, ∑ a : P.Mem, f a = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
            fun f => Fin.sum_univ_two f
          rcases hsr_cases sr with rfl | rfl <;> fin_cases f0 <;> rcases hmem m with rfl | rfl <;> fin_cases x <;>
            simp [hsum_mem, hmid_fn, hκ1_val, hκ0_val, sr0, sr1, q, hq_sq,
              show s0 = (0 : Fin P.L) from rfl, show s1 = (1 : Fin P.L) from rfl] <;>
            ring_nf <;>
            (try rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ by rw [sq]; exact hq_sq]) <;>
            (try norm_num) <;>
            (try (simp; done)) <;>
            (try (rintro h; cases h)) <;>
            (try decide)
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun x' _ => ?_
          by_cases hm' : x'.2 = m
          · rw [if_neg (by intro h; exact hcond ⟨by rw [← hm']; exact h.1, h.2.1, h.2.2⟩), mul_zero]
          · have h0 : P.mid s0 (x, m) x' = 0 := by
              dsimp only [P, mkProto2A, s0]
              simp only [Fin.val_zero, if_true, Matrix.of_apply]
              exact if_pos (Ne.symm hm')
            rw [h0, zero_mul]
      · intro κ' _ hκ'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hκ']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun _ _ => by simp [show (r, sr) ≠ r' from Ne.symm hr']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Now compute `∑ ω, ‖h1 ω‖ ^ 2 = 5 / 4`.
  have hh1_eq : ∀ ω, h1 ω =
      if ω.2.1.1 = (0, d0, ω.1.2) ∧ (∃ f0 : Fin 2, ω.2.2 s0 = some (.inl (.ord f0 d0 d0))) then
        if ω.2.2 s1 = some (.inl (.ord 0 d0 d0)) then
          if ω.1.1 = 0 ∧ ω.2.1.2 = sr1 then (2 : ℂ)⁻¹ * q
          else if ω.1.1 = 2 ∧ ω.2.1.2 = sr1 then (4 : ℂ)⁻¹ * q
          else if ω.1.1 = 2 ∧ ω.2.1.2 = sr0 then -((4 : ℂ)⁻¹ * q)
          else 0
        else if ω.2.2 s1 = some (.inl (.ord 1 d0 d0)) then
          if ω.1.1 = 1 ∧ ω.2.1.2 = sr1 then (4 : ℂ)⁻¹ * q
          else if ω.1.1 = 3 ∧ ω.2.1.2 = sr1 then (4 : ℂ)⁻¹ * q
          else if ω.1.1 = 1 ∧ ω.2.1.2 = sr0 then (4 : ℂ)⁻¹ * q
          else if ω.1.1 = 3 ∧ ω.2.1.2 = sr0 then -((4 : ℂ)⁻¹ * q)
          else 0
        else 0
      else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    change (slots s1 *ᵥ v1) ((x, m), (r, sr), κ) = _
    rw [Matrix.mulVec, dotProduct]
    let κ0 : TC.Env P.L (LC.Lab2 0 ⊕ LC.Lab2 0) := Function.update κ s1 none
    let b00 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((0, m), (r, sr0), κ0)
    let b20 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((2, m), (r, sr0), κ0)
    let b01 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((0, m), (r, sr1), κ0)
    let b21 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((2, m), (r, sr1), κ0)
    have hsum4 : ∑ ω', slots s1 ((x, m), (r, sr), κ) ω' * v1 ω' =
        ∑ ω' ∈ ({b00, b20, b01, b21} : Finset _), slots s1 ((x, m), (r, sr), κ) ω' * v1 ω' := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hs : slots s1 ((x, m), (r, sr), κ) ω' = 0
      · rw [hs, zero_mul]
      · have hc : m = ω'.1.2 ∧ r = ω'.2.1.1 ∧ ω'.2.2 s1 = none ∧ κ0 = Function.update ω'.2.2 s1 none := by
          simp only [slots, supSlotMatrix, Matrix.of_apply] at hs
          by_contra h; rw [if_neg h] at hs; exact hs rfl
        have hκ' : ω'.2.2 = κ0 := by
          rw [hc.2.2.2]; funext j; by_cases hj : j = s1; subst hj; simp [hc.2.2.1]; simp [hj]
        have hv0' : v1 ω' = 0 := by
          rw [hv1_eq]
          by_cases hx : ω'.1.1 = 0 ∨ ω'.1.1 = 2
          · exfalso; rcases ω' with ⟨⟨x', m'⟩, ⟨r', sr'⟩, κ'⟩; dsimp only at hc hκ' hx
            rcases hc with ⟨hc1, hc2, _, _⟩
            subst hc1 hc2 hκ'
            rcases hsr_cases sr' with rfl | rfl <;> rcases hx with rfl | rfl
            · exact hnot.1 rfl
            · exact hnot.2.1 rfl
            · exact hnot.2.2.1 rfl
            · exact hnot.2.2.2 rfl
          · push Not at hx; simp [hx.1, hx.2]
        rw [hv0', mul_zero]
    rw [hsum4]
    have h4eval : ∀ (f : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ),
        ∑ ω' ∈ ({b00, b20, b01, b21} : Finset _), f ω' = f b00 + f b20 + f b01 + f b21 := by
      intro f
      have h12 : b00 ≠ b20 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b00, b20] at this
      have h13 : b00 ≠ b01 := fun h => by have := congrArg (fun z => z.2.1.2.1) h; simp [b00, b01, sr0, sr1] at this
      have h14 : b00 ≠ b21 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b00, b21] at this
      have h23 : b20 ≠ b01 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b20, b01] at this
      have h24 : b20 ≠ b21 := fun h => by have := congrArg (fun z => z.2.1.2.1) h; simp [b20, b21, sr0, sr1] at this
      have h34 : b01 ≠ b21 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b01, b21] at this
      rw [Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_insert (by simp [h34]),
          Finset.sum_singleton]
      ring
    rw [h4eval]
    have hκ0_s0 : κ0 s0 = κ s0 := by simp [κ0, s0, s1]
    have hκ0_s1 : κ0 s1 = none := by simp [κ0]
    have hupd_s1 : Function.update κ0 s1 none = κ0 := by simp [κ0]
    have hupd_eq_κ0 : Function.update κ s1 none = Function.update κ0 s1 none := by simp [κ0]
    have htarget : sr = ⟨⟨sr0.1.1 + 1, by decide⟩,
        (by decide : 2 * 1 - (sr0.1 : ℕ) - 1 = 2 * 1 - (sr0.1.1 + 1)) ▸
          (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).2⟩ ↔ sr = sr1 := by
      rcases hsr_cases sr with rfl | rfl
      · simp [sr0, sr1]
      · exact ⟨fun _ => rfl, fun _ => by dsimp only [sr1]; congr 1⟩
    have huw : (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).1 = (d0, d0) :=
      congrArg Prod.fst hsplit_eq
    have hne01 : sr0 ≠ sr1 := fun h => by have := congrArg Sigma.fst h; simp [sr0, sr1] at this
    have hne10 : sr1 ≠ sr0 := hne01.symm
    by_cases hcond : r = (0, d0, m) ∧ ∃ f0 : Fin 2, κ s0 = some (.inl (.ord f0 d0 d0))
    · rcases hcond with ⟨rfl, hκ0⟩
      simp only [b00, b20, b01, b21, hv1_eq, hκ0_s0, hκ0_s1, hκ0, and_self, ↓reduceIte,
        hne01, hne10, if_false, if_true, slots, supSlotMatrix, Matrix.of_apply, P, mkProto2A,
        ne_eq, not_true_eq_false, hupd_eq_κ0, hupd_s1, Function.update_idem, true_and,
        dif_pos (by decide : (sr0.1 : ℕ) < 1),
        dif_neg (by simp [sr1] : ¬ ((sr1.1 : ℕ) < 1)), htarget, huw]
      have hκ_pos : ∀ {d₁ d₂ : DecidableEq (Fin P.L)},
          @Function.update (Fin P.L) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) d₁ κ s1 none =
            @Function.update (Fin P.L) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) d₂ κ0 s1 none :=
        funext fun j => by
          simp only [Function.update_apply, κ0]
          split_ifs <;> rfl
      have hκ_pos' : ∀ {d₁ : DecidableEq (Fin P.L)},
          @Function.update (Fin P.L) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) d₁ κ s1 none = κ0 :=
        funext fun j => by
          simp only [Function.update_apply, κ0]
          split_ifs <;> rfl
      have hboxA2_ord : ∀ (θ' : LC.Theta2 0) (a b : Fin 6) (f : Fin 2) (u v : TC.Dat 0),
          LC.boxA2 S 0 0 0 0 θ' (a, .ord f u v) b = LC.branchA2 S 0 θ' (.ord f u v) a b := fun θ' a b f u v => by
        have h := congrFun (congrFun (LC.krausOf_boxA2_of_isMark_eq_false S 0 0 0 0 θ'
          (by rfl : (LC.Lab2.ord f u v).isMark = false)) a) b
        simpa [TC.krausOf] using h
      have hboxA2_mark : ∀ (θ' : LC.Theta2 0) (a b : Fin 6) (f : Fin 2) (u v : TC.Dat 0),
          LC.boxA2 S 0 0 0 0 θ' (a, .mark f u v) b = LC.branchA2 S 0 θ' (.mark f u v) a b := fun θ' a b f u v => by
        have h := congrFun (congrFun (LC.krausOf_boxA2_mark S 0 0 0 0 θ' f u v) a) b
        simpa [TC.krausOf, LC.biasCoeffs] using h
      have hboxA2_bot : ∀ (θ' : LC.Theta2 0) (a b : Fin 6),
          LC.boxA2 S 0 0 0 0 θ' (a, .bot) b = LC.branchA2 S 0 θ' .bot a b := fun θ' a b => by
        have h := congrFun (congrFun (LC.krausOf_boxA2_of_isMark_eq_false S 0 0 0 0 θ'
          (by rfl : (LC.Lab2.bot (k := 0)).isMark = false)) a) b
        simpa [TC.krausOf] using h
      have hboxA2_unused : ∀ (θ' : LC.Theta2 0) (a b : Fin 6),
          LC.boxA2 S 0 0 0 0 θ' (a, .unused) b = LC.branchA2 S 0 θ' .unused a b := fun θ' a b => by
        have h := congrFun (congrFun (LC.krausOf_boxA2_of_isMark_eq_false S 0 0 0 0 θ'
          (by rfl : (LC.Lab2.unused (k := 0)).isMark = false)) a) b
        simpa [TC.krausOf] using h
      cases hl : κ s1 with
      | none => simp [LC.slotOp_apply, hl]
      | some lab => cases lab with
        | inr b =>
          cases b <;> rcases hsr_cases sr with rfl | rfl <;> fin_cases x <;>
            simp [hl, hne01, hne10, hupd_eq_κ0, hupd_s1,
              LC.slotOp_apply, TC.Protocol.slotKraus, TC.Protocol.boxKraus,
              show P.pattern s1 = false from rfl]
        | inl a => cases a with
          | ord f1 u v =>
            have hu : u = d0 := Subsingleton.elim _ _
            have hv : v = d0 := Subsingleton.elim _ _
            subst hu; subst hv
            rcases hsr_cases sr with rfl | rfl <;> fin_cases f1 <;> fin_cases x <;>
              simp [hl, hne01, hne10, hupd_eq_κ0, supBranchNonCons, supBranchCons,
                LC.slotOp_apply, TC.Protocol.slotKraus, TC.Protocol.boxKraus,
                show P.pattern s1 = false from rfl, hboxA2_ord,
                LC.branchA2, LC.flipWire, LC.gate2, setThetaU, setPairAt, θ,
                S, mkSectors0_coreOp_fin, Matrix.single_apply, Fin.sum_univ_two, LC.amp2, q, hq_sq,
                hupd_s1, d0] <;>
              (try (split_ifs with h1 h2 <;>
                first
                  | (ring; done)
                  | (norm_num; done)
                  | (exact absurd hκ_pos h1)
                  | (exact absurd hκ_pos' h2)
                  | (exact absurd hκ_pos' h1)
                  | (exfalso; assumption)
                  | (exfalso; apply_assumption; funext j; dsimp only [Function.update, κ0]; split_ifs <;> first | rfl | contradiction))) <;>
              (try ring) <;> (try norm_num)
          | mark _ _ _ =>
            rcases hsr_cases sr with rfl | rfl <;> fin_cases x <;>
              simp [hl, hne01, hne10, supBranchNonCons, LC.slotOp_apply, TC.Protocol.slotKraus,
                TC.Protocol.boxKraus, show P.pattern s1 = false from rfl,
                hboxA2_mark, LC.branchA2, hκ_pos, hκ_pos', hupd_s1, S, mkSectors0_coreOp_fin]
          | bot =>
            rcases hsr_cases sr with rfl | rfl <;> fin_cases x <;>
              simp [hl, hne01, hne10, supBranchNonCons, LC.slotOp_apply, TC.Protocol.slotKraus,
                TC.Protocol.boxKraus, show P.pattern s1 = false from rfl,
                hboxA2_bot, LC.branchA2, S, mkSectors0_pathProj_fin, hκ_pos, hκ_pos', hupd_s1]
          | unused =>
            rcases hsr_cases sr with rfl | rfl <;> fin_cases x <;>
              simp [hl, hne01, hne10, supBranchNonCons, LC.slotOp_apply, TC.Protocol.slotKraus,
                TC.Protocol.boxKraus, show P.pattern s1 = false from rfl,
                hboxA2_unused, LC.branchA2, S, mkSectors0_unusedProj_fin, hκ_pos, hκ_pos', hupd_s1]
    · simp only [b00, b20, b01, b21, hv1_eq, hκ0_s0, hκ0_s1]
      rw [if_neg hcond, if_neg (by intro h; exact hcond ⟨h.1, h.2.2⟩),
          if_neg (by intro h; exact hcond ⟨h.1, h.2.2⟩),
          if_neg (by intro h; exact hcond ⟨h.1, h.2.2⟩),
          if_neg (by intro h; exact hcond ⟨h.1, h.2.2⟩)]
      simp
  -- Now that `h0` and `h1` are known explicitly, ordinary-support and mass collapse are trivial.
  have hord_supp_s0 : ∀ ω, h0 ω ≠ 0 → (ordPart (ω.2.2 s0)).isSome := fun ω hω => by
    rw [hh0_eq] at hω; split_ifs at hω with hc
    · rcases hc.2.2 with ⟨f0, hf0⟩; simp [hf0, ordPart]
    · exact absurd rfl hω
    · exact absurd rfl hω
  have hord_supp_s1 : ∀ ω, h1 ω ≠ 0 → (ordPart (ω.2.2 s1)).isSome := fun ω hω => by
    rw [hh1_eq] at hω
    by_cases hc : ω.2.1.1 = (0, d0, ω.1.2) ∧ ∃ f0 : Fin 2, ω.2.2 s0 = some (.inl (.ord f0 d0 d0))
    · rw [if_pos hc] at hω
      by_cases h0' : ω.2.2 s1 = some (.inl (.ord 0 d0 d0))
      · simp [h0', ordPart]
      · rw [if_neg h0'] at hω
        by_cases h1' : ω.2.2 s1 = some (.inl (.ord 1 d0 d0))
        · simp [h1', ordPart]
        · rw [if_neg h1'] at hω; exact absurd rfl hω
    · rw [if_neg hc] at hω; exact absurd rfl hω
  have hsum_eq_v2 : ∑ r : SampleSeq P.L des0,
      ∑ ω, ‖LC.finalWith P (fun j =>
        envRegOp (X := Fin 6 × P.Mem) (R := LC.Ref 0 × SupRem 0 1) j (regKraus des0 (r j)) *
          slots j) ψ ω‖ ^ 2 =
      ∑ ω, ‖h1 ω‖ ^ 2 := by
    have hr_eq : ∀ r : SampleSeq P.L des0,
        ∑ ω, ‖LC.finalWith P (fun j =>
          envRegOp (X := Fin 6 × P.Mem) (R := LC.Ref 0 × SupRem 0 1) j (regKraus des0 (r j)) *
            slots j) ψ ω‖ ^ 2 =
        (4 : ℝ)⁻¹ * ∑ ω, ‖h1 ω‖ ^ 2 := fun r => by
      rw [LC.finalWith, postOp_normSq]
      have hhist_eq : LC.historyWith P (fun j =>
          envRegOp (X := Fin 6 × P.Mem) (R := LC.Ref 0 × SupRem 0 1) j (regKraus des0 (r j)) *
            slots j) ψ P.L =
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • h1 := by
        change LC.historyWith P (fun j =>
          envRegOp (X := Fin 6 × P.Mem) (R := LC.Ref 0 × SupRem 0 1) j (regKraus des0 (r j)) *
            slots j) ψ 2 = _
        rw [LC.historyWith_succ P _ ψ (by decide : 1 < P.L),
          LC.historyWith_succ P _ ψ (by decide : 0 < P.L),
          LC.historyWith_zero]
        change (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s1 *ᵥ
          ((envRegOp s1 (regKraus des0 (r s1)) * slots s1) *ᵥ
            (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s0 *ᵥ
              ((envRegOp s0 (regKraus des0 (r s0)) * slots s0) *ᵥ v0)))) = _
        rw [← Matrix.mulVec_mulVec v0 (envRegOp s0 _) (slots s0),
          envRegOp_des0_mulVec P s0 (r s0) h0 hord_supp_s0,
          Matrix.mulVec_smul,
          Matrix.mulVec_smul,
          Matrix.mulVec_smul,
          ← Matrix.mulVec_mulVec v1 (envRegOp s1 _) (slots s1),
          envRegOp_des0_mulVec P s1 (r s1) h1 hord_supp_s1,
          Matrix.mulVec_smul, smul_smul, hmid1_eq, Matrix.one_mulVec]
      rw [hhist_eq, sq_inv_sqrt_two]
      have h4 : ‖(2 : ℂ)⁻¹‖ ^ 2 = (4 : ℝ)⁻¹ := by norm_num
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, h4, ← Finset.mul_sum]
    simp_rw [hr_eq]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : Fintype.card (SampleSeq P.L des0) = 4 := by
      simp [SampleSeq, SampleRec, des0, P, mkProto2A]
    rw [Finset.card_univ, hcard_r]; ring
  rw [hsum_eq_v2] at heq
  -- Sum `‖h1 ω‖ ^ 2` explicitly over `(m, f0)` (`4` identical copies of `5/16`).
  have hnorm_sum : ∑ ω, ‖h1 ω‖ ^ 2 = 5 / 4 := by
    let term (m : Fin 2) (f0 : Fin 2) (f1 : Fin 2) (x : Fin 6) (sr : SupRem 0 1) : ℝ :=
      ‖h1 ((x, m), ((0, d0, m), sr), fun j =>
        if j.1 = 0 then some (.inl (.ord f0 d0 d0)) else some (.inl (.ord f1 d0 d0)))‖ ^ 2
    have hbij : ∑ ω, ‖h1 ω‖ ^ 2 = ∑ q' : Fin 2 × Fin 2 × Fin 2 × Fin 6 × SupRem 0 1,
        term q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2 := by
      let emb (q' : Fin 2 × Fin 2 × Fin 2 × Fin 6 × SupRem 0 1) :
          LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) :=
        ((q'.2.2.2.1, q'.1), ((0, d0, q'.1), q'.2.2.2.2), fun j =>
          if j.1 = 0 then some (.inl (.ord q'.2.1 d0 d0)) else some (.inl (.ord q'.2.2.1 d0 d0)))
      have hinj : Function.Injective emb := by
        rintro ⟨m1, f01, f11, x1, sr1'⟩ ⟨m2, f02, f12, x2, sr2'⟩ heq
        have hx : x1 = x2 := congrArg (fun z => z.1.1) heq
        have hm : m1 = m2 := congrArg (fun z => z.1.2) heq
        have hsr : sr1' = sr2' := congrArg (fun z => z.2.1.2) heq
        have hf0 : f01 = f02 := by
          have := congrFun (congrArg (fun z => z.2.2) heq) s0
          simpa [emb, s0] using this
        have hf1 : f11 = f12 := by
          have := congrFun (congrArg (fun z => z.2.2) heq) s1
          simpa [emb, s1] using this
        subst hx hm hsr hf0 hf1; rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      · intro ω _ hnot
        have hzero : h1 ω = 0 := by
          rw [hh1_eq]
          by_cases h1c : ω.2.1.1 = (0, d0, ω.1.2) ∧ ∃ f0 : Fin 2, ω.2.2 s0 = some (.inl (.ord f0 d0 d0))
          · by_cases h2c : ∃ f1 : Fin 2, ω.2.2 s1 = some (.inl (.ord f1 d0 d0))
            · exfalso; apply hnot
              rcases h1c with ⟨hr, f0, hf0⟩; rcases h2c with ⟨f1, hf1⟩
              refine Finset.mem_image.2 ⟨(ω.1.2, f0, f1, ω.1.1, ω.2.1.2), Finset.mem_univ _, ?_⟩
              rcases ω with ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩; dsimp only at hr hf0 hf1
              exact Prod.ext rfl (Prod.ext (Prod.ext hr.symm rfl) (funext fun j => by
                fin_cases j
                · exact hf0.symm
                · exact hf1.symm))
            · push Not at h2c; simp [h1c, h2c 0, h2c 1]
          · rw [if_neg h1c]
        simp [hzero]
    rw [hbij]
    have hsr_sum : ∀ g : SupRem 0 1 → ℝ, ∑ sr : SupRem 0 1, g sr = g sr0 + g sr1 := by
      intro g
      have hsub : (Finset.univ : Finset (SupRem 0 1)) = {sr0, sr1} := by
        ext sr; simp [hsr_cases sr]
      have hne : sr0 ≠ sr1 := fun h => by have := congrArg Sigma.fst h; simp [sr0, sr1] at this
      rw [hsub, Finset.sum_pair hne]
    have hne01 : sr0 ≠ sr1 := fun h => by have := congrArg Sigma.fst h; simp [sr0, sr1] at this
    have hterm_val : ∀ (m f0 f1 : Fin 2),
        ∑ x : Fin 6, (term m f0 f1 x sr0 + term m f0 f1 x sr1) =
          if f1 = 0 then (3 / 16 : ℝ) else 2 / 16 := by
      intro m f0 f1
      have hs01 : ∀ (g : Fin P.L → Option (LC.Lab2 0 ⊕ LC.Lab2 0)),
          g s0 = g ⟨0, by decide⟩ := fun _ => rfl
      have hterm_eval : ∀ (x : Fin 6) (sr : SupRem 0 1),
          term m f0 f1 x sr =
            ‖(if f1 = 0 then
                if x = 0 ∧ sr = sr1 then (2 : ℂ)⁻¹ * q
                else if x = 2 ∧ sr = sr1 then (4 : ℂ)⁻¹ * q
                else if x = 2 ∧ sr = sr0 then -((4 : ℂ)⁻¹ * q)
                else 0
              else
                if x = 1 ∧ sr = sr1 then (4 : ℂ)⁻¹ * q
                else if x = 3 ∧ sr = sr1 then (4 : ℂ)⁻¹ * q
                else if x = 1 ∧ sr = sr0 then (4 : ℂ)⁻¹ * q
                else if x = 3 ∧ sr = sr0 then -((4 : ℂ)⁻¹ * q)
                else 0)‖ ^ 2 := by
        intro x sr
        dsimp only [term]
        rw [hh1_eq]
        simp only [s0, s1, true_and, if_true, Fin.isValue, Fin.val_zero, Fin.val_one,
          Nat.one_ne_zero, if_false, Option.some.injEq, Sum.inl.injEq,
          LC.Lab2.ord.injEq, and_true]
        rw [if_pos ⟨rfl, f0, rfl⟩]
        fin_cases f1 <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, if_true, if_false]
      simp_rw [hterm_eval, Fin.sum_univ_six, hne01, hne01.symm]
      fin_cases f1 <;>
        simp [norm_neg, norm_mul, norm_inv, mul_pow, hq_norm_sq, Fin.ext_iff] <;>
        norm_num
    simp_rw [Fintype.sum_prod_type, hsr_sum, hterm_val, Fin.sum_univ_two]
    norm_num
  rw [hnorm_sum] at heq
  norm_num at heq

/-- `L = 3` protocol with `pattern = ![true, true, false]` (`B, B, A`) violating
`sum_normSq_B_orth_eq_sup` when `countA = 1` and `ψ` is supported on both `c = 0` and `c = 1`. -/
noncomputable def mkProto3B : TC.Protocol 6 (Fin 2 × Fin 6) (Fin 2 × Fin 6) where
  L := 3
  Mem := Fin 2
  Junk := Fin 2
  pattern := fun j => decide (j.1 < 2)
  pre := mkProto1.pre
  pre_iso := mkProto1.pre_iso
  mid := fun j =>
    if j.1 = 0 then
      Matrix.of fun p q =>
        if p.2 = q.2 ∧ ((q.1 = 0 ∧ p.1 = 2) ∨ (q.1 = 2 ∧ p.1 = 0) ∨
          (q.1 = 1 ∧ p.1 = 3) ∨ (q.1 = 3 ∧ p.1 = 1) ∨
          (q.1 = 4 ∧ p.1 = 4) ∨ (q.1 = 5 ∧ p.1 = 5)) then 1 else 0
    else if j.1 = 1 then
      Matrix.of fun p q =>
        if p.2 = q.2 ∧ ((q.1 = 0 ∧ p.1 = 2) ∨ (q.1 = 2 ∧ p.1 = 0) ∨
          (q.1 = 1 ∧ p.1 = 1) ∨ (q.1 = 3 ∧ p.1 = 3) ∨
          (q.1 = 4 ∧ p.1 = 4) ∨ (q.1 = 5 ∧ p.1 = 5)) then 1 else 0
    else 1
  mid_unitary := fun j => by
    rw [Matrix.mem_unitaryGroup_iff']
    fin_cases j
    · ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hm : m₁ = m₂
      · subst hm; fin_cases x₁ <;> fin_cases x₂ <;>
          simp [Fin.sum_univ_six, Fin.sum_univ_two]
      · rw [if_neg (show ¬ (x₁ = x₂ ∧ m₁ = m₂) from fun h => hm h.2)]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : m = m₁ <;> by_cases h2 : m = m₂ <;> simp_all
    · ext ⟨x₁, m₁⟩ ⟨x₂, m₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hm : m₁ = m₂
      · subst hm; fin_cases x₁ <;> fin_cases x₂ <;>
          simp [Fin.sum_univ_six, Fin.sum_univ_two]
      · rw [if_neg (show ¬ (x₁ = x₂ ∧ m₁ = m₂) from fun h => hm h.2)]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : m = m₁ <;> by_cases h2 : m = m₂ <;> simp_all
    · change (1 : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℂ)ᴴ * 1 = 1
      simp
  post := mkProto1.post
  post_iso := mkProto1.post_iso

set_option maxHeartbeats 4000000 in
/-- `sum_normSq_B_orth_eq_sup` is FALSE without `P.countA ≤ m` and `c_cnt = 0` support on `ψ`:
for `mkProto3B` (`pattern = ![true, true, false]`), `des0`, `p = 0`, `h₀ = 0`, `θ = id`, `m = 1`,
`A₀ = 1`, `ψ = (|1,0⟩_{c=0} + |1,0⟩_{c=1})/√2`, we have `LHS - RHS = 1/2 ≠ 0`. -/
theorem not_sum_normSq_B_orth_eq_sup :
    let P := mkProto3B
    let S := mkSectors0
    let θ : LC.Theta2 0 :=
      ((((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ)),
        ((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ))),
       (((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ)),
        ((1 : unitaryGroup (TC.Dat 0) ℂ), (1 : unitaryGroup (TC.Dat 0) ℂ))))
    let d0 : TC.Dat 0 := fun i => Fin.elim0 i
    let q : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let ψ : (Fin 2 × Fin 6) × (LC.Ref 0 × SupRem 0 1) → ℂ :=
      fun x => if x.1 = (0, 2) ∧ x.2.1 = (0, d0, 0) then q else 0
    let A₀ : Fin P.L → SampleSeq P.L des0 →
        QIT.CMatrix ((LC.Ref 0 × SupRem 0 1) × TC.Env P.L (LC.Lab2 0 ⊕ LC.Lab2 0)) :=
      fun _ _ => Matrix.of fun a b => @ite _ (a = b) (Classical.propDecidable _) 1 0
    let slots := supSlotMatrix P S 0 false 0 θ 1
    let rf (r : SampleSeq P.L des0) :=
      LC.finalWith P (fun j => envRegOp (X := Fin 6 × P.Mem) (R := LC.Ref 0 × SupRem 0 1) j
        (regKraus des0 (r j)) * slots j) ψ
    ¬ (∑ r : SampleSeq P.L des0, ∑ ω,
        ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • ((slotSignOp P (LC.Ref 0 × SupRem 0 1) t *
              ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t * liftRE P (A₀ t r)) *ᵥ rf r)) ω‖ ^ 2 =
      4 * ∑ r : SampleSeq P.L des0,
        ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ
            (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t *ᵥ rf r)) ω‖ ^ 2) := by
  intro P S θ d0 q ψ A₀ slots rf heq
  haveI hss_dat : Subsingleton (TC.Dat 0) :=
    ⟨fun a b => funext fun i => Fin.elim0 i⟩
  haveI hss_pair : ∀ n, Subsingleton (QIT.TensorPower (TC.Dat 0 × TC.Dat 0) n) := fun n =>
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) n).injective.subsingleton
  have hq_sq : q * q = (2 : ℂ)⁻¹ := sq_inv_sqrt_two
  have hq_norm_sq : ‖q‖ ^ 2 = (2 : ℝ)⁻¹ := by
    simp [q, norm_inv, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let rem1 : QIT.TensorPower (TC.Dat 0 × TC.Dat 0) 1 :=
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) 1).symm (fun _ => (d0, d0))
  let rem2 : QIT.TensorPower (TC.Dat 0 × TC.Dat 0) 2 :=
    (QIT.tensorPowerEquiv (a := TC.Dat 0 × TC.Dat 0) 2).symm (fun _ => (d0, d0))
  let sr1 : SupRem 0 1 := ⟨⟨1, by decide⟩, rem1⟩
  let sr0 : SupRem 0 1 := ⟨⟨0, by decide⟩, rem2⟩
  have hne01 : sr0 ≠ sr1 := fun h => by have := congrArg Sigma.fst h; simp [sr0, sr1] at this
  have hsr_cases : ∀ sr : SupRem 0 1, sr = sr0 ∨ sr = sr1 := by
    intro ⟨c, rem⟩; fin_cases c
    · left; exact congrArg (Sigma.mk (⟨0, by decide⟩ : Fin 2)) (Subsingleton.elim _ _)
    · right; exact congrArg (Sigma.mk (⟨1, by decide⟩ : Fin 2)) (Subsingleton.elim _ _)
  have hsplit_eq : (splitFirstEquiv 0 (2 * 1 - (sr0.1 : ℕ)) (by decide) sr0.2) = ((d0, d0), rem1) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have htarget : ∀ sr : SupRem 0 1, sr = ⟨⟨sr0.1.1 + 1, by decide⟩,
      (by decide : 2 * 1 - (sr0.1 : ℕ) - 1 = 2 * 1 - (sr0.1.1 + 1)) ▸
        (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).2⟩ ↔ sr = sr1 := fun sr => by
    rcases hsr_cases sr with rfl | rfl
    · simp [sr0, sr1]
    · exact ⟨fun _ => rfl, fun _ => by dsimp only [sr1]; congr 1⟩
  have huw : (splitFirstEquiv 0 (2 * 1 - sr0.1) (by decide) sr0.2).1 = (d0, d0) :=
    congrArg Prod.fst hsplit_eq
  let s0 : Fin P.L := ⟨0, by decide⟩
  let s1 : Fin P.L := ⟨1, by decide⟩
  let s2 : Fin P.L := ⟨2, by decide⟩
  -- Unsampled intermediate states `v0, h0, v1, h1, v2, h2`.
  let v0 := LC.historyWith P slots ψ 0
  let h0 := slots s0 *ᵥ v0
  let v1 := LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s0 *ᵥ h0
  let h1 := slots s1 *ᵥ v1
  let v2 := LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s1 *ᵥ h1
  let h2 := slots s2 *ᵥ v2
  have hmid2_eq : LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s2 = 1 := by
    ext a b
    simp only [LC.midOp, P, mkProto3B, s2, Matrix.kroneckerMap_apply,
      show ¬ (s2.1 = 0) by decide, show ¬ (s2.1 = 1) by decide, if_false, Matrix.one_apply]
    change (if a.1 = b.1 then (1 : ℂ) else 0) * (if a.2 = b.2 then 1 else 0) = if a = b then 1 else 0
    by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2
    · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h)), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]
  have hv0_eq : ∀ ω, v0 ω =
      if ω.1 = (2, (0 : Fin 2)) ∧ ω.2.1.1 = (0, d0, 0) ∧ ω.2.2 = (fun _ => none) then q else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    simp only [v0, LC.historyWith_zero, LC.initVec, P, mkProto3B, mkProto1, Matrix.of_apply, ψ]
    change (if κ = fun _ => none then _ else 0) = _
    by_cases hκ : κ = fun _ => none
    · rw [if_pos hκ, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
      · rw [Finset.sum_eq_single (2 : Fin 6)]
        · fin_cases x <;> fin_cases m <;> by_cases hr : r = (0, d0, 0) <;>
            simp [hr, hκ] <;> intro h <;> exact absurd rfl h
        · intro ix _ hix; simp [hix]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro cx _ hcx; exact Finset.sum_eq_zero fun _ _ => by simp [hcx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg hκ, if_neg (fun h => hκ h.2.2)]
  have h_lift1 : ∀ t r, liftRE P (A₀ t r) = 1 := fun t r => by
    ext a b
    simp only [A₀, liftRE, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2
    · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (congrArg Prod.snd h)), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_mul]
  have h_sign_mul : ∀ (t : Fin P.L)
      (v : LC.OmegaOut P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ)
      (ω : LC.OmegaOut P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0)),
      (slotSignOp P (LC.Ref 0 × SupRem 0 1) t *ᵥ v) ω =
      (match ordPart (ω.2.2 t) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) * v ω := by
    intro t v ω
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
    · rw [slotSignOp, slotSignOpCfg, envRegOp_apply]
      simp only [true_and, if_true, ordSignOp]
      cases ω.2.2 t with
      | none => simp [ordPart]
      | some l => cases l <;> rename_i a <;> cases a <;> simp [ordPart]
    · intro ω' _ hne
      rw [slotSignOp, slotSignOpCfg, envRegOp_apply]
      by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
          Function.update ω.2.2 t none = Function.update ω'.2.2 t none
      · have hnej : ω.2.2 t ≠ ω'.2.2 t := fun h2 => hne (Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => by
          by_cases hq : q = t; subst hq; exact h2; have := congrFun h1.2.2 q; simpa [hq] using this))).symm
        simp [h1, ordSignOp, hnej]
      · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h_ord_mul : ∀ (t : Fin P.L)
      (v : LC.OmegaOut P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ)
      (ω : LC.OmegaOut P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0)),
      (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t *ᵥ v) ω =
      (if ∃ f u v', ω.2.2 t = some (sideLab (P.pattern t) (.ord f u v')) then 1 else 0) * v ω := by
    intro t v ω
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
    · rw [ordSideOp, envRegOp_apply]
      simp only [true_and, if_true, ordPairOp]
      congr 1; cases ω.2.2 t with
      | none => simp [ordPart, sideLab]
      | some l => cases l <;> rename_i a <;> cases a <;> cases P.pattern t <;> simp [ordPart, sideLab]
    · intro ω' _ hne
      rw [ordSideOp, envRegOp_apply]
      by_cases h1 : ω.1 = ω'.1 ∧ ω.2.1 = ω'.2.1 ∧
          Function.update ω.2.2 t none = Function.update ω'.2.2 t none
      · have hnej : ω.2.2 t ≠ ω'.2.2 t := fun h2 => hne (Prod.ext h1.1 (Prod.ext h1.2.1 (funext fun q => by
          by_cases hq : q = t; subst hq; exact h2; have := congrFun h1.2.2 q; simpa [hq] using this))).symm
        rw [if_pos h1, ordPairOp_apply]
        cases h1o : ordPart (ω.2.2 t) with
        | none => simp
        | some p1 => cases h2o : ordPart (ω'.2.2 t) with
          | none => simp
          | some p2 =>
            rcases p1 with ⟨b1, f1, u1, v1⟩; rcases p2 with ⟨b2, f2, u2, v2⟩
            have hu : u1 = d0 := Subsingleton.elim _ _; have hu2 : u2 = d0 := Subsingleton.elim _ _
            have hv : v1 = d0 := Subsingleton.elim _ _; have hv2 : v2 = d0 := Subsingleton.elim _ _
            by_cases hb : b1 = b2 ∧ b1 = P.pattern t ∧ f1 = f2
            · exfalso; apply hnej
              have hc1 : ω.2.2 t = some (sideLab b1 (.ord f1 u1 v1)) := by
                cases h : ω.2.2 t with
                | none => simp [h, ordPart] at h1o
                | some l => cases l with
                  | inl a => cases a <;> simp [h, ordPart] at h1o <;> rcases h1o with ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
                  | inr a => cases a <;> simp [h, ordPart] at h1o <;> rcases h1o with ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
              have hc2 : ω'.2.2 t = some (sideLab b2 (.ord f2 u2 v2)) := by
                cases h : ω'.2.2 t with
                | none => simp [h, ordPart] at h2o
                | some l => cases l with
                  | inl a => cases a <;> simp [h, ordPart] at h2o <;> rcases h2o with ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
                  | inr a => cases a <;> simp [h, ordPart] at h2o <;> rcases h2o with ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
              rw [hc1, hc2, hb.1, hb.2.2, hu, hu2, hv, hv2]
            · by_cases h1p : b1 = P.pattern t
              · by_cases h2p : b2 = P.pattern t
                · by_cases hf : f1 = f2
                  · exact absurd ⟨h1p.trans h2p.symm, h1p, hf⟩ hb
                  · simp [h1p, h2p, hf]
                · simp [h1p, h2p]
              · simp [h1p]
      · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hh0_eq : ∀ ω, h0 ω =
      if ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0) ∧ ω.2.2 s1 = none ∧ ω.2.2 s2 = none ∧
          ((ω.1.1 = 0 ∧ ω.2.2 s0 = some (.inr (.ord 0 d0 d0))) ∨
           (ω.1.1 = 1 ∧ ω.2.2 s0 = some (.inr (.ord 1 d0 d0)))) then (2 : ℂ)⁻¹ else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    change (slots s0 *ᵥ v0) ((x, m), (r, sr), κ) = _
    rw [Matrix.mulVec, dotProduct]
    simp_rw [hv0_eq]
    rw [Finset.sum_eq_single ((((2 : Fin 6), (0 : Fin 2)), (r, sr), fun _ => none) :
        LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0))]
    · have hupd : Function.update κ s0 none = (fun _ => none) ↔ κ s1 = none ∧ κ s2 = none := by
        constructor
        · intro h; exact ⟨by simpa [s0, s1] using congrFun h s1, by simpa [s0, s2] using congrFun h s2⟩
        · rintro ⟨h1, h2⟩; funext j; fin_cases j <;> simp [s0, s1, s2, h1, h2]
      by_cases hcond : m = (0 : Fin 2) ∧ r = (0, d0, 0) ∧ κ s1 = none ∧ κ s2 = none
      · rcases hcond with ⟨rfl, rfl, h1, h2⟩
        have hs0_eq : (⟨0, by decide⟩ : Fin P.L) = s0 := rfl
        have hupd0 : Function.update κ s0 none = fun _ => none := hupd.mpr ⟨h1, h2⟩
        have hpat0 : P.pattern s0 = true := rfl
        have hlt0 : s0.1 < 2 := by decide
        have hne_s0 : s0.1 ≠ 2 := by decide
        have hslot_eq : slots s0 ((x, (0 : Fin 2)), ((0, d0, 0), sr), κ) (((2 : Fin 6), (0 : Fin 2)), ((0, d0, 0), sr), fun _ => none) =
            LC.slotOp P (LC.Ref 0 × SupRem 0 1) (LC.boxA2 S 0 0 0 0 θ) (LC.boxB2 S θ) s0
              ((x, (0 : Fin 2)), ((0, d0, 0), sr), κ) (((2 : Fin 6), (0 : Fin 2)), ((0, d0, 0), sr), fun _ => none) := by
          dsimp only [slots, supSlotMatrix, Matrix.of_apply]
          have hpb : P.pattern s0 = true := rfl
          simp [LC.slotOp_apply, hpb, hupd0]
        rw [hslot_eq, if_pos ⟨rfl, rfl, rfl⟩, LC.slotOp_apply,
          if_pos ⟨rfl, rfl, hupd0⟩]
        simp only [TC.Protocol.slotKraus, TC.Protocol.boxKraus, hpat0]
        cases hl : κ s0 with
        | none => simp
        | some lab => cases lab with
          | inl _ => simp
          | inr b => cases b with
            | ord f u v =>
              have hu : u = d0 := Subsingleton.elim _ _; have hv : v = d0 := Subsingleton.elim _ _
              subst hu; subst hv
              fin_cases f <;> fin_cases x <;>
                simp [LC.krausOf_boxB2, LC.branchB2, LC.flipWire, LC.gate2, θ,
                  S, mkSectors0_coreOp_fin, Matrix.single_apply, LC.amp2,
                  Fin.sum_univ_two, q, hq_sq, h1, h2, Subsingleton.elim d0 (fun t => t.elim0)] <;>
                (try norm_num) <;> (try ring)
            | mark _ _ _ => fin_cases x <;> simp [LC.krausOf_boxB2, LC.branchB2]
            | bot => fin_cases x <;> simp [LC.krausOf_boxB2, LC.branchB2, S, mkSectors0_pathProj_fin]
            | unused => fin_cases x <;> simp [LC.krausOf_boxB2, LC.branchB2, S, mkSectors0_unusedProj_fin]
      · have hpb : P.pattern s0 = true := rfl
        have hslot_eq : slots s0 ((x, m), (r, sr), κ) (((2 : Fin 6), (0 : Fin 2)), (r, sr), fun _ => none) =
            LC.slotOp P (LC.Ref 0 × SupRem 0 1) (LC.boxA2 S 0 0 0 0 θ) (LC.boxB2 S θ) s0
              ((x, m), (r, sr), κ) (((2 : Fin 6), (0 : Fin 2)), (r, sr), fun _ => none) := by
          dsimp only [slots, supSlotMatrix, Matrix.of_apply]
          by_cases hc : m = (0 : Fin 2) ∧ r = r ∧
              (fun _ : Fin P.L => (none : Option (LC.Lab2 0 ⊕ LC.Lab2 0))) s0 = none ∧
              Function.update κ s0 none = Function.update (fun _ => none) s0 none
          · have hupd_none : Function.update (fun _ : Fin P.L => (none : Option (LC.Lab2 0 ⊕ LC.Lab2 0))) s0 none = fun _ => none := by
              funext j; by_cases h : j = s0 <;> simp [h]
            have hupd_c : Function.update κ s0 none = fun _ => none := hupd_none ▸ hc.2.2.2
            rw [if_pos hc, if_pos (by simp [hpb] : P.pattern s0 ≠ false), if_pos rfl]
            simp only [LC.slotOp_apply]
          · rw [if_neg hc, LC.slotOp_apply, if_neg (fun h => hc ⟨h.1, rfl, rfl, by simpa using h.2.2⟩)]
        rw [hslot_eq, LC.slotOp_apply]
        by_cases hrr : r = (0, d0, 0)
        · rw [if_neg (fun h => hcond ⟨h.1, hrr, (hupd.mp h.2.2).1, (hupd.mp h.2.2).2⟩),
            zero_mul, if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]
        · simp [hrr]
    · intro ω' _ hne
      by_cases hv : ω'.1 = ((2 : Fin 6), (0 : Fin 2)) ∧ ω'.2.1.1 = (0, d0, 0) ∧ ω'.2.2 = fun _ => none
      · rw [if_pos hv]
        have hs0 : slots s0 ((x, m), (r, sr), κ) ω' = 0 := by
          have hpb : P.pattern s0 = true := rfl
          dsimp only [slots, supSlotMatrix, Matrix.of_apply]
          by_cases h1 : m = ω'.1.2 ∧ r = ω'.2.1.1 ∧ ω'.2.2 s0 = none ∧ Function.update κ s0 none = Function.update ω'.2.2 s0 none
          · by_cases h2 : sr = ω'.2.1.2
            · exfalso; apply hne; rcases ω' with ⟨⟨x', m'⟩, ⟨r', sr'⟩, κ'⟩
              rcases hv with ⟨hv1, hv2, hv3⟩
              rcases h1 with ⟨_, h1r, _, _⟩
              dsimp only at hv1 hv2 hv3 h1r h2
              exact Prod.ext hv1 (Prod.ext (Prod.ext h1r.symm h2.symm) hv3)
            · simp [h1, hpb, h2]
          · simp [h1]
        rw [hs0, zero_mul]
      · rw [if_neg hv, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hv1_eq : ∀ (ω : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0)), v1 ω =
      if ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0) ∧ ω.2.2 s1 = none ∧ ω.2.2 s2 = none ∧
          ((ω.1.1 = 2 ∧ ω.2.2 s0 = some (.inr (.ord 0 d0 d0))) ∨
           (ω.1.1 = 3 ∧ ω.2.2 s0 = some (.inr (.ord 1 d0 d0)))) then (2 : ℂ)⁻¹ else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    change (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s0 *ᵥ h0)
      ((x, m), (r, sr), κ) = _
    rw [Matrix.mulVec, dotProduct]
    simp_rw [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hh0_eq]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type, Finset.sum_eq_single (r, sr)]
    · rw [Finset.sum_eq_single κ]
      · rw [Fintype.sum_prod_type]
        simp only [if_true, mul_one]
        have hmid0 : ∀ a b : Fin 6, ∀ c d : Fin 2,
            P.mid s0 (a, c) (b, d) = if c = d ∧
              (b = 0 ∧ a = 2 ∨ b = 2 ∧ a = 0 ∨ b = 1 ∧ a = 3 ∨
               b = 3 ∧ a = 1 ∨ b = 4 ∧ a = 4 ∨ b = 5 ∧ a = 5) then 1 else 0 := fun _ _ _ _ => rfl
        simp_rw [hmid0]
        by_cases hmr : m = (0 : Fin 2) ∧ r = (0, d0, 0) ∧ κ s1 = none ∧ κ s2 = none
        · rcases hmr with ⟨rfl, rfl, h1, h2⟩
          simp only [Fin.sum_univ_six, Fin.sum_univ_two]
          by_cases hκ0 : κ s0 = some (.inr (.ord 0 d0 d0))
          · fin_cases x <;> simp [h1, h2, hκ0]
          · by_cases hκ1 : κ s0 = some (.inr (.ord 1 d0 d0))
            · fin_cases x <;> simp [h1, h2, hκ0, hκ1]
            · fin_cases x <;> simp [h1, h2, hκ0, hκ1]
        · have hfalse : ¬ (m = (0 : Fin 2) ∧ r = (0, d0, 0) ∧ κ s1 = none ∧ κ s2 = none ∧
              ((x = 2 ∧ κ s0 = some (.inr (.ord 0 d0 d0))) ∨
               (x = 3 ∧ κ s0 = some (.inr (.ord 1 d0 d0))))) :=
            fun h => hmr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          rw [if_neg hfalse]
          refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun c' _ => ?_
          by_cases h2 : m = c'
          · subst h2
            by_cases hm' : m = (0 : Fin 2)
            · by_cases hr' : r = (0, d0, 0)
              · by_cases hs1' : κ s1 = none
                · by_cases hs2' : κ s2 = none
                  · exact absurd ⟨hm', hr', hs1', hs2'⟩ hmr
                  · simp [hs2']
                · simp [hs1']
              · simp [hr']
            · simp [hm']
          · rw [if_neg (fun h => h2 h.1), zero_mul]
      · intro κ' _ hκ'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hκ']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hh1_eq : ∀ ω, h1 ω =
      if ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0) ∧ ω.2.2 s2 = none then
        if ∃ f0 f1 : Fin 2, ω.2.2 s0 = some (.inr (.ord f0 d0 d0)) ∧
            ω.2.2 s1 = some (.inr (.ord f1 d0 d0)) ∧
            ω.1.1 = (if f0 = f1 then 0 else 1) then (2 : ℂ)⁻¹ * q else 0
      else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    change (slots s1 *ᵥ v1) ((x, m), (r, sr), κ) = _
    rw [Matrix.mulVec, dotProduct]
    let κ0 := Function.update κ s1 none
    let a2 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((2, m), (r, sr), κ0)
    let a3 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((3, m), (r, sr), κ0)
    have hne : a2 ≠ a3 := fun h => by have := congrArg (fun z => z.1.1) h; simp [a2, a3] at this
    have hsub : ∑ ω' : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0),
        slots s1 ((x, m), (r, sr), κ) ω' * v1 ω' =
        ∑ ω' ∈ ({a2, a3} : Finset _), slots s1 ((x, m), (r, sr), κ) ω' * v1 ω' := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hs : slots s1 ((x, m), (r, sr), κ) ω' = 0
      · rw [hs, zero_mul]
      · have hc : m = ω'.1.2 ∧ r = ω'.2.1.1 ∧ ω'.2.2 s1 = none ∧ κ0 = Function.update ω'.2.2 s1 none ∧
            sr = ω'.2.1.2 := by
          change (supSlotMatrix mkProto3B S 0 false 0 θ 1 s1) ((x, m), (r, sr), κ) ω' ≠ 0 at hs
          rw [supSlotMatrix, Matrix.of_apply] at hs
          by_cases h1 : m = ω'.1.2 ∧ r = ω'.2.1.1 ∧ ω'.2.2 s1 = none ∧ κ0 = Function.update ω'.2.2 s1 none
          · rw [if_pos h1, if_pos (show mkProto3B.pattern s1 ≠ false by decide)] at hs
            by_cases h2 : sr = ω'.2.1.2
            · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
            · rw [if_neg h2] at hs; exact absurd rfl hs
          · rw [if_neg h1] at hs; exact absurd rfl hs
        have hκ' : ω'.2.2 = κ0 := by
          rw [hc.2.2.2.1]; funext j; by_cases hj : j = s1; subst hj; simp [hc.2.2.1]; simp [hj]
        have hv0' : v1 ω' = 0 := by
          rw [hv1_eq]
          by_cases hx : ω'.1.1 = 2 ∨ ω'.1.1 = 3
          · exfalso; rcases ω' with ⟨⟨x', m'⟩, ⟨r', sr'⟩, κ'⟩; dsimp only at hc hκ' hx
            rcases hc with ⟨rfl, rfl, _, _, rfl⟩; subst hκ'
            rcases hx with rfl | rfl
            · exact hnot.1 rfl
            · exact hnot.2 rfl
          · push Not at hx; simp [hx.1, hx.2]
        rw [hv0', mul_zero]
    rw [hsub, Finset.sum_pair hne]
    have hκ0_s0 : κ0 s0 = κ s0 := by simp [κ0, s0, s1]
    have hκ0_s1 : κ0 s1 = none := by simp [κ0]
    have hκ0_s2 : κ0 s2 = κ s2 := by simp [κ0, s1, s2]
    have hupd : Function.update κ0 s1 none = κ0 := by simp [κ0]
    by_cases hcond : m = (0 : Fin 2) ∧ r = (0, d0, 0) ∧ κ s2 = none
    · rcases hcond with ⟨rfl, rfl, hκ2⟩
      have hite1 : Function.update κ s1 none = Function.update κ0 s1 none := by simp [κ0]
      have hite2 : ¬ (true = false) := by decide
      have hite3 : Function.update κ s1 none = κ0 := rfl
      simp only [a2, a3, hv1_eq, hκ0_s0, hκ0_s1, hκ0_s2, hκ2, and_self, true_and, if_true,
        slots, supSlotMatrix, Matrix.of_apply, P, mkProto3B, ne_eq,
        show decide (s1.1 < 2) ≠ false by decide, not_false_eq_true, hupd,
        if_pos hite1, if_pos hite2, if_pos hite3,
        LC.slotOp_apply, TC.Protocol.slotKraus, TC.Protocol.boxKraus,
        show decide (s1.1 < 2) = true by decide]
      have hfin : ∀ (l1 l0 : Option (LC.Lab2 0 ⊕ LC.Lab2 0)),
          ((l1.elim 0 fun l => ((fun _ => 0) ⊕ᵥ TC.krausOf (LC.boxB2 S θ)) l x 2) *
            (if l0 = some (Sum.inr (LC.Lab2.ord 0 d0 d0)) ∨ (2 : Fin 6) = 3 ∧ l0 = some (Sum.inr (LC.Lab2.ord 1 d0 d0)) then (2⁻¹ : ℂ) else 0) +
           (l1.elim 0 fun l => ((fun _ => 0) ⊕ᵥ TC.krausOf (LC.boxB2 S θ)) l x 3) *
            (if (3 : Fin 6) = 2 ∧ l0 = some (Sum.inr (LC.Lab2.ord 0 d0 d0)) ∨ l0 = some (Sum.inr (LC.Lab2.ord 1 d0 d0)) then (2⁻¹ : ℂ) else 0)) =
          (if ∃ f0 f1, l0 = some (Sum.inr (LC.Lab2.ord f0 d0 d0)) ∧
              l1 = some (Sum.inr (LC.Lab2.ord f1 d0 d0)) ∧ x = if f0 = f1 then 0 else 1
           then (2⁻¹ : ℂ) * q else 0) := by
        intro l1 l0
        cases l1 with
        | none => simp
        | some lab1 => cases lab1 with
          | inl _ => simp
          | inr b1 => cases b1 with
            | ord f1 u v =>
              have hu : u = d0 := Subsingleton.elim _ _; have hv : v = d0 := Subsingleton.elim _ _
              subst hu; subst hv
              cases l0 with
              | none => simp
              | some lab0 => cases lab0 with
                | inl _ => simp
                | inr b0 => cases b0 with
                  | ord f0 u0 v0 =>
                    have hu0 : u0 = d0 := Subsingleton.elim _ _; have hv0 : v0 = d0 := Subsingleton.elim _ _
                    subst hu0; subst hv0
                    fin_cases f0 <;> fin_cases f1 <;> fin_cases x <;>
                      simp [LC.krausOf_boxB2, LC.branchB2, LC.flipWire, LC.gate2, θ,
                        S, mkSectors0_coreOp_fin, Matrix.single_apply, LC.amp2, q, d0, mul_comm]
                  | mark _ _ _ => simp
                  | bot => simp
                  | unused => simp
            | mark _ _ _ => simp [LC.krausOf_boxB2, LC.branchB2]
            | bot => fin_cases x <;> simp [LC.krausOf_boxB2, LC.branchB2, S, mkSectors0_pathProj_fin]
            | unused => simp [LC.krausOf_boxB2, LC.branchB2, S, mkSectors0_unusedProj_fin]
      refine Eq.trans ?_ (hfin (κ s1) (κ s0))
      refine congrArg₂ (· + ·) (congrArg (· * _) ?_) (congrArg (· * _) ?_) <;>
        (split_ifs with h1 h2
         · rfl
         · refine absurd ?_ h2
           funext q; simp only [Function.update, κ0]
           by_cases hq : q = s1
           · subst hq; simp
           · simp [hq]; exact fun h => absurd h hq
         · refine absurd ?_ h1
           funext q; simp only [Function.update, κ0]
           by_cases hq : q = s1
           · subst hq; simp
           · simp [hq]; exact fun h => absurd h hq)
    · simp only [a2, a3, hv1_eq, hκ0_s0, hκ0_s1, hκ0_s2]
      rw [if_neg hcond, if_neg (by intro h; exact hcond ⟨h.1, h.2.1, h.2.2.2.1⟩),
          if_neg (by intro h; exact hcond ⟨h.1, h.2.1, h.2.2.2.1⟩)]
      simp
  have hv2_eq : ∀ ω, v2 ω =
      if ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0) ∧ ω.2.2 s2 = none then
        if ∃ f0 f1 : Fin 2, ω.2.2 s0 = some (.inr (.ord f0 d0 d0)) ∧
            ω.2.2 s1 = some (.inr (.ord f1 d0 d0)) ∧
            ω.1.1 = (if f0 = f1 then 2 else 1) then (2 : ℂ)⁻¹ * q else 0
      else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    change (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s1 *ᵥ h1)
      ((x, m), (r, sr), κ) = _
    rw [Matrix.mulVec, dotProduct]
    simp_rw [LC.midOp, Matrix.kroneckerMap_apply, Matrix.one_apply, hh1_eq]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type, Finset.sum_eq_single (r, sr)]
    · rw [Finset.sum_eq_single κ]
      · simp only [if_true, mul_one]
        by_cases hcond : m = (0 : Fin 2) ∧ r = (0, d0, 0) ∧ κ s2 = none
        · rcases hcond with ⟨rfl, rfl, hκ2⟩
          rw [Fintype.sum_prod_type]
          simp only [Fin.sum_univ_six, Fin.sum_univ_two]
          have hmid1 : ∀ a b : Fin 6, ∀ c d : Fin 2,
              P.mid s1 (a, c) (b, d) = if c = d ∧
                (b = 0 ∧ a = 2 ∨ b = 2 ∧ a = 0 ∨ b = 1 ∧ a = 1 ∨
                 b = 3 ∧ a = 3 ∨ b = 4 ∧ a = 4 ∨ b = 5 ∧ a = 5) then 1 else 0 := fun _ _ _ _ => rfl
          simp_rw [hmid1]
          fin_cases x <;> simp [hκ2] <;>
            (constructor <;> rintro ⟨f0, f1, h0', h1', hx'⟩ <;>
              exact ⟨f0, f1, h0', h1', by by_cases hf : f0 = f1 <;> simp_all⟩)
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun x' _ => ?_
          by_cases hm' : x'.2 = m
          · rw [if_neg (by intro h; exact hcond ⟨by rw [← hm']; exact h.1, h.2.1, h.2.2⟩), mul_zero]
          · have h0 : P.mid s1 (x, m) x' = 0 := by
              change (if m = x'.2 ∧ _ then (1 : ℂ) else 0) = 0
              rw [if_neg (fun h => hm' h.1.symm)]
            rw [h0, zero_mul]
      · intro κ' _ hκ'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hκ']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Now compute `h2` explicitly:
  -- For `f0 = f1`: input is `x = 2, sr ∈ {sr0, sr1}` -> `(f2=0, x=0, sr=sr1)` gets `2⁻¹`,
  --   `(f2=1, x=1, sr ∈ {sr0, sr1})` gets `4⁻¹` each.
  -- For `f0 ≠ f1`: input is `x = 1, sr ∈ {sr0, sr1}` -> `(f2=0, x=3, sr ∈ {sr0, sr1})` gets `4⁻¹` each,
  --   `(f2=1, x=2, sr ∈ {sr0, sr1})` gets `4⁻¹` each.
  have hh2_eq : ∀ ω, h2 ω =
      if ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0) then
        match ω.2.2 s0, ω.2.2 s1, ω.2.2 s2 with
        | some (.inr (.ord f0 _ _)), some (.inr (.ord f1 _ _)), some (.inl (.ord f2 _ _)) =>
            if f0 = f1 then
              if f2 = 0 ∧ ω.1.1 = 0 ∧ ω.2.1.2 = sr1 then (2 : ℂ)⁻¹
              else if f2 = 1 ∧ ω.1.1 = 1 then (4 : ℂ)⁻¹
              else 0
            else if (f2 = 0 ∧ ω.1.1 = 3) ∨ (f2 = 1 ∧ ω.1.1 = 2) then (4 : ℂ)⁻¹ else 0
        | _, _, _ => 0
      else 0 := by
    intro ⟨⟨x, m⟩, ⟨r, sr⟩, κ⟩
    change (slots s2 *ᵥ v2) ((x, m), (r, sr), κ) = _
    rw [Matrix.mulVec, dotProduct]
    let κ0 := Function.update κ s2 none
    let b10 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((1, m), (r, sr0), κ0)
    let b20 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((2, m), (r, sr0), κ0)
    let b11 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((1, m), (r, sr1), κ0)
    let b21 : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) := ((2, m), (r, sr1), κ0)
    have hsub : ∑ ω' : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0),
        slots s2 ((x, m), (r, sr), κ) ω' * v2 ω' =
      ∑ ω' ∈ ({b10, b20, b11, b21} : Finset (LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0))),
        slots s2 ((x, m), (r, sr), κ) ω' * v2 ω' := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun ω' _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hs : slots s2 ((x, m), (r, sr), κ) ω' = 0
      · rw [hs, zero_mul]
      · have hc : m = ω'.1.2 ∧ r = ω'.2.1.1 ∧ ω'.2.2 s2 = none ∧ κ0 = Function.update ω'.2.2 s2 none := by
          simp only [slots, supSlotMatrix, Matrix.of_apply] at hs
          by_contra h; rw [if_neg h] at hs; exact hs rfl
        have hκ' : ω'.2.2 = κ0 := by
          rw [hc.2.2.2]; funext j; by_cases hj : j = s2; subst hj; simp [hc.2.2.1]; simp [hj]
        have hv0' : v2 ω' = 0 := by
          rw [hv2_eq]
          by_cases hx : ω'.1.1 = 1 ∨ ω'.1.1 = 2
          · exfalso; rcases ω' with ⟨⟨x', m'⟩, ⟨r', sr'⟩, κ'⟩; dsimp only at hc hκ' hx
            rcases hc with ⟨hc1, hc2, _, _⟩
            subst hc1 hc2 hκ'
            rcases hsr_cases sr' with rfl | rfl <;> rcases hx with rfl | rfl
            · exact hnot.1 rfl
            · exact hnot.2.1 rfl
            · exact hnot.2.2.1 rfl
            · exact hnot.2.2.2 rfl
          · push Not at hx; split_ifs with h1 h2
            · exfalso; rcases h2 with ⟨f0, f1, _, _, hf⟩
              by_cases hfe : f0 = f1
              · rw [if_pos hfe] at hf; exact hx.2 hf
              · rw [if_neg hfe] at hf; exact hx.1 hf
            · rfl
            · rfl
        rw [hv0', mul_zero]
    rw [hsub]
    have h4eval : ∀ (f : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ),
        ∑ ω' ∈ ({b10, b20, b11, b21} : Finset _), f ω' = f b10 + f b20 + f b11 + f b21 := by
      intro f
      have h12 : b10 ≠ b20 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b10, b20] at this
      have h13 : b10 ≠ b11 := fun h => by have := congrArg (fun z => z.2.1.2.1) h; simp [b10, b11, sr0, sr1] at this
      have h14 : b10 ≠ b21 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b10, b21] at this
      have h23 : b20 ≠ b11 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b20, b11] at this
      have h24 : b20 ≠ b21 := fun h => by have := congrArg (fun z => z.2.1.2.1) h; simp [b20, b21, sr0, sr1] at this
      have h34 : b11 ≠ b21 := fun h => by have := congrArg (fun z => z.1.1) h; simp [b11, b21] at this
      rw [Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_insert (by simp [h34]),
          Finset.sum_singleton]; ring
    rw [h4eval]
    have hκ0_s0 : κ0 s0 = κ s0 := by simp [κ0, s0, s2]
    have hκ0_s1 : κ0 s1 = κ s1 := by simp [κ0, s1, s2]
    have hκ0_s2 : κ0 s2 = none := by simp [κ0]
    have hupd : Function.update κ0 s2 none = κ0 := by simp [κ0]
    by_cases hcond : m = (0 : Fin 2) ∧ r = (0, d0, 0)
    · rcases hcond with ⟨hm, hr⟩
      rw [hm, hr]
      simp only [b10, b20, b11, b21, hv2_eq, hm, hr, hκ0_s0, hκ0_s1, hκ0_s2, and_self, true_and, if_true,
        slots, supSlotMatrix, Matrix.of_apply, P, mkProto3B, s2, ne_eq,
        show decide (2 < 2) = false by decide, not_true_eq_false, if_false, hupd,
        dif_pos (by decide : (sr0.1 : ℕ) < 1),
        dif_neg (by simp [sr1] : ¬ ((sr1.1 : ℕ) < 1)), htarget, huw, hne01, hne01.symm]
      cases hl0 : κ s0 with
      | none => simp
      | some lab0 => cases lab0 with
        | inl _ => simp
        | inr b0 => cases b0 with
          | ord f0 u0 v0 =>
            cases hl1 : κ s1 with
            | none => simp
            | some lab1 => cases lab1 with
              | inl _ => simp
              | inr b1 => cases b1 with
                | ord f1 u1 v1 =>
                  have hs2_eq : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
                  cases hl2 : κ (2 : Fin 3) with
                  | none =>
                    rcases hsr_cases sr with rfl | rfl <;>
                      simp [hl2, hne01, hne01.symm, LC.slotOp_apply, TC.Protocol.slotKraus,
                        TC.Protocol.boxKraus, P, mkProto3B]
                  | some lab2 => cases lab2 with
                    | inr val2 =>
                      rcases hsr_cases sr with rfl | rfl <;>
                        cases val2 <;>
                        simp [hl2, hne01, hne01.symm, LC.slotOp_apply, TC.Protocol.slotKraus,
                          TC.Protocol.boxKraus, P, mkProto3B]
                    | inl a2 => cases a2 with
                      | ord f2 u2 v2 =>
                        have hu0 : u0 = d0 := Subsingleton.elim _ _
                        have hv0 : v0 = d0 := Subsingleton.elim _ _
                        have hu1 : u1 = d0 := Subsingleton.elim _ _
                        have hv1 : v1 = d0 := Subsingleton.elim _ _
                        have hu2 : u2 = d0 := Subsingleton.elim _ _
                        have hv2 : v2 = d0 := Subsingleton.elim _ _
                        subst hu0; subst hv0; subst hu1; subst hv1; subst hu2; subst hv2
                        have hκ0_2 : κ0 (2 : Fin 3) = none := hκ0_s2
                        have hupd_any : ∀ (inst1 inst2 : DecidableEq (Fin 3)),
                            @Function.update (Fin 3) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) inst1 κ 2 none =
                            @Function.update (Fin 3) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) inst2 κ0 2 none := by
                          intro inst1 inst2; funext j
                          by_cases hj : j = 2
                          · simp [Function.update, hj]
                          · have h1 : (@Function.update (Fin 3) _ inst1 κ 2 none) j = κ j :=
                              @Function.update_of_ne _ _ inst1 _ _ hj none κ
                            have h2 : (@Function.update (Fin 3) _ inst2 κ0 2 none) j = κ0 j :=
                              @Function.update_of_ne _ _ inst2 _ _ hj none κ0
                            rw [h1, h2]
                            change κ j = Function.update κ ⟨2, by decide⟩ none j
                            have hj' : j ≠ (⟨2, by decide⟩ : Fin 3) := by simpa [hs2_eq] using hj
                            exact (@Function.update_of_ne _ _ (instDecidableEqFin P.L) _ _ hj' none κ).symm
                        have hκ0_2_eq : ∀ hlt : 2 < 3, κ0 ⟨2, hlt⟩ = none := fun _ => hκ0_2
                        have hq_sq' : q ^ 2 = 2⁻¹ := by rw [sq, hq_sq]
                        have hqq1 : q * (2⁻¹ * q) = 4⁻¹ := by
                          rw [mul_left_comm, hq_sq]; norm_num
                        have hqq2 : q * (1 / 2 * q) = 1 / 4 := by
                          rw [mul_left_comm, hq_sq]; norm_num
                        have h12_f : ((1 : Fin 6) = 2) = False := propext (by decide)
                        have h21_f : ((2 : Fin 6) = 1) = False := propext (by decide)
                        have hA2_val : ∀ (f : Fin 2) (xa xb : Fin 6),
                            LC.boxA2 S 0 0 0 0 (setThetaU θ 0 1) (xa, LC.Lab2.ord f d0 d0) xb =
                              if (f = 0 ∧ ((xb = 0 ∧ xa = 2) ∨ (xb = 1 ∧ xa = 3) ∨
                                           (xb = 2 ∧ xa = 0) ∨ (xb = 3 ∧ xa = 1))) ∨
                                 (f = 1 ∧ ((xb = 0 ∧ xa = 3) ∨ (xb = 1 ∧ xa = 2) ∨
                                           (xb = 2 ∧ xa = 1) ∨ (xb = 3 ∧ xa = 0))) then q else 0 := by
                          intro f xa xb
                          rw [show LC.boxA2 S 0 0 0 0 (setThetaU θ 0 1) (xa, LC.Lab2.ord f d0 d0) xb =
                              LC.branchA2 S 0 (setThetaU θ 0 1) (LC.Lab2.ord f d0 d0) xa xb from
                            congrFun (congrFun (LC.krausOf_boxA2_of_isMark_eq_false S 0 0 0 0 (setThetaU θ 0 1)
                              (l := LC.Lab2.ord f d0 d0) rfl) xa) xb]
                          fin_cases f <;> fin_cases xa <;> fin_cases xb <;>
                            simp [LC.branchA2, LC.flipWire, LC.gate2, setThetaU,
                              setPairAt, θ, S, mkSectors0_coreOp_fin, Matrix.single_apply, LC.amp2, q, d0] <;>
                            norm_num
                        have hnc_val : ∀ (f : Fin 2) (xa xb : Fin 6),
                            supBranchNonCons S 0 false 0 θ (.ord f d0 d0) xa xb =
                              if (f = 0 ∧ ((xb = 0 ∧ xa = 2) ∨ (xb = 1 ∧ xa = 3) ∨ (xb = 3 ∧ xa = 1))) ∨
                                 (f = 1 ∧ ((xb = 0 ∧ xa = 3) ∨ (xb = 1 ∧ xa = 2) ∨ (xb = 2 ∧ xa = 1))) then q else 0 := by
                          intro f xa xb
                          fin_cases f <;> fin_cases xa <;> fin_cases xb <;>
                            simp [supBranchNonCons, LC.flipWire, LC.gate2, θ, S,
                              mkSectors0_coreOp_fin, Matrix.single_apply, LC.amp2, q, d0] <;>
                            norm_num
                        have hcs_val : ∀ (f : Fin 2) (xa xb : Fin 6),
                            supBranchCons S false 0 θ f d0 d0 xa xb =
                              if (f = 0 ∧ xb = 2 ∧ xa = 0) ∨ (f = 1 ∧ xb = 3 ∧ xa = 0) then q else 0 := by
                          intro f xa xb
                          fin_cases f <;> fin_cases xa <;> fin_cases xb <;>
                            simp [supBranchCons, θ, S, mkSectors0_coreOp_fin, Matrix.single_apply, q, d0]
                        have hK_val : ∀ (xa xb : Fin 6),
                            TC.krausOf (LC.boxA2 S 0 0 0 0 (setThetaU θ 0 1)) (LC.Lab2.ord f2 d0 d0) xa xb =
                              if (f2 = 0 ∧ ((xb = 0 ∧ xa = 2) ∨ (xb = 1 ∧ xa = 3) ∨
                                           (xb = 2 ∧ xa = 0) ∨ (xb = 3 ∧ xa = 1))) ∨
                                 (f2 = 1 ∧ ((xb = 0 ∧ xa = 3) ∨ (xb = 1 ∧ xa = 2) ∨
                                           (xb = 2 ∧ xa = 1) ∨ (xb = 3 ∧ xa = 0))) then q else 0 :=
                          fun xa xb => hA2_val f2 xa xb
                        have hdec2 : decide ((2 : ℕ) < 2) = false := rfl
                        have hκ0_2_self : ∀ (inst : DecidableEq (Fin 3)),
                            @Function.update (Fin 3) (fun _ => Option (LC.Lab2 0 ⊕ LC.Lab2 0)) inst κ0 2 none = κ0 :=
                          fun inst => funext fun j => by
                            by_cases hj : j = 2
                            · subst hj; simp [Function.update, hκ0_2]
                            · exact @Function.update_of_ne _ _ inst _ _ hj none κ0
                        have hqq_raw : (↑(Real.sqrt 2) : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹) = (4 : ℂ)⁻¹ := hqq1
                        have hdec_any : ∀ (inst : Decidable ((2 : ℕ) < 2)),
                            @decide ((2 : ℕ) < 2) inst = false := fun _ => decide_eq_false (Nat.lt_irrefl 2)
                        have hslot_match : ∀ (inst : Decidable ((2 : ℕ) < 2)) (f : Fin 2) (xa xb : Fin 6),
                            (match (motive := Bool → LC.Lab2 0 ⊕ LC.Lab2 0 → QIT.CMatrix (Fin 6))
                              @decide ((2 : ℕ) < 2) inst with
                            | false => TC.krausOf (LC.boxA2 S 0 0 0 0 (setThetaU θ 0 1)) ⊕ᵥ fun _ => 0
                            | true => (fun _ => 0) ⊕ᵥ TC.krausOf (LC.boxB2 S (setThetaV θ 0 1)))
                            (Sum.inl (LC.Lab2.ord f d0 d0)) xa xb =
                            if (f = 0 ∧ ((xb = 0 ∧ xa = 2) ∨ (xb = 1 ∧ xa = 3) ∨
                                         (xb = 2 ∧ xa = 0) ∨ (xb = 3 ∧ xa = 1))) ∨
                               (f = 1 ∧ ((xb = 0 ∧ xa = 3) ∨ (xb = 1 ∧ xa = 2) ∨
                                         (xb = 2 ∧ xa = 1) ∨ (xb = 3 ∧ xa = 0))) then q else 0 := by
                          intro inst f xa xb
                          rw [hdec_any inst]
                          exact hA2_val f xa xb
                        have hex_val : ∀ (a b : Fin 2) (c : Fin 6),
                            (∃ f0 f1 : Fin 2, a = f0 ∧ b = f1 ∧ c = (if f0 = f1 then (2 : Fin 6) else 1)) ↔
                              c = (if a = b then (2 : Fin 6) else 1) := by
                          intro a b c
                          constructor
                          · rintro ⟨f0, f1, rfl, rfl, hc⟩; exact hc
                          · intro hc; exact ⟨a, b, rfl, rfl, hc⟩
                        have hf0_cases : f0 = 0 ∨ f0 = 1 := by fin_cases f0 <;> simp
                        have hf1_cases : f1 = 0 ∨ f1 = 1 := by fin_cases f1 <;> simp
                        have hf2_cases : f2 = 0 ∨ f2 = 1 := by fin_cases f2 <;> simp
                        have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by fin_cases x <;> simp
                        rcases hsr_cases sr with rfl | rfl <;>
                          simp only [hs2_eq, hl2, hκ0_2, hne01, hne01.symm, Option.elim_some,
                            LC.slotOp_apply, TC.Protocol.slotKraus, TC.Protocol.boxKraus,
                            P, mkProto3B, hdec2, hdec_any, hslot_match, hK_val, Sum.elim_inl,
                            Option.some.injEq, Sum.inr.injEq, LC.Lab2.ord.injEq, and_true,
                            hex_val] <;>
                          rcases hf0_cases with rfl | rfl <;>
                          rcases hf1_cases with rfl | rfl <;>
                          rcases hf2_cases with rfl | rfl <;>
                          rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
                          simp only [hdec2, hdec_any, hslot_match, hK_val, Sum.elim_inl, hκ0_2_self,
                            hnc_val, hcs_val, hA2_val, hupd_any, hκ0_2, hκ0_2_eq, h12_f, h21_f,
                            Option.some.injEq, Sum.inr.injEq, LC.Lab2.ord.injEq, hex_val,
                            exists_eq_left', Fin.isValue, Fin.reduceEq, reduceCtorEq, eq_self,
                            if_true, if_false, true_and, false_and, and_true, and_false,
                            true_or, false_or, or_true, or_false, mul_zero, zero_mul, mul_one,
                            one_mul, add_zero, zero_add, sub_zero, sub_self, hq_sq, hq_sq',
                            hqq1, hqq2, hqq_raw] <;>
                          try (simp only [Fin.exists_fin_two, Fin.ext_iff, Fin.val_zero, Fin.val_one,
                            Fin.val_two, Fin.val_ofNat, Nat.reduceMod, Nat.reduceEqDiff,
                            if_false, if_true, and_true, true_and, false_and, and_false,
                            or_false, false_or, true_or, or_true, eq_self, mul_zero, add_zero,
                            zero_add, hqq1, hqq_raw]) <;>
                          try norm_num <;>
                          try (simp only [TC.krausOf_apply, hA2_val, Fin.isValue, Fin.reduceEq, eq_self,
                            if_true, if_false, true_and, false_and, and_true, and_false,
                            true_or, false_or, or_true, or_false, mul_zero, zero_mul, add_zero,
                            zero_add, hqq1, hqq2, hqq_raw]) <;>
                          try norm_num <;>
                          try (rw [hA2_val]; simp [Fin.isValue, Fin.reduceEq, hqq1, hqq2, hqq_raw]; norm_num) <;>
                          try (ring_nf; simp only [inv_pow, ← Complex.ofReal_pow,
                            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num) <;>
                          try (intro h; first | exact absurd h (by decide) | (rw [Fin.ext_iff] at h; norm_num at h))
                      | mark f2 u2 v2 =>
                        have hM : ∀ (xa xb : Fin 6),
                            LC.boxA2 S 0 0 0 0 (setThetaU θ 0 1) (xa, LC.Lab2.mark f2 u2 v2) xb =
                              LC.branchA2 S 0 (setThetaU θ 0 1) (LC.Lab2.mark f2 u2 v2) xa xb := fun xa xb => by
                          have h := congrFun (congrFun (LC.krausOf_boxA2_mark S 0 0 0 0 (setThetaU θ 0 1) f2 u2 v2) xa) xb
                          simpa [TC.krausOf, LC.biasCoeffs] using h
                        rcases hsr_cases sr with rfl | rfl <;> fin_cases x <;>
                          simp [hs2_eq, hl2, hne01, hne01.symm, supBranchNonCons, LC.slotOp_apply,
                            TC.Protocol.slotKraus, TC.Protocol.boxKraus, P, mkProto3B,
                            hM, LC.branchA2]
                      | bot =>
                        have hB : ∀ (xa xb : Fin 6),
                            LC.boxA2 S 0 0 0 0 (setThetaU θ 0 1) (xa, LC.Lab2.bot) xb =
                              LC.branchA2 S 0 (setThetaU θ 0 1) LC.Lab2.bot xa xb := fun xa xb => by
                          simpa [TC.krausOf] using congrFun (congrFun (LC.krausOf_boxA2_of_isMark_eq_false S 0 0 0 0 (setThetaU θ 0 1) (l := LC.Lab2.bot) rfl) xa) xb
                        rcases hsr_cases sr with rfl | rfl <;> fin_cases x <;>
                          simp [hs2_eq, hl2, hne01, hne01.symm, supBranchNonCons, LC.slotOp_apply,
                            TC.Protocol.slotKraus, TC.Protocol.boxKraus, P, mkProto3B,
                            hB, LC.branchA2, S, mkSectors0_pathProj_fin]
                      | unused =>
                        have hU : ∀ (xa xb : Fin 6),
                            LC.boxA2 S 0 0 0 0 (setThetaU θ 0 1) (xa, LC.Lab2.unused) xb =
                              LC.branchA2 S 0 (setThetaU θ 0 1) LC.Lab2.unused xa xb := fun xa xb => by
                          simpa [TC.krausOf] using congrFun (congrFun (LC.krausOf_boxA2_of_isMark_eq_false S 0 0 0 0 (setThetaU θ 0 1) (l := LC.Lab2.unused) rfl) xa) xb
                        rcases hsr_cases sr with rfl | rfl <;> fin_cases x <;>
                          simp [hs2_eq, hl2, hne01, hne01.symm, supBranchNonCons, LC.slotOp_apply,
                            TC.Protocol.slotKraus, TC.Protocol.boxKraus, P, mkProto3B,
                            hU, LC.branchA2, S, mkSectors0_unusedProj_fin]
                | mark _ _ _ => simp
                | bot => simp
                | unused => simp
          | mark _ _ _ => simp
          | bot => simp
          | unused => simp
    · simp only [b10, b20, b11, b21, hv2_eq]; rw [if_neg hcond]
      simp [show ¬ (m = (0 : Fin 2) ∧ r = (0, d0, 0) ∧ κ0 s2 = none) from fun h => hcond ⟨h.1, h.2.1⟩]
  -- Support facts for `des0`.
  have hord0 : ∀ ω, h0 ω ≠ 0 → (ordPart (ω.2.2 s0)).isSome := fun ω hω => by
    rw [hh0_eq] at hω; split_ifs at hω with hc
    · rcases hc.2.2.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, ordPart]
    · exact absurd rfl hω
  have hord1 : ∀ ω, h1 ω ≠ 0 → (ordPart (ω.2.2 s1)).isSome := fun ω hω => by
    rw [hh1_eq] at hω
    by_cases hc : ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0) ∧ ω.2.2 s2 = none
    · rw [if_pos hc] at hω
      by_cases hex : ∃ f0 f1 : Fin 2, ω.2.2 s0 = some (.inr (.ord f0 d0 d0)) ∧
          ω.2.2 s1 = some (.inr (.ord f1 d0 d0)) ∧ ω.1.1 = (if f0 = f1 then 0 else 1)
      · rcases hex with ⟨_, _, _, h1', _⟩; simp [h1', ordPart]
      · rw [if_neg hex] at hω; exact absurd rfl hω
    · rw [if_neg hc] at hω; exact absurd rfl hω
  have hord2 : ∀ ω, h2 ω ≠ 0 → (ordPart (ω.2.2 s2)).isSome := fun ω hω => by
    rw [hh2_eq] at hω
    by_cases hc : ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0)
    · rw [if_pos hc] at hω
      cases h0' : ω.2.2 s0 with
      | none => simp [h0'] at hω
      | some a => cases h1' : ω.2.2 s1 with
        | none => simp [h0', h1'] at hω
        | some b => cases h2' : ω.2.2 s2 with
          | none => simp [h0', h1', h2'] at hω
          | some c =>
            cases a with
            | inl _ => simp [h0', h1', h2'] at hω
            | inr x => cases b with
              | inl _ => simp [h0', h1', h2'] at hω
              | inr y => cases c with
                | inr _ => simp [h0', h1', h2'] at hω
                | inl z => cases x <;> cases y <;> cases z <;> simp [h0', h1', h2', ordPart] at hω ⊢
    · rw [if_neg hc] at hω; exact absurd rfl hω
  have hrf_eq : ∀ r : SampleSeq P.L des0,
      rf r = (q * q * q) • (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ h2) := fun r => by
    change LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ
      LC.historyWith P _ ψ 3 = _
    rw [LC.historyWith_succ P _ ψ (by decide : 2 < P.L),
      LC.historyWith_succ P _ ψ (by decide : 1 < P.L),
      LC.historyWith_succ P _ ψ (by decide : 0 < P.L),
      LC.historyWith_zero]
    change LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ
      (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s2 *ᵥ
        ((envRegOp s2 (regKraus des0 (r s2)) * slots s2) *ᵥ
          (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s1 *ᵥ
            ((envRegOp s1 (regKraus des0 (r s1)) * slots s1) *ᵥ
              (LC.midOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) s0 *ᵥ
                ((envRegOp s0 (regKraus des0 (r s0)) * slots s0) *ᵥ v0)))))) = _
    rw [← Matrix.mulVec_mulVec v0 (envRegOp s0 _) (slots s0),
      envRegOp_des0_mulVec P s0 (r s0) h0 hord0]
    simp only [Matrix.mulVec_smul]
    rw [← Matrix.mulVec_mulVec v1 (envRegOp s1 _) (slots s1),
      envRegOp_des0_mulVec P s1 (r s1) h1 hord1]
    simp only [Matrix.mulVec_smul]
    rw [← Matrix.mulVec_mulVec v2 (envRegOp s2 _) (slots s2),
      envRegOp_des0_mulVec P s2 (r s2) h2 hord2]
    simp only [Matrix.mulVec_smul, smul_smul, hmid2_eq, Matrix.one_mulVec]
    rw [mul_assoc]
  have hdiff : (∑ r : SampleSeq P.L des0,
      ((∑ ω, ‖(∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          (2 : ℂ) • ((slotSignOp P (LC.Ref 0 × SupRem 0 1) t *
              ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t * liftRE P (A₀ t r)) *ᵥ rf r)) ω‖ ^ 2) -
        4 * (∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none),
          ∑ ω, ‖(liftRE P (A₀ t r) *ᵥ
            (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t *ᵥ rf r)) ω‖ ^ 2))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, heq, sub_self]
  -- Simplify `LHS` and `RHS` for each `r`.
  have hdiff' : (∑ r : SampleSeq P.L des0, if r s0 = none ∧ r s1 = none then (4 : ℝ)⁻¹ else 0) = 0 := by
    refine (Finset.sum_congr rfl fun r _ => Eq.symm ?_).trans hdiff
    have hfilt : Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ r t = none) =
        (if r s0 = none then {s0} else ∅) ∪ (if r s1 = none then {s1} else ∅) := by
      have hp0 : P.pattern s0 = true := rfl
      have hp1 : P.pattern s1 = true := rfl
      have hp2 : P.pattern s2 = false := rfl
      have h01 : s0 ≠ s1 := fun h => by have := congrArg Fin.val h; exact absurd this (by decide)
      have h02 : s0 ≠ s2 := fun h => by have := congrArg Fin.val h; exact absurd this (by decide)
      have h12 : s1 ≠ s2 := fun h => by have := congrArg Fin.val h; exact absurd this (by decide)
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hcases : t = s0 ∨ t = s1 ∨ t = s2 := by
        fin_cases t
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hcases with rfl | rfl | rfl <;> by_cases h0r : r s0 = none <;> by_cases h1r : r s1 = none <;>
        simp [hp0, hp1, hp2, h0r, h1r, h01, h01.symm, h02, h02.symm, h12, h12.symm]
    have hpost_drop : ∀ (F : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ)
        (g : TC.Env P.L (LC.Lab2 0 ⊕ LC.Lab2 0) → ℂ),
        (∀ t : Fin P.L, t = s0 ∨ t = s1 → True) →
        ∑ ω, ‖(LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ
            fun ω' => g ω'.2.2 * h2 ω') ω‖ ^ 2 =
          ∑ ω, ‖g ω.2.2 * h2 ω‖ ^ 2 := fun _ g _ => postOp_normSq P _
    have h_op_post : ∀ (t : Fin P.L) (sflag : Bool),
        (fun ω => (if sflag then (match ordPart (ω.2.2 t) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) else 1) *
            ((ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t *ᵥ rf r) ω)) =
        (q * q * q) • (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ
          fun ω' => (if sflag then (match ordPart (ω'.2.2 t) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) else 1) * h2 ω') := by
      intro t sflag; funext ω
      rw [h_ord_mul, hrf_eq r]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      let Ppost := LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0)
      have hsame : ∀ ω', Ppost ω ω' ≠ 0 → ω'.2.2 = ω.2.2 := fun ω' hne => by
        simp only [Ppost, LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply] at hne
        have : ω.2 = ω'.2 := by by_contra h; rw [if_neg h, mul_zero] at hne; exact hne rfl
        exact congrArg Prod.snd this.symm
      change _ * ((if ∃ f u v', ω.2.2 t = some (sideLab (P.pattern t) (.ord f u v')) then (1 : ℂ) else 0) *
          ((q * q * q) * ∑ ω', Ppost ω ω' * h2 ω')) =
        (q * q * q) * ∑ ω', Ppost ω ω' * (_ * h2 ω')
      have h1 : ∀ (c : TC.Env P.L (LC.Lab2 0 ⊕ LC.Lab2 0) → ℂ),
          c ω.2.2 * ∑ ω', Ppost ω ω' * h2 ω' = ∑ ω', Ppost ω ω' * (c ω'.2.2 * h2 ω') := fun c => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h0 : Ppost ω ω' = 0
        · rw [h0, zero_mul, zero_mul, mul_zero]
        · rw [hsame ω' h0]; ring
      rw [← mul_assoc, mul_left_comm _ (q * q * q),
        h1 (fun e => (if sflag then (match ordPart (e t) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) else 1) *
          (if ∃ f u v', e t = some (sideLab (P.pattern t) (.ord f u v')) then 1 else 0))]
      refine congrArg (q * q * q * ·) (Finset.sum_congr rfl fun ω' _ => ?_)
      by_cases hv : h2 ω' = 0
      · simp [hv]
      · have ht_ord : ∃ f u v', ω'.2.2 t = some (sideLab (P.pattern t) (.ord f u v')) := by
          rw [hh2_eq] at hv
          by_cases hc : ω'.1.2 = (0 : Fin 2) ∧ ω'.2.1.1 = (0, d0, 0)
          · rw [if_pos hc] at hv
            cases h0' : ω'.2.2 s0 with
            | none => rw [h0'] at hv; exact absurd rfl hv
            | some l0 => cases l0 with
              | inl _ => rw [h0'] at hv; exact absurd rfl hv
              | inr b0 => cases b0 with
                | ord f0 u0 v0 =>
                  cases h1' : ω'.2.2 s1 with
                  | none => rw [h0', h1'] at hv; exact absurd rfl hv
                  | some l1 => cases l1 with
                    | inl _ => rw [h0', h1'] at hv; exact absurd rfl hv
                    | inr b1 => cases b1 with
                      | ord f1 u1 v1 =>
                        cases h2' : ω'.2.2 s2 with
                        | none => rw [h0', h1', h2'] at hv; exact absurd rfl hv
                        | some l2 => cases l2 with
                          | inr _ => rw [h0', h1', h2'] at hv; exact absurd rfl hv
                          | inl a2 => cases a2 with
                            | ord f2 u2 v2 =>
                              fin_cases t
                              · exact ⟨f0, u0, v0, h0'⟩
                              · exact ⟨f1, u1, v1, h1'⟩
                              · exact ⟨f2, u2, v2, h2'⟩
                            | mark _ _ _ => rw [h0', h1', h2'] at hv; exact absurd rfl hv
                            | bot => rw [h0', h1', h2'] at hv; exact absurd rfl hv
                            | unused => rw [h0', h1', h2'] at hv; exact absurd rfl hv
                      | mark _ _ _ => rw [h0', h1'] at hv; exact absurd rfl hv
                      | bot => rw [h0', h1'] at hv; exact absurd rfl hv
                      | unused => rw [h0', h1'] at hv; exact absurd rfl hv
                | mark _ _ _ => rw [h0'] at hv; exact absurd rfl hv
                | bot => rw [h0'] at hv; exact absurd rfl hv
                | unused => rw [h0'] at hv; exact absurd rfl hv
          · rw [if_neg hc] at hv; exact absurd rfl hv
        rw [if_pos ht_ord, mul_one]
    have hq6_norm : ‖q * q * q‖ ^ 2 = (8 : ℝ)⁻¹ := by
      simp [norm_mul, mul_pow, hq_norm_sq]; norm_num
    have hdisj : Disjoint (if r s0 = none then ({s0} : Finset (Fin P.L)) else ∅)
        (if r s1 = none then ({s1} : Finset (Fin P.L)) else ∅) := by
      by_cases h0' : r s0 = none <;> by_cases h1' : r s1 = none <;>
        simp [h0', h1', show s0 ≠ s1 by decide]
    by_cases h0' : r s0 = none <;> by_cases h1' : r s1 = none
    · rw [if_pos ⟨h0', h1'⟩, hfilt, if_pos h0', if_pos h1', Finset.sum_union (by simp [show s0 ≠ s1 by decide])]
      simp only [Finset.sum_singleton, h_lift1, Matrix.mul_one, Matrix.one_mulVec]
      have hterm_s : ∀ t : Fin P.L,
          ((slotSignOp P (LC.Ref 0 × SupRem 0 1) t *
              ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t) *ᵥ rf r) =
          (q * q * q) • (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ
            fun ω' => (match ordPart (ω'.2.2 t) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) * h2 ω') := by
        intro t; rw [← Matrix.mulVec_mulVec]; funext ω; rw [h_sign_mul]
        simpa using congrFun (h_op_post t true) ω
      have hterm_o : ∀ t : Fin P.L,
          ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 t *ᵥ rf r =
          (q * q * q) • (LC.postOp P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) *ᵥ h2) := by
        intro t; simpa using h_op_post t false
      have hL : ∑ ω, ‖((((2 : ℂ) • ((slotSignOp P (LC.Ref 0 × SupRem 0 1) s0 *
              ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s0) *ᵥ rf r)) +
            ((2 : ℂ) • ((slotSignOp P (LC.Ref 0 × SupRem 0 1) s1 *
              ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s1) *ᵥ rf r))) :
            LC.OmegaOut P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) → ℂ) ω‖ ^ 2 =
          (2 : ℝ)⁻¹ * ∑ ω, ‖((match ordPart (ω.2.2 s0) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) +
            (match ordPart (ω.2.2 s1) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0)) * h2 ω‖ ^ 2 := by
        rw [hterm_s s0, hterm_s s1, ← smul_add, ← smul_add, smul_smul, ← Matrix.mulVec_add]
        simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [show ‖(2 : ℂ)‖ ^ 2 * (‖q‖ ^ 2 * ‖q‖ ^ 2 * ‖q‖ ^ 2) = (2 : ℝ)⁻¹ by
          simp only [hq_norm_sq]; norm_num]
        refine congrArg ((2 : ℝ)⁻¹ * ·) ?_
        have hfadd : ((fun ω' : LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) =>
              (match ordPart (ω'.2.2 s0) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) * h2 ω') +
            (fun ω' => (match ordPart (ω'.2.2 s1) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) * h2 ω')) =
            fun ω' => ((match ordPart (ω'.2.2 s0) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) +
              (match ordPart (ω'.2.2 s1) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0)) * h2 ω' :=
          funext fun ω' => by simp only [Pi.add_apply, add_mul]
        rw [hfadd]
        simpa [norm_mul, mul_pow] using hpost_drop h2 (fun κ =>
          (match ordPart (κ s0) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) +
          (match ordPart (κ s1) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0)) (fun _ _ => trivial)
      have hR : 4 * (∑ ω, ‖(ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s0 *ᵥ rf r) ω‖ ^ 2 +
            ∑ ω, ‖(ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s1 *ᵥ rf r) ω‖ ^ 2) =
          ∑ ω, ‖h2 ω‖ ^ 2 := by
        rw [hterm_o s0, hterm_o s1]
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [hq_norm_sq, postOp_normSq]
        ring
      rw [hL, Finset.sum_union (by simp [show s0 ≠ s1 by decide]),
        Finset.sum_singleton, Finset.sum_singleton, hR]
      -- Compute the difference explicitly on the finite support of `h2` (`(f0, f1, f2, x, sr)`).
      let emb (q' : Fin 2 × Fin 2 × Fin 2 × Fin 6 × SupRem 0 1) :
          LC.Omega P (LC.Ref 0 × SupRem 0 1) (LC.Lab2 0) (LC.Lab2 0) :=
        ((q'.2.2.2.1, (0 : Fin 2)), ((0, d0, 0), q'.2.2.2.2), fun j =>
          if j.1 = 0 then some (.inr (.ord q'.1 d0 d0))
          else if j.1 = 1 then some (.inr (.ord q'.2.1 d0 d0))
          else some (.inl (.ord q'.2.2.1 d0 d0)))
      have hinj : Function.Injective emb := by
        rintro ⟨a1, b1, c1, x1, sr1'⟩ ⟨a2, b2, c2, x2, sr2'⟩ h
        have hx : x1 = x2 := congrArg (fun z => z.1.1) h
        have hs : sr1' = sr2' := congrArg (fun z => z.2.1.2) h
        have ha : a1 = a2 := by simpa [emb, s0] using congrFun (congrArg (fun z => z.2.2) h) s0
        have hb : b1 = b2 := by simpa [emb, s1] using congrFun (congrArg (fun z => z.2.2) h) s1
        have hc : c1 = c2 := by simpa [emb, s2] using congrFun (congrArg (fun z => z.2.2) h) s2
        subst hx hs ha hb hc; rfl
      have hsum_img : ∀ (g : _ → ℝ), (∀ ω, h2 ω = 0 → g ω = 0) →
          ∑ ω, g ω = ∑ q' : Fin 2 × Fin 2 × Fin 2 × Fin 6 × SupRem 0 1, g (emb q') := fun g hg => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · exact Finset.sum_image fun _ _ _ _ h => hinj h
        · intro ω _ hnot; apply hg; rw [hh2_eq]
          by_cases hc : ω.1.2 = (0 : Fin 2) ∧ ω.2.1.1 = (0, d0, 0)
          · rw [if_pos hc]
            cases h0'' : ω.2.2 s0 with
            | none => rfl
            | some l0 => cases l0 with
              | inl _ => rfl
              | inr b0 => cases b0 with
                | ord f0 u0 v0 =>
                  cases h1'' : ω.2.2 s1 with
                  | none => rfl
                  | some l1 => cases l1 with
                    | inl _ => rfl
                    | inr b1 => cases b1 with
                      | ord f1 u1 v1 =>
                        cases h2'' : ω.2.2 s2 with
                        | none => rfl
                        | some l2 => cases l2 with
                          | inr _ => rfl
                          | inl a2 => cases a2 with
                            | ord f2 u2 v2 =>
                              exfalso; apply hnot
                              refine Finset.mem_image.2 ⟨(f0, f1, f2, ω.1.1, ω.2.1.2), Finset.mem_univ _, ?_⟩
                              rcases ω with ⟨⟨x, m⟩, ⟨r', sr⟩, κ⟩; dsimp only at hc h0'' h1'' h2''
                              rcases hc with ⟨rfl, rfl⟩
                              refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
                              fin_cases j <;> simp [emb, s0, s1, s2, h0'', h1'', h2'',
                                Subsingleton.elim u0 d0, Subsingleton.elim v0 d0,
                                Subsingleton.elim u1 d0, Subsingleton.elim v1 d0,
                                Subsingleton.elim u2 d0, Subsingleton.elim v2 d0]
                            | mark _ _ _ => rfl
                            | bot => rfl
                            | unused => rfl
                      | mark _ _ _ => rfl
                      | bot => rfl
                      | unused => rfl
                | mark _ _ _ => rfl
                | bot => rfl
                | unused => rfl
          · rw [if_neg hc]
      rw [hsum_img _ (fun ω h0 => by simp [h0]), hsum_img _ (fun ω h0 => by simp [h0])]
      have hsr_sum : ∀ g : SupRem 0 1 → ℝ, ∑ sr : SupRem 0 1, g sr = g sr0 + g sr1 := fun g => by
        have hsub : (Finset.univ : Finset (SupRem 0 1)) = {sr0, sr1} := by ext sr; simp [hsr_cases sr]
        rw [hsub, Finset.sum_pair hne01]
      have hsign0 : ∀ f0 f1 f2 x sr,
          ordPart ((emb (f0, f1, f2, x, sr)).2.2 s0) = some (true, f0, d0, d0) :=
        fun f0 f1 f2 x sr => by simp [emb, s0, ordPart]
      have hsign1 : ∀ f0 f1 f2 x sr,
          ordPart ((emb (f0, f1, f2, x, sr)).2.2 s1) = some (true, f1, d0, d0) :=
        fun f0 f1 f2 x sr => by simp [emb, s1, ordPart]
      have hh2_emb : ∀ f0 f1 f2 x sr,
          h2 (emb (f0, f1, f2, x, sr)) =
            if f0 = f1 then
              if f2 = 0 ∧ x = 0 ∧ sr = sr1 then (2 : ℂ)⁻¹
              else if f2 = 1 ∧ x = 1 then (4 : ℂ)⁻¹
              else 0
            else if (f2 = 0 ∧ x = 3) ∨ (f2 = 1 ∧ x = 2) then (4 : ℂ)⁻¹ else 0 := by
        intro f0 f1 f2 x sr
        rw [hh2_eq]
        simp only [emb, s0, s1, s2, Fin.isValue, eq_self, true_and, if_true,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, if_false]
      have hterm_l : ∀ f0 f1 f2 x sr,
          ‖((match ordPart ((emb (f0, f1, f2, x, sr)).2.2 s0) with
              | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) +
            (match ordPart ((emb (f0, f1, f2, x, sr)).2.2 s1) with
              | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0)) *
            h2 (emb (f0, f1, f2, x, sr))‖ ^ 2 =
          (if f0 = f1 then (4 : ℝ) else 0) * ‖h2 (emb (f0, f1, f2, x, sr))‖ ^ 2 := by
        intro f0 f1 f2 x sr
        rw [hsign0, hsign1, norm_mul, mul_pow]
        refine congrArg (· * _) ?_
        fin_cases f0 <;> fin_cases f1 <;> simp [LC.flowSign] <;> norm_num
      have hnorm_sum : ∀ f0 f1 : Fin 2,
          ∑ f2 : Fin 2, ∑ x : Fin 6, ∑ sr : SupRem 0 1, ‖h2 (emb (f0, f1, f2, x, sr))‖ ^ 2 =
            if f0 = f1 then (3 : ℝ) / 8 else 1 / 4 := by
        intro f0 f1
        by_cases hfe : f0 = f1
        · simp_rw [hh2_emb, if_pos hfe, hsr_sum, Fin.sum_univ_six, Fin.sum_univ_two]
          simp only [Fin.isValue, Fin.reduceEq, eq_self, if_true, if_false,
            hne01, hne01.symm, true_and, false_and, and_true, and_false, norm_zero]
          norm_num
        · simp_rw [hh2_emb, if_neg hfe, hsr_sum, Fin.sum_univ_six, Fin.sum_univ_two]
          simp only [Fin.isValue, Fin.reduceEq, eq_self, if_true, if_false,
            true_and, false_and, and_true, and_false, true_or, false_or, or_true, or_false, norm_zero]
          norm_num
      simp_rw [Fintype.sum_prod_type, hterm_l, ← Finset.mul_sum, hnorm_sum, Fin.sum_univ_two]
      norm_num
    · rw [if_neg (fun h => h1' h.2), hfilt, if_pos h0', if_neg h1', Finset.union_empty,
        Finset.sum_singleton, Finset.sum_singleton, h_lift1 s0 r, Matrix.mul_one, Matrix.one_mulVec]
      simp_rw [show ∀ ω, ((2 : ℂ) • ((slotSignOp P (LC.Ref 0 × SupRem 0 1) s0 *
            ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s0) *ᵥ rf r)) ω =
          (2 : ℂ) * (match ordPart (ω.2.2 s0) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) *
            (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s0 *ᵥ rf r) ω from fun ω => by
          rw [← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, h_sign_mul]; ring]
      have : ∀ ω, ‖(2 : ℂ) * (match ordPart (ω.2.2 s0) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) *
            (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s0 *ᵥ rf r) ω‖ ^ 2 =
          4 * ‖(ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s0 *ᵥ rf r) ω‖ ^ 2 := fun ω => by
        by_cases h0 : (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s0 *ᵥ rf r) ω = 0
        · simp [h0]
        · rw [h_ord_mul] at h0
          obtain ⟨f, u, v', hf⟩ : ∃ f u v', ω.2.2 s0 = some (sideLab (P.pattern s0) (.ord f u v')) := by
            by_contra hc; rw [if_neg hc, zero_mul] at h0; exact h0 rfl
          simp only [hf, show P.pattern s0 = true from rfl, sideLab, ordPart, norm_mul, mul_pow]
          fin_cases f <;> simp [LC.flowSign] <;> norm_num
      simp_rw [this, ← Finset.mul_sum]; ring
    · rw [if_neg (fun h => h0' h.1), hfilt, if_neg h0', if_pos h1', Finset.empty_union,
        Finset.sum_singleton, Finset.sum_singleton, h_lift1 s1 r, Matrix.mul_one, Matrix.one_mulVec]
      simp_rw [show ∀ ω, ((2 : ℂ) • ((slotSignOp P (LC.Ref 0 × SupRem 0 1) s1 *
            ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s1) *ᵥ rf r)) ω =
          (2 : ℂ) * (match ordPart (ω.2.2 s1) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) *
            (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s1 *ᵥ rf r) ω from fun ω => by
          rw [← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, h_sign_mul]; ring]
      have : ∀ ω, ‖(2 : ℂ) * (match ordPart (ω.2.2 s1) with | some (_, f, _, _) => (LC.flowSign f : ℂ) | none => 0) *
            (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s1 *ᵥ rf r) ω‖ ^ 2 =
          4 * ‖(ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s1 *ᵥ rf r) ω‖ ^ 2 := fun ω => by
        by_cases h0 : (ordSideOp P (LC.Ref 0 × SupRem 0 1) 0 s1 *ᵥ rf r) ω = 0
        · simp [h0]
        · rw [h_ord_mul] at h0
          obtain ⟨f, u, v', hf⟩ : ∃ f u v', ω.2.2 s1 = some (sideLab (P.pattern s1) (.ord f u v')) := by
            by_contra hc; rw [if_neg hc, zero_mul] at h0; exact h0 rfl
          simp only [hf, show P.pattern s1 = true from rfl, sideLab, ordPart, norm_mul, mul_pow]
          fin_cases f <;> simp [LC.flowSign] <;> norm_num
      simp_rw [this, ← Finset.mul_sum]; ring
    · rw [if_neg (fun h => h0' h.1), hfilt, if_neg h0', if_neg h1']; simp
  rw [← Finset.sum_filter] at hdiff'
  have hcard : (Finset.univ.filter fun r : SampleSeq P.L des0 => r s0 = none ∧ r s1 = none).card = 2 := by
    have hbij : (Finset.univ.filter fun r : SampleSeq P.L des0 => r s0 = none ∧ r s1 = none) =
        Finset.univ.image (fun x : SampleRec des0 => fun j : Fin P.L => if j = s2 then x else none) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h0', h1'⟩; refine ⟨r s2, funext fun j => ?_⟩
        fin_cases j <;> simp [s0, s1, s2, h0', h1']
      · rintro ⟨x, rfl⟩; simp [show s0 ≠ s2 by decide, show s1 ≠ s2 by decide]
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => by simpa using congrFun h s2)]
    simp [SampleRec, des0]; decide
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hdiff'
  norm_num at hdiff'

end Indefinite.SupplyCounterexamples
