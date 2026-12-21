import Indefinite.HMOneStep
import ICO.RecordingDistance

/-!
# Lemma 7 blueprint: the true process and the comparison experiment

A sequential circuit: memories `E t`, a unit initial vector `ψ` on `Q × E 0`, and after the call
at time `t` a known isometry `V t : Q × E t → Q × E (t+1)` (the ICO protocols `tailKnown`).

* `seqRun K X t`: the density evolution with the oracle Kraus family `K` (`= tailEvolution`);
* `trueVec t h U`: the true vector `f_h` of the Lüders measurement along the outcome history
  `h : Fin t → Fin d`;
* `compVec t h`: the tensor `w_h` of the comparison experiment, with label set `labels h`
  (the distinct outcomes) and `encVec = Γ_{S(h)} w_h = g_h`;
* `omegaRun`: the same circuit with every call replaced by `Ω` on the query.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder

namespace Indefinite.HM

noncomputable section

variable {d : ℕ} [NeZero d]
variable (E : ℕ → Type) [∀ t, Fintype (E t)] [∀ t, DecidableEq (E t)]
  (V : ∀ t, Matrix (Fin d × E (t + 1)) (Fin d × E t) ℂ) (ψ : Vis d (E 0))

/-- The labels seen along a history. -/
def labels {t : ℕ} (h : Fin t → Fin d) : Finset (Fin d) := Finset.univ.image h

/-- Extend a history by an outcome. -/
def hsnoc {t : ℕ} (h : Fin t → Fin d) (j : Fin d) : Fin (t + 1) → Fin d :=
  Fin.snoc (α := fun _ => Fin d) h j

/-- The density evolution with oracle Kraus family `K`. -/
def seqRun {I : Type} [Fintype I] (K : I → CMatrix (Fin d)) (X : CMatrix (Fin d × E 0)) :
    (t : ℕ) → CMatrix (Fin d × E t)
  | 0 => X
  | t + 1 => V t * ICO.AllChannelDilation.oracleMap (M := E t) K (seqRun K X t) * (V t)ᴴ

/-- The evolution with `Ω` on the query at every call. -/
def omegaRun (X : CMatrix (Fin d × E 0)) : (t : ℕ) → CMatrix (Fin d × E t)
  | 0 => X
  | t + 1 => V t * omegaQ (omegaRun X t) * (V t)ᴴ

/-- The true vectors `f_h`. -/
def trueVec : (t : ℕ) → (Fin t → Fin d) → UG d → Vis d (E t)
  | 0, _, _ => ψ
  | t + 1, h, U => mact (V t) (pj U (h (Fin.last t)) (trueVec t (Fin.init h) U))

/-- The comparison tensors `w_h`. -/
def compVec : (t : ℕ) → (Fin t → Fin d) → Ten d (E t)
  | 0, _ => embed0 ψ
  | t + 1, h => visAct (V t) (split (labels (Fin.init h)) (compVec t (Fin.init h)) (h (Fin.last t)))

/-- The encoded comparison vectors `g_h = Γ_{S(h)} w_h`. -/
def encVec (t : ℕ) (h : Fin t → Fin d) (U : UG d) : Vis d (E t) :=
  gam (labels h) (compVec E V ψ t h) U

/-! ### Auxiliary facts (private) -/

omit [NeZero d] in
/-- Sums over histories of length `t + 1` split into a history of length `t` and a last
outcome. -/
private theorem sum_hist_succ {t : ℕ} {β : Type*} [AddCommMonoid β]
    (F : (Fin (t + 1) → Fin d) → β) :
    ∑ h' : Fin (t + 1) → Fin d, F h' = ∑ h : Fin t → Fin d, ∑ j : Fin d, F (hsnoc h j) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ((Equiv.prodComm (Fin t → Fin d) (Fin d)).trans
    (Fin.snocEquiv (fun _ : Fin (t + 1) => Fin d)))
    (fun x : (Fin t → Fin d) × Fin d => F (hsnoc x.1 x.2)) F (fun x => rfl)).symm

private theorem mact_sub {m n : Type} [Fintype n] (A : Matrix m n ℂ) (v w : EuclideanSpace ℂ n) :
    mact A (v - w) = mact A v - mact A w := by
  simp only [mact, WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub]

omit [NeZero d] in
private theorem pj_sub {M : Type} [Fintype M] [DecidableEq M] (U : UG d) (j : Fin d)
    (v w : Vis d M) : pj U j (v - w) = pj U j v - pj U j w :=
  mact_sub _ v w

/-- `A |v⟩⟨v| A† = |Av⟩⟨Av|`. -/
private theorem mul_rankOneV_mul {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : A * rankOneV v * Aᴴ = rankOneV (mact A v) := by
  ext a b
  simp only [rankOneV, mact, Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

omit [NeZero d] in
/-- One Lüders step on a pure state. -/
private theorem oracleMap_rankOneV {M : Type} [Fintype M] [DecidableEq M] (U : UG d)
    (f : Vis d M) :
    ICO.AllChannelDilation.oracleMap (M := M)
        (ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d))) (rankOneV f) =
      ∑ j : Fin d, rankOneV (pj U j f) := by
  show ∑ j : Fin d, Matrix.kronecker (ICO.SwitchObservable.basisProjection
      (U : CMatrix (Fin d)) j) (1 : CMatrix M) * rankOneV f *
      (Matrix.kronecker (ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) j)
        (1 : CMatrix M))ᴴ = _
  exact Finset.sum_congr rfl fun j _ => mul_rankOneV_mul _ f

omit [NeZero d] in
private theorem continuous_basisProjection (j : Fin d) :
    Continuous (fun U : UG d => ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) j) := by
  unfold ICO.SwitchObservable.basisProjection
  exact (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose

omit [NeZero d] in
private theorem continuous_colProj {M : Type} [Fintype M] [DecidableEq M] (j : Fin d) :
    Continuous (fun U : UG d => (colProj (M := M) U j)) := by
  refine continuous_matrix fun p q => ?_
  simp only [colProj, Matrix.kronecker, Matrix.kroneckerMap_apply]
  exact ((continuous_basisProjection j).matrix_elem p.1 q.1).mul continuous_const

omit [NeZero d] in
private theorem continuous_pj {M : Type} [Fintype M] [DecidableEq M] (j : Fin d)
    {f : UG d → Vis d M} (hf : Continuous f) : Continuous (fun U => pj U j (f U)) := by
  show Continuous (fun U => WithLp.toLp 2 (colProj (M := M) U j *ᵥ WithLp.ofLp (f U)))
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_colProj j).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hf))

omit [NeZero d] in
private theorem continuous_mact_comp {m n : Type} [Fintype n] (A : Matrix m n ℂ)
    {f : UG d → EuclideanSpace ℂ n} (hf : Continuous f) : Continuous (fun U => mact A (f U)) := by
  show Continuous (fun U => WithLp.toLp 2 (A *ᵥ WithLp.ofLp (f U)))
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hf))

omit [NeZero d] in
/-- `P_j` only depends on the column `j` of `U`. -/
private theorem pj_congr {M : Type} [Fintype M] [DecidableEq M] (U U' : UG d) (j : Fin d)
    (hU : ∀ a, (U : CMatrix (Fin d)) a j = (U' : CMatrix (Fin d)) a j) (v : Vis d M) :
    pj U j v = pj U' j v := by
  have hP : ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d)) j =
      ICO.SwitchObservable.basisProjection (U' : CMatrix (Fin d)) j := by
    rw [ICO.LudersPromise.basisProjection_rankOne, ICO.LudersPromise.basisProjection_rankOne]
    congr 1
    funext a
    exact hU a
  simp only [pj, colProj, hP]

omit [NeZero d] in
private theorem small_mono {k n : ℕ} (hn : Small d n) (hk : k ≤ n) : Small d k := by
  unfold Small at *
  have h2 : (k + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact le_trans (Nat.mul_le_mul le_rfl h2) hn

omit [NeZero d] in
private theorem labels_card_le {t : ℕ} (h : Fin t → Fin d) : (labels h).card ≤ t := by
  calc (labels h).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

/-- The Kraus map of `Ω` on the query register. -/
private theorem depolKraus_map (Y : CMatrix (Fin d)) :
    MatrixMap.ofKraus (ICO.SwitchObservable.depolarizingKraus (n := Fin d)) Y =
      (Y.trace / (d : ℂ)) • (1 : CMatrix (Fin d)) := by
  haveI : Nonempty (Fin d) := ⟨0⟩
  have h := ICO.SwitchObservable.depolarizing_channel (n := Fin d) Y
  rw [Fintype.card_fin] at h
  exact h

/-- `Ω ⊗ id` is the oracle map of the depolarizing Kraus family. -/
private theorem omegaQ_eq_kraus {M : Type} [Fintype M] [DecidableEq M]
    (X : CMatrix (Fin d × M)) :
    omegaQ X = ICO.AllChannelDilation.oracleMap (M := M)
      (ICO.SwitchObservable.depolarizingKraus (n := Fin d)) X := by
  rw [ICO.OracleLift.oracleMap_lift]
  ext p q
  show _ = MatrixMap.ofKraus (ICO.SwitchObservable.depolarizingKraus (n := Fin d))
    (fun a b => X (a, p.2) (b, q.2) : CMatrix (Fin d)) p.1 q.1
  rw [depolKraus_map]
  simp only [omegaQ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, div_eq_mul_inv]
  split_ifs <;> ring

/-- Entries of `Λ = (id + dΩ)/(d+1)`. -/
private theorem twirled_entry (Y : CMatrix (Fin d)) (a b : Fin d) :
    twirledDephasing Y a b = ((d : ℂ) + 1)⁻¹ * (Y a b + if a = b then Y.trace else 0) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [twirledDephasing, depolarizing, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, Matrix.traceLinearMap_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Fintype.card_fin, Complex.real_smul,
    smul_eq_mul]
  push_cast
  split_ifs <;> simp [hd]

theorem labels_hsnoc {t : ℕ} (h : Fin t → Fin d) (j : Fin d) :
    labels (hsnoc h j) = insert j (labels h) ∧ Fin.init (hsnoc h j) = h ∧
      hsnoc h j (Fin.last t) = j ∧ (labels h).card ≤ t := by
  refine ⟨?_, Fin.init_snoc _ _, Fin.snoc_last _ _, labels_card_le h⟩
  ext x
  simp only [labels, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi⟩
    subst hi
    cases i using Fin.lastCases with
    | last => exact Or.inl (Fin.snoc_last _ _)
    | cast i => exact Or.inr ⟨i, (Fin.snoc_castSucc (α := fun _ => Fin d) j h i).symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last t, Fin.snoc_last _ _⟩
    · exact ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩

/-! ### More auxiliary facts (private) -/

private theorem labels_succ {t : ℕ} (h : Fin (t + 1) → Fin d) :
    labels h = insert (h (Fin.last t)) (labels (Fin.init h)) := by
  have hl := (labels_hsnoc (Fin.init h) (h (Fin.last t))).1
  rwa [show hsnoc (Fin.init h) (h (Fin.last t)) = h from Fin.snoc_init_self h] at hl

omit [NeZero d] in
private theorem seqRun_succ {I : Type} [Fintype I] (K : I → CMatrix (Fin d))
    (X : CMatrix (Fin d × E 0)) (t : ℕ) :
    seqRun E V K X (t + 1) =
      V t * ICO.AllChannelDilation.oracleMap (M := E t) K (seqRun E V K X t) * (V t)ᴴ := rfl

omit [NeZero d] in
private theorem trueVec_succ (t : ℕ) (h : Fin (t + 1) → Fin d) (U : UG d) :
    trueVec E V ψ (t + 1) h U =
      mact (V t) (pj U (h (Fin.last t)) (trueVec E V ψ t (Fin.init h) U)) := rfl

private theorem trueVec_hsnoc (t : ℕ) (h : Fin t → Fin d) (j : Fin d) (U : UG d) :
    trueVec E V ψ (t + 1) (hsnoc h j) U = mact (V t) (pj U j (trueVec E V ψ t h U)) := by
  rw [trueVec_succ, (labels_hsnoc h j).2.1, (labels_hsnoc h j).2.2.1]

private theorem compVec_succ (t : ℕ) (h : Fin (t + 1) → Fin d) :
    compVec E V ψ (t + 1) h = visAct (V t)
      (split (labels (Fin.init h)) (compVec E V ψ t (Fin.init h)) (h (Fin.last t))) := rfl

private theorem compVec_hsnoc (t : ℕ) (h : Fin t → Fin d) (j : Fin d) :
    compVec E V ψ (t + 1) (hsnoc h j) =
      visAct (V t) (split (labels h) (compVec E V ψ t h) j) := by
  rw [compVec_succ, (labels_hsnoc h j).2.1, (labels_hsnoc h j).2.2.1]

omit [NeZero d] in
private theorem trueVec_cont (t : ℕ) :
    ∀ h : Fin t → Fin d, Continuous (trueVec E V ψ t h) := by
  induction t with
  | zero => intro h; exact continuous_const
  | succ t ih =>
    intro h
    have hfun : trueVec E V ψ (t + 1) h =
        fun U => mact (V t) (pj U (h (Fin.last t)) (trueVec E V ψ t (Fin.init h) U)) :=
      funext fun U => trueVec_succ E V ψ t h U
    rw [hfun]
    exact continuous_mact_comp (V t) (continuous_pj (h (Fin.last t)) (ih (Fin.init h)))

private theorem trueVec_dep (t : ℕ) :
    ∀ h : Fin t → Fin d, DependsOn (labels h) (trueVec E V ψ t h) := by
  induction t with
  | zero => intro h U U' _; rfl
  | succ t ih =>
    intro h U U' hUU'
    have hl := labels_succ h
    have hsub : labels (Fin.init h) ⊆ labels h := by
      rw [hl]; exact Finset.subset_insert _ _
    have hlast : h (Fin.last t) ∈ labels h := by
      rw [hl]; exact Finset.mem_insert_self _ _
    rw [trueVec_succ, trueVec_succ, ih (Fin.init h) U U' (fun l hl' a => hUU' l (hsub hl') a),
      pj_congr U U' _ (hUU' _ hlast)]

private theorem trueVec_norm (hV : ∀ s, (V s)ᴴ * V s = 1) (U : UG d) (t : ℕ) :
    ∑ h : Fin t → Fin d, ‖trueVec E V ψ t h U‖ ^ 2 = ‖ψ‖ ^ 2 := by
  induction t with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ t ih =>
    rw [sum_hist_succ]
    have hm : ∀ v : Vis d (E t), ‖mact (V t) v‖ = ‖v‖ := (norm_visAct (V t) (hV t) 0).2
    simp only [trueVec_hsnoc, hm, sum_norm_pj_sq]
    exact ih

/-- `oracleMap L = Λ ⊗ id = (id + d Ω)/(d+1)` on the query register. -/
theorem oracleMap_twirled {M : Type} [Fintype M] [DecidableEq M] {I : Type} [Fintype I]
    [DecidableEq I] (L : I → CMatrix (Fin d)) (hL : MatrixMap.ofKraus L = twirledDephasing)
    (X : CMatrix (Fin d × M)) :
    ICO.AllChannelDilation.oracleMap (M := M) L X = (((d : ℂ) + 1)⁻¹) • (X + (d : ℂ) • omegaQ X) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [ICO.OracleLift.oracleMap_lift, hL]
  ext p q
  show twirledDephasing (fun x y => X (x, p.2) (y, q.2) : CMatrix (Fin d)) p.1 q.1 = _
  rw [twirled_entry]
  simp only [Matrix.smul_apply, Matrix.add_apply, omegaQ, smul_eq_mul, Matrix.trace,
    Matrix.diag, Prod.mk.eta]
  split_ifs <;> simp [hd]

/-- `Ω ⊗ id` is a channel: it preserves positivity and trace and contracts the trace norm of
Hermitian matrices. -/
theorem omegaQ_props {M : Type} [Fintype M] [DecidableEq M] (X : CMatrix (Fin d × M)) :
    (X.PosSemidef → (omegaQ X).PosSemidef) ∧ (omegaQ X).trace = X.trace ∧
      (X.IsHermitian → traceNorm (omegaQ X) ≤ traceNorm X) := by
  haveI : Nonempty (Fin d) := ⟨0⟩
  have hc := ICO.SwitchObservable.depolarizing_kraus_complete (n := Fin d)
  let Φ := ICO.AllChannelDilation.oracleChannel (M := M)
    (ICO.SwitchObservable.depolarizingKraus (n := Fin d)) hc
  have hmap : ∀ Y : CMatrix (Fin d × M), omegaQ Y = Φ.map Y := fun Y => omegaQ_eq_kraus Y
  refine ⟨fun hX => ?_, ?_, fun hX => ?_⟩
  · rw [hmap]
    exact Φ.mapsPositive X hX
  · rw [hmap]
    exact Φ.tracePreserving X
  · rw [hmap]
    exact ICO.RecordingDistance.traceNorm_contract_hermitian Φ.map
      ⟨Φ.completelyPositive, fun Y _ => le_of_eq (congrArg Complex.re (Φ.tracePreserving Y))⟩
      X hX

/-- The Lüders evolution of a pure state is the sum over outcome histories. -/
theorem seqRun_luders (U : UG d) (t : ℕ) :
    seqRun E V (ICO.SwitchObservable.basisProjection (U : CMatrix (Fin d))) (rankOneV ψ) t =
      ∑ h : Fin t → Fin d, rankOneV (trueVec E V ψ t h U) := by
  induction t with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ t ih =>
    rw [seqRun_succ, ih, map_sum, sum_hist_succ]
    simp only [oracleMap_rankOneV, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_rankOneV_mul, trueVec_hsnoc]

/-- The true vectors are continuous, depend only on the seen columns, and keep the norm. -/
theorem trueVec_props (t : ℕ) (h : Fin t → Fin d) :
    Continuous (trueVec E V ψ t h) ∧ DependsOn (labels h) (trueVec E V ψ t h) ∧
      ((∀ s, (V s)ᴴ * V s = 1) → ∀ U, ∑ h' : Fin t → Fin d, ‖trueVec E V ψ t h' U‖ ^ 2 = ‖ψ‖ ^ 2) := by
  exact ⟨trueVec_cont E V ψ t h, trueVec_dep E V ψ t h, fun hV U => trueVec_norm E V ψ hV U t⟩

/-- The comparison tensors stay traceless and keep the norm while `Small d n`, `t ≤ n`. -/
theorem compVec_props (hV : ∀ s, (V s)ᴴ * V s = 1) (n : ℕ) (hn : Small d n) (t : ℕ) (ht : t ≤ n) :
    (∀ h : Fin t → Fin d, IsTL (labels h) (compVec E V ψ t h)) ∧
      ∑ h : Fin t → Fin d, ‖compVec E V ψ t h‖ ^ 2 = ‖ψ‖ ^ 2 := by
  induction t with
  | zero =>
    refine ⟨fun h => ?_, ?_⟩
    · have hl : labels h = ∅ := by simp [labels]
      rw [hl]
      exact (embed0_isTL ψ).1
    · rw [Fintype.sum_unique]
      exact congrArg (· ^ 2) (embed0_isTL ψ).2
  | succ t ih =>
    obtain ⟨ihTL, ihN⟩ := ih (by omega)
    have hsmall : ∀ h : Fin t → Fin d, Small d (labels h).card := fun h =>
      small_mono hn (le_trans (labels_card_le h) (by omega))
    refine ⟨fun h' => ?_, ?_⟩
    · obtain ⟨h, j, rfl⟩ : ∃ (h : Fin t → Fin d) (j : Fin d), h' = hsnoc h j :=
        ⟨Fin.init h', h' (Fin.last t), (Fin.snoc_init_self h').symm⟩
      rw [compVec_hsnoc, (labels_hsnoc h j).1]
      exact isTL_visAct (V t) _ _ (split_tl _ (hsmall h) _ (ihTL h) j)
    · rw [sum_hist_succ]
      have hvn : ∀ w : Ten d (E t), ‖visAct (V t) w‖ = ‖w‖ := fun w =>
        (norm_visAct (V t) (hV t) w).1
      simp only [compVec_hsnoc, hvn]
      rw [← ihN]
      exact Finset.sum_congr rfl fun h _ => split_norm _ (hsmall h) _ (ihTL h)

/-- One step of the difference (paper, `sec:accum`): `f_{hj} - g_{hj} = V (P_j(f_h - g_h) + e_j + R_j)`. -/
theorem diff_step (t : ℕ) (h : Fin t → Fin d) (j : Fin d) (U : UG d) :
    trueVec E V ψ (t + 1) (hsnoc h j) U - encVec E V ψ (t + 1) (hsnoc h j) U =
      mact (V t) (pj U j (trueVec E V ψ t h U - encVec E V ψ t h U) +
        errE (labels h) (compVec E V ψ t h) j U + errR (labels h) (compVec E V ψ t h) j U) := by
  have henc : encVec E V ψ (t + 1) (hsnoc h j) U =
      mact (V t) (gam (insert j (labels h)) (split (labels h) (compVec E V ψ t h) j) U) := by
    show gam (labels (hsnoc h j)) (compVec E V ψ (t + 1) (hsnoc h j)) U = _
    rw [compVec_hsnoc, (labels_hsnoc h j).1, gam_visAct]
  rw [trueVec_hsnoc, henc, ← mact_sub]
  congr 1
  rw [pj_sub]
  simp only [errR, encVec]
  abel

end

end Indefinite.HM
