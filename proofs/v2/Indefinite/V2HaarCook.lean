import Indefinite.V2HaarCompressCook

/-!
For a fixed coin mask the dependence of the seven tests on the directions,
inverse weights and calibration scalars is continuous. This step treats the
weights as data so the threshold in the inverse rule needs no continuity.
-/

set_option autoImplicit false

open Matrix QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L D : ℕ} {X : Type*} [TopologicalSpace X]

theorem continuous_op1 {Ω : Type*} [DecidableEq Ω] (R : TC.Regs Ω L k)
    (i : TC.Addr L) {f : X → CMatrix (TC.Dat k)} (hf : Continuous f) :
    Continuous (fun x => R.op1 i (f x)) := by
  refine continuous_matrix fun a b => ?_
  simp only [TC.Regs.op1_apply]
  cases (R.lens i).link a b with
  | none => exact continuous_const
  | some p => exact hf.matrix_elem p.1 p.2

private theorem continuous_toRef {f : X → CMatrix (LC.Env2 L k)} (hf : Continuous f) :
    Continuous (fun x => LC.envToRefEnv (f x)) := by
  refine continuous_matrix fun a b => ?_
  change Continuous (fun x => (1 : CMatrix (LC.Ref k)) a.1 b.1 * f x a.2 b.2)
  exact continuous_const.mul (hf.matrix_elem _ _)

private theorem continuous_Cu (i : Fin L) :
    Continuous (fun y : Inputs k L => y.2.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

private theorem continuous_ci (i : Fin L) :
    Continuous (fun y : Inputs k L => (y.2.2.1 i : ℂ)) :=
  Complex.continuous_ofReal.comp
    ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))

private theorem continuous_Rs (i : Fin L) :
    Continuous (fun y : Inputs k L => y.2.2.2 i) :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

private theorem continuous_dirK {f : X → (TC.Dat k → ℂ)} (hf : Continuous f) :
    Continuous (fun x => dirK (f x)) := by
  unfold dirK
  exact continuous_const.smul (hf.matrix_vecMulVec hf.star)

theorem continuous_compress {Ω : Type*} [Fintype Ω] {A F : X → CMatrix Ω}
    (hA : Continuous A) (hF : Continuous F) :
    Continuous fun x => (A x)ᴴ * F x * A x :=
  (hA.matrix_conjTranspose.mul hF).mul hA

private theorem continuous_rawK (h : Bool) {u v : X → (TC.Dat k → ℂ)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => rawK h (u x) (v x)) := by
  cases h with
  | false =>
    simp only [rawK, Bool.false_eq_true, ↓reduceIte]
    exact continuous_const
  | true =>
    refine continuous_matrix fun c' c => ?_
    simp only [rawK, ↓reduceIte, Matrix.of_apply]
    cases ordPart c' with
    | none => exact continuous_const
    | some p =>
      rcases p with ⟨s', f', i', j'⟩
      cases ordPart c with
      | none => exact continuous_const
      | some q =>
        rcases q with ⟨s, f, i, j⟩
        dsimp only
        split_ifs
        · exact (continuous_const.mul ((continuous_dirK hu).matrix_elem i' i)).mul
            ((continuous_dirK hv).matrix_elem j' j)
        · exact continuous_const

/-- The full branch Kraus matrix is a finite product of continuous factors. -/
theorem continuous_rawEnv (b : Fin L → Bool) :
    Continuous (rawEnv (k := k) b) := by
  unfold rawEnv
  refine continuous_matrix fun a c => ?_
  simp only [Matrix.of_apply]
  exact continuous_finsetProd _ fun t _ =>
    (continuous_rawK (b t) (continuous_apply (t, false))
      (continuous_apply (t, true))).matrix_elem (a t) (c t)

theorem continuous_rawRef (b : Fin L → Bool) :
    Continuous (rawRef (k := k) b) :=
  continuous_toRef (continuous_rawEnv b)

theorem continuous_rawOut (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (b : Fin P.L → Bool) : Continuous (rawOut (k := k) P b) :=
  LC.continuous_lift P (continuous_rawRef b)

open LC Weights

/-- Form all lifted weights using a fixed mask. -/
theorem continuous_weights (b : Fin L → Bool) : Continuous (weights (k := k) b) := by
  unfold weights
  refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
    (continuous_pi fun i => ?_) (Continuous.prodMk (continuous_pi fun i => ?_) continuous_const))
  · exact continuous_op1 (wtEnvRegs L k) (.slotIn i) (continuous_Cu i)
  · exact (continuous_ci i).smul continuous_const
  · exact continuous_Rs i

private theorem continuous_input (i : Fin L) :
    Continuous (fun z : Weights k L => z.1 i) :=
  (continuous_apply i).comp continuous_fst

private theorem continuous_normalizer (i : Fin L) :
    Continuous (fun z : Weights k L => z.2.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

private theorem continuous_output (i : Fin L) :
    Continuous (fun z : Weights k L => z.2.2.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

private theorem continuous_indicator (i : Fin L) :
    Continuous (fun z : Weights k L => z.2.2.2 i) :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

private theorem continuous_opU (i : Fin L) (Q : CMatrix (TC.Dat k)) :
    Continuous (fun z => opU z i Q) := by
  unfold opU
  exact (((continuous_normalizer i).mul (continuous_input i)).mul
    continuous_const).mul (continuous_input i)

private theorem continuous_opD (i : Fin L) (Q : CMatrix (TC.Dat k)) :
    Continuous (fun z => opD z i Q) := by
  unfold opD
  exact continuous_op1 _ _ (((continuous_output i).mul continuous_const).mul (continuous_output i))

theorem continuous_jRef (i : Fin L) :
    Continuous (fun z : Weights k L => jRef z i) := by
  unfold jRef
  exact ((continuous_toRef ((continuous_normalizer i).mul (continuous_input i))).mul
    continuous_const).mul (continuous_toRef (continuous_input i))

private theorem continuous_ePair (s t : Fin L) :
    Continuous (fun z : Weights k L => ePair z s t) := by
  unfold ePair
  have h := continuous_op1 (wtEnvRegs L k) (.slotOut s) (continuous_output (k := k) s)
  exact (h.mul continuous_const).mul h

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

private theorem continuous_jOut (i : Fin P.L) :
    Continuous (fun z => jOut P S z i) := by
  unfold jOut
  exact ((continuous_lift P (continuous_toRef
    ((continuous_normalizer i).mul (continuous_input i)))).mul
    continuous_const).mul (continuous_lift P (continuous_toRef (continuous_input i)))

private theorem continuous_order (s t : Fin P.L) :
    Continuous (fun z : Weights k P.L => envToRefEnv
      (z.2.2.2 s * z.2.2.2 t * wtOrdSignEnv s * wtOrdSignEnv t)) := by
  exact continuous_toRef ((((continuous_indicator s).mul (continuous_indicator t)).mul
    continuous_const).mul continuous_const)

private theorem continuous_mark : Continuous (mark P S) := by
  unfold mark
  refine continuous_finsetSum _ fun s _ => ?_
  exact (continuous_lift P (continuous_const.mul (continuous_jRef s))).mul continuous_const

private theorem continuous_first : Continuous (first P S) := by
  unfold first
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    continuous_const.smul ?_
  exact ((continuous_lift P ((continuous_order P s t).mul (continuous_jRef s))).mul
    (continuous_jOut P S t)).mul (continuous_lift P (continuous_toRef (continuous_ePair s t)))

private theorem continuous_second : Continuous (second P S) := by
  unfold second
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    continuous_const.smul ?_
  exact ((continuous_lift P (continuous_order P s t)).mul (continuous_jOut P S s)).mul
    (continuous_lift P ((continuous_jRef t).mul (continuous_toRef (continuous_ePair s t))))

private theorem continuous_varW (H : PIdx k) (s : Fin P.L) :
    Continuous (fun z => varW P z H s) := by
  unfold varW
  exact continuous_const.smul ((continuous_const.mul (continuous_jRef s)).mul continuous_const)

private theorem continuous_varU (H : PIdx k) (t : Fin P.L) :
    Continuous (fun z => varU P z H t) := by
  unfold varU
  refine continuous_finsetSum _ fun s _ => continuous_const.smul (continuous_const.smul ?_)
  exact (((continuous_order P s t).mul (continuous_toRef (continuous_opU s _))).mul
    (continuous_jRef t)).mul (continuous_toRef (continuous_ePair s t))

private theorem continuous_varV (H : PIdx k) (t : Fin P.L) :
    Continuous (fun z => varV P z H t) := by
  unfold varV
  refine continuous_finsetSum _ fun s _ => continuous_const.smul (continuous_const.smul ?_)
  exact ((continuous_order P s t).mul (continuous_jRef s)).mul
    (continuous_toRef ((continuous_opU t _).mul (continuous_ePair s t)))

private theorem continuous_varG (H : PIdx k) (s : Fin P.L) :
    Continuous (fun z => varG P z H s) := by
  unfold varG
  have ho : Continuous (fun z : Weights k P.L =>
      envToRefEnv (z.2.2.2 s * wtOrdSignEnv s)) :=
    continuous_toRef ((continuous_indicator s).mul continuous_const)
  exact continuous_const.smul (continuous_const.smul
    ((ho.mul (continuous_jRef s)).mul (continuous_toRef (continuous_opD s _))))

theorem continuous_rawTests :
    Continuous (rawTests P S) := by
  unfold rawTests
  refine (continuous_mark P S).prodMk ((continuous_first P S).prodMk
    ((continuous_second P S).prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_
      (Continuous.prodMk ?_ ?_)))))
  · refine continuous_pi fun H => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · exact continuous_varW P H t
    · exact continuous_const
  · refine continuous_pi fun H => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · exact continuous_varU P H t
    · exact continuous_const
  · refine continuous_pi fun H => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · exact continuous_varV P H t
    · exact continuous_const
  · refine continuous_pi fun H => continuous_finsetSum _ fun t _ => ?_
    split_ifs
    · exact continuous_varG P H t
    · exact continuous_const

theorem continuous_sandwich {R : X → CMatrix (RefEnv2 P.L k)}
    {O : X → CMatrix (OmegaOut2 P k)} {T : X → Coeff k P}
    (hr : Continuous R) (ho : Continuous O) (ht : Continuous T) :
    Continuous (fun x => sandwich P S (R x) (O x) (T x)) := by
  unfold sandwich
  refine Continuous.prodMk (continuous_const.mul (continuous_compress ho ht.fst))
    (Continuous.prodMk (continuous_const.mul (continuous_compress ho ht.snd.fst))
    (Continuous.prodMk (continuous_const.mul (continuous_compress ho ht.snd.snd.fst))
    (Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)))))
  · exact continuous_pi fun H => continuous_compress hr
      ((continuous_apply H).comp ht.snd.snd.snd.fst)
  · exact continuous_pi fun H => continuous_compress hr
      ((continuous_apply H).comp ht.snd.snd.snd.snd.fst)
  · exact continuous_pi fun H => continuous_compress hr
      ((continuous_apply H).comp ht.snd.snd.snd.snd.snd.fst)
  · exact continuous_pi fun H => continuous_compress hr
      ((continuous_apply H).comp ht.snd.snd.snd.snd.snd.snd)

/-- With the mask and protocol fixed the seven branch coefficients depend
continuously on the observed directions and already computed filters. -/
theorem continuous_cook (b : Fin P.L → Bool) : Continuous (cook P S b) := by
  unfold cook
  exact continuous_sandwich P S ((continuous_rawRef b).comp continuous_fst)
    ((continuous_rawOut P b).comp continuous_fst) ((continuous_rawTests P S).comp (continuous_weights b))

end

end Indefinite.LApp.Haar
