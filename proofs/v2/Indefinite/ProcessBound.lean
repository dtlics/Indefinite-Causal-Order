import Indefinite.BlockTest
import QIT.States.TraceNorm.Distance
import QIT.States.TraceNorm.Variational
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# Theorem 3, the `Ω(1/p)` lower bound even with switches (Section 5.1)

"All `q` calls act as the identity with probability `(1-p)^q` in either model.  Even with
switches the trace distance is at most `1-(1-p)^q ≤ pq`."

A process that uses the device `q` times — an ordinary circuit, a circuit with switches of
calls or of blocks of calls, or any other higher-order operation — produces an output that is
multilinear in the `q` device channels.  `QueryProcess n O ι` is any multilinear map from
`ι`-indexed families of linear maps on `n × n` matrices to `O × O` matrices that sends every
family of channels to a density matrix; it has `q = card ι` device calls.  The lower bound
`process_distance` holds for all of them.  `blockTrialProcess` shows that one trial of the switch
test of `Indefinite.BlockTest` is such a process with `2m` calls.

The dephasing model is a fixed-basis device `E_{p,U}` in every slot.  The depolarizing model draws
a fresh basis at each call, so each call is the channel `M_p = E_U E_{p,U}`
(`haar_average_promise`), and by multilinearity the output is the process applied to `M_p` in
every slot.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment

namespace Indefinite
noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A process with `card ι` calls to a device on `n`: multilinear in the device channels and
sending channels to states. -/
structure QueryProcess (n O ι : Type) [Fintype n] [DecidableEq n] [Fintype O] [DecidableEq O]
    [Fintype ι] where
  out : MultilinearMap ℂ (fun _ : ι => MatrixMap n n) (Matrix O O ℂ)
  out_posSemidef : ∀ Φ : ι → Channel n n, (out fun k => (Φ k).map).PosSemidef
  out_trace : ∀ Φ : ι → Channel n n, (out fun k => (Φ k).map).trace = 1

namespace ProcessBoundAux

/-! ### Expanding a multilinear process over the subsets of slots -/

/-- The weight `(1-p)^|s| p^|sᶜ|` of the set `s` of slots in which the identity acts. -/
def weight {ι : Type} [Fintype ι] (p : ℝ) (s : Finset ι) : ℝ :=
  (1 - p) ^ s.card * p ^ (Fintype.card ι - s.card)

theorem weight_nonneg {ι : Type} [Fintype ι] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) : 0 ≤ weight p s := by
  have h1 : 0 ≤ 1 - p := by linarith [hp.2]
  exact mul_nonneg (pow_nonneg h1 _) (pow_nonneg hp.1 _)

theorem sum_weight {ι : Type} [Fintype ι] (p : ℝ) :
    ∑ s : Finset ι, weight p s = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow (1 - p) p (Finset.univ : Finset ι)
  rw [Finset.powerset_univ, Finset.card_univ, sub_add_cancel, one_pow] at h
  exact h

theorem weight_univ {ι : Type} [Fintype ι] (p : ℝ) :
    weight p (Finset.univ : Finset ι) = (1 - p) ^ Fintype.card ι := by
  simp [weight, Finset.card_univ]

/-- A weighted sum of numbers `≤ c` that vanish at `s = univ` is at most `c (1 - (1-p)^q)`. -/
theorem sum_weight_mul_le {ι : Type} [Fintype ι] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (t : Finset ι → ℝ) {c : ℝ} (ht : ∀ s, t s ≤ c) (hu : t Finset.univ = 0) :
    ∑ s, weight p s * t s ≤ c * (1 - (1 - p) ^ Fintype.card ι) := by
  have h1 : weight p Finset.univ * (c - t Finset.univ) ≤ ∑ s, weight p s * (c - t s) :=
    Finset.single_le_sum (f := fun s => weight p s * (c - t s))
      (fun s _ => mul_nonneg (weight_nonneg hp s) (sub_nonneg.mpr (ht s))) (Finset.mem_univ _)
  have h2 : ∑ s, weight p s * (c - t s) = c - ∑ s, weight p s * t s := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_weight, one_mul]
  rw [h2, hu, weight_univ, sub_zero] at h1
  nlinarith [h1]

/-- A real multiple of a linear map is the complex multiple. -/
theorem real_smul_eq (r : ℝ) (Φ : MatrixMap n n) : r • Φ = (r : ℂ) • Φ := by
  rw [algebra_compatible_smul ℂ r Φ]
  rfl

/-- Expansion of a multilinear map at `(1-p) Φ₀ + p Φ₁` in every slot over the subsets `s` of
slots in which `Φ₀` acts. -/
theorem multilinear_expand {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    [Module ℂ M] (f : MultilinearMap ℂ (fun _ : ι => MatrixMap n n) M) (p : ℝ)
    (Φ₀ Φ₁ : MatrixMap n n) :
    f (fun _ => (1 - p) • Φ₀ + p • Φ₁) =
      ∑ s : Finset ι, ((weight p s : ℝ) : ℂ) • f (s.piecewise (fun _ => Φ₀) (fun _ => Φ₁)) := by
  have hsplit : (fun _ : ι => (1 - p) • Φ₀ + p • Φ₁) =
      (fun _ : ι => (1 - p) • Φ₀) + (fun _ : ι => p • Φ₁) := rfl
  rw [hsplit, f.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpw : s.piecewise (fun _ : ι => (1 - p) • Φ₀) (fun _ : ι => p • Φ₁) =
      fun i => (s.piecewise (fun _ : ι => ((1 - p : ℝ) : ℂ)) (fun _ => ((p : ℝ) : ℂ)) i) •
        s.piecewise (fun _ : ι => Φ₀) (fun _ => Φ₁) i := by
    funext i
    by_cases h : i ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ h, real_smul_eq]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ h, real_smul_eq]
  rw [hpw, f.map_smul_univ]
  congr 1
  rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
  simp only [weight, Complex.ofReal_mul, Complex.ofReal_pow]

/-- The identity channel acts as the identity map. -/
theorem idChannel_map : (Channel.idChannel n).map = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- A process with the channel `C₀` in the slots of `s` and `C₁` elsewhere outputs a state. -/
theorem out_piecewise {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι]
    (P : QueryProcess n O ι) (s : Finset ι) (C₀ C₁ : Channel n n) :
    (P.out (s.piecewise (fun _ => C₀.map) (fun _ => C₁.map))).PosSemidef ∧
      (P.out (s.piecewise (fun _ => C₀.map) (fun _ => C₁.map))).trace = 1 := by
  have h : s.piecewise (fun _ => C₀.map) (fun _ => C₁.map) =
      fun k => (s.piecewise (fun _ => C₀) (fun _ => C₁) k).map := by
    funext k
    by_cases hk : k ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hk]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hk]
  rw [h]
  exact ⟨P.out_posSemidef _, P.out_trace _⟩

/-- Two density matrices are at trace-norm distance at most `2`. -/
theorem traceNorm_sub_le_two {O : Type} [Fintype O] [DecidableEq O] {ρ σ : Matrix O O ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    traceNorm (ρ - σ) ≤ 2 := by
  have h := traceNorm_add_le ρ (-σ)
  rw [traceNorm_neg, traceNorm_posSemidef_eq_trace_re ρ hρ,
    traceNorm_posSemidef_eq_trace_re σ hσ, hρ1, hσ1, ← sub_eq_add_neg] at h
  norm_num at h
  linarith

/-- The trace norm of a weighted sum of differences of states that vanishes at `s = univ`. -/
theorem traceNorm_weighted_le {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ρ σ : Finset ι → Matrix O O ℂ)
    (hρ : ∀ s, (ρ s).PosSemidef ∧ (ρ s).trace = 1)
    (hσ : ∀ s, (σ s).PosSemidef ∧ (σ s).trace = 1) (hu : ρ Finset.univ = σ Finset.univ) :
    traceNorm (∑ s, ((weight p s : ℝ) : ℂ) • (ρ s - σ s)) ≤
      2 * (1 - (1 - p) ^ Fintype.card ι) := by
  calc traceNorm (∑ s, ((weight p s : ℝ) : ℂ) • (ρ s - σ s))
      ≤ ∑ s, traceNorm (((weight p s : ℝ) : ℂ) • (ρ s - σ s)) :=
        traceNorm_sum_le_sum_traceNorm _ _
    _ ≤ ∑ s, weight p s * traceNorm (ρ s - σ s) :=
        Finset.sum_le_sum fun s _ => traceNorm_real_smul_le (weight_nonneg hp s) _
    _ ≤ 2 * (1 - (1 - p) ^ Fintype.card ι) :=
        sum_weight_mul_le hp (fun s => traceNorm (ρ s - σ s))
          (fun s => traceNorm_sub_le_two (hρ s).1 (hρ s).2 (hσ s).1 (hσ s).2)
          (by simp [hu])

/-- The distance bound for any process and any three channels: with `C₀` in common, the two
mixtures `(1-p) C₀ + p C₁` and `(1-p) C₀ + p C₂` in every slot give outputs within trace distance
`1 - (1-p)^q`. -/
theorem distance_mix {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι]
    (P : QueryProcess n O ι) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (C₀ C₁ C₂ : Channel n n) :
    normalizedTraceDistance (P.out fun _ => (1 - p) • C₀.map + p • C₁.map)
        (P.out fun _ => (1 - p) • C₀.map + p • C₂.map) ≤ 1 - (1 - p) ^ Fintype.card ι := by
  rw [normalizedTraceDistance_eq, traceNormDistance_eq_traceNorm_sub,
    multilinear_expand P.out p C₀.map C₁.map, multilinear_expand P.out p C₀.map C₂.map,
    ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  have h := traceNorm_weighted_le hp
    (fun s => P.out (s.piecewise (fun _ => C₀.map) (fun _ => C₁.map)))
    (fun s => P.out (s.piecewise (fun _ => C₀.map) (fun _ => C₂.map)))
    (fun s => out_piecewise P s C₀ C₁) (fun s => out_piecewise P s C₀ C₂)
    (by simp only [Finset.piecewise_univ])
  refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num)) (le_of_eq ?_)
  ring

/-- `0 ≤ Tr(ρE) ≤ 1` for a state `ρ` and an effect `0 ≤ E ≤ 1`. -/
theorem effect_bounds {O : Type} [Fintype O] [DecidableEq O] (E : Matrix O O ℂ)
    (hE0 : E.PosSemidef) (hE1 : E ≤ 1) {ρ : Matrix O O ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    0 ≤ (ρ * E).trace.re ∧ (ρ * E).trace.re ≤ 1 := by
  have h := POVM.prob_eq_trace_re (POVM.binaryOfEffect E hE0 hE1) (⟨ρ, hρ, hρ1⟩ : State O) true
  have h1 := POVM.prob_le_one (POVM.binaryOfEffect E hE0 hE1) (⟨ρ, hρ, hρ1⟩ : State O) true
  have e : ((⟨ρ, hρ, hρ1⟩ : State O).matrix *
      (POVM.binaryOfEffect E hE0 hE1).effects true).trace.re = (ρ * E).trace.re := rfl
  rw [e] at h
  constructor
  · rw [← h]
    exact NNReal.coe_nonneg _
  · rw [← h]
    exact h1

/-- The acceptance gap of an effect for the two mixtures of `distance_mix`. -/
theorem effect_gap_mix {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [DecidableEq ι]
    (P : QueryProcess n O ι) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (C₀ C₁ C₂ : Channel n n)
    (E : Matrix O O ℂ) (hE0 : E.PosSemidef) (hE1 : E ≤ 1) :
    ((P.out fun _ => (1 - p) • C₀.map + p • C₁.map) * E).trace.re -
      ((P.out fun _ => (1 - p) • C₀.map + p • C₂.map) * E).trace.re ≤
        1 - (1 - p) ^ Fintype.card ι := by
  have key : ∀ ρ : Finset ι → Matrix O O ℂ,
      ((∑ s, ((weight p s : ℝ) : ℂ) • ρ s) * E).trace.re =
        ∑ s, weight p s * (ρ s * E).trace.re := by
    intro ρ
    simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
  rw [multilinear_expand P.out p C₀.map C₁.map, multilinear_expand P.out p C₀.map C₂.map, key,
    key, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have h := sum_weight_mul_le hp
    (fun s => (P.out (s.piecewise (fun _ => C₀.map) (fun _ => C₁.map)) * E).trace.re -
      (P.out (s.piecewise (fun _ => C₀.map) (fun _ => C₂.map)) * E).trace.re) (c := 1)
    (fun s => by
      obtain ⟨h1, h2⟩ := out_piecewise P s C₀ C₁
      obtain ⟨h3, h4⟩ := out_piecewise P s C₀ C₂
      have b1 := effect_bounds E hE0 hE1 h1 h2
      have b2 := effect_bounds E hE0 hE1 h3 h4
      linarith [b1.2, b2.1])
    (by simp only [Finset.piecewise_univ, sub_self])
  rw [one_mul] at h
  exact h

end ProcessBoundAux

/-- **Theorem 3, lower bound with switches.**  For every `q`-call process, the outputs for the
fixed-basis device and the depolarizing device are within trace distance `1 - (1-p)^q`. -/
theorem process_distance [Nontrivial n] {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι]
    (P : QueryProcess n O ι) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix.unitaryGroup n ℂ) :
    normalizedTraceDistance (P.out fun _ => promiseDephasing p (U : Matrix n n ℂ))
        (P.out fun _ => promiseDepolarizing p) ≤ 1 - (1 - p) ^ Fintype.card ι := by
  classical
  have h := ProcessBoundAux.distance_mix P hp (Channel.idChannel n) (dephasingChannel U)
    (twirledDephasingChannel (n := n))
  rw [ProcessBoundAux.idChannel_map, dephasingChannel_map, twirledDephasingChannel_map] at h
  exact h

theorem one_sub_one_sub_pow_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (q : ℕ) :
    1 - (1 - p) ^ q ≤ p * q := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith [hp.2]) q
  have e1 : (1 : ℝ) + -p = 1 - p := by ring
  have e2 : (1 : ℝ) + (q : ℝ) * -p = 1 - p * q := by ring
  rw [e1, e2] at h
  linarith

/-- **Theorem 3, `Ω(1/p)` even with switches.**  If a `q`-call process followed by a two-outcome
measurement (effect `E` = "report dephasing") is correct with probability at least `2/3` on a
fixed-basis device and on the depolarizing device, then `q ≥ 1/(3p)`. -/
theorem switch_lower_bound [Nontrivial n] {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι]
    (P : QueryProcess n O ι) (E : Matrix O O ℂ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Matrix.unitaryGroup n ℂ)
    (hdeph : 2 / 3 ≤ ((P.out fun _ => promiseDephasing p (U : Matrix n n ℂ)) * E).trace.re)
    (hdepol : ((P.out fun _ => promiseDepolarizing p) * E).trace.re ≤ 1 / 3) :
    1 / (3 * p) ≤ Fintype.card ι := by
  classical
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  have hgap : ((P.out fun _ => promiseDephasing p (U : Matrix n n ℂ)) * E).trace.re -
      ((P.out fun _ => promiseDepolarizing p) * E).trace.re ≤
        1 - (1 - p) ^ Fintype.card ι := by
    have h := ProcessBoundAux.effect_gap_mix P hp (Channel.idChannel n) (dephasingChannel U)
      (twirledDephasingChannel (n := n)) E (Matrix.nonneg_iff_posSemidef.mp hE0) hE1
    rw [ProcessBoundAux.idChannel_map, dephasingChannel_map, twirledDephasingChannel_map] at h
    exact h
  have hb := one_sub_one_sub_pow_le hp (Fintype.card ι)
  have h3 : (1 : ℝ) ≤ 3 * (p * Fintype.card ι) := by linarith
  have e : (Fintype.card ι : ℝ) * (3 * p) = 3 * (p * Fintype.card ι) := by ring
  rw [div_le_iff₀ (by positivity), e]
  exact h3

/-! ### One trial of the switch test is a `2m`-call process -/

namespace ProcessBoundAux

theorem crossBlock_add_left (Φ₁ Φ₂ Ψ : MatrixMap n n) (Y : Matrix n n ℂ) :
    crossBlock (Φ₁ + Φ₂) Ψ Y = crossBlock Φ₁ Ψ Y + crossBlock Φ₂ Ψ Y := by
  ext a b
  simp only [crossBlock, Matrix.of_apply, Matrix.add_apply, LinearMap.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem crossBlock_add_right (Φ Ψ₁ Ψ₂ : MatrixMap n n) (Y : Matrix n n ℂ) :
    crossBlock Φ (Ψ₁ + Ψ₂) Y = crossBlock Φ Ψ₁ Y + crossBlock Φ Ψ₂ Y := by
  ext a b
  simp only [crossBlock, Matrix.of_apply, Matrix.add_apply, LinearMap.add_apply, mul_add,
    add_mul, Finset.sum_add_distrib]

theorem crossBlock_smul_left (z : ℂ) (Φ Ψ : MatrixMap n n) (Y : Matrix n n ℂ) :
    crossBlock (z • Φ) Ψ Y = z • crossBlock Φ Ψ Y := by
  ext a b
  simp only [crossBlock, Matrix.of_apply, Matrix.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem crossBlock_smul_right (z : ℂ) (Φ Ψ : MatrixMap n n) (Y : Matrix n n ℂ) :
    crossBlock Φ (z • Ψ) Y = z • crossBlock Φ Ψ Y := by
  ext a b
  simp only [crossBlock, Matrix.of_apply, Matrix.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem fullSwitchOf_add_left (Φ₁ Φ₂ Ψ : MatrixMap n n) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    fullSwitchOf (Φ₁ + Φ₂) Ψ X = fullSwitchOf Φ₁ Ψ X + fullSwitchOf Φ₂ Ψ X := by
  simp only [fullSwitchOf, Matrix.fromBlocks_add, crossBlock_add_left, crossBlock_add_right,
    LinearMap.add_apply, map_add]

theorem fullSwitchOf_add_right (Φ Ψ₁ Ψ₂ : MatrixMap n n) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    fullSwitchOf Φ (Ψ₁ + Ψ₂) X = fullSwitchOf Φ Ψ₁ X + fullSwitchOf Φ Ψ₂ X := by
  simp only [fullSwitchOf, Matrix.fromBlocks_add, crossBlock_add_left, crossBlock_add_right,
    LinearMap.add_apply, map_add]

theorem fullSwitchOf_smul_left (z : ℂ) (Φ Ψ : MatrixMap n n) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    fullSwitchOf (z • Φ) Ψ X = z • fullSwitchOf Φ Ψ X := by
  simp only [fullSwitchOf, Matrix.fromBlocks_smul, crossBlock_smul_left, crossBlock_smul_right,
    LinearMap.smul_apply, map_smul]

theorem fullSwitchOf_smul_right (z : ℂ) (Φ Ψ : MatrixMap n n) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    fullSwitchOf Φ (z • Ψ) X = z • fullSwitchOf Φ Ψ X := by
  simp only [fullSwitchOf, Matrix.fromBlocks_smul, crossBlock_smul_left, crossBlock_smul_right,
    LinearMap.smul_apply, map_smul]

end ProcessBoundAux

/-- The switch with control `|+⟩` and target `I/d`, as a bilinear function of the two channels. -/
def switchBilinear [Nonempty n] :
    MatrixMap n n →ₗ[ℂ] MatrixMap n n →ₗ[ℂ] Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  LinearMap.mk₂ ℂ (fun Φ Ψ => fullSwitchOf Φ Ψ (plusTarget (mixedState (n := n)).matrix))
    (by intro Φ₁ Φ₂ Ψ; exact ProcessBoundAux.fullSwitchOf_add_left Φ₁ Φ₂ Ψ _)
    (by intro z Φ Ψ; exact ProcessBoundAux.fullSwitchOf_smul_left z Φ Ψ _)
    (by intro Φ Ψ₁ Ψ₂; exact ProcessBoundAux.fullSwitchOf_add_right Φ Ψ₁ Ψ₂ _)
    (by intro z Φ Ψ; exact ProcessBoundAux.fullSwitchOf_smul_right z Φ Ψ _)

namespace ProcessBoundAux

/-- Evaluation of the trial process: the switch of the two composed blocks. -/
theorem blockOut_apply [Nonempty n] (m : ℕ) (v : Fin m ⊕ Fin m → MatrixMap n n) :
    (TensorProduct.lift switchBilinear).compMultilinearMap
        ((MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n)).domCoprod
          (MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n))) v =
      fullSwitchOf (List.ofFn fun i => v (Sum.inl i)).prod
        (List.ofFn fun i => v (Sum.inr i)).prod (plusTarget (mixedState (n := n)).matrix) := by
  rw [LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul,
    MultilinearMap.mkPiAlgebraFin_apply, MultilinearMap.mkPiAlgebraFin_apply]
  rfl

/-- A composition of channels is a channel. -/
theorem exists_channel_ofFn_prod : ∀ (m : ℕ) (Φ : Fin m → Channel n n),
    ∃ C : Channel n n, C.map = (List.ofFn fun i => (Φ i).map).prod
  | 0, _ => ⟨Channel.idChannel n, by rw [idChannel_map, List.ofFn_zero, List.prod_nil]; rfl⟩
  | m + 1, Φ => by
    obtain ⟨C, hC⟩ := exists_channel_ofFn_prod m (fun i => Φ i.succ)
    refine ⟨(Φ 0).comp C, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, ← hC]
    rfl

/-- A complete Kraus family of a channel. -/
theorem exists_kraus_complete (C : Channel n n) :
    ∃ K : n × n → Matrix n n ℂ, C.map = MatrixMap.ofKraus K ∧ ∑ k, (K k)ᴴ * K k = 1 := by
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus_of_choi_psd C.map C.completelyPositive
  refine ⟨K, hK, ?_⟩
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact C.tracePreserving
  have h := MatrixMap.krausAdjoint_one_of_tracePreserving K hTP
  rw [MatrixMap.krausAdjoint] at h
  simpa only [Matrix.mul_one] using h

/-- The switch of two channels with control `|+⟩` and target `I/d` is a state. -/
theorem switch_channels_state [Nonempty n] (C₁ C₂ : Channel n n) :
    (fullSwitchOf C₁.map C₂.map (plusTarget (mixedState (n := n)).matrix)).PosSemidef ∧
      (fullSwitchOf C₁.map C₂.map (plusTarget (mixedState (n := n)).matrix)).trace = 1 := by
  obtain ⟨K₁, hK₁, hc₁⟩ := exists_kraus_complete C₁
  obtain ⟨K₂, hK₂, hc₂⟩ := exists_kraus_complete C₂
  rw [hK₁, hK₂, ← fullSwitch_eq_fullSwitchOf, ← switchOutput_eq_fullSwitch]
  exact ⟨(switchedState K₁ K₂ hc₁ hc₂ mixedState).pos,
    (switchedState K₁ K₂ hc₁ hc₂ mixedState).trace_eq_one⟩

theorem blockOut_channels [Nonempty n] (m : ℕ) (Φ : Fin m ⊕ Fin m → Channel n n) :
    ((TensorProduct.lift switchBilinear).compMultilinearMap
        ((MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n)).domCoprod
          (MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n))) fun k => (Φ k).map).PosSemidef ∧
      ((TensorProduct.lift switchBilinear).compMultilinearMap
        ((MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n)).domCoprod
          (MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n))) fun k => (Φ k).map).trace = 1 := by
  rw [blockOut_apply]
  obtain ⟨C₁, h₁⟩ := exists_channel_ofFn_prod m fun i => Φ (Sum.inl i)
  obtain ⟨C₂, h₂⟩ := exists_channel_ofFn_prod m fun i => Φ (Sum.inr i)
  rw [← h₁, ← h₂]
  exact switch_channels_state C₁ C₂

end ProcessBoundAux

/-- One trial of the switch test: the first block composes the channels in slots `inl k`, the
second those in slots `inr k`, and the two blocks are switched with control `|+⟩`, target `I/d`. -/
def blockTrialProcess [Nonempty n] (m : ℕ) : QueryProcess n (n ⊕ n) (Fin m ⊕ Fin m) where
  out := (TensorProduct.lift switchBilinear).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n)).domCoprod
      (MultilinearMap.mkPiAlgebraFin ℂ m (MatrixMap n n)))
  out_posSemidef := by intro Φ; exact (ProcessBoundAux.blockOut_channels m Φ).1
  out_trace := by intro Φ; exact (ProcessBoundAux.blockOut_channels m Φ).2

/-- On a device with Kraus operators `K` in every slot, the trial process outputs the switch of
two blocks of `m` calls (as in `Indefinite.BlockTest`). -/
theorem blockTrialProcess_out [Nonempty n] {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (m : ℕ) :
    (blockTrialProcess m).out (fun _ => MatrixMap.ofKraus K) =
      switchOutput (blockKraus K m) (blockKraus K m) (mixedState (n := n)).matrix := by
  refine (ProcessBoundAux.blockOut_apply m _).trans ?_
  simp only [List.ofFn_const, List.prod_replicate]
  rw [← ofKraus_blockKraus, ← fullSwitch_eq_fullSwitchOf, ← switchOutput_eq_fullSwitch]

end
end Indefinite
