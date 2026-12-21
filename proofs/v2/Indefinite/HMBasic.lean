import Indefinite.OrdinaryCircuit
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Lemma 7 blueprint, part 0: notation for the hidden-measurement analysis

Conventions of Section 5.3 (`sec:recording`) and Appendix H (`app:haar`) of the paper.

* `Hid d = (Fin d → Fin d) × (Fin d → Fin d)` holds the hidden registers `X_l, Y_l` for every
  label `l : Fin d`.  A tensor "with label set `S`" keeps the registers of the labels outside `S`
  at the value `0` (padding).  This keeps all tensors in one type while `S` grows.
* `Ten d M`: tensors on the hidden registers, the query register `Q = Fin d` and a memory `M`.
* `gam S w U` is the evaluation of eq. (noise-eval),
  `(Γ_S w)(U) = d^{|S|} Σ_{x,y} w_{x,y} Π_{i∈S} U_{x_i i} conj(U_{y_i i})`.
* `IsTL S w`: `w` is supported on `S` and annihilated by every contraction `⟨Φ|_{X_i Y_j}`
  (`i, j ∈ S`), the traceless or no-EPR subspace; `IsQTL` adds the Bell tests `⟨Φ|_{Q X_i}`.
* `pj U j` applies the column projector `P_j = |u_j⟩⟨u_j|` to the query register.
* `l2sq`, `l2`, `l2inner`: the `L²` structure of functions of a Haar unitary.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder

namespace Indefinite.HM

noncomputable section

/-- Hidden registers `X_l` (first component) and `Y_l` (second component), `l : Fin d`. -/
abbrev Hid (d : ℕ) := (Fin d → Fin d) × (Fin d → Fin d)

/-- Index of a tensor: hidden registers, then the circuit registers `Q × M`. -/
abbrev Idx (d : ℕ) (M : Type) := Hid d × (Fin d × M)

/-- Tensors on the hidden registers, the query register and a memory `M`. -/
abbrev Ten (d : ℕ) (M : Type) [Fintype M] := EuclideanSpace ℂ (Idx d M)

/-- Circuit vectors (query register and memory). -/
abbrev Vis (d : ℕ) (M : Type) [Fintype M] := EuclideanSpace ℂ (Fin d × M)

/-- The unitary group `U(d)`. -/
abbrev UG (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

/-- The Haar probability measure on `U(d)`. -/
abbrev haar (d : ℕ) [NeZero d] : Measure (UG d) := unitaryHaarMeasure (a := Fin d)

/-- Smallness hypothesis `10⁴ (k+1)² ≤ d` used throughout ("`q²/d` sufficiently small"). -/
def Small (d k : ℕ) : Prop := 10000 * (k + 1) ^ 2 ≤ d

variable {d : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]

/-- Matrix action on Euclidean vectors. -/
def mact {m n : Type} [Fintype n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ m :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)

/-- The hidden index `z` keeps every register outside `S` at `0`. -/
def Good (S : Finset (Fin d)) (z : Hid d) : Prop :=
  ∀ l : Fin d, l ∉ S → z.1 l = 0 ∧ z.2 l = 0

/-- Coordinate functional. -/
abbrev coord (z : Idx d M) : Ten d M →ₗ[ℂ] ℂ := EuclideanSpace.projₗ z

/-- The (unnormalized) contraction of `X_i` with `Y_j`, read at the remaining indices of `z`. -/
def contrF (i j : Fin d) (z : Idx d M) : Ten d M →ₗ[ℂ] ℂ :=
  ∑ a : Fin d, coord ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2)

/-- The (unnormalized) Bell test contracting `X_i` with the query register `Q`. -/
def contrQF (i : Fin d) (z : Idx d M) : Ten d M →ₗ[ℂ] ℂ :=
  ∑ a : Fin d, coord ((Function.update z.1.1 i a, z.1.2), (a, z.2.2))

/-- Tensors supported on the label set `S`. -/
def suppSub (S : Finset (Fin d)) : Submodule ℂ (Ten d M) :=
  ⨅ (z : Idx d M) (_ : ¬ Good S z.1), LinearMap.ker (coord z)

/-- The traceless (no-EPR) subspace for the label set `S`. -/
def tlSub (S : Finset (Fin d)) : Submodule ℂ (Ten d M) :=
  suppSub S ⊓
    ⨅ (i : Fin d) (_ : i ∈ S) (j : Fin d) (_ : j ∈ S) (z : Idx d M), LinearMap.ker (contrF i j z)

/-- `w` is traceless for the label set `S`. -/
def IsTL (S : Finset (Fin d)) (w : Ten d M) : Prop := w ∈ tlSub (M := M) S

/-- Traceless and annihilated by every Bell test `⟨Φ|_{Q X_i}`, `i ∈ S`. -/
def IsQTL (S : Finset (Fin d)) (w : Ten d M) : Prop :=
  IsTL S w ∧ ∀ i ∈ S, ∀ z : Idx d M, contrQF i z w = 0

/-- The evaluation `Γ_S` of eq. (noise-eval). -/
def gam (S : Finset (Fin d)) (w : Ten d M) (U : UG d) : Vis d M :=
  WithLp.toLp 2 (fun c => (d : ℂ) ^ S.card * ∑ z : Hid d, w (z, c) *
    ∏ l ∈ S, ((U : Matrix (Fin d) (Fin d) ℂ) (z.1 l) l *
      star ((U : Matrix (Fin d) (Fin d) ℂ) (z.2 l) l)))

/-- `P_j ⊗ 1_M` for the column projector `P_j = |u_j⟩⟨u_j|`. -/
def colProj (U : UG d) (j : Fin d) : Matrix (Fin d × M) (Fin d × M) ℂ :=
  Matrix.kronecker (ICO.SwitchObservable.basisProjection (U : Matrix (Fin d) (Fin d) ℂ) j)
    (1 : Matrix M M ℂ)

/-- The column projector acting on circuit vectors. -/
def pj (U : UG d) (j : Fin d) (v : Vis d M) : Vis d M := mact (colProj U j) v

/-- Squared `L²` norm over the Haar measure. -/
def l2sq {E : Type} [NormedAddCommGroup E] (f : UG d → E) : ℝ := ∫ U, ‖f U‖ ^ 2 ∂haar d

/-- `L²` norm over the Haar measure. -/
def l2 {E : Type} [NormedAddCommGroup E] (f : UG d → E) : ℝ := Real.sqrt (l2sq f)

/-- `L²` inner product over the Haar measure. -/
def l2inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f g : UG d → E) : ℂ :=
  ∫ U, inner ℂ (f U) (g U) ∂haar d

/-- `f` depends only on the columns in `S`. -/
def DependsOn {X : Type} (S : Finset (Fin d)) (f : UG d → X) : Prop :=
  ∀ U V : UG d, (∀ l ∈ S, ∀ a : Fin d,
    (U : Matrix (Fin d) (Fin d) ℂ) a l = (V : Matrix (Fin d) (Fin d) ℂ) a l) → f U = f V

/-- `|v⟩⟨v|`. -/
def rankOneV {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι) : CMatrix ι :=
  fun a b => v a * star (v b)

/-- The reduced state `Tr_hidden |w⟩⟨w|` on the circuit registers. -/
def hidTrace (w : Ten d M) : CMatrix (Fin d × M) :=
  fun c c' => ∑ z : Hid d, w (z, c) * star (w (z, c'))

/-- `(Ω ⊗ id)(X) = (I/d) ⊗ Tr_Q X`, the depolarizing channel on the query register. -/
def omegaQ (X : CMatrix (Fin d × M)) : CMatrix (Fin d × M) :=
  fun c c' => if c.1 = c'.1 then (d : ℂ)⁻¹ * ∑ a : Fin d, X (a, c.2) (a, c'.2) else 0

/-- `(1_hidden ⊗ V)`: a circuit operation acting on a tensor. -/
def visAct {M' : Type} [Fintype M'] (V : Matrix (Fin d × M') (Fin d × M) ℂ) (w : Ten d M) :
    Ten d M' :=
  WithLp.toLp 2 (fun z => ∑ c : Fin d × M, V z.2 c * w (z.1, c))

/-- The tensor with no labels holding the circuit vector `ψ`. -/
def embed0 (ψ : Vis d M) : Ten d M :=
  WithLp.toLp 2 (fun z => if z.1 = ((fun _ => 0), (fun _ => 0)) then ψ z.2 else 0)

/-! ### Helper lemmas -/

omit [NeZero d] [DecidableEq M] in
private lemma coord_apply (z : Idx d M) (w : Ten d M) : coord z w = w z := rfl

omit [NeZero d] [DecidableEq M] in
private lemma contrF_apply (i j : Fin d) (z : Idx d M) (w : Ten d M) :
    contrF i j z w =
      ∑ a : Fin d, w ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2) := by
  unfold contrF
  rw [LinearMap.sum_apply]
  rfl

private lemma mact_mact {m n p : Type} [Fintype n] [Fintype p] (A : Matrix m n ℂ)
    (B : Matrix n p ℂ) (v : EuclideanSpace ℂ p) : mact A (mact B v) = mact (A * B) v := by
  simp only [mact, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

private lemma mact_one {n : Type} [Fintype n] [DecidableEq n] (v : EuclideanSpace ℂ n) :
    mact (1 : Matrix n n ℂ) v = v := by
  simp only [mact, Matrix.one_mulVec, WithLp.toLp_ofLp]

private lemma mact_zero {m n : Type} [Fintype n] (v : EuclideanSpace ℂ n) :
    mact (0 : Matrix m n ℂ) v = 0 := by
  simp only [mact, Matrix.zero_mulVec, WithLp.toLp_zero]

private lemma mact_sum {m n ι : Type} [Fintype n] (s : Finset ι) (A : ι → Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) : mact (∑ j ∈ s, A j) v = ∑ j ∈ s, mact (A j) v := by
  refine PiLp.ext fun i => ?_
  simp only [mact, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec,
    dotProduct, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma inner_mact_left {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) (v' : EuclideanSpace ℂ m) :
    inner ℂ (mact A v) v' = inner ℂ v (mact Aᴴ v') := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [mact, WithLp.ofLp_toLp]
  rw [Matrix.star_mulVec, _root_.dotProduct_comm (WithLp.ofLp v'), ← Matrix.dotProduct_mulVec,
    _root_.dotProduct_comm]

private lemma norm_mact_of_isometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (v : EuclideanSpace ℂ n) : ‖mact V v‖ = ‖v‖ := by
  have h : ‖mact V v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_mact_left,
      mact_mact, hV, mact_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

private lemma sum_kron {ι l m n p : Type} (s : Finset ι) (A : ι → Matrix l m ℂ)
    (B : Matrix n p ℂ) :
    ∑ j ∈ s, Matrix.kroneckerMap (· * ·) (A j) B =
      Matrix.kroneckerMap (· * ·) (∑ j ∈ s, A j) B := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

omit [NeZero d] in
private lemma unitary_left (U : UG d) :
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  rwa [Matrix.star_eq_conjTranspose] at h

omit [NeZero d] in
private lemma unitary_right (U : UG d) :
    (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp U.2
  rwa [Matrix.star_eq_conjTranspose] at h

omit [NeZero d] [Fintype M] in
private lemma colProj_conjTranspose (U : UG d) (j : Fin d) :
    (colProj (M := M) U j)ᴴ = colProj U j := by
  simp only [colProj, Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, ICO.SwitchObservable.basisProjection_hermitian,
    Matrix.conjTranspose_one]

omit [NeZero d] in
private lemma colProj_mul (U : UG d) (i j : Fin d) :
    colProj (M := M) U i * colProj U j = if i = j then colProj U j else 0 := by
  simp only [colProj, Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, ICO.SwitchObservable.basisProjection_mul _ (unitary_left U),
    Matrix.mul_one]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h]
    exact Matrix.zero_kronecker _

omit [NeZero d] [Fintype M] in
private lemma sum_colProj (U : UG d) : ∑ j : Fin d, colProj (M := M) U j = 1 := by
  simp only [colProj, Matrix.kronecker]
  rw [sum_kron, ICO.SwitchObservable.basisProjection_complete _ (unitary_right U),
    Matrix.one_kronecker_one]

omit [NeZero d] in
private lemma inner_pj_left_aux (U : UG d) (j : Fin d) (v v' : Vis d M) :
    inner ℂ (pj U j v) v' = inner ℂ v (pj U j v') := by
  unfold pj
  rw [inner_mact_left, colProj_conjTranspose]

omit [NeZero d] in
private lemma pj_pj_aux (U : UG d) (i j : Fin d) (v : Vis d M) :
    pj U i (pj U j v) = if i = j then pj U j v else 0 := by
  unfold pj
  rw [mact_mact, colProj_mul]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mact_zero]

/-- The matrix `c, z ↦ w (z, c)`, so that `hidTrace w = W Wᴴ`. -/
private def wmat (w : Ten d M) : Matrix (Fin d × M) (Hid d) ℂ := fun c z => w (z, c)

omit [NeZero d] [DecidableEq M] in
private lemma hidTrace_eq_wmat (w : Ten d M) : hidTrace w = wmat w * (wmat w)ᴴ := by
  refine Matrix.ext fun c c' => ?_
  simp only [hidTrace, wmat, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [NeZero d] [DecidableEq M] in
private lemma wmat_visAct {M' : Type} [Fintype M'] [DecidableEq M']
    (V : Matrix (Fin d × M') (Fin d × M) ℂ) (w : Ten d M) :
    wmat (visAct V w) = V * wmat w := by
  refine Matrix.ext fun c z => ?_
  simp only [wmat, visAct, PiLp.toLp_apply, Matrix.mul_apply]

/-! ### Basic facts -/

/-- The column projectors form a projective measurement: `Σ_j ‖P_j v‖² = ‖v‖²`. -/
theorem sum_norm_pj_sq (U : UG d) (v : Vis d M) :
    ∑ j : Fin d, ‖pj U j v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ∀ j, ‖pj U j v‖ ^ 2 = RCLike.re (inner ℂ v (pj U j v)) := by
    intro j
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (pj U j v), inner_pj_left_aux, pj_pj_aux, if_pos rfl]
  have h2 : ∑ j, pj U j v = v := by
    simp only [pj]
    rw [← mact_sum, sum_colProj, mact_one]
  calc ∑ j : Fin d, ‖pj U j v‖ ^ 2 = ∑ j : Fin d, RCLike.re (inner ℂ v (pj U j v)) :=
        Finset.sum_congr rfl fun j _ => h1 j
    _ = RCLike.re (inner ℂ v (∑ j : Fin d, pj U j v)) := by rw [inner_sum, map_sum]
    _ = ‖v‖ ^ 2 := by rw [h2, inner_self_eq_norm_sq]

/-- `P_j` is self-adjoint. -/
theorem inner_pj_left (U : UG d) (j : Fin d) (v v' : Vis d M) :
    inner ℂ (pj U j v) v' = inner ℂ v (pj U j v') := by
  exact inner_pj_left_aux U j v v'

/-- `P_j` is idempotent and the `P_j` are mutually orthogonal. -/
theorem pj_pj (U : UG d) (i j : Fin d) (v : Vis d M) :
    pj U i (pj U j v) = if i = j then pj U j v else 0 := by
  exact pj_pj_aux U i j v

/-- The evaluation is continuous in `U`. -/
theorem gam_continuous (S : Finset (Fin d)) (w : Ten d M) : Continuous (gam S w) := by
  have hU : ∀ a b : Fin d, Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) a b :=
    fun a b => continuous_subtype_val.matrix_elem a b
  unfold gam
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
  refine continuous_const.mul (continuous_finsetSum _ fun z _ => continuous_const.mul ?_)
  exact continuous_finsetProd _ fun l _ => (hU _ _).mul (hU _ _).star

/-- Circuit operations commute with the evaluation. -/
theorem gam_visAct {M' : Type} [Fintype M'] [DecidableEq M']
    (V : Matrix (Fin d × M') (Fin d × M) ℂ) (S : Finset (Fin d)) (w : Ten d M) (U : UG d) :
    gam S (visAct V w) U = mact V (gam S w U) := by
  refine PiLp.ext fun c => ?_
  simp only [gam, visAct, mact, PiLp.toLp_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Circuit operations preserve tracelessness. -/
theorem isTL_visAct {M' : Type} [Fintype M'] [DecidableEq M']
    (V : Matrix (Fin d × M') (Fin d × M) ℂ) (S : Finset (Fin d)) (w : Ten d M)
    (hw : IsTL S w) : IsTL S (visAct V w) := by
  simp only [IsTL, tlSub, suppSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    at hw ⊢
  obtain ⟨hs, hc⟩ := hw
  refine ⟨fun z hz => ?_, fun i hi j hj z => ?_⟩
  · show ∑ c, V z.2 c * w (z.1, c) = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    have h0 : w (z.1, c) = 0 := hs (z.1, c) hz
    rw [h0, mul_zero]
  · have h0 : ∀ c, ∑ a : Fin d,
        w ((Function.update z.1.1 i a, Function.update z.1.2 j a), c) = 0 := by
      intro c
      have h1 := hc i hi j hj (z.1, c)
      rw [contrF_apply] at h1
      exact h1
    rw [contrF_apply]
    calc ∑ a : Fin d, (visAct V w) ((Function.update z.1.1 i a, Function.update z.1.2 j a), z.2)
        = ∑ a : Fin d, ∑ c, V z.2 c *
            w ((Function.update z.1.1 i a, Function.update z.1.2 j a), c) := rfl
      _ = ∑ c, V z.2 c *
            ∑ a : Fin d, w ((Function.update z.1.1 i a, Function.update z.1.2 j a), c) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = 0 := by simp only [h0, mul_zero, Finset.sum_const_zero]

/-- Isometric circuit operations preserve norms of tensors and of circuit vectors. -/
theorem norm_visAct {M' : Type} [Fintype M'] [DecidableEq M']
    (V : Matrix (Fin d × M') (Fin d × M) ℂ) (hV : Vᴴ * V = 1) (w : Ten d M) :
    ‖visAct V w‖ = ‖w‖ ∧ ∀ v : Vis d M, ‖mact V v‖ = ‖v‖ := by
  have hm : ∀ v : Vis d M, ‖mact V v‖ = ‖v‖ := norm_mact_of_isometry V hV
  refine ⟨?_, hm⟩
  have key : ∀ {N : Type} [Fintype N] (u : Ten d N),
      ‖u‖ ^ 2 = ∑ h : Hid d, ‖(WithLp.toLp 2 (fun c => u (h, c)) : Vis d N)‖ ^ 2 := by
    intro N _ u
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  have h2 : ‖visAct V w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [key (visAct V w), key w]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← hm (WithLp.toLp 2 (fun c => w (h, c)))]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- The reduced state transforms covariantly. -/
theorem hidTrace_visAct {M' : Type} [Fintype M'] [DecidableEq M']
    (V : Matrix (Fin d × M') (Fin d × M) ℂ) (w : Ten d M) :
    hidTrace (visAct V w) = V * hidTrace w * Vᴴ := by
  rw [hidTrace_eq_wmat, hidTrace_eq_wmat, wmat_visAct, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- With no labels the evaluation is the stored circuit vector. -/
theorem gam_embed0 (ψ : Vis d M) (U : UG d) : gam ∅ (embed0 ψ) U = ψ := by
  refine PiLp.ext fun c => ?_
  simp only [gam, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, mul_one,
    PiLp.toLp_apply]
  rw [Finset.sum_eq_single (((fun _ => (0 : Fin d)), (fun _ => (0 : Fin d))) : Hid d)]
  · simp [embed0]
  · intro z _ hz
    simp [embed0, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The empty tensor is traceless and has the norm of `ψ`. -/
theorem embed0_isTL (ψ : Vis d M) : IsTL ∅ (embed0 ψ) ∧ ‖embed0 ψ‖ = ‖ψ‖ := by
  refine ⟨?_, ?_⟩
  · simp only [IsTL, tlSub, suppSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    refine ⟨fun z hz => ?_, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    show (if z.1 = ((fun _ => (0 : Fin d)), (fun _ => (0 : Fin d))) then ψ z.2 else 0) = 0
    rw [if_neg]
    intro h
    apply hz
    intro l _
    rw [h]
    exact ⟨rfl, rfl⟩
  · have h : ‖embed0 ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Finset.sum_eq_single (((fun _ => (0 : Fin d)), (fun _ => (0 : Fin d))) : Hid d)]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp [embed0]
      · intro z _ hz
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [embed0, hz]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The reduced state of the empty tensor. -/
theorem hidTrace_embed0 (ψ : Vis d M) : hidTrace (embed0 ψ) = rankOneV ψ := by
  refine Matrix.ext fun c c' => ?_
  simp only [hidTrace, rankOneV, embed0, PiLp.toLp_apply]
  rw [Finset.sum_eq_single (((fun _ => (0 : Fin d)), (fun _ => (0 : Fin d))) : Hid d)]
  · simp
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

end Indefinite.HM
