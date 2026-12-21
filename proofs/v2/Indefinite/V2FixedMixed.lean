import Indefinite.V2Interface
import Indefinite.LCFamily1
import Indefinite.LCPauli
import Indefinite.LAppFixedBound
import Indefinite.TDMixedUnitary

/-!
# v2 Proposition 9: mixed-unitary and uniform-mixture fixed-error lower bounds (`V2FixedMixed`)

Proves that both boxes (`fixedBoxA` and `fixedBoxB`) of the fixed-error lower-bound family
(`LAppFixedScore`, `p = 1`, `r = 1`, no terminal rotations, hidden blocks of size `n + ⌈ρ n⌉`)
are finite convex mixtures of unitary conjugations (`TD.IsMixedUnitary`), and derives:

1. `fixedMembersMixed` (`V2.FixedMembersMixed fp`): mixed-unitary membership of both fixed-error
   boxes for every `fp : LApp.FixedParams`.
2. `fixed_mixed_lower_bound_padded` and `fixed_mixed_lower_bound` (`V2.FixedMixedTarget`):
   v2 Proposition 9 for every margin `μ > 0` (via `μ' = min μ (1/4)`), both on padded dimensions
   `6 * 2^k ≤ D` and at the exact dimension `D = 6 * 2^k`.
3. `fixed_uniform_lower_bound`: the `Ω_μ(4^k)` lower bound for every `μ > 0` and `6 * 2^k ≤ D`
   under the uniform-mixture-of-unitaries promise (`TD.uniformKraus U`, `TD.uniformKraus V` with
   common length `K`).

## Construction

At return and activation probability `1`, the branches `.fail u` and `.idle` vanish, so the box
acts as a two-path unitary swap on paths `0` and `1` (with independent random signs on `⊥` and
unused levels). Conditional on the hidden unitaries `X̂, Ẑ`, each contraction mean
`η · TC.block X̂` and `(TC.block Ẑ)ᴴ` is realized as the average of two unitaries
(`TD.contraction_eq_average_unitaries`), drawn with independent fair coins and combined with a
single shared `k`-qubit Pauli pad `P` on the outward path and `Pᵀ` on the returning path.
Matching the second moments against the branch Gram matrix (`TC.EnvBox.channel_eq_gram`) yields
an explicit finite uniform unitary-mixture realization.
-/

set_option autoImplicit false

namespace Indefinite.V2

namespace FixedMixedAux

noncomputable section

open Matrix QIT Indefinite Indefinite.LC Indefinite.LApp

section UniformGram

variable {ι α β E : Type} [Fintype ι] [Fintype α] [DecidableEq α] [Fintype β] [Fintype E]

def av (f : ι → ℂ) : ℂ := (Fintype.card ι : ℂ)⁻¹ * ∑ i, f i

theorem av_const [Nonempty ι] (c : ℂ) : av (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [av, hn]

theorem av_prod (f : ι × β → ℂ) :
    av f = av (fun i => av (fun j => f (i, j))) := by
  simp only [av, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, _root_.mul_inv_rev]
  ring

theorem av_smul (c : ℂ) (f : ι → ℂ) : av (fun i => c * f i) = c * av f := by
  rw [av, av, ← Finset.mul_sum]; ring

theorem av_mul (f : ι → ℂ) (c : ℂ) : av (fun i => f i * c) = av f * c := by
  rw [av, av, ← Finset.sum_mul]; ring

theorem av_sum (f : ι → β → ℂ) : av (fun i => ∑ j, f i j) = ∑ j, av (fun i => f i j) := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem av_star (f : ι → ℂ) : av (fun i => star (f i)) = star (av f) := by
  simp [av, star_sum, mul_comm]

/-- Certify a mixed-unitary channel from its branch Gram matrix using a finite uniform sample
space of unitaries formed as linear combinations of the branch operators. -/
theorem mixed_of_gram [Nonempty ι] (X : TC.EnvBox α β E)
    (F : β → ι → ℂ)
    (hu : ∀ i, (∑ b, F b i • X.B b) ∈ Matrix.unitaryGroup α ℂ)
    (hG : ∀ b c, X.B b ≠ 0 → X.B c ≠ 0 →
      X.gram b c = av (fun i => star (F b i) * F c i)) :
    TD.IsMixedUnitary (MatrixMap.ofKraus X.kraus) := by
  let w : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
  have hw (i : ι) : 0 ≤ w i := by unfold w; positivity
  have hw' : ∑ i, w i = 1 := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [w, hn]
  let U : ι → Matrix.unitaryGroup α ℂ := fun i => ⟨_, hu i⟩
  let Y : TC.EnvBox α β ι :=
    ⟨X.B, fun b i => (Real.sqrt (w i) : ℂ) * F b i⟩
  have hk : Y.kraus = TD.mixedUnitaryKraus w U := by
    funext i
    simp [TC.EnvBox.kraus, TD.mixedUnitaryKraus, Y, U, Finset.smul_sum, smul_smul]
  have hyg (b c : β) : Y.gram b c = av (fun i => star (F b i) * F c i) := by
    change ∑ i, star ((Real.sqrt (w i) : ℂ) * F b i) * ((Real.sqrt (w i) : ℂ) * F c i) = _
    rw [av, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Real.sqrt (w i) : ℂ) * (Real.sqrt (w i) : ℂ) = (Fintype.card ι : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
      simp [w]
    rw [star_mul, show star (Real.sqrt (w i) : ℂ) = _ from Complex.conj_ofReal _, ← hs]
    ring
  have heq : MatrixMap.ofKraus X.kraus = MatrixMap.ofKraus Y.kraus := by
    rw [TC.EnvBox.channel_eq_gram, TC.EnvBox.channel_eq_gram]
    apply LinearMap.ext
    intro ρ
    rw [TC.gramMap_apply, TC.gramMap_apply]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    change X.gram c b • (X.B b * ρ * (X.B c)ᴴ) = Y.gram c b • (X.B b * ρ * (X.B c)ᴴ)
    by_cases hb : X.B b = 0
    · simp [hb]
    by_cases hc : X.B c = 0
    · simp [hc]
    rw [hyg, hG c b hc hb]
  rw [heq, hk]
  exact (TD.isUnitaryMixture_mixedUnitaryKraus w U hw hw').isMixedUnitary

end UniformGram

section PauliMoments

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

theorem av_conj_sym (f g : ι → ℂ) :
    av (fun p => star (f p) * g p) = star (av (fun p => star (g p) * f p)) := by
  rw [← av_star]
  simp only [star_mul, star_star]

omit [DecidableEq n] in
theorem av_conj_mul (F : ι → CMatrix n) (z : ι → ℂ) (L R : CMatrix n) (a u : n) :
    av (fun p => star (z p) * (L * F p * R) a u) =
    (L * (Matrix.of fun x y => av (fun p => star (z p) * F p x y)) * R) a u := by
  simp only [av, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  ring

theorem sandwich_single (L R : CMatrix n) (a u x y : n) :
    (L * Matrix.single x y (1 : ℂ) * R) a u = L a x * R y u := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem cross_rotate (F : ι → CMatrix n)
    (h : ∀ x y z t, av (fun p => star (F p x y) * F p z t) =
      if x = z ∧ y = t then 1 else 0)
    (L R : CMatrix n) (x y a u : n) :
    av (fun p => star (F p x y) * (L * F p * R) a u) = L a x * R y u := by
  rw [av_conj_mul F (fun p => F p x y)]
  have e : (Matrix.of fun i j => av (fun p => star (F p x y) * F p i j)) =
      Matrix.single x y (1 : ℂ) := by
    ext i j
    simp only [Matrix.of_apply, h, Matrix.single_apply]
  rw [e, sandwich_single]

theorem rotate_rotate (F : ι → CMatrix n)
    (h : ∀ x y z t, av (fun p => star (F p x y) * F p z t) =
      if x = z ∧ y = t then 1 else 0)
    (L R : U n) (a u b v : n) :
    av (fun p => star (((L : CMatrix n) * F p * (R : CMatrix n)) a u) *
      ((L : CMatrix n) * F p * (R : CMatrix n)) b v) =
      if a = b ∧ u = v then 1 else 0 := by
  let A := (L : CMatrix n)
  let B := (R : CMatrix n)
  have hA : A * Aᴴ = 1 := by
    have he := Matrix.mem_unitaryGroup_iff.mp L.2
    rwa [Matrix.star_eq_conjTranspose] at he
  have hB : Bᴴ * B = 1 := by
    have he := Matrix.mem_unitaryGroup_iff'.mp R.2
    rwa [Matrix.star_eq_conjTranspose] at he
  rw [av_conj_mul F (fun p => (A * F p * B) a u) A B]
  have e : (Matrix.of fun i j => av (fun p => star ((A * F p * B) a u) * F p i j)) =
      Aᴴ * Matrix.single a u (1 : ℂ) * Bᴴ := by
    ext i j
    rw [Matrix.of_apply, av_conj_sym (fun p => (A * F p * B) a u) (fun p => F p i j),
      cross_rotate F h, sandwich_single]
    simp
  rw [e, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hA, Matrix.one_mul,
    Matrix.mul_assoc, hB, Matrix.mul_one]
  simp only [Matrix.single_apply]

def pad {k : ℕ} (P : PIdx k) : CMatrix (Bits k) :=
  (Real.sqrt (2 ^ k) : ℂ) • (pauli P)ᵀ

theorem pad_moment {k : ℕ} (x y z t : Bits k) :
    av (fun P : PIdx k => star (pad P x y) * pad P z t) =
      if x = z ∧ y = t then 1 else 0 := by
  have hs (P : PIdx k) : star (pauli P y x) = pauli P x y :=
    congrArg (fun M : CMatrix (Bits k) => M x y) (pauli_isHermitian P).eq
  have he (P : PIdx k) : star (pad P x y) * pad P z t =
      (2 ^ k : ℂ) * (pauli P x y * pauli P t z) := by
    have hr : (Real.sqrt (2 ^ k) : ℂ) * (Real.sqrt (2 ^ k) : ℂ) = (2 ^ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      simp
    simp only [pad, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, star_mul,
      hs, Complex.star_def, Complex.conj_ofReal]
    rw [← hr]; ring
  simp only [av, he, ← Finset.mul_sum, pauli_complete, card_pidx, Nat.cast_pow, Nat.cast_ofNat]
  split
  · rw [← mul_assoc, LCPauliAux.inv_pow4_mul_pow2, inv_mul_cancel₀ (LCPauliAux.pow2_ne_zero k)]
  · simp

end PauliMoments

section PathUnitaries

variable {k D : ℕ} (S : TC.Sectors k D)

def hop (x y : TC.Path) (A : CMatrix (Bits k)) : CMatrix (Fin D) :=
  S.coreOp (Matrix.single x y 1) 1 A

theorem hop_adj (x y : TC.Path) (A : CMatrix (Bits k)) :
    (hop S x y A)ᴴ = hop S y x Aᴴ := by
  simp [hop]

theorem hop_mul_same (x y z : TC.Path) (A B : CMatrix (Bits k)) :
    hop S x y A * hop S y z B = hop S x z (A * B) := by
  simp only [hop, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one]

theorem hop_mul_ne (x y z t : TC.Path) (A B : CMatrix (Bits k)) (h : y ≠ z) :
    hop S x y A * hop S z t B = 0 := by
  rw [hop, hop, TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ h,
    TC.Sectors.coreOp_zero_left]

theorem two_paths_unitary (P R : CMatrix (Bits k))
    (hP : P ∈ Matrix.unitaryGroup (Bits k) ℂ)
    (hR : R ∈ Matrix.unitaryGroup (Bits k) ℂ)
    (s t : ℂ) (hs : s * star s = 1) (ht : t * star t = 1) :
    hop S .one .zero P + hop S .zero .one R + s • S.pathProj .bot + t • S.unusedProj ∈
      Matrix.unitaryGroup (Fin D) ℂ := by
  have ha := Matrix.mem_unitaryGroup_iff.mp hP
  have hb := Matrix.mem_unitaryGroup_iff.mp hR
  rw [Matrix.star_eq_conjTranspose] at ha hb
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hbot : S.pathProj .bot = hop S .bot .bot 1 := rfl
  have hz (x y : TC.Path) (A : CMatrix (Bits k)) : hop S x y A * S.unusedProj = 0 :=
    S.coreOp_mul_unusedProj _ _ _
  have hz' (x y : TC.Path) (A : CMatrix (Bits k)) : S.unusedProj * hop S x y A = 0 :=
    S.unusedProj_mul_coreOp _ _ _
  have hzz : S.unusedProj * S.unusedProj = S.unusedProj := by simp
  simp only [hbot, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hop_adj,
    Matrix.conjTranspose_one, TC.Sectors.conjTranspose_unusedProj, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, show star s * s = 1 by rw [mul_comm, hs],
    show star t * t = 1 by rw [mul_comm, ht], hop_mul_same, ha, hb,
    hop_mul_ne S .one .zero .one .zero _ _ (by decide),
    hop_mul_ne S .one .zero .bot .bot _ _ (by decide),
    hop_mul_ne S .zero .one .zero .one _ _ (by decide),
    hop_mul_ne S .zero .one .bot .bot _ _ (by decide),
    hop_mul_ne S .bot .bot .zero .one _ _ (by decide),
    hop_mul_ne S .bot .bot .one .zero _ _ (by decide),
    hz, hz', hzz, mul_one, one_smul, smul_zero, add_zero, zero_add]
  rw [add_comm (hop S .one .one 1)]
  exact S.pathProj_three_add_unusedProj

theorem hop_sum (x y : TC.Path) (A : CMatrix (Bits k)) :
    (∑ j, ∑ v, A v j • hop S x y (Matrix.single v j 1)) = hop S x y A := by
  ext i l
  rcases S.lvl_or_unusedLvl i with ⟨p, h, a, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases S.lvl_or_unusedLvl l with ⟨q, g, b, rfl⟩ | ⟨q, rfl⟩ <;>
      simp [hop, Matrix.sum_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul,
        Matrix.one_apply]

theorem qubit_sum (x y : TC.Path) (A : CMatrix (Bits k)) :
    (∑ h : Fin 2, S.coreOp (Matrix.single x y 1) (Matrix.single h h 1) A) = hop S x y A := by
  rw [Fin.sum_univ_two, ← S.coreOp_add_mid]
  have he : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) + Matrix.single 1 1 1 =
      (1 : CMatrix (Fin 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [he]
  rfl

end PathUnitaries

section FixedCoins

abbrev Samples (k : ℕ) := (Bool × Bool) × PIdx k
abbrev Draw (k : ℕ) := (Bool × Bool) × Samples k

def phase (s : Bool) : ℂ := if s then -1 else 1

theorem phase_norm (s : Bool) : phase s * star (phase s) = 1 := by
  cases s <;> simp [phase]

variable {k : ℕ}

abbrev Gate (k : ℕ) := Bool → U (Bits k)

def outward (j v : Bits k) (l : Samples k) : ℂ := pad l.2 j v

def back (L R : Gate k) (u a : Bits k) (l : Samples k) : ℂ :=
  ((L l.1.1 : CMatrix (Bits k)) * pad l.2 * (R l.1.2 : CMatrix (Bits k))) a u

def coef (L R : Gate k) : Br1 k → Draw k → ℂ
  | .out j v, s => outward j v s.2
  | .ret u a, s => back L R u a s.2
  | .bot, s => phase s.1.1
  | .unused, s => phase s.1.2
  | _, _ => 0

def ip {ι : Type} [Fintype ι] (f g : ι → ℂ) : ℂ := av fun i => star (f i) * g i

theorem ip_sym {ι : Type} [Fintype ι] (f g : ι → ℂ) : ip f g = star (ip g f) :=
  av_conj_sym f g

theorem ip_lift (f g : Samples k → ℂ) :
    ip (fun s : Draw k => f s.2) (fun s => g s.2) = ip f g := by
  unfold ip
  rw [av_prod]
  dsimp only
  rw [av_const]

theorem ip_out (j v j' v' : Bits k) :
    ip (outward j v) (outward j' v') = if j = j' ∧ v = v' then 1 else 0 := by
  unfold ip outward
  rw [av_prod]
  dsimp only
  rw [av_const]
  exact pad_moment j v j' v'

theorem ip_ret (L R : Gate k) (u a u' a' : Bits k) :
    ip (back L R u a) (back L R u' a') = if u = u' ∧ a = a' then 1 else 0 := by
  unfold ip back
  rw [av_prod]
  dsimp only
  simp_rw [rotate_rotate pad pad_moment]
  rw [av_const]
  simp only [and_comm]

theorem av_bool (f : Bool → ℂ) : av f = (1 / 2 : ℂ) * (f true + f false) := by
  simp [av, add_comm]

theorem mean_entry (L : Gate k) (A : CMatrix (Bits k))
    (hL : (1 / 2 : ℂ) • ∑ s, (L s : CMatrix (Bits k)) = A) (a j : Bits k) :
    av (fun s => (L s : CMatrix (Bits k)) a j) = A a j := by
  rw [← hL]
  simp [av]

theorem ip_cross (L R : Gate k) (A B : CMatrix (Bits k))
    (hL : (1 / 2 : ℂ) • ∑ s, (L s : CMatrix (Bits k)) = A)
    (hR : (1 / 2 : ℂ) • ∑ s, (R s : CMatrix (Bits k)) = B) (j v u a : Bits k) :
    ip (outward j v) (back L R u a) = A a j * B v u := by
  unfold ip outward back
  rw [av_prod]
  simp_rw [cross_rotate pad pad_moment]
  rw [av_prod]
  simp_rw [av_smul]
  rw [av_mul, mean_entry L A hL, mean_entry R B hR]

def flagSign (i : Bool) (s : Draw k) : ℂ :=
  phase (if i then s.1.2 else s.1.1)

theorem ip_sign (i j : Bool) :
    ip (flagSign (k := k) i) (flagSign j) = if i = j then 1 else 0 := by
  unfold ip
  rw [av_prod]
  dsimp only [flagSign]
  simp_rw [av_const]
  rw [av_prod]
  dsimp only
  cases i <;> cases j <;> norm_num [av_bool, phase]

theorem ip_sign_live (i : Bool) (f : Samples k → ℂ) :
    ip (flagSign i) (fun s => f s.2) = 0 := by
  unfold ip
  rw [av_prod]
  dsimp only [flagSign]
  simp_rw [av_smul]
  rw [av_prod]
  dsimp only
  cases i
  · simp [av_bool, phase]; ring
  · simp [av_bool, phase]

theorem ip_live_sign (i : Bool) (f : Samples k → ℂ) :
    ip (fun s : Draw k => f s.2) (flagSign i) = 0 := by
  rw [ip_sym, ip_sign_live, star_zero]

theorem coeff_bot (L R : Gate k) : coef L R .bot = flagSign false := rfl
theorem coeff_unused (L R : Gate k) : coef L R .unused = flagSign true := rfl
theorem coeff_out (L R : Gate k) (j v : Bits k) :
    coef L R (.out j v) = fun s => outward j v s.2 := rfl
theorem coeff_ret (L R : Gate k) (u a : Bits k) :
    coef L R (.ret u a) = fun s => back L R u a s.2 := rfl

end FixedCoins

section Realization

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

def raw (S : TC.Sectors k D) (η : ℝ) (X Z : U (TC.Dat k ⊕ κ)) :
    TC.EnvBox (Fin D) (Br1 k) (Lab1 k κ) :=
  box1 S 1 η 1 X Z (1, 1)

theorem coef_gram (S : TC.Sectors k D) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : U (TC.Dat k ⊕ κ)) (L R : Gate k)
    (hL : (1 / 2 : ℂ) • ∑ s, (L s : CMatrix (Bits k)) = (η : ℂ) • TC.block X)
    (hR : (1 / 2 : ℂ) • ∑ s, (R s : CMatrix (Bits k)) = (TC.block Z)ᴴ)
    (b c : Br1 k) (hb : (raw S η X Z).B b ≠ 0) (hc : (raw S η X Z).B c ≠ 0) :
    (raw S η X Z).gram b c = ip (coef L R b) (coef L R c) := by
  have hcross (j v u a : TC.Dat k) :
      star (envP (κ := κ) η j v) ⬝ᵥ envC η X Z u a =
        ip (outward j v) (back L R u a) := by
    rw [inner_envP_envC hη.1, ip_cross L R _ _ hL hR]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
  have hrev (u a j v : TC.Dat k) :
      star (envC η X Z u a) ⬝ᵥ envP (κ := κ) η j v =
        ip (back L R u a) (outward j v) := by
    rw [ip_sym, ← hcross]
    simp [dotProduct, star_sum, mul_comm]
  rw [TC.EnvBox.gram_apply]
  cases b <;> cases c <;>
    simp only [raw, box1, Real.sqrt_one, sub_self, Real.sqrt_zero, Complex.ofReal_zero,
      mul_zero, zero_smul, ne_eq, not_true_eq_false] at hb hc ⊢ <;>
    try contradiction
  all_goals
    simp only [coeff_bot, coeff_unused, coeff_out, coeff_ret, ip_lift, ip_out, ip_ret,
      ip_sign, ip_sign_live, ip_live_sign, envP_orthonormal hη, envC_orthonormal hη, hcross,
      hrev]
  all_goals simp [envP, envC, coreVec]

theorem ret_raw (S : TC.Sectors k D) (η : ℝ) (X Z : U (TC.Dat k ⊕ κ))
    (u a : TC.Dat k) :
    (raw S η X Z).B (.ret u a) =
      (Real.sqrt (2 ^ k) : ℂ)⁻¹ • hop S .zero .one (Matrix.single a u 1) := by
  have hu (h : Fin 2) : ((Pair.get ((1, 1) : Pair (Bits k)) h) : CMatrix (Bits k)) = 1 := by
    simp [Pair.get]
  simp only [raw, box1, Real.sqrt_one, Complex.ofReal_one, one_mul, hu, qubit_sum]

theorem coef_unitary (S : TC.Sectors k D) (η : ℝ) (X Z : U (TC.Dat k ⊕ κ))
    (L R : Gate k) (s : Draw k) :
    (∑ b, coef L R b s • (raw S η X Z).B b) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  let P := pauli s.2.2
  let A := (L s.2.1.1 : CMatrix (Bits k))
  let B := (R s.2.1.2 : CMatrix (Bits k))
  have hP : P ∈ Matrix.unitaryGroup (Bits k) ℂ := pauli_mem_unitaryGroup _
  have hr : A * Pᵀ * B ∈ Matrix.unitaryGroup (Bits k) ℂ := by
    have hpt : Pᵀ ∈ Matrix.unitaryGroup (Bits k) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      exact (show (pauli s.2.2)ᵀ * ((pauli s.2.2)ᵀ)ᴴ = 1 by
        rw [(pauli_transpose_isHermitian _).eq, pauli_transpose_mul_self])
    exact (Matrix.unitaryGroup (Bits k) ℂ).mul_mem
      ((Matrix.unitaryGroup (Bits k) ℂ).mul_mem (L s.2.1.1).2 hpt) (R s.2.1.2).2
  have hn : (Real.sqrt (2 ^ k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have ho (j v : TC.Dat k) : coef L R (.out j v) s • (raw S η X Z).B (.out j v) =
      P v j • hop S .one .zero (Matrix.single v j 1) := by
    simp only [coef, outward, pad, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      raw, box1, Real.sqrt_one, Complex.ofReal_one, one_mul, smul_smul, hop, P]
    rw [mul_comm _ (Real.sqrt (2 ^ k) : ℂ)⁻¹, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hb (u a : TC.Dat k) : coef L R (.ret u a) s • (raw S η X Z).B (.ret u a) =
      (A * Pᵀ * B) a u • hop S .zero .one (Matrix.single a u 1) := by
    rw [ret_raw]
    simp only [coef, back, pad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, smul_smul]
    rw [mul_comm _ (Real.sqrt (2 ^ k) : ℂ)⁻¹, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [Br1.sum_univ]
  simp_rw [ho, hb]
  rw [hop_sum, hop_sum]
  simpa only [coef, raw, box1, Real.sqrt_one, Complex.ofReal_one, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero] using
    (two_paths_unitary S P (A * Pᵀ * B) hP hr (phase s.1.1) (phase s.1.2)
      (phase_norm _) (phase_norm _))

theorem raw_mixed (S : TC.Sectors k D) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X Z : U (TC.Dat k ⊕ κ)) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (raw S η X Z).kraus) := by
  have hX : TD.IsContraction ((η : ℂ) • TC.block X) := by
    apply TC.TCDiamondOpsAux.conjTranspose_mul_self_le_one
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.1]
    exact mul_le_one₀ hη.2 (norm_nonneg _) (TC.norm_block_le X)
  have hZ : TD.IsContraction (TC.block Z)ᴴ := by
    apply TC.TCDiamondOpsAux.conjTranspose_mul_self_le_one
    rw [Matrix.l2_opNorm_conjTranspose]
    exact TC.norm_block_le Z
  obtain ⟨L, hL⟩ := TD.contraction_eq_average_unitaries _ hX
  obtain ⟨R, hR⟩ := TD.contraction_eq_average_unitaries _ hZ
  exact mixed_of_gram (raw S η X Z) (coef L R) (coef_unitary S η X Z L R)
    (coef_gram S hη X Z L R hL hR)

end Realization

end

end FixedMixedAux

/-! ## Public theorems for v2 Proposition 9 -/

section Public

open Matrix QIT

noncomputable section

/-- Box `A` of the fixed-error family is a mixed-unitary channel. -/
theorem fixedBoxA_isMixedUnitary (fp : LApp.FixedParams) {k D : ℕ}
    (S : TC.Sectors k D) (t : LApp.FixedHidden fp k) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (LApp.fixedBoxA fp S t).iso)) :=
  FixedMixedAux.raw_mixed S fp.η_mem_Icc (LApp.fixedTheta fp t).Xh (LApp.fixedTheta fp t).Zh

/-- Box `B` of the fixed-error family is a mixed-unitary channel. -/
theorem fixedBoxB_isMixedUnitary (fp : LApp.FixedParams) {k D : ℕ}
    (S : TC.Sectors k D) (t : LApp.FixedHidden fp k) :
    TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (LApp.fixedBoxB fp S t).iso)) :=
  FixedMixedAux.raw_mixed S fp.η_mem_Icc (LApp.fixedTheta fp t).Yh
    (Matrix.UnitaryGroup.transpose (LApp.fixedTheta fp t).Zh)

/-- Both boxes of the fixed-error hard family are mixed-unitary channels for every parameter
choice `fp : LApp.FixedParams`. -/
theorem fixedMembersMixed (fp : LApp.FixedParams) : FixedMembersMixed fp :=
  fun S t => ⟨fixedBoxA_isMixedUnitary fp S t, fixedBoxB_isMixedUnitary fp S t⟩

/-- The fixed-error family `LApp.fixedFam fp S` lies in the `MixedPair` promise. -/
theorem fixedFam_in_mixedPair (fp : LApp.FixedParams) {k D : ℕ} (S : TC.Sectors k D) :
    FamilyIn (LApp.fixedFam fp S) MixedPair := by
  intro t
  have h := fixedMembersMixed fp S t
  change TD.IsMixedUnitary (ICO.EmbeddingChannels.krausChannel _ _).map ∧
    TD.IsMixedUnitary (ICO.EmbeddingChannels.krausChannel _ _).map
  rw [TC.krausChannel_map, TC.krausChannel_map]
  exact h

/-- Padded strict version of v2 Proposition 9: for every `μ > 0`, simulating the switch on all
mixed-unitary pairs to error at most `1/2 - μ` on `D ≥ 6 · 2^k` levels (with `n₀ ≤ 2^k`) requires
strictly more than `c · 4^k` queries. -/
theorem fixed_mixed_lower_bound_padded :
    ∀ μ : ℝ, 0 < μ → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (k D : ℕ) [NeZero D], n₀ ≤ 2 ^ k → 6 * 2 ^ k ≤ D →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M),
          AccurateOn T MixedPair (1 / 2 - μ) → c * (4 : ℝ) ^ k < (q : ℝ) := by
  intro μ hμ
  let μ' : ℝ := min μ (1 / 4)
  have hμ'0 : 0 < μ' := lt_min hμ (by norm_num)
  have hμ'1 : μ' < 1 / 2 := (min_le_right μ (1 / 4)).trans_lt (by norm_num)
  have hμ'le : μ' ≤ μ := min_le_left μ (1 / 4)
  let fp : LApp.FixedParams := LApp.FixedParams.ofMargin hμ'0 hμ'1
  obtain ⟨n₀, hbound⟩ := fixed_family_bound fp
  refine ⟨LApp.fixedBoundC fp, n₀, LApp.fixedBoundC_pos fp, ?_⟩
  intro k D _ hk hD q M _ _ T hAcc
  let S := TC.Sectors.std hD
  refine hbound k D hk S T ?_
  intro t
  have hK := (promise_iff T MixedPair (1 / 2 - μ)).mp hAcc
    (TC.krausOf (LApp.fixedBoxA fp S t).iso)
    (TC.krausOf (LApp.fixedBoxB fp S t).iso)
    (TC.krausOf_complete (LApp.fixedBoxA_iso fp S t))
    (TC.krausOf_complete (LApp.fixedBoxB_iso fp S t))
    (fixedFam_in_mixedPair fp S t)
  have hle : 1 / 2 - μ ≤ 1 / 2 - fp.μ := by
    change 1 / 2 - μ ≤ 1 / 2 - μ'
    linarith
  exact hK.trans hle

/-- **v2 Proposition 9 (`FixedMixedTarget`)**: for every `μ > 0`, there exist `c > 0` and `n₀`
such that on `D = 6 · 2^k` levels with `n₀ ≤ 2^k`, any simulator accurate to error `1/2 - μ`
on all pairs of mixed-unitary channels requires `c · 4^k ≤ q` queries. -/
theorem fixed_mixed_lower_bound : FixedMixedTarget := by
  intro μ hμ
  obtain ⟨c, n₀, hc, hbound⟩ := fixed_mixed_lower_bound_padded μ hμ
  refine ⟨c, n₀, hc, ?_⟩
  intro k D _ hk hD q M _ _ T hAcc
  exact (hbound k D hk (le_of_eq hD.symm) T hAcc).le

/-- **v2 Proposition 9, uniform-mixture strengthening**: for every `μ > 0`, there exist `c > 0`
and `n₀` such that on `D ≥ 6 · 2^k` levels with `n₀ ≤ 2^k`, any simulator accurate to error
`1/2 - μ` on all pairs of uniform mixtures of `K` unitaries (common list length `K ≥ 1`)
requires strictly more than `c · 4^k` queries. -/
theorem fixed_uniform_lower_bound :
    ∀ μ : ℝ, 0 < μ → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ (k D : ℕ) [NeZero D], n₀ ≤ 2 ^ k → 6 * 2 ^ k ≤ D →
        ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
          (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)),
          (∀ (K : ℕ) [NeZero K] (U V : Fin K → Matrix.unitaryGroup (Fin D) ℂ),
            TC.simulationError T (TD.uniformKraus U) (TD.uniformKraus V)
              (TD.uniformKraus_complete U) (TD.uniformKraus_complete V) ≤ 1 / 2 - μ) →
          c * (4 : ℝ) ^ k < (q : ℝ) := by
  intro μ hμ
  let μ' : ℝ := min μ (1 / 4)
  have hμ'0 : 0 < μ' := lt_min hμ (by norm_num)
  have hμ'1 : μ' < 1 / 2 := (min_le_right μ (1 / 4)).trans_lt (by norm_num)
  have hμ'le : μ' ≤ μ := min_le_left μ (1 / 4)
  let fp : LApp.FixedParams := LApp.FixedParams.ofMargin hμ'0 hμ'1
  obtain ⟨c, n₀, hc, hbound⟩ := fixed_uniform_of_members fp (fixedMembersMixed fp)
  refine ⟨c, n₀, hc, ?_⟩
  intro k D _ hk hD q M _ _ T hu
  refine hbound k D hk hD T ?_
  intro K _ U V
  have hle : 1 / 2 - μ ≤ 1 / 2 - fp.μ := by
    change 1 / 2 - μ ≤ 1 / 2 - μ'
    linarith
  exact (hu K U V).trans hle

end

end Public

end Indefinite.V2
