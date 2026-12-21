import Indefinite.ExactSimulation

/-!
# The flagged phase flip: the general form of the proof of Theorem 1 (gap TD-12)

Gap **TD-12** of coverage review (module `TDFlaggedFlip`).  Paper: `sections/qubit.tex:33-86`
(the proof of Theorem 1, `thm:exact-simulation`), restated at `sections/intro.tex:96-97`.

The proof of Theorem 1 opens with a claim that is more general than Theorem 1
(`qubit.tex:34-36`): "Suppose a finite circuit applies $Z_U$ with probability $p_U$ and otherwise
returns the input, exactly for every $U$. If it ever succeeds, choose coordinates so $p_I>0$."
It ends with "The left side is purely imaginary since $J_q^\dagger=-J_q$. The right side is
$p_I>0$." (`qubit.tex:84-85`), a contradiction: such a circuit never succeeds.  The introduction
restates it (`intro.tex:96-97`): "In a finite circuit, exactness on both outcomes for every basis
forces the probability of a flip to be zero".  The project had proved only the instance that
Theorem 1 needs (`ExactSimulation.shape_of_exact`, `exact_simulation`): flip probability `1/2`,
with the control states `|±⟩` of the switch as the flags.

## How the informal claim is read

* *A finite circuit*: an October tree `ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d)`,
  as in `ExactSimulation`: finite memory `M`, finite flag register `F`, adaptive instruments, at
  most `q` calls on every branch (a branch may stop early).  Both boxes are the device `D_U` of
  `qubit.tex:8-16` (Kraus family `Device.mixKraus d U`, a uniform mixture of two unitaries; the
  family `flipKraus d U` gives the same box, `Device.oracleMap_mix`), acting as `D_U ⊗ id_M`.
  Standing assumption of the paper's setting: `d ≥ 2`.
* *The input*: a qubit state `ρ : QIT.State (Fin 2)` on the levels `0, 1` of `ℂ^d`, that is the
  state `E ρ E†` with `E = qubitEmbed d`.  The circuit is constrained only on these inputs, as in
  the paper ("On qubit inputs its isometry must satisfy", `qubit.tex:37`); on the other levels it
  may do anything.  (A constraint on all of `ℂ^d` would make the claim trivial for `d ≥ 3`: `Z_U`
  vanishes on the levels `≥ 2`, so on the input `|2⟩⟨2|` trace preservation alone forces
  `p_U = 0`.)  By linearity, exactness on qubit states is exactness on all `2 × 2` inputs.
* *"applies $Z_U$ with probability $p_U$ and otherwise returns the input, exactly"*: the output
  (flag register first) is exactly the flagged mixture
  `(1 - p_U) σ₀ ⊗ E ρ E† + p_U σ₁ ⊗ Z_U (E ρ E†) Z_U†` (`flaggedFlipOut`), where the two
  orthogonal flag states record which branch occurred: `σ₀` "input returned", `σ₁` "`Z_U`
  applied".  The flag is what gives `p_U` its meaning ("exactness on both outcomes"); without a
  flag the claim would be false, since two calls in sequence already give `½ ρ + ½ Z_U ρ Z_U`
  (`qubit.tex:4`).  `FlaggedFlip` uses classical flags `|f₀⟩⟨f₀|`, `|f₁⟩⟨f₁|` with `f₀ ≠ f₁`;
  `flaggedFlipWith_pure_prob_eq_zero` allows any two orthonormal pure flags `φ₀, φ₁` (the paper's
  proof calls them `|+⟩, |−⟩`, `qubit.tex:41`).
* *"exactness on both outcomes"* (`intro.tex:96`): the flag is a record of the outcome, as the
  control is in eq. (3) (`qubit.tex:22-24`), so the whole output is required to be the flagged
  mixture; in particular it has no coherence between the two flag states and no extra garbage.
  This is no loss: a circuit that is exact only after its flag is measured (coherences between
  the outcomes left arbitrary), or whose flags carry garbage, becomes a flagged flip in this
  sense with the same `p_U` and no extra call, by measuring the flag (and discarding the garbage)
  before it stops.
* *"for every $U$"*: one circuit, independent of `U`, for all qubit unitaries `U`.  The flip
  probability `p : U(2) → ℝ` is an arbitrary function of `U`: it is neither assumed constant nor
  assumed to lie in `[0, 1]` (exactness forces the latter).
* *The conclusion* ("it never succeeds"): `p U = 0` for every `U`.

## Main declarations

* `flaggedFlipOut`, `FlaggedFlipAt` (one basis), `FlaggedFlipWith` (every basis, flag states
  `σ₀, σ₁`), `FlaggedFlip` (every basis, classical flags): the flagged-flip property.
* `flaggedFlip_prob_eq_zero` (TD-12): with classical flags `f₀ ≠ f₁`, `p U = 0` for every `U`.
* `flaggedFlipWith_pure_prob_eq_zero` (TD-12): the same for any two orthonormal pure flags.
* `flaggedFlipAt_shape` (TD-12, the step `qubit.tex:36-42`): on qubit inputs every path operator
  is `α_π |φ₀⟩ ⊗ E + β_π |φ₁⟩ ⊗ Z_U E`, with `∑ |α_π|² = 1 - p_U` and `∑ |β_π|² = p_U`.
* `switchMap_mix_eq_flaggedFlipOut`: eq. (3) (`qubit.tex:22`) in this language, the switch of
  `D_U` with itself (control `|+⟩`) is the flagged flip with `p = 1/2` and the flags `|±⟩`.
* `flaggedFlipWith_of_switch`, `exact_simulation_of_flaggedFlip`: hence an exact simulator of the
  switch would be a flagged flip with `p ≡ 1/2`, so Theorem 1 is the case `p ≡ 1/2`.
* `flaggedFlip_zero_satisfiable`, `flaggedFlipAt_known_basis`: non-vacuity checks.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
namespace TD

noncomputable section

/-! ### The flagged-flip property -/

/-- **The output of a flagged phase flip.**  For flag states `σ₀, σ₁` on the flag register `F`, a
flip probability `p` and an input `X` on `ℂ^d`, the state (flag register first)
`(1 - p) σ₀ ⊗ X + p σ₁ ⊗ Z_U X Z_U†`,
where `Z_U = Ũ Z Ũ†` is `Device.ZU` (`Z = diag(1, -1)` on the qubit levels `0, 1` and zero on the
other levels; on qubit inputs `Z_U X Z_U†` is the qubit phase flip in the basis `U`).
Paper: `qubit.tex:34-35`, "applies $Z_U$ with probability $p_U$ and otherwise returns the input";
the flag states are "the distinct flags" of `qubit.tex:41`. -/
def flaggedFlipOut {F : Type} (d : ℕ) (σ₀ σ₁ : Matrix F F ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℝ) (X : CMatrix (Fin d)) : CMatrix (F × Fin d) :=
  ((1 - p : ℝ) : ℂ) • (σ₀ ⊗ₖ X) + ((p : ℝ) : ℂ) • (σ₁ ⊗ₖ (ZU d U * X * (ZU d U)ᴴ))

/-- **Exactness of a flagged flip at one basis `U`.**  The circuit `tree`, with the device `D_U`
in both slots (the boxes of `exact_simulation`), maps every qubit input state `ρ`, placed on the
levels `0, 1` of `ℂ^d`, exactly to `flaggedFlipOut d σ₀ σ₁ U p (E ρ E†)`, `E = qubitEmbed d`.
Paper: `qubit.tex:34-35`, "Suppose a finite circuit applies $Z_U$ with probability $p_U$ and
otherwise returns the input, exactly for every $U$." (this predicate is that property at one
`U`). -/
def FlaggedFlipAt {M F : Type} [Fintype M] [DecidableEq M] [Fintype F] [DecidableEq F] {d q : ℕ}
    (hd : 2 ≤ d) (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d))
    (σ₀ σ₁ : Matrix F F ℂ) (U : Matrix.unitaryGroup (Fin 2) ℂ) (p : ℝ) : Prop :=
  ∀ ρ : QIT.State (Fin 2),
    (tree.channel
        (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd U.2))
        (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
          (mixKraus_complete hd U.2))).map (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) =
      flaggedFlipOut d σ₀ σ₁ U p (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ)

/-- **The flagged-flip property with flag states `σ₀, σ₁`**: for every qubit basis `U` the
circuit applies `Z_U` with probability `p U`, flagged by `σ₁`, and otherwise returns the input,
flagged by `σ₀`, exactly on every qubit input state.  `p` is an arbitrary function of `U`.
Paper: `qubit.tex:34-35`, "Suppose a finite circuit applies $Z_U$ with probability $p_U$ and
otherwise returns the input, exactly for every $U$." -/
def FlaggedFlipWith {M F : Type} [Fintype M] [DecidableEq M] [Fintype F] [DecidableEq F]
    {d q : ℕ} (hd : 2 ≤ d) (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d))
    (σ₀ σ₁ : Matrix F F ℂ) (p : Matrix.unitaryGroup (Fin 2) ℂ → ℝ) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, FlaggedFlipAt hd tree σ₀ σ₁ U (p U)

/-- **The flagged-flip property with classical flags** `f₀` ("input returned") and `f₁` ("`Z_U`
applied"): for every qubit basis `U` and every qubit input state `ρ` the output is exactly
`(1 - p U) |f₀⟩⟨f₀| ⊗ ρ + p U |f₁⟩⟨f₁| ⊗ Z_U ρ Z_U†`.
Paper: `qubit.tex:34-35`, "Suppose a finite circuit applies $Z_U$ with probability $p_U$ and
otherwise returns the input, exactly for every $U$."; `intro.tex:96`, "exactness on both outcomes
for every basis". -/
abbrev FlaggedFlip {M F : Type} [Fintype M] [DecidableEq M] [Fintype F] [DecidableEq F]
    {d q : ℕ} (hd : 2 ≤ d) (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d))
    (f₀ f₁ : F) (p : Matrix.unitaryGroup (Fin 2) ℂ → ℝ) : Prop :=
  FlaggedFlipWith hd tree (Matrix.single f₀ f₀ 1) (Matrix.single f₁ f₁ 1) p

/-- `|φ⟩ ⊗ A`: the operator `ℂ² → F ⊗ ℂ^d` that tensors the flag vector `φ` with `A`.  For
`A = E` it is `|ψ⟩ ↦ |φ⟩ ⊗ |ψ⟩` on qubit inputs, the flag part of the paper's isometry
(`qubit.tex:37-41`, "On qubit inputs its isometry must satisfy
$V_U\ket\psi=\ket\psi\,a_U+Z_U\ket\psi\,b_U$. The vectors $a_U,b_U$ include the distinct
flags"). -/
def flagTensor {F : Type} {d : ℕ} (φ : F → ℂ) (A : Matrix (Fin d) (Fin 2) ℂ) :
    Matrix (F × Fin d) (Fin 2) ℂ :=
  Matrix.of fun x a => φ x.1 * A x.2 a

/-! ### Private helpers for TD-12 -/

section TDHelpers

variable {d : ℕ}

private def tdZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma td_tdZ_conjTranspose : tdZᴴ = tdZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tdZ]

private lemma td_tdZ_mul_self : tdZ * tdZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tdZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma td_tdZ_trace : tdZ.trace = 0 := by
  simp [tdZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma td_tdZ_mem_unitaryGroup : tdZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, td_tdZ_conjTranspose]
  exact td_tdZ_mul_self

private lemma td_unitary_left {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : Uᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

private lemma td_unitary_right {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : U * Uᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private lemma td_lvl_inj (hd : 2 ≤ d) (a b : Fin 2) : lvl hd a = lvl hd b ↔ a = b := by
  constructor
  · intro h
    exact Fin.ext (by simpa [lvl_val] using congrArg Fin.val h)
  · intro h
    rw [h]

private lemma td_qubitEmbed_apply (hd : 2 ≤ d) (i : Fin d) (a : Fin 2) :
    qubitEmbed d i a = if i = lvl hd a then 1 else 0 := by
  by_cases h : i = lvl hd a
  · subst h
    simp [qubitEmbed, lvl_val]
  · have h' : (i : ℕ) ≠ (a : ℕ) := fun h' => h (Fin.ext (by rw [lvl_val]; exact h'))
    simp [qubitEmbed, h, h']

private lemma td_mul_qubitEmbed_apply (hd : 2 ≤ d) {n : Type*} (M : Matrix n (Fin d) ℂ)
    (i : n) (a : Fin 2) : (M * qubitEmbed d) i a = M i (lvl hd a) := by
  simp only [Matrix.mul_apply, td_qubitEmbed_apply hd, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma td_qubitEmbed_conjTranspose_mul (hd : 2 ≤ d) :
    (qubitEmbed d)ᴴ * qubitEmbed d = 1 := by
  ext a b
  rw [td_mul_qubitEmbed_apply hd, Matrix.conjTranspose_apply, td_qubitEmbed_apply hd,
    Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · have h' : lvl hd b ≠ lvl hd a := fun heq => h ((td_lvl_inj hd b a).mp heq).symm
    simp [h, h']

private lemma td_qubitEmbed_mulVec_single (hd : 2 ≤ d) (a : Fin 2) :
    qubitEmbed d *ᵥ Pi.single a (1 : ℂ) = Pi.single (lvl hd a) 1 := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, td_qubitEmbed_apply hd, Pi.single_apply]

private lemma td_liftQubit_apply_lt {U : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d}
    (hi : (i : ℕ) < 2) (hj : (j : ℕ) < 2) : liftQubit d U i j = U ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [liftQubit, Matrix.of_apply, dif_pos ⟨hi, hj⟩]

private lemma td_liftQubit_apply_left_ge {U : Matrix (Fin 2) (Fin 2) ℂ} {i : Fin d}
    (hi : 2 ≤ (i : ℕ)) (j : Fin d) : liftQubit d U i j = if i = j then 1 else 0 := by
  rw [liftQubit, Matrix.of_apply,
    dif_neg (show ¬ ((i : ℕ) < 2 ∧ (j : ℕ) < 2) from fun h => absurd h.1 (by omega))]

private lemma td_liftQubit_apply_right_ge {U : Matrix (Fin 2) (Fin 2) ℂ} {j : Fin d}
    (hj : 2 ≤ (j : ℕ)) (i : Fin d) : liftQubit d U i j = if i = j then 1 else 0 := by
  rw [liftQubit, Matrix.of_apply,
    dif_neg (show ¬ ((i : ℕ) < 2 ∧ (j : ℕ) < 2) from fun h => absurd h.2 (by omega))]

private lemma td_liftQubit_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftQubit d U)ᴴ = liftQubit d Uᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : (i : ℕ) < 2 ∧ (j : ℕ) < 2
  · rw [td_liftQubit_apply_lt h.2 h.1, td_liftQubit_apply_lt h.1 h.2, Matrix.conjTranspose_apply]
  · have h' : ¬ ((j : ℕ) < 2 ∧ (i : ℕ) < 2) := fun h' => h ⟨h'.2, h'.1⟩
    rw [liftQubit, liftQubit, Matrix.of_apply, Matrix.of_apply, dif_neg h, dif_neg h']
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]

private lemma td_liftQubit_mul (hd : 2 ≤ d) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubit d (U * V) = liftQubit d U * liftQubit d V := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) < 2
  · by_cases hi : (i : ℕ) < 2
    · rw [Fintype.sum_eq_add (lvl hd 0) (lvl hd 1)]
      · rw [td_liftQubit_apply_lt hi hj,
          td_liftQubit_apply_lt hi (show ((lvl hd 0 : Fin d) : ℕ) < 2 from (0 : Fin 2).isLt),
          td_liftQubit_apply_lt hi (show ((lvl hd 1 : Fin d) : ℕ) < 2 from (1 : Fin 2).isLt),
          td_liftQubit_apply_lt (show ((lvl hd 0 : Fin d) : ℕ) < 2 from (0 : Fin 2).isLt) hj,
          td_liftQubit_apply_lt (show ((lvl hd 1 : Fin d) : ℕ) < 2 from (1 : Fin 2).isLt) hj,
          Matrix.mul_apply, Fin.sum_univ_two]
        rfl
      · intro h
        have h' := congrArg Fin.val h
        rw [lvl_val, lvl_val] at h'
        exact absurd h' (by decide)
      · rintro k ⟨hk0, hk1⟩
        have hk0' : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext (h.trans (lvl_val hd 0).symm))
        have hk1' : (k : ℕ) ≠ 1 := fun h => hk1 (Fin.ext (h.trans (lvl_val hd 1).symm))
        have hk : 2 ≤ (k : ℕ) := by omega
        rw [td_liftQubit_apply_right_ge hk, if_neg (fun h => by rw [h] at hi; omega), zero_mul]
    · have hi' : 2 ≤ (i : ℕ) := by omega
      simp [td_liftQubit_apply_left_ge hi', ite_mul]
  · have hj' : 2 ≤ (j : ℕ) := by omega
    simp [td_liftQubit_apply_right_ge hj', mul_ite]

private lemma td_liftQubit_unitary_left (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : (liftQubit d U)ᴴ * liftQubit d U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp (liftQubit_mem_unitaryGroup hd hU)

private lemma td_liftQubit_unitary_right (hd : 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : liftQubit d U * (liftQubit d U)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp (liftQubit_mem_unitaryGroup hd hU)

private lemma td_liftQubit_mul_qubitEmbed (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubit d U * qubitEmbed d = qubitEmbed d * U := by
  ext i a
  rw [td_mul_qubitEmbed_apply hd, Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2
  · rw [td_liftQubit_apply_lt hi a.isLt, Finset.sum_eq_single (⟨i, hi⟩ : Fin 2)]
    · simp only [qubitEmbed, Matrix.of_apply, ↓reduceIte, one_mul]
      rfl
    · intro b _ hb
      have hne : (i : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [qubitEmbed, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hi' : 2 ≤ (i : ℕ) := by omega
    rw [td_liftQubit_apply_left_ge hi', if_neg (fun h => by
        have := congrArg Fin.val h; rw [lvl_val] at this; have := a.isLt; omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : (i : ℕ) ≠ (b : ℕ) := by have := b.isLt; omega
    simp [qubitEmbed, hne]

private lemma td_Zq_mul_qubitEmbed (hd : 2 ≤ d) : Zq d * qubitEmbed d = qubitEmbed d * tdZ := by
  ext i a
  rw [td_mul_qubitEmbed_apply hd, Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2
  · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, lvl hd b = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩
    rw [Finset.sum_eq_single b]
    · fin_cases a <;> fin_cases b <;>
        simp [Zq, qubitEmbed, tdZ, lvl_val, td_lvl_inj hd]
    · intro c _ hc
      have hne : ((lvl hd b : Fin d) : ℕ) ≠ (c : ℕ) := fun h => hc (Fin.ext h.symm)
      simp [qubitEmbed, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hi' : 2 ≤ (i : ℕ) := by omega
    have h0 : (i : ℕ) ≠ 0 := by omega
    have h1 : (i : ℕ) ≠ 1 := by omega
    rw [show Zq d i (lvl hd a) = 0 by simp [Zq, h0, h1]]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : (i : ℕ) ≠ (b : ℕ) := by have := b.isLt; omega
    simp [qubitEmbed, hne]

private lemma td_ZU_mul_qubitEmbed (hd : 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ZU d U * qubitEmbed d = qubitEmbed d * (U * tdZ * Uᴴ) := by
  unfold ZU
  rw [Matrix.mul_assoc, Matrix.mul_assoc, td_liftQubit_conjTranspose,
    td_liftQubit_mul_qubitEmbed hd, ← Matrix.mul_assoc (Zq d), td_Zq_mul_qubitEmbed hd,
    Matrix.mul_assoc, ← Matrix.mul_assoc (liftQubit d U), td_liftQubit_mul_qubitEmbed hd]
  simp only [Matrix.mul_assoc]

private lemma td_ZU_mul_eq (hd : 2 ≤ d) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    ZU d (U * V) = liftQubit d U * ZU d V * (liftQubit d U)ᴴ := by
  simp only [ZU, td_liftQubit_mul hd, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! #### Spanning `2 × 2` matrices by `QIT.State (Fin 2)` -/

private def tdAmp : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private lemma td_star_amp : star tdAmp = tdAmp :=
  Complex.conj_ofReal _

private lemma td_amp_mul_self : tdAmp * tdAmp = 1 / 2 := by
  show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

private def tdPureState (v : Fin 2 → ℂ) (hv : star v ⬝ᵥ v = 1) : QIT.State (Fin 2) where
  matrix := vecMulVec v (star v)
  pos := Matrix.posSemidef_vecMulVec_self_star v
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
    simpa only [dotProduct, Pi.star_apply, mul_comm] using hv

private def tdState0 : QIT.State (Fin 2) :=
  tdPureState ![1, 0] (by simp [dotProduct, Fin.sum_univ_two])

private def tdState1 : QIT.State (Fin 2) :=
  tdPureState ![0, 1] (by simp [dotProduct, Fin.sum_univ_two])

private def tdStateP : QIT.State (Fin 2) :=
  tdPureState ![tdAmp, tdAmp] (by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, td_star_amp, td_amp_mul_self]
    norm_num)

private def tdStateI : QIT.State (Fin 2) :=
  tdPureState ![tdAmp, Complex.I * tdAmp] (by
    have hc : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul', hc, td_star_amp]
    have h : tdAmp * tdAmp = 1 / 2 := td_amp_mul_self
    linear_combination (1 - Complex.I ^ 2) * h - (1 / 2 : ℂ) * Complex.I_sq)

private lemma td_fin2_eq_state_comb (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = (X 0 0 - (1 / 2 : ℂ) * ((X 0 1 + X 1 0) + Complex.I * (X 0 1 - X 1 0))) • tdState0.matrix +
      (X 1 1 - (1 / 2 : ℂ) * ((X 0 1 + X 1 0) + Complex.I * (X 0 1 - X 1 0))) • tdState1.matrix +
      (X 0 1 + X 1 0) • tdStateP.matrix +
      (Complex.I * (X 0 1 - X 1 0)) • tdStateI.matrix := by
  ext a b
  have h : tdAmp * tdAmp = 1 / 2 := td_amp_mul_self
  have hc : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tdState0, tdState1, tdStateP,
      tdStateI, tdPureState, vecMulVec_apply, Pi.star_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero, star_mul',
      td_star_amp, hc]
  · linear_combination (-(X 0 1 + X 1 0) - Complex.I * (X 0 1 - X 1 0)) * h
  · linear_combination (-(X 0 1 + X 1 0) + Complex.I ^ 2 * (X 0 1 - X 1 0)) * h +
      ((1 / 2 : ℂ) * (X 0 1 - X 1 0)) * Complex.I_sq
  · linear_combination (-(X 0 1 + X 1 0) - Complex.I ^ 2 * (X 0 1 - X 1 0)) * h -
      ((1 / 2 : ℂ) * (X 0 1 - X 1 0)) * Complex.I_sq
  · linear_combination (-(X 0 1 + X 1 0) + Complex.I ^ 3 * (X 0 1 - X 1 0)) * h +
      ((1 / 2 : ℂ) * Complex.I * (X 0 1 - X 1 0)) * Complex.I_sq

private lemma td_linearMap_eq_of_states {O : Type*} [Fintype O] [DecidableEq O]
    {L₁ L₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix O O ℂ}
    (h : ∀ ρ : QIT.State (Fin 2), L₁ ρ.matrix = L₂ ρ.matrix) : L₁ = L₂ := by
  refine LinearMap.ext fun X => ?_
  rw [td_fin2_eq_state_comb X]
  simp only [map_add, map_smul, h]

/-! #### `flagTensor` and the Hilbert–Schmidt quadratic form -/

private lemma td_flagTensor_conj {F : Type} {d : ℕ} (φ : F → ℂ) (A : Matrix (Fin d) (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    flagTensor φ A * X * (flagTensor φ A)ᴴ = vecMulVec φ (star φ) ⊗ₖ (A * X * Aᴴ) := by
  ext ⟨f, i⟩ ⟨f', i'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flagTensor, Matrix.of_apply,
    Matrix.kronecker_apply, vecMulVec_apply, Pi.star_apply, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma td_flagTensor_conjTranspose_mul {F : Type} [Fintype F] {d : ℕ}
    (φ ψ : F → ℂ) (A B : Matrix (Fin d) (Fin 2) ℂ) :
    (flagTensor φ A)ᴴ * flagTensor ψ B = (star φ ⬝ᵥ ψ) • (Aᴴ * B) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flagTensor, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, dotProduct, Pi.star_apply, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private def tdIp {O A : Type*} [Fintype O] [Fintype A] (Y Z : Matrix O A ℂ) : ℂ :=
  (Yᴴ * Z).trace

private lemma tdIp_eq_sum {O A : Type*} [Fintype O] [Fintype A] (Y Z : Matrix O A ℂ) :
    tdIp Y Z = ∑ p : O × A, star (Y p.1 p.2) * Z p.1 p.2 := by
  simp only [tdIp, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type_right]

private lemma tdIp_sub_right {O A : Type*} [Fintype O] [Fintype A] (Y Z W : Matrix O A ℂ) :
    tdIp Y (Z - W) = tdIp Y Z - tdIp Y W := by
  simp only [tdIp, Matrix.mul_sub, Matrix.trace_sub]

private lemma tdIp_smul_right {O A : Type*} [Fintype O] [Fintype A] (Y Z : Matrix O A ℂ) (c : ℂ) :
    tdIp Y (c • Z) = c * tdIp Y Z := by
  simp only [tdIp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma tdIp_swap {O A : Type*} [Fintype O] [Fintype A] (Y Z : Matrix O A ℂ) :
    tdIp Z Y = star (tdIp Y Z) := by
  simp only [tdIp]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma td_eq_zero_of_sum_star_mul_self {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (h : ∑ i, star (z i) * z i = 0) (i : ι) : z i = 0 := by
  have hn : ∀ j, star (z j) * z j = ((Complex.normSq (z j) : ℝ) : ℂ) := fun j => by
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  simp only [hn] at h
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (z j))).1 h i
    (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.1 hi

private lemma tdIp_self_eq_zero {O A : Type*} [Fintype O] [Fintype A] {D : Matrix O A ℂ}
    (h : tdIp D D = 0) : D = 0 := by
  rw [tdIp_eq_sum] at h
  ext o a
  exact td_eq_zero_of_sum_star_mul_self (fun p : O × A => D p.1 p.2) h (o, a)

private lemma td_ofKraus_single_apply {κ O A : Type*} [Fintype κ] [Fintype O] [Fintype A]
    [DecidableEq O] [DecidableEq A] (K : κ → Matrix O A ℂ) (x x' : A) (y y' : O) :
    MatrixMap.ofKraus K (Matrix.single x x' (1 : ℂ)) y y' =
      ∑ k : κ, K k y x * star (K k y' x') := by
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (K k * Matrix.single x x' (1 : ℂ) * (K k)ᴴ) y y' = K k y x * star (K k y' x')
  simp only [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply]
  have hinner : ∀ x1 : A,
      (∑ x2 : A, (if x = x2 ∧ x' = x1 then K k y x2 else 0)) =
        if x' = x1 then K k y x else 0 := by
    intro x1
    by_cases hx1 : x' = x1
    · subst x1; simp
    · simp [hx1]
  simp [hinner]

private def tdQuad {O A : Type*} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (Φ : MatrixMap A O) (Y : Matrix O A ℂ) : ℂ :=
  ∑ p : O × A, ∑ q : O × A, (Y p.1 p.2 * star (Y q.1 q.2)) *
    Φ (Matrix.single q.2 p.2 (1 : ℂ)) q.1 p.1

private lemma tdQuad_ofKraus {κ O A : Type*} [Fintype κ] [Fintype O] [Fintype A]
    [DecidableEq O] [DecidableEq A] (K : κ → Matrix O A ℂ) (Y : Matrix O A ℂ) :
    tdQuad (MatrixMap.ofKraus K) Y = ∑ k, star (tdIp Y (K k)) * tdIp Y (K k) := by
  symm
  simp only [tdQuad, tdIp_eq_sum, star_sum, star_mul', star_star, Finset.sum_mul_sum]
  simp only [td_ofKraus_single_apply, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma tdQuad_add {O A : Type*} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (Φ Ψ : MatrixMap A O) (Y : Matrix O A ℂ) :
    tdQuad (Φ + Ψ) Y = tdQuad Φ Y + tdQuad Ψ Y := by
  simp only [tdQuad, LinearMap.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma tdQuad_smul {O A : Type*} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (c : ℂ) (Φ : MatrixMap A O) (Y : Matrix O A ℂ) :
    tdQuad (c • Φ) Y = c * tdQuad Φ Y := by
  simp only [tdQuad, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma td_flaggedFlipAt_map_eq {M F : Type} [Fintype M] [DecidableEq M] [Fintype F]
    [DecidableEq F] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d))
    (φ₀ φ₁ : F → ℂ) (U : Matrix.unitaryGroup (Fin 2) ℂ) (p : ℝ)
    (h : FlaggedFlipAt hd tree (vecMulVec φ₀ (star φ₀)) (vecMulVec φ₁ (star φ₁)) U p) :
    MatrixMap.ofKraus (fun π => tree.pathOp (oracleKraus d M U) π * qubitEmbed d) =
      ((1 - p : ℝ) : ℂ) • MatrixMap.ofKraus (fun _ : Unit => flagTensor φ₀ (qubitEmbed d)) +
        ((p : ℝ) : ℂ) •
          MatrixMap.ofKraus (fun _ : Unit => flagTensor φ₁ (ZU d U * qubitEmbed d)) := by
  have hmap : (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
      (mixKraus_complete hd U.2)).map = MatrixMap.ofKraus (oracleKraus d M U) :=
    oracleMap_mix M U
  have htree := ICO.BudgetQueryTree.Tree.channel_map_eq_ofKraus (oracleKraus d M U) hmap hmap tree
  refine td_linearMap_eq_of_states fun ρ => ?_
  have hL : MatrixMap.ofKraus (fun π => tree.pathOp (oracleKraus d M U) π * qubitEmbed d)
      ρ.matrix =
      (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd U.2))
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
            (mixKraus_complete hd U.2))).map (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) := by
    rw [htree]
    simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hR : (((1 - p : ℝ) : ℂ) • MatrixMap.ofKraus (fun _ : Unit => flagTensor φ₀ (qubitEmbed d)) +
      ((p : ℝ) : ℂ) •
        MatrixMap.ofKraus (fun _ : Unit => flagTensor φ₁ (ZU d U * qubitEmbed d))) ρ.matrix =
      flaggedFlipOut d (vecMulVec φ₀ (star φ₀)) (vecMulVec φ₁ (star φ₁)) U p
        (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, MatrixMap.ofKraus, LinearMap.coe_mk,
      AddHom.coe_mk, Fintype.sum_unique, td_flagTensor_conj, flaggedFlipOut]
    congr 2
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hL, hR]
  exact h ρ

/-! #### Response and twist-form helpers at arbitrary base unitary `U₀` -/

private def tdVecOf {F : Type} {d : ℕ} (φ : F → ℂ) (w : Fin d → ℂ) : F × Fin d → ℂ :=
  fun x => φ x.1 * w x.2

private lemma td_flagTensor_mulVec {F : Type} {d : ℕ} (φ : F → ℂ) (A : Matrix (Fin d) (Fin 2) ℂ)
    (w : Fin 2 → ℂ) : flagTensor φ A *ᵥ w = tdVecOf φ (A *ᵥ w) := by
  ext ⟨f, i⟩
  simp only [Matrix.mulVec, dotProduct, flagTensor, Matrix.of_apply, tdVecOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma td_star_vecOf_dotProduct {F : Type} [Fintype F] {d : ℕ} (φ ψ : F → ℂ)
    (w w' : Fin d → ℂ) :
    star (tdVecOf φ w) ⬝ᵥ tdVecOf ψ w' = (star φ ⬝ᵥ ψ) * (star w ⬝ᵥ w') := by
  simp only [dotProduct, Pi.star_apply, tdVecOf, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private def tdBasisVec (hd : 2 ≤ d) (U₀ : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) : Fin d → ℂ :=
  liftQubit d U₀ *ᵥ Pi.single (lvl hd a) 1

private lemma tdBasisVec_eq_qubitEmbed (hd : 2 ≤ d) (U₀ : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) :
    tdBasisVec hd U₀ a = qubitEmbed d *ᵥ (U₀ *ᵥ Pi.single a 1) := by
  rw [tdBasisVec, ← td_qubitEmbed_mulVec_single hd a, Matrix.mulVec_mulVec,
    td_liftQubit_mul_qubitEmbed hd, ← Matrix.mulVec_mulVec]

private lemma tdBasisVec_dot (hd : 2 ≤ d) {U₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (a b : Fin 2) :
    star (tdBasisVec hd U₀ a) ⬝ᵥ tdBasisVec hd U₀ b = if a = b then 1 else 0 := by
  rw [tdBasisVec, tdBasisVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, td_liftQubit_unitary_left hd hU₀, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : a = b
  · subst h; simp
  · have h' : lvl hd b ≠ lvl hd a := fun heq => h ((td_lvl_inj hd b a).mp heq).symm
    simp [h, h']

private lemma tdBasisVec_dot_ZU (hd : 2 ≤ d) {U₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    star (tdBasisVec hd U₀ a) ⬝ᵥ (ZU d (U₀ * V) *ᵥ tdBasisVec hd U₀ b) =
      ZU d V (lvl hd a) (lvl hd b) := by
  have hM : (liftQubit d U₀)ᴴ * ZU d (U₀ * V) * liftQubit d U₀ = ZU d V := by
    rw [td_ZU_mul_eq hd]
    simp only [Matrix.mul_assoc]
    rw [td_liftQubit_unitary_left hd hU₀, Matrix.mul_one, ← Matrix.mul_assoc,
      td_liftQubit_unitary_left hd hU₀, Matrix.one_mul]
  rw [tdBasisVec, tdBasisVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM, Matrix.mulVec_single_one]
  simp only [dotProduct, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.col_apply]

private lemma td_ZU_mulVec_basisVec0 (hd : 2 ≤ d) {U₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ZU d U₀ *ᵥ tdBasisVec hd U₀ 0 = tdBasisVec hd U₀ 0 := by
  rw [tdBasisVec, ZU, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    td_liftQubit_unitary_left hd hU₀, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply]
  by_cases h : i = lvl hd 0
  · subst h; simp [Zq, lvl_val]
  · have h' : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext (by rw [lvl_val]; exact h'))
    simp [Zq, h, h']

private lemma td_flipKraus_mul (hd : 2 ≤ d) (U₀ V : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    flipKraus d (U₀ * V) j = liftQubit d U₀ * flipKraus d V j * (liftQubit d U₀)ᴴ := by
  simp only [flipKraus, td_liftQubit_mul hd, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma td_oracleKraus_mul (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    (U₀ V : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    oracleKraus d M (U₀ * V) j =
      (liftQubit d U₀ ⊗ₖ (1 : CMatrix M)) * oracleKraus d M V j *
        (liftQubit d U₀ ⊗ₖ (1 : CMatrix M))ᴴ := by
  rw [oracleKraus, oracleKraus, td_flipKraus_mul hd, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one]

private lemma td_oracleKraus_h01 (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    {U₀ : Matrix (Fin 2) (Fin 2) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (oracleKraus d M U₀ 0)ᴴ * oracleKraus d M U₀ 1 = 0 := by
  rw [oracleKraus, oracleKraus, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h : (flipKraus d U₀ 0)ᴴ * flipKraus d U₀ 1 = 0 := by
    simp only [flipKraus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (liftQubit d U₀)ᴴ (liftQubit d U₀), td_liftQubit_unitary_left hd hU₀,
      Matrix.one_mul, ← Matrix.mul_assoc (K0 d)ᴴ (K1 d), K0_conjTranspose_mul_K1,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [h, Matrix.zero_kronecker]

private lemma td_oracleKraus_h10 (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    {U₀ : Matrix (Fin 2) (Fin 2) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (oracleKraus d M U₀ 1)ᴴ * oracleKraus d M U₀ 0 = 0 := by
  rw [oracleKraus, oracleKraus, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h : (flipKraus d U₀ 1)ᴴ * flipKraus d U₀ 0 = 0 := by
    simp only [flipKraus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (liftQubit d U₀)ᴴ (liftQubit d U₀), td_liftQubit_unitary_left hd hU₀,
      Matrix.one_mul, ← Matrix.mul_assoc (K1 d)ᴴ (K0 d), K1_conjTranspose_mul_K0,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [h, Matrix.zero_kronecker]

private lemma td_hasMatDerivAt_congr {m n : Type*} {A B : ℝ → Matrix m n ℂ}
    {D D' : Matrix m n ℂ} {t : ℝ} (h : HasMatDerivAt A D t) (hAB : ∀ s, A s = B s)
    (hD : D = D') : HasMatDerivAt B D' t := by
  have hAB' : A = B := funext hAB
  subst hAB' hD
  exact h

private lemma td_oracleKraus_hasMatDerivAt_x (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    (U₀ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    HasMatDerivAt (fun t => oracleKraus d M (U₀ * qubitCurve Gx t) j)
      (ZU d U₀ ⊗ₖ (1 : CMatrix M)) 0 := by
  let W : CMatrix (Fin d × M) := liftQubit d U₀ ⊗ₖ (1 : CMatrix M)
  have h := ((hasMatDerivAt_const W 0).mul (oracleKraus_hasMatDerivAt_x M hd j)).mul
    (hasMatDerivAt_const Wᴴ 0)
  refine td_hasMatDerivAt_congr h (fun s => (td_oracleKraus_mul M hd U₀ (qubitCurve Gx s) j).symm) ?_
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, W, ZU,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

private lemma td_oracleKraus_hasMatDerivAt_y (M : Type) [Fintype M] [DecidableEq M] (hd : 2 ≤ d)
    (U₀ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    HasMatDerivAt (fun t => oracleKraus d M (U₀ * qubitCurve Gy t) j)
      (Complex.I • ![ZU d U₀ ⊗ₖ (1 : CMatrix M), -(ZU d U₀ ⊗ₖ (1 : CMatrix M))] j) 0 := by
  let W : CMatrix (Fin d × M) := liftQubit d U₀ ⊗ₖ (1 : CMatrix M)
  have h := ((hasMatDerivAt_const W 0).mul (oracleKraus_hasMatDerivAt_y M hd j)).mul
    (hasMatDerivAt_const Wᴴ 0)
  refine td_hasMatDerivAt_congr h (fun s => (td_oracleKraus_mul M hd U₀ (qubitCurve Gy s) j).symm) ?_
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.mul_smul, Matrix.smul_mul,
      W, ZU, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, W, ZU,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

private lemma td_hasDerivAt_inner_mulVec {O A : Type*} [Fintype O] [Fintype A]
    {T : ℝ → Matrix O A ℂ} {D : Matrix O A ℂ} {t : ℝ} (hT : HasMatDerivAt T D t)
    (v : O → ℂ) (u : A → ℂ) :
    HasDerivAt (fun s => star v ⬝ᵥ (T s *ᵥ u)) (star v ⬝ᵥ (D *ᵥ u)) t := by
  show HasDerivAt (fun s => ∑ i, star (v i) * (T s *ᵥ u) i) (∑ i, star (v i) * (D *ᵥ u) i) t
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hT.mulVec u i).const_mul (star (v i))

private lemma td_hasDerivAt_neg_sin_two :
    HasDerivAt (fun t : ℝ => -((Real.sin (2 * t) : ℝ) : ℂ)) (-2) 0 := by
  have h := ((hasDerivAt_const_mul (x := (0 : ℝ)) (2 : ℝ)).sin).ofReal_comp.fun_neg
  convert h using 1
  rw [mul_zero, Real.cos_zero, one_mul, Complex.ofReal_ofNat]

private lemma td_hasDerivAt_neg_cos_two :
    HasDerivAt (fun t : ℝ => -((Real.cos (2 * t) : ℝ) : ℂ)) 0 0 := by
  have h := ((hasDerivAt_const_mul (x := (0 : ℝ)) (2 : ℝ)).cos).ofReal_comp.fun_neg
  convert h using 1
  rw [mul_zero, Real.sin_zero, neg_zero, zero_mul, Complex.ofReal_zero, neg_zero]

private lemma td_hasDerivAt_neg_I_sin_two :
    HasDerivAt (fun t : ℝ => -(Complex.I * ((Real.sin (2 * t) : ℝ) : ℂ)))
      (-(Complex.I * 2)) 0 := by
  have h := (((hasDerivAt_const_mul (x := (0 : ℝ)) (2 : ℝ)).sin).ofReal_comp.const_mul
    Complex.I).fun_neg
  convert h using 1
  rw [mul_zero, Real.cos_zero, one_mul, Complex.ofReal_ofNat]

private lemma td_shape_mulVec_basisVec {F : Type} {d : ℕ} (hd : 2 ≤ d)
    (U₀ V : Matrix (Fin 2) (Fin 2) ℂ) (φ₀ φ₁ : F → ℂ) (T : Matrix (F × Fin d) (Fin d) ℂ)
    (α β : ℂ)
    (hshape : T * qubitEmbed d =
      α • flagTensor φ₀ (qubitEmbed d) + β • flagTensor φ₁ (ZU d (U₀ * V) * qubitEmbed d))
    (a : Fin 2) :
    T *ᵥ tdBasisVec hd U₀ a =
      α • tdVecOf φ₀ (tdBasisVec hd U₀ a) + β • tdVecOf φ₁ (ZU d (U₀ * V) *ᵥ tdBasisVec hd U₀ a) := by
  rw [tdBasisVec_eq_qubitEmbed hd U₀ a, Matrix.mulVec_mulVec, hshape, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, td_flagTensor_mulVec, td_flagTensor_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma td_shape_eqs {F : Type} [Fintype F] {d : ℕ} (hd : 2 ≤ d)
    {U₀ : Matrix (Fin 2) (Fin 2) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) {φ₀ φ₁ : F → ℂ}
    (h₁ : star φ₁ ⬝ᵥ φ₁ = 1) (h₀₁ : star φ₀ ⬝ᵥ φ₁ = 0)
    (T : Matrix (F × Fin d) (Fin d) ℂ) (α β : ℂ)
    (hshape : T * qubitEmbed d =
      α • flagTensor φ₀ (qubitEmbed d) + β • flagTensor φ₁ (ZU d (U₀ * V) * qubitEmbed d)) :
    star (tdVecOf φ₀ (tdBasisVec hd U₀ 0)) ⬝ᵥ (T *ᵥ tdBasisVec hd U₀ 1) = 0 ∧
      star (tdVecOf φ₁ (tdBasisVec hd U₀ 0)) ⬝ᵥ (T *ᵥ tdBasisVec hd U₀ 1) =
        β * ZU d V (lvl hd 0) (lvl hd 1) ∧
      star (tdVecOf φ₁ (tdBasisVec hd U₀ 1)) ⬝ᵥ (T *ᵥ tdBasisVec hd U₀ 1) =
        β * ZU d V (lvl hd 1) (lvl hd 1) := by
  have h₁₀ : star φ₁ ⬝ᵥ φ₀ = 0 := by
    have hs := Matrix.star_dotProduct φ₀ φ₁
    rw [h₀₁] at hs
    exact star_eq_zero.mp hs.symm
  rw [td_shape_mulVec_basisVec hd U₀ V φ₀ φ₁ T α β hshape 1]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, td_star_vecOf_dotProduct,
    tdBasisVec_dot hd hU₀, tdBasisVec_dot_ZU hd hU₀, h₁, h₀₁, h₁₀]
  refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma td_star_comb_dot {ι : Type*} [Fintype ι] (a b : ℂ) (v₁ v₂ w : ι → ℂ) :
    star (a • v₁ + b • v₂) ⬝ᵥ w = star a * (star v₁ ⬝ᵥ w) + star b * (star v₂ ⬝ᵥ w) := by
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]

end TDHelpers

/-! ### The theorem (TD-12) -/

/-- **The isometry on qubit inputs** (TD-12, step).  Paper: `qubit.tex:36-42`, "Pad to $q$ calls
and purify, keeping the environment bits in order. On qubit inputs its isometry must satisfy
$V_U\ket\psi=\ket\psi\,a_U+Z_U\ket\psi\,b_U$. The vectors $a_U,b_U$ include the distinct flags
$\ket+,\ket-$ and $\|b_U\|^2=p_U$."
The purification is the family of path operators `T_π = tree.pathOp (oracleKraus d M U) π`
(`PathKraus`: a path records the instrument outcomes and the environment bit of every call, in
order, so no padding is needed).  If the circuit is an exact flagged flip at the basis `U`, with
flip probability `p` and unit flag vectors `φ₀, φ₁`, then on qubit inputs
`T_π E = α_π |φ₀⟩ ⊗ E + β_π |φ₁⟩ ⊗ Z_U E` for every path `π`, with `∑_π |α_π|² = 1 - p` and
`∑_π |β_π|² = p`.  In the paper's notation `a_U = (α_π φ₀)_π` and `b_U = (β_π φ₁)_π`, so
`‖b_U‖² = p`.  (This step does not use the orthogonality of the flags.) -/
theorem flaggedFlipAt_shape {M F : Type} [Fintype M] [DecidableEq M] [Fintype F] [DecidableEq F]
    {d q : ℕ} (hd : 2 ≤ d) (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d))
    {φ₀ φ₁ : F → ℂ} (h₀ : star φ₀ ⬝ᵥ φ₀ = 1) (h₁ : star φ₁ ⬝ᵥ φ₁ = 1)
    {U : Matrix.unitaryGroup (Fin 2) ℂ} {p : ℝ}
    (h : FlaggedFlipAt hd tree (vecMulVec φ₀ (star φ₀)) (vecMulVec φ₁ (star φ₁)) U p) :
    ∃ α β : tree.Path → ℂ,
      (∀ π, tree.pathOp (oracleKraus d M U) π * qubitEmbed d =
        α π • flagTensor φ₀ (qubitEmbed d) + β π • flagTensor φ₁ (ZU d U * qubitEmbed d)) ∧
      ∑ π, star (α π) * α π = ((1 - p : ℝ) : ℂ) ∧ ∑ π, star (β π) * β π = ((p : ℝ) : ℂ) := by
  let T : tree.Path → Matrix (F × Fin d) (Fin 2) ℂ :=
    fun π => tree.pathOp (oracleKraus d M U) π * qubitEmbed d
  let R₀ : Matrix (F × Fin d) (Fin 2) ℂ := flagTensor φ₀ (qubitEmbed d)
  let R₁ : Matrix (F × Fin d) (Fin 2) ℂ := flagTensor φ₁ (ZU d U * qubitEmbed d)
  have hmap := td_flaggedFlipAt_map_eq hd tree φ₀ φ₁ U p h
  have key : ∀ Y : Matrix (F × Fin d) (Fin 2) ℂ,
      ∑ π, star (tdIp Y (T π)) * tdIp Y (T π) =
        ((1 - p : ℝ) : ℂ) * (star (tdIp Y R₀) * tdIp Y R₀) +
          ((p : ℝ) : ℂ) * (star (tdIp Y R₁) * tdIp Y R₁) := by
    intro Y
    rw [← tdQuad_ofKraus T Y, hmap, tdQuad_add, tdQuad_smul, tdQuad_smul,
      tdQuad_ofKraus (fun _ : Unit => R₀) Y, tdQuad_ofKraus (fun _ : Unit => R₁) Y,
      Fintype.sum_unique, Fintype.sum_unique]
  have h00 : tdIp R₀ R₀ = 2 := by
    simp only [tdIp, R₀, td_flagTensor_conjTranspose_mul, h₀, one_smul,
      td_qubitEmbed_conjTranspose_mul hd, Matrix.trace_one, Fintype.card_fin]
    norm_num
  let U' : Matrix (Fin 2) (Fin 2) ℂ := U
  have hW : (U' * tdZ * U'ᴴ)ᴴ * (U' * tdZ * U'ᴴ) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, td_tdZ_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U'ᴴ U', td_unitary_left U.2, Matrix.one_mul,
      ← Matrix.mul_assoc tdZ tdZ, td_tdZ_mul_self, Matrix.one_mul, td_unitary_right U.2]
  have h11 : tdIp R₁ R₁ = 2 := by
    have hZE : (ZU d U * qubitEmbed d)ᴴ * (ZU d U * qubitEmbed d) = 1 := by
      rw [td_ZU_mul_qubitEmbed hd, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (qubitEmbed d)ᴴ, td_qubitEmbed_conjTranspose_mul hd, Matrix.one_mul]
      exact hW
    simp only [tdIp, R₁, td_flagTensor_conjTranspose_mul, h₁, one_smul, hZE, Matrix.trace_one,
      Fintype.card_fin]
    norm_num
  have h01 : tdIp R₀ R₁ = 0 := by
    have htr : ((U : Matrix (Fin 2) (Fin 2) ℂ) * tdZ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace =
        0 := by
      rw [Matrix.trace_mul_cycle, td_unitary_left U.2, Matrix.one_mul, td_tdZ_trace]
    simp only [tdIp, R₀, R₁, td_flagTensor_conjTranspose_mul, Matrix.trace_smul, smul_eq_mul,
      td_ZU_mul_qubitEmbed hd, ← Matrix.mul_assoc (qubitEmbed d)ᴴ,
      td_qubitEmbed_conjTranspose_mul hd, Matrix.one_mul, htr, mul_zero]
  have h10 : tdIp R₁ R₀ = 0 := by rw [tdIp_swap, h01, star_zero]
  refine ⟨fun π => (1 / 2 : ℂ) * tdIp R₀ (T π), fun π => (1 / 2 : ℂ) * tdIp R₁ (T π), ?_, ?_, ?_⟩
  · intro π
    set D : Matrix (F × Fin d) (Fin 2) ℂ :=
      T π - ((1 / 2 : ℂ) * tdIp R₀ (T π)) • R₀ - ((1 / 2 : ℂ) * tdIp R₁ (T π)) • R₁
    have hlin : ∀ Y : Matrix (F × Fin d) (Fin 2) ℂ, tdIp Y D =
        tdIp Y (T π) - ((1 / 2 : ℂ) * tdIp R₀ (T π)) * tdIp Y R₀ -
          ((1 / 2 : ℂ) * tdIp R₁ (T π)) * tdIp Y R₁ := by
      intro Y
      rw [tdIp_sub_right, tdIp_sub_right, tdIp_smul_right, tdIp_smul_right]
    have hR0D : tdIp R₀ D = 0 := by rw [hlin, h00, h01]; ring
    have hR1D : tdIp R₁ D = 0 := by rw [hlin, h10, h11]; ring
    have hDR0 : tdIp D R₀ = 0 := by rw [tdIp_swap, hR0D, star_zero]
    have hDR1 : tdIp D R₁ = 0 := by rw [tdIp_swap, hR1D, star_zero]
    have hQ : ∑ π', star (tdIp D (T π')) * tdIp D (T π') = 0 := by
      rw [key D, hDR0, hDR1]
      simp
    have hDT : tdIp D (T π) = 0 :=
      td_eq_zero_of_sum_star_mul_self (fun π' => tdIp D (T π')) hQ π
    have hDD : tdIp D D = 0 := by rw [hlin D, hDT, hDR0, hDR1]; ring
    have hD0 : D = 0 := tdIp_self_eq_zero hDD
    dsimp only [D] at hD0
    rw [sub_sub, sub_eq_zero] at hD0
    exact hD0
  · have hR := key R₀
    rw [h00, h01, star_zero, mul_zero, mul_zero, add_zero] at hR
    have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hsum : ∑ π, star ((1 / 2 : ℂ) * tdIp R₀ (T π)) * ((1 / 2 : ℂ) * tdIp R₀ (T π)) =
        (1 / 4 : ℂ) * ∑ π, star (tdIp R₀ (T π)) * tdIp R₀ (T π) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [star_mul', hs]
      ring
    rw [hsum, hR]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
    ring
  · have hR := key R₁
    rw [h10, h11, star_zero, mul_zero, mul_zero, zero_add] at hR
    have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hsum : ∑ π, star ((1 / 2 : ℂ) * tdIp R₁ (T π)) * ((1 / 2 : ℂ) * tdIp R₁ (T π)) =
        (1 / 4 : ℂ) * ∑ π, star (tdIp R₁ (T π)) * tdIp R₁ (T π) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [star_mul', hs]
      ring
    rw [hsum, hR]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
    ring

/-- **TD-12: a flagged phase flip never succeeds** (general form: orthonormal pure flags).
Paper: `qubit.tex:34-36`, "Suppose a finite circuit applies $Z_U$ with probability $p_U$ and
otherwise returns the input, exactly for every $U$. If it ever succeeds, choose coordinates so
$p_I>0$."; the proof ends with "The right side is $p_I>0$." against a purely imaginary left side
(`qubit.tex:84-85`).  Restated at `intro.tex:96-97`: "In a finite circuit, exactness on both
outcomes for every basis forces the probability of a flip to be zero".
Read as: let a finite circuit (any memory `M`, flag register `F` and budget `q`), with the device
`D_U` in both slots, map every qubit input state `ρ` exactly to
`(1 - p U) |φ₀⟩⟨φ₀| ⊗ ρ + p U |φ₁⟩⟨φ₁| ⊗ Z_U ρ Z_U†`, for every qubit unitary `U`, where `φ₀, φ₁`
are orthonormal flag vectors (the paper's "distinct flags", `qubit.tex:41`).  Then the flip
probability vanishes: `p U = 0` for every `U`.  Nothing is assumed about the function `p`. -/
theorem flaggedFlipWith_pure_prob_eq_zero {M F : Type} [Fintype M] [DecidableEq M] [Fintype F]
    [DecidableEq F] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d))
    {φ₀ φ₁ : F → ℂ} (h₀ : star φ₀ ⬝ᵥ φ₀ = 1) (h₁ : star φ₁ ⬝ᵥ φ₁ = 1)
    (h₀₁ : star φ₀ ⬝ᵥ φ₁ = 0) {p : Matrix.unitaryGroup (Fin 2) ℂ → ℝ}
    (h : FlaggedFlipWith hd tree (vecMulVec φ₀ (star φ₀)) (vecMulVec φ₁ (star φ₁)) p) :
    ∀ U, p U = 0 := by
  intro U₀
  obtain ⟨α, β, hshape₀, -, hβ⟩ := flaggedFlipAt_shape hd tree h₀ h₁ (h U₀)
  let u₀ : Fin d → ℂ := tdBasisVec hd U₀ 0
  let u₁ : Fin d → ℂ := tdBasisVec hd U₀ 1
  let v₀₀ : F × Fin d → ℂ := tdVecOf φ₀ u₀
  let v₁₀ : F × Fin d → ℂ := tdVecOf φ₁ u₀
  let v₁₁ : F × Fin d → ℂ := tdVecOf φ₁ u₁
  let P : tree.Path → Matrix (F × Fin d) (Fin d) ℂ := tree.pathOp (oracleKraus d M U₀)
  let Z₀ : CMatrix (Fin d × M) := ZU d U₀ ⊗ₖ (1 : CMatrix M)
  let Du : tree.Path → Matrix (F × Fin d) (Fin d) ℂ :=
    tree.pathDeriv (oracleKraus d M U₀) (fun _ => Z₀)
  let Dw : tree.Path → Matrix (F × Fin d) (Fin d) ℂ :=
    tree.pathDeriv (oracleKraus d M U₀) ![Z₀, -Z₀]
  have hP0 : ∀ π, P π *ᵥ u₀ = α π • v₀₀ + β π • v₁₀ := by
    intro π
    have hs : P π * qubitEmbed d =
        α π • flagTensor φ₀ (qubitEmbed d) + β π • flagTensor φ₁ (ZU d (U₀ * 1) * qubitEmbed d) := by
      simpa only [mul_one] using hshape₀ π
    have hmul := td_shape_mulVec_basisVec hd U₀ 1 φ₀ φ₁ (P π) (α π) (β π) hs 0
    simpa only [mul_one, td_ZU_mulVec_basisVec0 hd U₀.2] using hmul
  have hf11_zero : ∀ π, star v₁₁ ⬝ᵥ (P π *ᵥ u₁) = -β π := by
    intro π
    have hs : P π * qubitEmbed d =
        α π • flagTensor φ₀ (qubitEmbed d) + β π • flagTensor φ₁ (ZU d (U₀ * 1) * qubitEmbed d) := by
      simpa only [mul_one] using hshape₀ π
    have heq := (td_shape_eqs hd U₀.2 1 h₁ h₀₁ (P π) (α π) (β π) hs).2.2
    have hz : ZU d 1 (lvl hd 1) (lvl hd 1) = -1 := by
      rw [ZU_one]
      simp [Zq, lvl_val]
    rw [heq, hz]
    ring
  have hx : ∀ π, star v₀₀ ⬝ᵥ (Du π *ᵥ u₁) = 0 ∧ star v₁₀ ⬝ᵥ (Du π *ᵥ u₁) = -2 * β π := by
    intro π
    have hT := ICO.BudgetQueryTree.Tree.hasMatDerivAt_pathOp
      (fun s => oracleKraus d M (U₀ * qubitCurve Gx s)) (fun _ => Z₀) 0
      (fun j => td_oracleKraus_hasMatDerivAt_x M hd U₀ j) tree π
    simp only [qubitCurve_zero, mul_one] at hT
    have hd00 := td_hasDerivAt_inner_mulVec hT v₀₀ u₁
    have hd10 := td_hasDerivAt_inner_mulVec hT v₁₀ u₁
    have hd11 := td_hasDerivAt_inner_mulVec hT v₁₁ u₁
    have hcurve : ∀ t : ℝ,
        star v₀₀ ⬝ᵥ (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gx t)) π *ᵥ u₁) = 0 ∧
          (star v₁₀ ⬝ᵥ (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gx t)) π *ᵥ u₁)) *
              ZU d (qubitCurve Gx t) (lvl hd 1) (lvl hd 1) =
            (star v₁₁ ⬝ᵥ (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gx t)) π *ᵥ u₁)) *
              ZU d (qubitCurve Gx t) (lvl hd 0) (lvl hd 1) := by
      intro t
      let Ut : Matrix.unitaryGroup (Fin 2) ℂ :=
        ⟨U₀ * qubitCurve Gx t, mul_mem U₀.2 (qubitCurve_Gx_mem_unitaryGroup t)⟩
      obtain ⟨αt, βt, hst, -, -⟩ := flaggedFlipAt_shape hd tree h₀ h₁ (h Ut)
      have heqs := td_shape_eqs hd U₀.2 (qubitCurve Gx t) h₁ h₀₁
        (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gx t)) π) (αt π) (βt π) (hst π)
      refine ⟨heqs.1, ?_⟩
      rw [heqs.2.1, heqs.2.2]
      ring
    have hz01 : HasDerivAt (fun t => ZU d (qubitCurve Gx t) (lvl hd 0) (lvl hd 1)) (-2) 0 := by
      have e : (fun t => ZU d (qubitCurve Gx t) (lvl hd 0) (lvl hd 1)) =
          fun t : ℝ => -((Real.sin (2 * t) : ℝ) : ℂ) := funext (ZU_x_01 hd)
      rw [e]
      exact td_hasDerivAt_neg_sin_two
    have hz11 : HasDerivAt (fun t => ZU d (qubitCurve Gx t) (lvl hd 1) (lvl hd 1)) 0 0 := by
      have e : (fun t => ZU d (qubitCurve Gx t) (lvl hd 1) (lvl hd 1)) =
          fun t : ℝ => -((Real.cos (2 * t) : ℝ) : ℂ) := funext (ZU_x_11 hd)
      rw [e]
      exact td_hasDerivAt_neg_cos_two
    refine ⟨?_, ?_⟩
    · exact deriv_eq_of_forall_eq (fun t => (hcurve t).1) hd00 (hasDerivAt_const 0 (0 : ℂ))
    · have hprod := deriv_eq_of_forall_eq (fun t => (hcurve t).2) (hd10.fun_mul hz11)
        (hd11.fun_mul hz01)
      rw [ZU_x_01 hd, ZU_x_11 hd, qubitCurve_zero, mul_one] at hprod
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one,
        neg_zero] at hprod
      change star v₁₀ ⬝ᵥ (Du π *ᵥ u₁) * -1 + 0 = 0 + star v₁₁ ⬝ᵥ (P π *ᵥ u₁) * -2 at hprod
      rw [hf11_zero π] at hprod
      linear_combination -hprod
  have hy : ∀ π, star v₀₀ ⬝ᵥ (Dw π *ᵥ u₁) = 0 ∧ star v₁₀ ⬝ᵥ (Dw π *ᵥ u₁) = -2 * β π := by
    intro π
    have hT := ICO.BudgetQueryTree.Tree.hasMatDerivAt_pathOp
      (fun s => oracleKraus d M (U₀ * qubitCurve Gy s))
      (fun j => Complex.I • ![Z₀, -Z₀] j) 0
      (fun j => td_oracleKraus_hasMatDerivAt_y M hd U₀ j) tree π
    rw [ICO.BudgetQueryTree.Tree.pathDeriv_smul] at hT
    simp only [qubitCurve_zero, mul_one] at hT
    have hd00 := td_hasDerivAt_inner_mulVec hT v₀₀ u₁
    have hd10 := td_hasDerivAt_inner_mulVec hT v₁₀ u₁
    have hd11 := td_hasDerivAt_inner_mulVec hT v₁₁ u₁
    have hcurve : ∀ t : ℝ,
        star v₀₀ ⬝ᵥ (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gy t)) π *ᵥ u₁) = 0 ∧
          (star v₁₀ ⬝ᵥ (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gy t)) π *ᵥ u₁)) *
              ZU d (qubitCurve Gy t) (lvl hd 1) (lvl hd 1) =
            (star v₁₁ ⬝ᵥ (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gy t)) π *ᵥ u₁)) *
              ZU d (qubitCurve Gy t) (lvl hd 0) (lvl hd 1) := by
      intro t
      let Ut : Matrix.unitaryGroup (Fin 2) ℂ :=
        ⟨U₀ * qubitCurve Gy t, mul_mem U₀.2 (qubitCurve_Gy_mem_unitaryGroup t)⟩
      obtain ⟨αt, βt, hst, -, -⟩ := flaggedFlipAt_shape hd tree h₀ h₁ (h Ut)
      have heqs := td_shape_eqs hd U₀.2 (qubitCurve Gy t) h₁ h₀₁
        (tree.pathOp (oracleKraus d M (U₀ * qubitCurve Gy t)) π) (αt π) (βt π) (hst π)
      refine ⟨heqs.1, ?_⟩
      rw [heqs.2.1, heqs.2.2]
      ring
    have hz01 : HasDerivAt (fun t => ZU d (qubitCurve Gy t) (lvl hd 0) (lvl hd 1))
        (-(Complex.I * 2)) 0 := by
      have e : (fun t => ZU d (qubitCurve Gy t) (lvl hd 0) (lvl hd 1)) =
          fun t : ℝ => -(Complex.I * ((Real.sin (2 * t) : ℝ) : ℂ)) := funext (ZU_y_01 hd)
      rw [e]
      exact td_hasDerivAt_neg_I_sin_two
    have hz11 : HasDerivAt (fun t => ZU d (qubitCurve Gy t) (lvl hd 1) (lvl hd 1)) 0 0 := by
      have e : (fun t => ZU d (qubitCurve Gy t) (lvl hd 1) (lvl hd 1)) =
          fun t : ℝ => -((Real.cos (2 * t) : ℝ) : ℂ) := funext (ZU_y_11 hd)
      rw [e]
      exact td_hasDerivAt_neg_cos_two
    refine ⟨?_, ?_⟩
    · have h0 := deriv_eq_of_forall_eq (fun t => (hcurve t).1) hd00 (hasDerivAt_const 0 (0 : ℂ))
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
      exact mul_left_cancel₀ Complex.I_ne_zero (by simpa using h0)
    · have hprod := deriv_eq_of_forall_eq (fun t => (hcurve t).2) (hd10.fun_mul hz11)
        (hd11.fun_mul hz01)
      rw [ZU_y_01 hd, ZU_y_11 hd, qubitCurve_zero, mul_one, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul] at hprod
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one,
        neg_zero] at hprod
      change Complex.I * (star v₁₀ ⬝ᵥ (Dw π *ᵥ u₁)) * -1 + 0 =
        0 + star v₁₁ ⬝ᵥ (P π *ᵥ u₁) * -(Complex.I * 2) at hprod
      rw [hf11_zero π] at hprod
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      linear_combination -hprod
  have hcore := ICO.BudgetQueryTree.Tree.twistForm_core (oracleKraus d M U₀)
    (td_oracleKraus_h01 M hd U₀.2) (td_oracleKraus_h10 M hd U₀.2)
    (oracleKraus_complete M hd U₀.2) Z₀ tree u₀ u₁
  have hR : ∑ π, star (P π *ᵥ u₀) ⬝ᵥ (Du π *ᵥ u₁) = (-2 : ℂ) * ((p U₀ : ℝ) : ℂ) := by
    have hπ : ∀ π, star (P π *ᵥ u₀) ⬝ᵥ (Du π *ᵥ u₁) = (-2 : ℂ) * (star (β π) * β π) := by
      intro π
      rw [hP0 π, td_star_comb_dot, (hx π).1, (hx π).2]
      ring
    rw [Finset.sum_congr rfl fun π _ => hπ π, ← Finset.mul_sum, hβ]
  have hL : tree.twistForm (fun π => P π *ᵥ u₀) (fun π => Dw π *ᵥ u₁) =
      (-2 : ℂ) * tree.twistForm (W := Unit) (fun π _ => β π) (fun π _ => β π) := by
    have hfun : (fun π => P π *ᵥ u₀) = fun π => α π • v₀₀ + β π • v₁₀ := funext hP0
    have hg0 : (fun (π : tree.Path) (_ : Unit) => star v₀₀ ⬝ᵥ (Dw π *ᵥ u₁)) = fun _ => 0 := by
      funext π _; exact (hy π).1
    have hg1 : (fun (π : tree.Path) (_ : Unit) => star v₁₀ ⬝ᵥ (Dw π *ᵥ u₁)) =
        fun π => (-2 : ℂ) • fun (_ : Unit) => β π := by
      funext π _
      rw [(hy π).2]
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [hfun, ICO.BudgetQueryTree.Tree.twistForm_add_left,
      ICO.BudgetQueryTree.Tree.twistForm_scalarize tree α,
      ICO.BudgetQueryTree.Tree.twistForm_scalarize tree β, hg0, hg1,
      ICO.BudgetQueryTree.Tree.twistForm_zero_right,
      ICO.BudgetQueryTree.Tree.twistForm_smul_right]
    ring
  have hJ : tree.twistForm (W := Unit) (fun π _ => β π) (fun π _ => β π) = ((p U₀ : ℝ) : ℂ) := by
    have hc : (-2 : ℂ) * tree.twistForm (W := Unit) (fun π _ => β π) (fun π _ => β π) =
        (-2 : ℂ) * ((p U₀ : ℝ) : ℂ) := by
      rw [← hL, ← hR]
      exact hcore
    exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) hc
  have hanti := ICO.BudgetQueryTree.Tree.twistForm_antisymm tree (W := Unit)
    (fun π _ => β π) (fun π _ => β π)
  rw [hJ, show star ((p U₀ : ℝ) : ℂ) = ((p U₀ : ℝ) : ℂ) from Complex.conj_ofReal _] at hanti
  have hp0 : ((p U₀ : ℝ) : ℂ) = 0 := by
    have h2 : (2 : ℂ) * ((p U₀ : ℝ) : ℂ) = 0 := by linear_combination hanti
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact Complex.ofReal_eq_zero.mp hp0

/-- **TD-12: a flagged phase flip never succeeds** (classical flags).  Paper: `qubit.tex:34-36`,
"Suppose a finite circuit applies $Z_U$ with probability $p_U$ and otherwise returns the input,
exactly for every $U$. If it ever succeeds, choose coordinates so $p_I>0$." (the proof refutes
$p_I>0$, `qubit.tex:84-85`); `intro.tex:96-97`, "In a finite circuit, exactness on both outcomes
for every basis forces the probability of a flip to be zero".
Read as: if a finite circuit, with the device `D_U` in both slots, outputs exactly
`(1 - p U) |f₀⟩⟨f₀| ⊗ ρ + p U |f₁⟩⟨f₁| ⊗ Z_U ρ Z_U†` on every qubit input state `ρ`, for every
qubit unitary `U`, with distinct classical flags `f₀ ≠ f₁`, then `p U = 0` for every `U`.
This is the case `φᵢ = |fᵢ⟩` of `flaggedFlipWith_pure_prob_eq_zero`. -/
theorem flaggedFlip_prob_eq_zero {M F : Type} [Fintype M] [DecidableEq M] [Fintype F]
    [DecidableEq F] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d))
    {f₀ f₁ : F} (hf : f₀ ≠ f₁) {p : Matrix.unitaryGroup (Fin 2) ℂ → ℝ}
    (h : FlaggedFlip hd tree f₀ f₁ p) :
    ∀ U, p U = 0 := by
  have hs : ∀ f : F,
      Matrix.single f f (1 : ℂ) = vecMulVec (Pi.single f 1) (star (Pi.single f 1)) := by
    intro f
    rw [Pi.star_single, star_one]
    exact Matrix.single_eq_single_vecMulVec_single f f
  have h' : FlaggedFlipWith hd tree (vecMulVec (Pi.single f₀ 1) (star (Pi.single f₀ 1)))
      (vecMulVec (Pi.single f₁ 1) (star (Pi.single f₁ 1))) p := by
    rw [← hs f₀, ← hs f₁]
    exact h
  exact flaggedFlipWith_pure_prob_eq_zero hd tree (by simp) (by simp) (by simp [hf]) h'

/-! ### Theorem 1 is the case `p ≡ 1/2` -/

/-- The amplitude `1/√2` of the control states `|±⟩` of eq. (3) (`qubit.tex:22-24`). -/
def flagAmp : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- `|+⟩ = (|0⟩ + |1⟩)/√2` on the control qubit: the switch's flag "input returned" in eq. (3)
(`qubit.tex:22-24`). -/
def flagPlus : Fin 2 → ℂ := ![flagAmp, flagAmp]

/-- `|−⟩ = (|0⟩ − |1⟩)/√2` on the control qubit: the switch's flag "`Z_U` applied" in eq. (3)
(`qubit.tex:22-24`). -/
def flagMinus : Fin 2 → ℂ := ![flagAmp, -flagAmp]

/-- `1/√2` is real. -/
private theorem star_flagAmp : star flagAmp = flagAmp := by
  show star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  exact Complex.conj_ofReal _

/-- `(1/√2)² = 1/2`. -/
private theorem flagAmp_mul_self : flagAmp * flagAmp = 1 / 2 := by
  show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- `|+⟩` is a unit vector: a flag state of the proof of Theorem 1 (`qubit.tex:41`, "The vectors
$a_U,b_U$ include the distinct flags $\ket+,\ket-$"). -/
theorem flagPlus_dot_self : star flagPlus ⬝ᵥ flagPlus = 1 := by
  simp only [flagPlus, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_flagAmp, flagAmp_mul_self]
  norm_num

/-- `|−⟩` is a unit vector: a flag state of the proof of Theorem 1 (`qubit.tex:41`, "The vectors
$a_U,b_U$ include the distinct flags $\ket+,\ket-$"). -/
theorem flagMinus_dot_self : star flagMinus ⬝ᵥ flagMinus = 1 := by
  simp only [flagMinus, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_neg, star_flagAmp, neg_mul_neg, flagAmp_mul_self]
  norm_num

/-- `|+⟩ ⊥ |−⟩`: the flags of the proof of Theorem 1 are distinct (`qubit.tex:41`, "The vectors
$a_U,b_U$ include the distinct flags $\ket+,\ket-$"). -/
theorem flagPlus_dot_flagMinus : star flagPlus ⬝ᵥ flagMinus = 0 := by
  simp only [flagPlus, flagMinus, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_flagAmp, mul_neg, flagAmp_mul_self]
  norm_num

/-- `|+⟩⟨+|` is `Reflection.plusProj`, the control state of the no-flip branch of eq. (3)
(`qubit.tex:20-24`, "Hence for $D_U$ in both slots and control $\ket+$, the switch gives
$\rho\longmapsto\tfrac12\proj+\otimes\rho+\tfrac12\proj-\otimes Z_U\rho Z_U$"). -/
theorem vecMulVec_flagPlus : vecMulVec flagPlus (star flagPlus) = plusProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMulVec_apply, flagPlus, plusProj, star_flagAmp, flagAmp_mul_self]

/-- `|−⟩⟨−|` is `Reflection.minusProj`, the control state of the flip branch of eq. (3)
(`qubit.tex:20-24`, "Hence for $D_U$ in both slots and control $\ket+$, the switch gives
$\rho\longmapsto\tfrac12\proj+\otimes\rho+\tfrac12\proj-\otimes Z_U\rho Z_U$"). -/
theorem vecMulVec_flagMinus : vecMulVec flagMinus (star flagMinus) = minusProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMulVec_apply, flagMinus, minusProj, star_flagAmp, flagAmp_mul_self]

/-- `Z = diag(1, -1) ⊕ 0` is Hermitian (a copy of a private lemma of `Reflection`). -/
private theorem zq_conjTranspose {d : ℕ} : (Zq d)ᴴ = Zq d := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Zq, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · have hji : j ≠ i := Ne.symm hij
    simp [Zq, hij, hji]

/-- `Z_U = Ũ Z Ũ†` is Hermitian (a copy of a private lemma of `Reflection`). -/
private theorem zU_conjTranspose {d : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (ZU d U)ᴴ = ZU d U := by
  simp only [ZU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    zq_conjTranspose, Matrix.mul_assoc]

/-- **The switch is a flagged flip with `p = 1/2` and the flags `|±⟩`** (eq. (3)).  Paper:
`qubit.tex:20-25`, "Hence for $D_U$ in both slots and control $\ket+$, the switch gives
$\rho\longmapsto\tfrac12\proj+\otimes\rho+\tfrac12\proj-\otimes Z_U\rho Z_U$", and
`intro.tex:93-95`, "Switching two calls applies a phase flip in that basis with probability $1/2$
and otherwise returns the input intact. Measuring $X$ on the control tells us which."
For every qubit unitary `U` and every qubit input `ρ` (placed on the levels `0, 1` of `ℂ^d`), the
switch of `D_U` with itself, control `|+⟩` (`ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U)
(mixKraus d U)`, the target of `exact_simulation`), outputs exactly
`flaggedFlipOut d |+⟩⟨+| |−⟩⟨−| U (1/2) (E ρ E†)`: it applies `Z_U` with probability `1/2`, flagged
by `|−⟩`, and otherwise returns the input, flagged by `|+⟩`.  This is
`Reflection.switch_reflection_apply_mix` with `Z_U† = Z_U`. -/
theorem switchMap_mix_eq_flaggedFlipOut {d : ℕ} (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U)
        (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) =
      flaggedFlipOut d plusProj minusProj U (1 / 2) (qubitEmbed d * ρ * (qubitEmbed d)ᴴ) := by
  rw [switch_reflection_apply_mix hd U.2 ρ, flaggedFlipOut, zU_conjTranspose]
  congr 2 <;> norm_num

/-- **An exact simulator of the switch would be a flagged flip with `p ≡ 1/2`.**  Paper:
`intro.tex:93-95`, "Switching two calls applies a phase flip in that basis with probability $1/2$
and otherwise returns the input intact. Measuring $X$ on the control tells us which."; this is
eq. (3) (`qubit.tex:20-25`).  If a circuit reproduces exactly, for every qubit basis `U`, the
switch of `D_U` with itself with control `|+⟩` (the target of `exact_simulation`), then it is a
flagged flip with the control states `|+⟩⟨+|`, `|−⟩⟨−|` as flags and `p ≡ 1/2`.
By Theorem 1 the hypothesis is never met; the content of this step is the unconditional identity
`switchMap_mix_eq_flaggedFlipOut`, from which it is proved, so the derivation of Theorem 1 in
`exact_simulation_of_flaggedFlip` does not rest on Theorem 1 itself. -/
theorem flaggedFlipWith_of_switch {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (hex : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd U.2))
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
            (mixKraus_complete hd U.2))).map =
        ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U)) :
    FlaggedFlipWith hd tree plusProj minusProj (fun _ => 1 / 2) := by
  intro U ρ
  rw [hex U]
  exact switchMap_mix_eq_flaggedFlipOut hd U ρ.matrix

/-- **Theorem 1 as the case `p ≡ 1/2` of TD-12.**  Paper: the proof of Theorem 1 begins with the
general claim (`qubit.tex:33-35`): "Suppose a finite circuit applies $Z_U$ with probability $p_U$
and otherwise returns the input, exactly for every $U$."; Theorem 1 (`intro.tex:86-89`): "For
$d\ge2$, no finite ordinary circuit simulates the switch exactly even with control $\ket+$ and
$A=B$ a uniform mixture of two unknown unitaries."
The statement of `Indefinite.exact_simulation`, derived as the paper derives it: by eq. (3)
(`switchMap_mix_eq_flaggedFlipOut`) an exact simulator would be a flagged flip with
`p ≡ 1/2 ≠ 0` and the flags `|±⟩` (`flaggedFlipWith_of_switch`), which
`flaggedFlipWith_pure_prob_eq_zero` excludes. -/
theorem exact_simulation_of_flaggedFlip {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}
    (hd : 2 ≤ d) (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d)) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd U.2))
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
            (mixKraus_complete hd U.2))).map ≠
        ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U) := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  have hflip : FlaggedFlipWith hd tree (vecMulVec flagPlus (star flagPlus))
      (vecMulVec flagMinus (star flagMinus)) (fun _ => (1 / 2 : ℝ)) := by
    rw [vecMulVec_flagPlus, vecMulVec_flagMinus]
    exact flaggedFlipWith_of_switch hd tree hcon
  have h := flaggedFlipWith_pure_prob_eq_zero hd tree flagPlus_dot_self flagMinus_dot_self
    flagPlus_dot_flagMinus hflip 1
  norm_num at h

/-! ### Non-vacuity checks -/

private def tdFlagOp {F : Type} [DecidableEq F] {d : ℕ} (f : F) (A : CMatrix (Fin d)) :
    Matrix (F × Fin d) (Fin d) ℂ :=
  Matrix.of fun x j => if x.1 = f then A x.2 j else 0

private lemma td_flagOp_conjTranspose_mul {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}
    (f : F) (A : CMatrix (Fin d)) :
    (tdFlagOp f A)ᴴ * tdFlagOp f A = Aᴴ * A := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tdFlagOp, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hgf; simp [hgf]
  · intro h; exact absurd (Finset.mem_univ f) h

private lemma td_flagOp_conj {F : Type} [DecidableEq F] {d : ℕ} (f : F) (A X : CMatrix (Fin d)) :
    tdFlagOp f A * X * (tdFlagOp f A)ᴴ = Matrix.single f f (1 : ℂ) ⊗ₖ (A * X * Aᴴ) := by
  ext ⟨g, i⟩ ⟨g', i'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tdFlagOp, Matrix.of_apply,
    Matrix.kronecker_apply, Matrix.single]
  by_cases hg : g = f <;> by_cases hg' : g' = f
  · subst hg; subst hg'; simp
  · simp [hg, hg', Ne.symm hg']
  · simp [hg, hg', Ne.symm hg]
  · simp [hg, hg', Ne.symm hg]

private lemma td_sqrt_ofReal_mul {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

/-- **The hypothesis of TD-12 is satisfiable** (a check, not a claim of the paper): for every
`d ≥ 2`, memory `M`, flags `f₀, f₁` and budget `q`, the circuit with no calls that returns its input
with the flag `f₀` is a flagged flip with `p ≡ 0`.  So `flaggedFlip_prob_eq_zero`
(`qubit.tex:34-36`, "Suppose a finite circuit applies $Z_U$ with probability $p_U$ and otherwise
returns the input, exactly for every $U$.") is not vacuous: `p ≡ 0` is the only possibility. -/
theorem flaggedFlip_zero_satisfiable {M F : Type} [Fintype M] [DecidableEq M] [Fintype F]
    [DecidableEq F] {d q : ℕ} (hd : 2 ≤ d) (f₀ f₁ : F) :
    ∃ tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d),
      FlaggedFlip hd tree f₀ f₁ (fun _ => 0) := by
  have hK : ∑ _ : Unit, (tdFlagOp f₀ (1 : CMatrix (Fin d)))ᴴ * tdFlagOp f₀ 1 = 1 := by
    rw [Fintype.sum_unique, td_flagOp_conjTranspose_mul, Matrix.conjTranspose_one, Matrix.one_mul]
  let after : Channel (Fin d) (F × Fin d) :=
    ICO.EmbeddingChannels.krausChannel (fun _ : Unit => tdFlagOp f₀ (1 : CMatrix (Fin d))) hK
  refine ⟨ICO.BudgetQueryTree.Tree.stop after, fun U ρ => ?_⟩
  rw [ICO.BudgetQueryTree.Tree.stop_map]
  change MatrixMap.ofKraus (fun _ : Unit => tdFlagOp f₀ (1 : CMatrix (Fin d)))
      (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) =
    flaggedFlipOut d (Matrix.single f₀ f₀ 1) (Matrix.single f₁ f₁ 1) U 0
      (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ)
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique,
    td_flagOp_conj, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, flaggedFlipOut,
    sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]

/-- **For one known basis the flagged flip is possible** (a check, not a claim of the paper): for
each fixed `U₀` and each `p₀ ∈ [0, 1]`, a circuit with no calls, built from `U₀`, applies `Z_{U₀}`
with probability `p₀` (flag `f₁`) and otherwise returns the input (flag `f₀`), exactly.  So
`flaggedFlip_prob_eq_zero` rests on the quantifier in "exactly for every $U$" (`qubit.tex:35`), as
it should, and not on a mismatch between `flaggedFlipOut` and the outputs of circuits. -/
theorem flaggedFlipAt_known_basis {M F : Type} [Fintype M] [DecidableEq M] [Fintype F]
    [DecidableEq F] {d q : ℕ} (hd : 2 ≤ d) (f₀ f₁ : F) (U₀ : Matrix.unitaryGroup (Fin 2) ℂ)
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    ∃ tree : ICO.BudgetQueryTree.Tree (Fin d × M) (F × Fin d) q (Fin d),
      FlaggedFlipAt hd tree (Matrix.single f₀ f₀ 1) (Matrix.single f₁ f₁ 1) U₀ p₀ := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := (U₀ : Matrix (Fin 2) (Fin 2) ℂ) * tdZ * (U₀ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have hUs : (U₀ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem U₀.2
    exact mul_mem (mul_mem U₀.2 td_tdZ_mem_unitaryGroup) hUs
  let V₀ : CMatrix (Fin d) := liftQubit d W
  have hV₀ : V₀ᴴ * V₀ = 1 := td_liftQubit_unitary_left hd hW
  let K : Fin 2 → Matrix (F × Fin d) (Fin d) ℂ :=
    ![((Real.sqrt (1 - p₀) : ℝ) : ℂ) • tdFlagOp f₀ 1,
      ((Real.sqrt p₀ : ℝ) : ℂ) • tdFlagOp f₁ V₀]
  have hK : ∑ j : Fin 2, (K j)ᴴ * K j = 1 := by
    rw [Fin.sum_univ_two]
    simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, td_flagOp_conjTranspose_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, hV₀]
    have hs0 : star (((Real.sqrt (1 - p₀) : ℝ) : ℂ)) = ((Real.sqrt (1 - p₀) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hs1 : star (((Real.sqrt p₀ : ℝ) : ℂ)) = ((Real.sqrt p₀ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [hs0, hs1, td_sqrt_ofReal_mul (sub_nonneg.mpr hp₁), td_sqrt_ofReal_mul hp₀, ← add_smul]
    have hsum : ((1 - p₀ : ℝ) : ℂ) + ((p₀ : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [hsum, one_smul]
  let after : Channel (Fin d) (F × Fin d) := ICO.EmbeddingChannels.krausChannel K hK
  refine ⟨ICO.BudgetQueryTree.Tree.stop after, fun ρ => ?_⟩
  rw [ICO.BudgetQueryTree.Tree.stop_map]
  change MatrixMap.ofKraus K (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) =
    flaggedFlipOut d (Matrix.single f₀ f₀ 1) (Matrix.single f₁ f₁ 1) U₀ p₀
      (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ)
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, K,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, td_flagOp_conj, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, flaggedFlipOut]
  have hs0 : star (((Real.sqrt (1 - p₀) : ℝ) : ℂ)) = ((Real.sqrt (1 - p₀) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs1 : star (((Real.sqrt p₀ : ℝ) : ℂ)) = ((Real.sqrt p₀ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hs0, hs1, td_sqrt_ofReal_mul (sub_nonneg.mpr hp₁), td_sqrt_ofReal_mul hp₀]
  have hVE : V₀ * qubitEmbed d = ZU d U₀ * qubitEmbed d := by
    rw [td_liftQubit_mul_qubitEmbed hd, td_ZU_mul_qubitEmbed hd]
  have hconj : V₀ * (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) * V₀ᴴ =
      ZU d U₀ * (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) * (ZU d U₀)ᴴ := by
    calc V₀ * (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) * V₀ᴴ
        = (V₀ * qubitEmbed d) * ρ.matrix * (V₀ * qubitEmbed d)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (ZU d U₀ * qubitEmbed d) * ρ.matrix * (ZU d U₀ * qubitEmbed d)ᴴ := by rw [hVE]
      _ = ZU d U₀ * (qubitEmbed d * ρ.matrix * (qubitEmbed d)ᴴ) * (ZU d U₀)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hconj]

end

end TD
end Indefinite
