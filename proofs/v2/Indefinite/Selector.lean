import Indefinite.Visibility

/-!
# Storing the choice of box in a selector (end of Appendix B)

"Let `E` have Kraus operators `|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`.  Measure the selector qubit, call
the indicated box and flip the selector. […] Store the desired control in the selector and switch
`E` with itself with physical control `|+⟩`.  Only mixed Kraus pairs survive.  XOR the selector
into the physical control. […] Discarding the physical control gives `SW[A,B]`."

Selector ⊗ target is `n ⊕ n` (`inl` = selector `0`).  The switch of `E` with itself acts on
`(n ⊕ n) ⊕ (n ⊕ n)` (the outer summand is the physical control).  `selector_switch` is the exact
identity `decode ∘ SW[E,E] ∘ (|+⟩⟨+| ⊗ ·) = SW[A,B]`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable

namespace Indefinite
noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Kraus operators of the selector channel: `|1⟩⟨0| ⊗ A_i` and `|0⟩⟨1| ⊗ B_j`. -/
def selectorKraus {I J : Type} (A : I → Matrix n n ℂ) (B : J → Matrix n n ℂ) :
    I ⊕ J → Matrix (n ⊕ n) (n ⊕ n) ℂ
  | .inl i => Matrix.fromBlocks 0 0 (A i) 0
  | .inr j => Matrix.fromBlocks 0 (B j) 0 0

omit [Fintype n] [DecidableEq n] in
/-- Finite sums of block matrices are computed blockwise. -/
private lemma selector_fromBlocks_sum {ι : Type*} (s : Finset ι) (P Q R T : ι → Matrix n n ℂ) :
    ∑ k ∈ s, Matrix.fromBlocks (P k) (Q k) (R k) (T k) =
      Matrix.fromBlocks (∑ k ∈ s, P k) (∑ k ∈ s, Q k) (∑ k ∈ s, R k) (∑ k ∈ s, T k) := by
  ext (a | a) (b | b) <;> simp [Matrix.sum_apply]

theorem selectorKraus_complete {I J : Type} [Fintype I] [Fintype J]
    (A : I → Matrix n n ℂ) (B : J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ k, (selectorKraus A B k)ᴴ * selectorKraus A B k = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [selectorKraus, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [selector_fromBlocks_sum, selector_fromBlocks_sum, Matrix.fromBlocks_add, hA, hB]
  simp

/-- The index of `(n ⊕ n) ⊕ (n ⊕ n)` whose physical control becomes `c` after XOR-ing the selector
of `x` into it. -/
def xorIndex (c : Bool) (x : n ⊕ n) : (n ⊕ n) ⊕ (n ⊕ n) :=
  if xor c x.isRight then Sum.inr x else Sum.inl x

/-- XOR the selector into the physical control, then discard the physical control. -/
def selectorDecode (Y : Matrix ((n ⊕ n) ⊕ (n ⊕ n)) ((n ⊕ n) ⊕ (n ⊕ n)) ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.of fun x y => ∑ c : Bool, Y (xorIndex c x) (xorIndex c y)

omit [Fintype n] [DecidableEq n] in
/-- The decoding is additive (finite sums). -/
private lemma selectorDecode_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix ((n ⊕ n) ⊕ (n ⊕ n)) ((n ⊕ n) ⊕ (n ⊕ n)) ℂ) :
    selectorDecode (∑ k ∈ s, f k) = ∑ k ∈ s, selectorDecode (f k) := by
  ext x y
  simp only [selectorDecode, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

omit [Fintype n] [DecidableEq n] in
private lemma selectorDecode_zero :
    selectorDecode (0 : Matrix ((n ⊕ n) ⊕ (n ⊕ n)) ((n ⊕ n) ⊕ (n ⊕ n)) ℂ) = 0 := by
  ext x y
  simp [selectorDecode]

omit [Fintype n] [DecidableEq n] in
/-- The decoding of a matrix given by its four physical-control blocks: the selector blocks are
read off from the physical-control blocks matching the selector. -/
private lemma selectorDecode_fromBlocks (P Q R T : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    selectorDecode (Matrix.fromBlocks P Q R T) =
      Matrix.fromBlocks (P.toBlocks₁₁ + T.toBlocks₁₁) (Q.toBlocks₁₂ + R.toBlocks₁₂)
        (R.toBlocks₂₁ + Q.toBlocks₂₁) (T.toBlocks₂₂ + P.toBlocks₂₂) := by
  ext (a | a) (b | b) <;>
    simp [selectorDecode, xorIndex, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, add_comm]

omit [DecidableEq n] in
private lemma selector_switchKraus_inl_inl (P P' : Matrix n n ℂ) :
    switchKraus (Matrix.fromBlocks 0 0 P 0) (Matrix.fromBlocks 0 0 P' 0) = 0 := by
  simp [switchKraus, Matrix.fromBlocks_multiply]

omit [DecidableEq n] in
private lemma selector_switchKraus_inr_inr (Q Q' : Matrix n n ℂ) :
    switchKraus (Matrix.fromBlocks 0 Q 0 0) (Matrix.fromBlocks 0 Q' 0 0) = 0 := by
  simp [switchKraus, Matrix.fromBlocks_multiply]

omit [DecidableEq n] in
/-- The two mixed Kraus pairs `(inl i, inr j)` and `(inr j, inl i)` together give the `(i, j)` term
of the switch after decoding. -/
private lemma selector_mixed (P Q : Matrix n n ℂ) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    selectorDecode (switchKraus (Matrix.fromBlocks 0 0 P 0) (Matrix.fromBlocks 0 Q 0 0) *
        plusTarget X * (switchKraus (Matrix.fromBlocks 0 0 P 0) (Matrix.fromBlocks 0 Q 0 0))ᴴ) +
      selectorDecode (switchKraus (Matrix.fromBlocks 0 Q 0 0) (Matrix.fromBlocks 0 0 P 0) *
        plusTarget X * (switchKraus (Matrix.fromBlocks 0 Q 0 0) (Matrix.fromBlocks 0 0 P 0))ᴴ) =
      switchKraus P Q * X * (switchKraus P Q)ᴴ := by
  obtain ⟨X₁, X₂, X₃, X₄, rfl⟩ :
      ∃ X₁ X₂ X₃ X₄ : Matrix n n ℂ, X = Matrix.fromBlocks X₁ X₂ X₃ X₄ :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks X).symm⟩
  simp only [switchKraus, plusTarget, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_smul, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, smul_zero, selectorDecode_fromBlocks, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← add_smul] <;> norm_num

/-- Switching the selector channel with itself (physical control `|+⟩`, the desired control
stored in the selector), XOR-ing and discarding the physical control gives `SW[A,B]` exactly. -/
theorem selector_switch {I J : Type} [Fintype I] [Fintype J]
    (A : I → Matrix n n ℂ) (B : J → Matrix n n ℂ) (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    selectorDecode (fullSwitch (selectorKraus A B) (selectorKraus A B) (plusTarget X)) =
      fullSwitch A B X := by
  have h₁ : ∀ i i' : I, selectorDecode
      (switchKraus (selectorKraus A B (.inl i)) (selectorKraus A B (.inl i')) * plusTarget X *
        (switchKraus (selectorKraus A B (.inl i)) (selectorKraus A B (.inl i')))ᴴ) = 0 := by
    intro i i'
    simp only [selectorKraus, selector_switchKraus_inl_inl, Matrix.zero_mul,
      Matrix.conjTranspose_zero, Matrix.mul_zero, selectorDecode_zero]
  have h₂ : ∀ j j' : J, selectorDecode
      (switchKraus (selectorKraus A B (.inr j)) (selectorKraus A B (.inr j')) * plusTarget X *
        (switchKraus (selectorKraus A B (.inr j)) (selectorKraus A B (.inr j')))ᴴ) = 0 := by
    intro j j'
    simp only [selectorKraus, selector_switchKraus_inr_inr, Matrix.zero_mul,
      Matrix.conjTranspose_zero, Matrix.mul_zero, selectorDecode_zero]
  have h₃ : ∀ (i : I) (j : J), selectorDecode
      (switchKraus (selectorKraus A B (.inl i)) (selectorKraus A B (.inr j)) * plusTarget X *
        (switchKraus (selectorKraus A B (.inl i)) (selectorKraus A B (.inr j)))ᴴ) +
      selectorDecode
      (switchKraus (selectorKraus A B (.inr j)) (selectorKraus A B (.inl i)) * plusTarget X *
        (switchKraus (selectorKraus A B (.inr j)) (selectorKraus A B (.inl i)))ᴴ) =
      switchKraus (A i) (B j) * X * (switchKraus (A i) (B j))ᴴ :=
    fun i j => selector_mixed (A i) (B j) X
  unfold fullSwitch
  simp only [selectorDecode_sum]
  simp only [Fintype.sum_sum_type, h₁, h₂, Finset.sum_const_zero, zero_add, add_zero]
  simp only [← h₃, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

end
end Indefinite
