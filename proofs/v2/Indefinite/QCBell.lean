import Indefinite.QCFamily
import Indefinite.SimulationEdges

/-!
# Proposition 8: the Bell-pair input, the error functional and the output observables

Blueprint module for the proof of Proposition 8 (`Indefinite.qubit_cubic_lower_bound`).

* `qcBellMatrix d`, `qcBell d hd` : the input "fixed Bell pair on two target levels and an untouched
  reference" (the same matrix as `Indefinite.bellPairInput`, which is defined in the main file);
* `bellVec hd A k` : the (unnormalized) output vector `(o, r) ↦ A_k(o, r)` of a Kraus operator on
  the Bell pair; `bell_output` : the output state is `½ ∑_k |bellVec_k⟩⟨bellVec_k|`;
* `bell_test` : for a contraction `E` the two expectations differ by at most `4` times the trace
  distance ("conditioning on the reference at most doubles the trace distance");
* `simErr hd tree K hK` : the trace distance appearing in Proposition 8;
* `eb hd a` : the basis vector `|a⟩` of level `a ∈ {0, 1}`;
* fibre observables on control ⊗ target (`Fin 2 × Fin d`, control first): `ctrlX d = X_C`,
  `tgt0 d` the projector of the target onto `|0⟩` (the paper's `a` is `tgt0 v₀`, `b` the rest), and
  `shift10 d = 1_C ⊗ |0⟩⟨1|` (moves "`c` to the desired target bit").
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite
noncomputable section

variable {d : ℕ}

/-- The Bell pair `(|0,0⟩ + |1,1⟩)/√2` on (target level, reference qubit), as a density matrix. -/
def qcBellMatrix (d : ℕ) : CMatrix (Fin d × Fin 2) :=
  Matrix.of fun x y =>
    if (x.1 : ℕ) = (x.2 : ℕ) ∧ (y.1 : ℕ) = (y.2 : ℕ) then (1 / 2 : ℂ) else 0

namespace QCBellAux

/-- The unnormalized Bell vector `|0,0⟩ + |1,1⟩`. -/
def bellDiag (d : ℕ) : Fin d × Fin 2 → ℂ := fun x => if (x.1 : ℕ) = (x.2 : ℕ) then 1 else 0

theorem qcBellMatrix_eq (d : ℕ) :
    qcBellMatrix d = (1 / 2 : ℂ) • Matrix.vecMulVec (bellDiag d) (star (bellDiag d)) := by
  ext x y
  simp only [qcBellMatrix, bellDiag, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  by_cases hx : (x.1 : ℕ) = (x.2 : ℕ) <;> by_cases hy : (y.1 : ℕ) = (y.2 : ℕ) <;> simp [hx, hy]

theorem half_nonneg : (0 : ℂ) ≤ 1 / 2 := by
  have h : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  rw [← h]
  exact Complex.zero_le_real.mpr (by norm_num)

theorem val_eq_iff (hd : 2 ≤ d) (i : Fin d) (a : Fin 2) : (i : ℕ) = (a : ℕ) ↔ i = lvl hd a := by
  rw [Fin.ext_iff, lvl_val]

theorem sum_diag (hd : 2 ≤ d) (a : Fin 2) :
    ∑ i : Fin d, (if (i : ℕ) = (a : ℕ) then (1 / 2 : ℂ) else 0) = 1 / 2 := by
  rw [Finset.sum_eq_single (lvl hd a)]
  · rw [if_pos (lvl_val hd a)]
  · intro i _ hi
    rw [if_neg (fun h => hi ((val_eq_iff hd i a).mp h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

end QCBellAux

theorem qcBellMatrix_posSemidef (d : ℕ) : (qcBellMatrix d).PosSemidef := by
  rw [QCBellAux.qcBellMatrix_eq]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul QCBellAux.half_nonneg

theorem qcBellMatrix_trace (hd : 2 ≤ d) : (qcBellMatrix d).trace = 1 := by
  have h : (qcBellMatrix d).trace =
      ∑ a : Fin 2, ∑ i : Fin d, (if (i : ℕ) = (a : ℕ) then (1 / 2 : ℂ) else 0) := by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
    simp only [Matrix.diag_apply, qcBellMatrix, Matrix.of_apply]
    by_cases h : (i : ℕ) = (a : ℕ) <;> simp [h]
  rw [h, Fin.sum_univ_two, QCBellAux.sum_diag hd, QCBellAux.sum_diag hd]
  norm_num

/-- The Bell-pair input state. -/
def qcBell (d : ℕ) (hd : 2 ≤ d) : State (Fin d × Fin 2) where
  matrix := qcBellMatrix d
  pos := qcBellMatrix_posSemidef d
  trace_eq_one := qcBellMatrix_trace hd

/-- Output vector of the Kraus operator `A k` on the (unnormalized) Bell pair. -/
def bellVec {O κ : Type} (hd : 2 ≤ d) (A : κ → Matrix O (Fin d) ℂ) (k : κ) : O × Fin 2 → ℂ :=
  fun x => A k x.1 (lvl hd x.2)

/-- The output of `Φ ⊗ id` on the Bell pair is `½ ∑_k |bellVec_k⟩⟨bellVec_k|`. -/
theorem bell_output {O κ : Type} [Fintype O] [DecidableEq O] [Fintype κ] (hd : 2 ≤ d)
    (Φ : Channel (Fin d) O) (A : κ → Matrix O (Fin d) ℂ) (hA : Φ.map = MatrixMap.ofKraus A) :
    ((Φ.prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd)).matrix =
      (1 / 2 : ℂ) • ∑ k, Matrix.vecMulVec (bellVec hd A k) (star (bellVec hd A k)) := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  change MatrixMap.kron Φ.map (Channel.idChannel (Fin 2)).map (qcBellMatrix d) (b, r) (b', r') = _
  rw [MatrixMap.kron_idChannel_apply_slice, hA]
  show MatrixMap.ofKraus A (fun i i' => qcBellMatrix d (i, r) (i', r')) b b' = _
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, bellVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_eq_single (lvl hd r')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (lvl hd r)]
    · simp only [qcBellMatrix, Matrix.of_apply, lvl_val, and_self, ↓reduceIte,
        Matrix.conjTranspose_apply]
      ring
    · intro i _ hi
      have hi' : ¬ ((i : ℕ) = (r : ℕ)) := fun h => hi ((QCBellAux.val_eq_iff hd i r).mp h)
      simp only [qcBellMatrix, Matrix.of_apply, hi', false_and, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    have hj' : ¬ ((j : ℕ) = (r' : ℕ)) := fun h => hj ((QCBellAux.val_eq_iff hd j r').mp h)
    rw [Matrix.mul_apply]
    simp only [qcBellMatrix, Matrix.of_apply, hj', and_false, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

namespace QCBellAux

/-- `⟨a, E a⟩ = Tr(|a⟩⟨a| E)`. -/
theorem dot_eq_trace {X : Type*} [Fintype X] (a : X → ℂ) (E : CMatrix X) :
    star a ⬝ᵥ (E *ᵥ a) = (Matrix.vecMulVec a (star a) * E).trace := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, Matrix.dotProduct_mulVec, dotProduct_comm]

theorem sum_dot_eq_trace {X ι : Type*} [Fintype X] [Fintype ι] (v : ι → X → ℂ)
    (E : CMatrix X) :
    ∑ k, star (v k) ⬝ᵥ (E *ᵥ v k) =
      ((∑ k, Matrix.vecMulVec (v k) (star (v k))) * E).trace := by
  rw [Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun k _ => dot_eq_trace (v k) E)

/-- The test inequality for two states given as halves of sums of rank-one matrices:
`|Tr(E (2ρ - 2σ))| ≤ 2 ‖ρ - σ‖₁ = 4 TD(ρ, σ)` for a contraction `E`. -/
theorem test_bound {X κ κ' : Type*} [Fintype X] [DecidableEq X] [Fintype κ] [Fintype κ']
    (ρ σ : State X) (a : κ → X → ℂ) (b : κ' → X → ℂ)
    (ha : ρ.matrix = (1 / 2 : ℂ) • ∑ k, Matrix.vecMulVec (a k) (star (a k)))
    (hb : σ.matrix = (1 / 2 : ℂ) • ∑ k, Matrix.vecMulVec (b k) (star (b k)))
    (E : CMatrix X) (hE : Eᴴ * E ≤ 1) :
    ‖(∑ k, star (a k) ⬝ᵥ (E *ᵥ a k)) - ∑ k, star (b k) ⬝ᵥ (E *ᵥ b k)‖ ≤
      4 * ρ.normalizedTraceDistance σ := by
  have hA' : ∑ k, Matrix.vecMulVec (a k) (star (a k)) = (2 : ℂ) • ρ.matrix := by
    rw [ha, smul_smul]
    norm_num
  have hB' : ∑ k, Matrix.vecMulVec (b k) (star (b k)) = (2 : ℂ) • σ.matrix := by
    rw [hb, smul_smul]
    norm_num
  have hkey : ‖((ρ.matrix - σ.matrix) * E).trace‖ ≤ traceNorm (ρ.matrix - σ.matrix) :=
    traceNorm_variational_contraction_abs_trace_le (ρ.matrix - σ.matrix) E hE
  have hTD : ρ.normalizedTraceDistance σ = (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) := rfl
  rw [sum_dot_eq_trace a E, sum_dot_eq_trace b E, hA', hB', ← Matrix.trace_sub,
    ← Matrix.sub_mul, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, hTD]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  linarith

end QCBellAux

/-- **Tests.**  For a contraction `E` on output ⊗ reference, the expectations of `E` in the two
outputs (computed from Kraus families) differ by at most four times their trace distance. -/
theorem bell_test {O κ κ' : Type} [Fintype O] [DecidableEq O] [Fintype κ] [Fintype κ']
    (hd : 2 ≤ d) (Φ Ψ : Channel (Fin d) O) (A : κ → Matrix O (Fin d) ℂ)
    (B : κ' → Matrix O (Fin d) ℂ) (hA : Φ.map = MatrixMap.ofKraus A)
    (hB : Ψ.map = MatrixMap.ofKraus B) (E : CMatrix (O × Fin 2)) (hE : Eᴴ * E ≤ 1) :
    ‖(∑ k, star (bellVec hd A k) ⬝ᵥ (E *ᵥ bellVec hd A k)) -
        ∑ k, star (bellVec hd B k) ⬝ᵥ (E *ᵥ bellVec hd B k)‖ ≤
      4 * ((Φ.prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd)).normalizedTraceDistance
        ((Ψ.prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd)) := by
  exact QCBellAux.test_bound _ _ _ _ (bell_output hd Φ A hA) (bell_output hd Ψ B hB) E hE

/-- The error of Proposition 8: trace distance between the circuit and the switch (control `|+⟩`),
both in parallel with the identity on the reference, on the Bell pair. -/
def simErr {M : Type} [Fintype M] [DecidableEq M] {q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1) : ℝ :=
  (((tree.channel (ICO.AllChannelDilation.oracleChannel (M := M) K hK)
        (ICO.AllChannelDilation.oracleChannel (M := M) K hK)).prod
      (Channel.idChannel (Fin 2))).applyState (qcBell d hd)).normalizedTraceDistance
    (((plusSwitchChannel K K hK hK).prod (Channel.idChannel (Fin 2))).applyState (qcBell d hd))

/-- `bell_test` for the circuit and the switch of `simErr`: the circuit's Kraus operators are its
path operators (`Tree.channel_map_eq_ofKraus`), the switch's are `switchKraus (K i) (K j)`. -/
theorem simErr_test {M : Type} [Fintype M] [DecidableEq M] {q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (K : Fin 2 → CMatrix (Fin d)) (hK : ∑ j, (K j)ᴴ * K j = 1)
    (E : CMatrix ((Fin 2 × Fin d) × Fin 2)) (hE : Eᴴ * E ≤ 1) :
    ‖(∑ π, star (bellVec hd (tree.pathOp (liftK M K)) π) ⬝ᵥ
          (E *ᵥ bellVec hd (tree.pathOp (liftK M K)) π)) -
        ∑ ij : Fin 2 × Fin 2,
          star (bellVec hd (fun ij : Fin 2 × Fin 2 =>
              ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2)) ij) ⬝ᵥ
            (E *ᵥ bellVec hd (fun ij : Fin 2 × Fin 2 =>
              ICO.EmbeddedSwitch.switchKraus (K ij.1) (K ij.2)) ij)‖ ≤
      4 * simErr hd tree K hK := by
  unfold simErr
  refine bell_test hd _ _ _ _ ?_ ?_ E hE
  · exact ICO.BudgetQueryTree.Tree.channel_map_eq_ofKraus (liftK M K) (by rfl) (by rfl) tree
  · rfl

/-- The basis vector `|a⟩` of the qubit level `a`. -/
def eb (hd : 2 ≤ d) (a : Fin 2) : Fin d → ℂ := Pi.single (lvl hd a) 1

/-- The Bell output vector of a path operator is the path vector of the input `|r⟩`. -/
theorem bellVec_pathOp {M : Type} [Fintype M] [DecidableEq M] {q : ℕ} (hd : 2 ≤ d)
    (tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d))
    (Ko : Fin 2 → CMatrix (Fin d × M)) (π : tree.Path) (x : (Fin 2 × Fin d) × Fin 2) :
    bellVec hd (tree.pathOp Ko) π x = tree.pv Ko (eb hd x.2) π x.1 := by
  show tree.pathOp Ko π x.1 (lvl hd x.2) = (tree.pathOp Ko π *ᵥ Pi.single (lvl hd x.2) 1) x.1
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- `X` on the control, identity on the target. -/
def ctrlX (d : ℕ) : CMatrix (Fin 2 × Fin d) :=
  Matrix.of fun x y => if x.2 = y.2 ∧ x.1 ≠ y.1 then 1 else 0

/-- The projector of the target onto `|0⟩`. -/
def tgt0 (d : ℕ) : CMatrix (Fin 2 × Fin d) :=
  Matrix.of fun x y => if x = y ∧ (x.2 : ℕ) = 0 then 1 else 0

/-- `1_C ⊗ |0⟩⟨1|` on the target. -/
def shift10 (d : ℕ) : CMatrix (Fin 2 × Fin d) :=
  Matrix.of fun x y => if x.1 = y.1 ∧ (x.2 : ℕ) = 0 ∧ (y.2 : ℕ) = 1 then 1 else 0

theorem vsq_eb (hd : 2 ≤ d) (a : Fin 2) : vsq (eb hd a) = 1 := by
  rw [vsq, Finset.sum_eq_single (lvl hd a)]
  · simp [eb]
  · intro b _ hb
    simp [eb, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `X_C` and the target projector are Hermitian and commute. -/
theorem fibre_facts :
    (ctrlX d)ᴴ = ctrlX d ∧ (tgt0 d)ᴴ = tgt0 d ∧ ctrlX d * tgt0 d = tgt0 d * ctrlX d := by
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply]
    simp only [ctrlX, Matrix.of_apply]
    by_cases h : x.2 = y.2 ∧ x.1 ≠ y.1
    · have h' : y.2 = x.2 ∧ y.1 ≠ x.1 := ⟨h.1.symm, Ne.symm h.2⟩
      rw [if_pos h, if_pos h', star_one]
    · have h' : ¬ (y.2 = x.2 ∧ y.1 ≠ x.1) := fun h' => h ⟨h'.1.symm, Ne.symm h'.2⟩
      rw [if_neg h, if_neg h', star_zero]
  · ext x y
    rw [Matrix.conjTranspose_apply]
    simp only [tgt0, Matrix.of_apply]
    by_cases h : x = y
    · subst h
      split_ifs <;> simp
    · have h' : ¬ (y = x ∧ ((y.2 : Fin d) : ℕ) = 0) := fun h' => h h'.1.symm
      have h'' : ¬ (x = y ∧ ((x.2 : Fin d) : ℕ) = 0) := fun h'' => h h''.1
      rw [if_neg h', if_neg h'', star_zero]
  · ext x y
    have h1 : (ctrlX d * tgt0 d) x y = ctrlX d x y * tgt0 d y y := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single y (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h)
      simp [tgt0, hz]
    have h2 : (tgt0 d * ctrlX d) x y = tgt0 d x x * ctrlX d x y := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single x (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h)
      simp [tgt0, Ne.symm hz]
    rw [h1, h2]
    simp only [ctrlX, tgt0, Matrix.of_apply, true_and]
    by_cases h : x.2 = y.2 ∧ x.1 ≠ y.1
    · rw [if_pos h, h.1, one_mul, mul_one]
    · rw [if_neg h, zero_mul, mul_zero]

namespace QCBellAux

theorem fin2_ne_iff (a b : Fin 2) : a ≠ b ↔ b = Fin.rev a := by
  revert a b
  decide

/-- The flip of the control qubit. -/
def flipC (d : ℕ) : Fin 2 × Fin d ≃ Fin 2 × Fin d := Equiv.prodCongr Fin.revPerm (Equiv.refl _)

/-- `X_C` permutes the coordinates: `(X_C v)(c, t) = v(1 - c, t)`. -/
theorem ctrlX_mulVec (v : Fin 2 × Fin d → ℂ) (x : Fin 2 × Fin d) :
    (ctrlX d *ᵥ v) x = v (flipC d x) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (flipC d x)]
  · have h : x.2 = (flipC d x).2 ∧ x.1 ≠ (flipC d x).1 := ⟨rfl, (fin2_ne_iff _ _).mpr rfl⟩
    simp only [ctrlX, Matrix.of_apply]
    rw [if_pos h, one_mul]
  · intro y _ hy
    have h : ¬ (x.2 = y.2 ∧ x.1 ≠ y.1) := by
      rintro ⟨h2, h1⟩
      apply hy
      refine Prod.ext ?_ ?_
      · exact (fin2_ne_iff _ _).mp h1
      · exact h2.symm
    simp only [ctrlX, Matrix.of_apply]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem vsq_ctrlX_mulVec (v : Fin 2 × Fin d → ℂ) : vsq (ctrlX d *ᵥ v) = vsq v := by
  unfold vsq
  simp only [ctrlX_mulVec]
  exact Equiv.sum_comp (flipC d) (fun x => ‖v x‖ ^ 2)

end QCBellAux

/-- `X_C` is unitary. -/
theorem pnorm_fib_ctrlX {P : Type*} [Fintype P] (f : P → Fin 2 × Fin d → ℂ) :
    pnorm (fib (ctrlX d) f) = pnorm f := by
  unfold pnorm psq
  congr 1
  exact Finset.sum_congr rfl (fun π _ => QCBellAux.vsq_ctrlX_mulVec (f π))

end
end Indefinite
