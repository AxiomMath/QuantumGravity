import QG.Scalar.BlackHoles.Records.Histories.SelectedHistoryBounds
import QG.Scalar.BlackHoles.Records.Histories.LateHistoryBlocks
import QG.Scalar.BlackHoles.Records.Histories.HistoryEventMarginal

/-! Finite end-block and mixed-input tests formed from the concrete path laws. -/

noncomputable section
open scoped Classical ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Simultaneous trace-zero output block control. The occurrence of each
individual end dimension keeps the additive contribution inverse in that
dimension after converting the Frobenius bound to trace norm. -/
theorem selectedHistoryMatrix_centered_trace_secondMoment
    (hR : 0 < R) {m : ℕ} (hm : m ≤ t.slots*t.rounds)
    (E : Finset ℕ) (hE : ∀ e ∈ E, 0 < e ∧ e ≤ s₀)
    (S : Finset (Path t)) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hX : Matrix.trace X = 0)
    (Pmax : ℕ → ℝ) (hPmax : ∀ e ∈ E, 0 ≤ Pmax e)
    (hprob : ∀ π ∈ S, ∀ e ∈ E, prior t π m = e → pathLaw t π m ≤ Pmax e) :
    realAverage (fun z => (∑ e ∈ E,
      matrixTraceNorm (selectedHistoryMatrix t z S m e (fun _ => X))) ^ 2) ≤
      (E.card : ℝ) * ∑ e ∈ E,
        let dim := (D d R e : ℝ)
        dim * (Pmax e * (1 + 2 * (s₀+1) / dim) ^ m) * ‖X‖ ^ 2 +
          (8 * (s₀+2) * (s₀+1) ^ 3 * (m : ℝ) ^ 3 / dim) *
            (1 + 2 / dim) ^ m * matrixTraceNorm X ^ 2 := by
  refine (selectedHistoryMatrix_traceNorm_secondMoment_le t E S m (fun _ => X)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun e hem => ?_
  obtain ⟨he, he₀⟩ := hE e hem
  let dim := (D d R e : ℝ)
  have hd : 0 < dim := by
    dsimp only [dim]
    exact_mod_cast dim_pos d R e
  have h := selectedHistorySecondMoment_centered t hR he hm S τ hS le_rfl he₀ X hX
    (hPmax e hem) (fun π hπ => hprob π hπ e hem)
  dsimp only at h ⊢
  refine (mul_le_mul_of_nonneg_left h hd.le).trans_eq ?_
  change dim * _ = dim * _ * ‖X‖ ^ 2 + _
  rw [mul_add]
  congr 1
  · ring
  · dsimp only [dim]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hd' : (D d R e : ℝ) ≠ 0 := hd.ne'
    field_simp [hd']
    ring

/-- A single draw controls the trace-zero block sum at any finite list of
tests from their individual squared mean budgets. -/
theorem historyTraceBlock_tests_simultaneous {I : Type} [Fintype I]
    (Q : I → Draw t → ℝ)
    (b η : I → ℝ) (hη : ∀ j, 0 < η j)
    (hb : ∀ j, realAverage (fun z => Q j z ^ 2) ≤ b j) :
    1 - (∑ j, b j / (η j)^2) ≤ probabilityOf (fun z => ∀ j, Q j z < η j) := by
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  refine probabilityOf_forall_fintype_lower _ _ (fun j => ?_) le_rfl
  simp only [not_lt]
  have h := probabilityOf_markov (Q j · ^ 2) (fun z => sq_nonneg _) (sq_pos_of_pos (hη j))
  rw [← realAverage_formula] at h
  refine (probabilityOf_mono (larger := fun z => (η j)^2 ≤ Q j z ^ 2) (fun z hz => ?_)).trans
    (h.trans (div_le_div_of_nonneg_right (hb j) (sq_nonneg _)))
  exact pow_le_pow_left₀ (hη j).le hz _

/-- The simultaneous mixed-input comparison for the whole numerical law.
The common event works on every prefix and all of the supplied densities. -/
theorem matrixHistoryDiscrepancy_full_simultaneous
    (hR : 0 < R) {I : Type} [Fintype I]
    (ρ : I → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, Matrix.trace (ρ i) = 1)
    {n : ℕ} (hn : n ≤ t.slots*t.rounds) (floor : ℕ) {η : ℝ} (hη : 0 < η)
    (b : ℕ → ℝ) (hb : ∀ m ≤ n, pathEventWeight t (fun π => prior t π m < floor) ≤ b m) :
    1 - (Fintype.card I : ℝ) * (n+1) * ((n : ℝ) ^ 2 *
      (2 * (s₀+1) / (D d R floor : ℝ)) / η ^ 2) ≤
      probabilityOf (fun z : Draw t => ∀ i m, m ≤ n →
        matrixHistoryDiscrepancy t z (ρ i) m 0 ≤ 2 * η + 2 * b m) := by
  refine (matrixHistoryDiscrepancy_simultaneous t hR ρ hρ ht hn floor hη).trans ?_
  apply probabilityOf_mono
  intro z hz i m hm
  have h := matrixHistoryDiscrepancy_full_le_event t hR z (ρ i) (hρ i) (ht i)
    (hm.trans hn) floor
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hz i ⟨m, Nat.lt_succ_of_le hm⟩).le (by norm_num))
    (mul_le_mul_of_nonneg_left (hb m hm) (by norm_num)))

end QG.Scalar.Records
