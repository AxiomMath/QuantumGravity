import QG.Scalar.BlackHoles.Records.Histories.HistoryTests
import QG.Scalar.BlackHoles.Records.Histories.HistoryInputEntries

/-! The finite late test on the entries of the same initial encoded column. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Trace-norm fluctuation of a centered entry of an encoded finite input.
The late price retains the actual Frobenius norm of the input entry and
uses its uniform trace-norm bound of two. -/
theorem historyInputEntry_late_secondMoment
    (hR : 0 < R) {m : ℕ} (hm : m ≤ t.slots*t.rounds)
    (E : Finset ℕ) (hE : ∀ e ∈ E, 0 < e ∧ e ≤ s₀)
    (S : Finset (Path t)) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {A i : Type*} [Fintype A] [DecidableEq i]
    (V : i → Matrix (Fin (D d R s₀)) A ℂ)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hV : ∀ a b, ((V b)ᴴ * V a).trace = if a = b then 1 else 0) (a b : i)
    (Pmax : ℕ → ℝ) (hPmax : ∀ e ∈ E, 0 ≤ Pmax e)
    (hprob : ∀ π ∈ S, ∀ e ∈ E, prior t π m = e → pathLaw t π m ≤ Pmax e) :
    let X := historyInputEntry V ρ a b
    realAverage (fun z => (∑ e ∈ E,
      matrixTraceNorm (selectedHistoryMatrix t z S m e (fun _ => X))) ^ 2) ≤
      (E.card : ℝ) * ∑ e ∈ E,
        let dim := (D d R e : ℝ)
        dim * (Pmax e * (1 + 2 * (s₀+1) / dim) ^ m) * ‖X‖ ^ 2 +
          (32 * (s₀+2) * (s₀+1) ^ 3 * (m : ℝ) ^ 3 / dim) * (1 + 2 / dim) ^ m := by
  let X := historyInputEntry V ρ a b
  obtain ⟨hX, hn⟩ := historyInputEntry_trace_and_traceNorm_le_two V ρ hρ htrace hV a b
  have hsq : matrixTraceNorm X ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (matrixTraceNorm_nonneg _) hn 2
  refine (selectedHistoryMatrix_centered_trace_secondMoment t hR hm E hE S τ hS X hX
    Pmax hPmax hprob).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (Nat.cast_nonneg _)
  dsimp only
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
  ring

end QG.Scalar.Records
