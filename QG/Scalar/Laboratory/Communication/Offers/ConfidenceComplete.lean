import QG.Scalar.Laboratory.Communication.Offers.ConfidenceProjection
import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Witness.IdleHistories

/-! Complete nonselective confidence error, including any originally
correlated countable idle. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing Recognition Witness QG.Scalar.Records
open scoped InnerProductSpace

def confidenceProjectionChannel {H : Hilbert} (P : Op H)
    (hP : ConfidenceProjection P) : Channel H H where
  toOperation := twoBranch P (1-P) fun v => (confidenceProjection_split P hP v).le
  total := sumUnital (confidenceProjection_split P hP)

theorem confidenceProjectionChannel_pull {H : Hilbert} (P : Op H) (hP : ConfidenceProjection P)
    (B : Op H) :
    (confidenceProjectionChannel P hP).pull B = sandwich P B + sandwich (1-P) B := rfl

private theorem amplify_projection {H : Hilbert} (R : Type) [Countable R] (P : Op H)
    (hP : ConfidenceProjection P) : ConfidenceProjection (H := joint H R) (amplify R P) := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_, ?_⟩
  · intro u v
    change ⟪amplify R P u, v⟫_ℂ = ⟪u, amplify R P v⟫_ℂ
    rw [← (lp.hasSum_inner (𝕜 := ℂ) (amplify R P u) v).tsum_eq,
      ← (lp.hasSum_inner (𝕜 := ℂ) u (amplify R P v)).tsum_eq]
    apply tsum_congr
    intro i
    exact hP.1.isSymmetric (u i) (v i)
  · refine ContinuousLinearMap.ext fun v => lp.ext (funext fun i => ?_)
    exact congrArg (fun K : Op H => K (v i)) hP.2.eq

private theorem amplify_complement {H : Hilbert} (R : Type) (P : Op H) :
    amplify R (1-P) = 1 - amplify R P :=
  ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)

private theorem amplify_sandwich_block {H : Hilbert} {R : Type} [Countable R]
    (P : Op H) (i j : R) (B : Op H) :
    sandwich (H := joint H R) (K := joint H R) (amplify R P) (unitBlock i j B) =
      unitBlock i j (sandwich P B) := by
  apply operatorDiag
  intro v
  rw [sandwichEntry, unitBlockEntry, unitBlockEntry, sandwichEntry]
  rfl

set_option maxHeartbeats 700000 in
private theorem confidence_applies_read {H : Hilbert} {R : Type} [Countable R]
    (P : Op H) (hP : ConfidenceProjection P) {ρ σ : Density (Idle H R)}
    (hσ : Applies (confidenceProjectionChannel P hP) ρ σ)
    (B : Op (joint H R)) :
    σ.read B = ρ.read (sandwich (H := joint H R) (K := joint H R) (amplify R P) B +
      sandwich (H := joint H R) (K := joint H R) (1-amplify R P) B) := by
  let C : Channel (joint H R) (joint H R) :=
    confidenceProjectionChannel (H := joint H R) (amplify R P) (amplify_projection R P hP)
  obtain ⟨σ', hRead⟩ := channelState C ρ
  have hRead' (X : Op (joint H R)) : σ'.read X =
      ρ.read (sandwich (H := joint H R) (K := joint H R) (amplify R P) X +
        sandwich (H := joint H R) (K := joint H R) (1-amplify R P) X) :=
    (hRead X).symm
  have hEq : ∀ i j B, block σ i j B = block σ' i j B := by
    intro i j O
    calc
      _ = ρ.read (unitBlock i j ((confidenceProjectionChannel P hP).pull O)) := by
        rw [hσ]
        exact (readBlock ρ i j _).symm
      _ = ρ.read (unitBlock i j (sandwich P O) + unitBlock i j (sandwich (1-P) O)) := by
        simp only [confidenceProjectionChannel_pull, unitBlock, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      _ = ρ.read (sandwich (H := joint H R) (K := joint H R) (amplify R P) (unitBlock i j O) +
          sandwich (H := joint H R) (K := joint H R) (1-amplify R P) (unitBlock i j O)) := by
        rw [← amplify_complement, amplify_sandwich_block P i j O,
          amplify_sandwich_block (1-P) i j O]
      _ = _ := (hRead' (unitBlock i j O)).symm.trans (readBlock σ' i j O)
  exact (sameReadings.mp hEq B).trans (hRead' B)

set_option maxHeartbeats 700000 in
/-- Pay the nonselective check after the true preceding channel, on
every permitted marginal and every original correlated idle. -/
theorem confidence_projection_completeError {F H : Hilbert}
    (U : Channel F H) (P : Op H) (hP : ConfidenceProjection P)
    (inputs : Set (State F)) {ε : ℝ} (hε : 0 ≤ ε)
    (hBudget : ∀ input ∈ inputs, Real.sqrt (probability input (U.pull (1-P))) ≤ ε) :
    completeError (postChannel U (confidenceProjectionChannel P hP)) U inputs ≤ 2*ε := by
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨R, hR, ρ, input, hInput, hMarginal, σ, τ, hσ, hτ, rfl⟩
  let : Countable R := hR
  have hApplied : Applies (confidenceProjectionChannel P hP) τ σ := by
    intro i j O
    rw [hσ, postChannel_pull, hτ]
  have hProb : probability (H := joint H R) τ (1-amplify R P) =
      probability input (U.pull (1-P)) := by
    unfold probability
    rw [← amplify_complement, appliesIffRead U ρ τ |>.mp hτ]
    exact congrArg Complex.re (extendedTest U.toOperation hMarginal (1-P))
  apply csSup_le (Set.nonempty_of_mem (zeroReading σ τ))
  rintro _ ⟨B, _, hB, rfl⟩
  rw [confidence_applies_read P hP hApplied]
  exact (confidence_projection_read_error (H := joint H R) (amplify R P) (amplify_projection R P hP) τ B hB).2.trans
    (by rw [hProb]; exact mul_le_mul_of_nonneg_left (hBudget input hInput) zero_le_two)

end QG.Scalar.Measurements.Laboratory
