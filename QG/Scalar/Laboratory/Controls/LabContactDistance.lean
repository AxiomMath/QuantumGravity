import QG.Scalar.BlackHoles.Records.Memory.Depolarizing
import QG.Scalar.BlackHoles.Records.Memory.Replacement
import QG.Scalar.BlackHoles.Records.Memory.Inverse

/-! Complete replacement distance of a coherent qubit read, with its
full erasure output. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Laboratory

open ScalarModel Recognition Witness QG.Scalar.Records
open private replacementErrors replacementErrors_bddBelow from QG.Scalar.BlackHoles.Records.Memory.Stability

variable {H K L : Hilbert}

private theorem labReplacementDistance_post (A : Channel H K) (D : Channel K L)
    (τ : State K) (P : Set (State H)) :
    replacementDistance (postChannel A D) P ≤ replacementDistance A P := by
  change sInf (replacementErrors _ P) ≤ sInf (replacementErrors _ P)
  refine le_csInf ⟨_, τ, prepare H τ, prepareReplacement H τ, rfl⟩ ?_
  rintro _ ⟨ω, C, hC, rfl⟩
  obtain ⟨ω', hω'⟩ := channelState D ω
  have hD : Replacement (postChannel C D) ω' := fun T => by rw [postChannel_pull, hC _, hω']
  exact (csInf_le (replacementErrors_bddBelow _ _)
    ⟨ω', postChannel C D, hD, rfl⟩).trans (completeError_post A C D P)

/-- The norm here is the original unhalved complete error.
The Bell input supplies the lower bound against every replacement. -/
theorem labQubit_replacementDistance :
    replacementDistance qubitIdentityChannel Set.univ = (3 / 2 : ℝ) := by
  change sInf (replacementErrors qubitIdentityChannel Set.univ) = _
  let A := prepare Qubit qubitMixed
  have hA : Replacement A qubitMixed := prepareReplacement Qubit qubitMixed
  apply le_antisymm
  · refine (csInf_le (replacementErrors_bddBelow _ _) ⟨qubitMixed, A, hA, rfl⟩).trans ?_
    rw [completeError_symm]
    refine (completeError_depolarizing A qubitMixed_maximallyMixed (p := 0)
      (by norm_num) (fun B => by simpa using hA B)).trans_eq (by norm_num)
  · refine le_csInf ⟨_, qubitMixed, A, hA, rfl⟩ ?_
    rintro _ ⟨τ, C, hC, rfl⟩
    obtain ⟨σ, hσ, _⟩ := extendedState C (bellDensity (Fin 2))
    obtain ⟨ρ, hρ⟩ := marginalExists (bellDensity (Fin 2))
    have hId : Applies qubitIdentityChannel (bellDensity (Fin 2)) (bellDensity (Fin 2)) := by
      intro i j B
      rw [qubitIdentityChannel_pull]
    have hLower := bellTest_distance (bellDensity (Fin 2)) σ
    rw [bellTest_bellDensity, bellTest_replacement C hC hσ, abs_of_nonneg (by norm_num)] at hLower
    linarith only [hLower, le_completeError (Set.mem_univ ρ) hρ hId hσ]

/-- The full output, including an erasure space, has the same exact
replacement distance as the coherent qubit embedded in it. -/
theorem labCoherentIso_replacementDistance (U : Iso Qubit K) :
    replacementDistance (inclusionChannel U) Set.univ = (3 / 2 : ℝ) := by
  let D := inverseChannel U qubitMixed
  have hRet : postChannel (inclusionChannel U) D = qubitIdentityChannel :=
    channel_eq_of_pull_eq fun B => by
      rw [postChannel_pull, qubitIdentityChannel_pull]
      change (sandwich U.toContinuousLinearMap + sandwich (0 : Between Qubit K)) (D.pull B) = B
      rw [add_apply, sandwichZero, add_zero]
      exact inverseChannel_left U qubitMixed B
  have hInc : postChannel qubitIdentityChannel (inclusionChannel U) = inclusionChannel U :=
    channel_eq_of_pull_eq fun B => by rw [postChannel_pull, qubitIdentityChannel_pull]
  obtain ⟨τ, _⟩ := channelState (inclusionChannel U) qubitMixed
  apply le_antisymm
  · rw [← labQubit_replacementDistance, ← hInc]
    exact labReplacementDistance_post qubitIdentityChannel (inclusionChannel U) qubitMixed Set.univ
  · rw [← labQubit_replacementDistance, ← hRet]
    exact labReplacementDistance_post (inclusionChannel U) D τ Set.univ

/-- Complete comparison also controls the deviation from the physical
coherent distance, with the original error parameter. -/
theorem labCoherentIso_replacementDistance_of_error (U : Iso Qubit K) (V : Channel Qubit K)
    {δ : ℝ} (h : completeError V (inclusionChannel U) Set.univ ≤ δ) :
    |replacementDistance V Set.univ - 3 / 2| ≤ δ := by
  have h₁ := replacementDistance_le_add V (inclusionChannel U) Set.univ
  have h₂ := replacementDistance_le_add (inclusionChannel U) V Set.univ
  rw [labCoherentIso_replacementDistance] at h₁ h₂
  rw [completeError_symm (inclusionChannel U) V] at h₂
  exact abs_le.mpr ⟨by linarith only [h, h₂], by linarith only [h, h₁]⟩

end QG.Scalar.Laboratory
