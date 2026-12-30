import QG.Scalar.Measurements.Stations.Pulses.StationPulseUniform

/-! The endpoint correction from the undischarged flag. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Shares QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationAppliedDeviation {H : Hilbert} (U F : Unitary H H) (A : Set H.E)
    (P : Op H) (W : H.E → H.E) (q : ℂ) {Δ D K ε : ℝ}
    (hu : ∀ u ∈ A, ‖u‖ ≤ 1) (hP : ‖P‖ ≤ 1) (hz : ∀ v ∈ A, P (F v) = 0)
    (hend : ∀ v ∈ A, ‖U v - q • F v‖ ≤ K*ε^3)
    (hW : ∀ v ∈ A, ‖W v‖ ≤ D*ε ∧ ∀ u ∈ A, ‖⟪u,W v⟫_ℂ‖ ≤ D*ε^2) :
    let X := fun v => W v - Δ • U.symm (P (U v))
    ∀ v ∈ A, ‖X v‖ ≤ D*ε + |Δ| * (K*ε^3) ∧
      ∀ u ∈ A, ‖⟪u,X v⟫_ℂ‖ ≤ D*ε^2 + |Δ| * (K*ε^3) := by
  intro X v hv
  let z := U.symm (P (U v))
  have hProjected : P (U v - q • F v) = P (U v) := by
    rw [map_sub, map_smul, hz v hv, smul_zero, sub_zero]
  have hSmall : ‖z‖ ≤ K*ε^3 := by
    change ‖U.symm (P (U v))‖ ≤ _
    rw [U.symm.norm_map, ← hProjected]
    exact (P.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans (hend v hv))
  have hCorrection : ‖Δ • z‖ ≤ |Δ| * (K*ε^3) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hSmall (abs_nonneg Δ)
  refine ⟨(norm_sub_le _ _).trans (add_le_add (hW v hv).1 hCorrection), ?_⟩
  intro u hu'
  have hInner : ‖⟪u,Δ • z⟫_ℂ‖ ≤ |Δ| * (K*ε^3) :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hu u hu')).trans hCorrection)
  change ‖⟪u,W v - Δ • z⟫_ℂ‖ ≤ _
  rw [inner_sub_right]
  exact (norm_sub_le _ _).trans (add_le_add ((hW v hv).2 u hu') hInner)

end QG.Scalar.Measurements.Stations
