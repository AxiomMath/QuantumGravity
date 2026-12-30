import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSigned
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private grazingEnergyFlight_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual

theorem flight_frame_direct {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0:ℝ), ∀ {d A δ T : ℝ} (_W : F.TangentWindow d A),
      δ ∈ Ioc 0 d → δ < r → 0 < T → 4*T < F.time/δ →
      ∃ C ≥ (1:ℝ), ∀ {z : Amp}, SmoothEnergy z → xNorm 6 z ≤ δ →
      (∀ s, |s| ≤ T → xNorm 6 (F.flow z s) ≤ δ) → ∀ {t : ℝ}, |t| < T/2 →
      ∀ {f : Amp}, SmoothEnergy f → xNorm 1 (F.tangent z f t) ≤ C * xNorm 1 f := by

  obtain ⟨r, hr, hSigned⟩ := pilotGrazingSigned F
  refine ⟨r, hr, ?_⟩
  intro d A δ T W hδ hδr hT hTime
  obtain ⟨L, _, hWeighted⟩ := hSigned W hδ (half_pos hT) hTime
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro z hz hSize hFlow t ht f hf
  have hRoom : ∀ s ∈ ({0,t} : Set ℝ), |s| + T / 2 ≤ T := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl)
    · rw [abs_zero]
      linarith only [hT]
    · linarith only [ht]
  have hDist : ∀ s ∈ ({0,t} : Set ℝ), ∀ u ∈ ({0,t} : Set ℝ), |u - s| < T / 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl) _ (rfl | rfl) <;>
      simp only [sub_self, abs_zero, zero_sub, abs_neg, sub_zero] <;>
      linarith only [hT, ht]
  have hFlight := (hWeighted hδr (S := {0,t}) hz hSize hFlow hRoom hDist
    0 (by simp) t (by simp) f hf).2.2
  have htT : |t| ≤ T := ht.le.trans (half_le_self hT.le)
  rw [xNorm_eq_of_ae 1 (grazingEnergyFlight_zero F W hδ hTime hz hSize hFlow htT hf)]
  exact hFlight.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (xNorm_nonneg 1 f))

end QG.Scalar.Fields
