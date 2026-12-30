import QG.Scalar.Fields.Flight.Columns.FlightFrameFibre
import QG.Scalar.Fields.Flight.Columns.FlightFrameScreen
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Geometry

set_option autoImplicit false

open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

theorem flight_frame_near :
    ∃ C ≥ (1:ℝ), ∀ {κ r M H ε : ℝ} {p y : Space3}, 0 < κ → 0 ≤ r → 0 ≤ M → 0 ≤ ε →
    1/2 ≤ ‖p‖ → ∀ f : Component → 𝓢(Space3, ℂ),
    (∀ a, (∫ x, (min 1 ‖x-y‖ * ‖f a x‖)^2) ≤ H^2 ∧
      (∫ k, ‖faceFlatComplexFourier (f a) k‖^2) ≤ M^2 ∧
      (∫ k in {k : Space3 | r ≤ ‖k-κ • p‖}, ‖faceFlatComplexFourier (f a) k‖^2) ≤ ε^2) →
    (∫ k, ‖faceFlatComplexFourier (f sc) k‖^2) ≤ ε^2 →
    ∀ {z : Amp}, (∀ᵐ k ∂volume, z k = radialMeshFibreProjection k
      (fun a => faceFlatComplexFourier (f a) k)) →
    ∀ a : Component, ∃ g : 𝓢(Space3, ℂ), (a = sc → g = 0) ∧
      (∫ x, (min 1 ‖x-y‖ * ‖g x‖)^2) ≤ (Real.sqrt (Fintype.card Component) * H)^2 ∧
      (∫ k, ‖z k a - faceFlatComplexFourier g k‖^2) ≤ (C*(r/κ*M+ε))^2 := by

  obtain ⟨C, hC, hScreen⟩ := flight_frame_screen
  refine ⟨C, hC, ?_⟩
  intro κ r M H ε p y hκ hr hM hε hp f hf hScalar z hz a
  let F : Amp := fun k d => faceFlatComplexFourier (f d) k
  by_cases ha : a = sc
  · subst a
    refine ⟨0, fun _ => rfl, ?_, ?_⟩
    · simpa using (sq_nonneg (Real.sqrt (Fintype.card Component) * H))
    · have hZero : faceFlatComplexFourier (0 : 𝓢(Space3, ℂ)) = 0 := by
        simp only [faceFlatComplexFourier_eq_grazing, map_zero]
      have hNonneg : 0 ≤ r / κ * M := mul_nonneg (div_nonneg hr hκ.le) hM
      have hScale : ε ≤ C * (r / κ * M + ε) :=
        (le_add_of_nonneg_left hNonneg).trans
          (le_mul_of_one_le_left (add_nonneg hNonneg hε) hC)
      calc
        _ = ∫ k, ‖F k sc‖ ^ 2 := by
          apply integral_congr_ae
          filter_upwards [hz] with k hk
          rw [hZero, zero_apply, sub_zero, hk, radialMeshFibreProjection_scalar]
        _ ≤ ε ^ 2 := hScalar
        _ ≤ _ := pow_le_pow_left₀ hε hScale 2
  · obtain ⟨g, hFourier, hMoment⟩ := flight_frame_fibre f (fun d => (hf d).1) (κ • p) a
    refine ⟨g, fun ha' => (ha ha').elim, hMoment, ?_⟩
    have hError := (hScreen (f := F) hκ hr hM hε hp
      (fun d => ⟨(faceFlatComplexFourier (f d)).memLp 2 volume, (hf d).2⟩) a).2
    calc
      _ = ∫ k, ‖radialMeshFibreProjection k (F k) a -
          radialMeshFibreProjection (κ • p) (F k) a‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hz] with k hk
        rw [hk, hFourier k]
      _ ≤ _ := hError

end QG.Scalar.Fields
