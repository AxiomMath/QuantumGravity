import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! A free rotation on a measurable frequency set realizes the localized physical test. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_add x_add)
open private annulus_indicator_valid annulus_indicator_contracts
  from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private toEnergy_add toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false

theorem broad_thin_flight (c : Constants) {f : Amp} (hf : Amplitude f) (hy : SmoothEnergy (toEnergy c f))
    (hSmall : xNorm 2 (toEnergy c f) ≤ 1) {V : Set Space3} (hV : MeasurableSet V) :
    let y := toEnergy c f
    let v := vectorField (V.indicator y)
    X 2 v ∧ normAmp v ≤ 1 ∧ (∀ k ∉ V, v k = 0) ∧
    ∃ g : ℝ → Amp, g 0 = f ∧
      (∀ t, Amplitude (g t) ∧ X 2 (toEnergy c (g t)) ∧ ∀ k i, ‖g t k i‖ = ‖f k i‖) ∧
      HasDerivAt (fun t => newtonPoint (toEnergy c (g t))) (newtonPoint v) 0 := by
  intro y v
  have hMask (A : Set Space3) (hA : MeasurableSet A) (m : ℕ) :
      X m (A.indicator y) ∧ xNorm m (A.indicator y) ≤ xNorm m y := by
    have hWeight : xWeight m (A.indicator y) = A.indicator (xWeight m y) := by
      funext k
      by_cases hk : k ∈ A <;> simp [xWeight, weightedAmp, hk]
    unfold X xNorm
    rw [hWeight]
    exact ⟨annulus_indicator_valid hA (hy m), annulus_indicator_contracts hA (hy m)⟩
  have hInside : SmoothEnergy (V.indicator y) := fun m => (hMask V hV m).1
  have hOutside : X 2 (Vᶜ.indicator y) := (hMask Vᶜ hV.compl 2).1
  have hv : X 2 v := newton_vector_smooth hInside 2
  have hNorm : normAmp v ≤ 1 :=
    (vectorField_amplitude_bound (hInside 2)).2.trans ((hMask V hV 2).2.trans hSmall)
  refine ⟨hv, hNorm, ?_, ?_⟩
  · intro k hk
    funext i
    simp [v, vectorField, hk]
  let g (t : ℝ) := freeFlight t (V.indicator f) + Vᶜ.indicator f
  have hEnergyMask (A : Set Space3) : toEnergy c (A.indicator f) = A.indicator y := by
    funext k
    by_cases hk : k ∈ A <;> simp [y, toEnergy, weightedAmp, hk]
  have hEnergy (t : ℝ) : toEnergy c (g t) = freeFlight t (V.indicator y) + Vᶜ.indicator y := by
    change toEnergy c (freeFlight t (V.indicator f) + Vᶜ.indicator f) = _
    rw [toEnergy_add, toEnergy_flight, hEnergyMask, hEnergyMask]
  refine ⟨g, ?_, ?_, ?_⟩
  · funext k
    by_cases hk : k ∈ V <;> simp [g, freeFlight_zero, hk]
  · intro t
    refine ⟨amplitude_add (freeFlight_valid t (annulus_indicator_valid hV hf))
      (annulus_indicator_valid hV.compl hf), ?_, ?_⟩
    · rw [hEnergy]
      exact x_add (freeFlight_X t (hInside 2)) hOutside
    · intro k i
      by_cases hk : k ∈ V <;>
        simp [g, freeFlight, hk, Complex.norm_exp, Complex.mul_re]
  · apply newton_point_derivative
    have hd := (newton_free_flight_hasDerivAt hInside 2 0).add_const
      (coordinates 2 (Vᶜ.indicator y))
    rw [freeFlight_zero] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      change coordinates 2 (toEnergy c (g t)) = _
      rw [hEnergy, coordinates_add (freeFlight_X t (hInside 2)) hOutside])

end QG.Scalar.Dynamics.Radiation
