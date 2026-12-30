import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackClockEven
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMonoFlux

/-! The time-time pole equation for all physical amplitude rows. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open QG.Scalar.Laboratory

open private backClockRate backClockRate_flat backClock_even_of_rate
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackClockEven

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The physical amplitude rows give the (00) Einstein equation at
every rotated pole where the (01) equation holds. -/
theorem metric_time_zero (v : SeedMasterAmplitude)
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H : Harmonics) (j : ModeIndex) (O : Space3 ≃ₗᵢ[ℝ] Space3) (positive : Bool)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a)
    (hRows : if j.type = .odd then v.OddAt (P.realize hχ hz) (angular j) a
      else v.EvenAt P positive j a)
    (hFlat : positive = false → j.degree < 2 → (P.realize hχ hz).φ =ᶠ[𝓝 a] 0) :
    let d := P.realize hχ hz
    let T := seedMasterBackResidual d (v.metric P H j) O (facePastArealPole a.1 a.2)
    T 0 1 = 0 → T 0 0 = 0 := by
  intro d T h01
  by_cases hj : j.type = .odd
  · rw [ite_eq_left hj] at hRows
    obtain ⟨hScalar, hLapse, hClock, _⟩ := hRows
    have h := v.backTime_odd P hχ hz H O hj ha hv hScalar hLapse hClock
    change a.2^2 * (T 0 0 - (d.V a / a.2)*T 0 1) = 0 at h
    rw [h01, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left
      (pow_ne_zero _ (d.chart.2.2.2 a ha).2.1.ne')
  · rw [ite_eq_right hj] at hRows
    have hEven := hRows.2
    have hRate : backClockRate v P (angular j) a := by
      by_cases hLow : positive = false ∧ j.degree < 2
      · rw [ite_eq_left hLow] at hEven
        exact backClockRate_flat v P (angular j) (hFlat hLow.1 hLow.2)
          hEven.2.1 hEven.2.2.1 hEven.2.2.2
      · rw [ite_eq_right hLow] at hEven
        by_cases hMono : j.degree = 0
        · rw [ite_eq_left hMono] at hEven
          obtain ⟨_, _, hg, hLr, hwr, hDefect⟩ := hEven
          have hFlux := v.monopole_flux P hχ hz ha hv hg hLr hwr hDefect
          have hA : angular j = 0 := by simp [angular, hMono]
          simpa [backClockRate, hA, neg_div, neg_mul] using hFlux
        · rw [ite_eq_right hMono] at hEven
          obtain ⟨hA, _, _, hFlux⟩ := hEven
          obtain ⟨hShear, hScalar, hShift, hLapse, hClock⟩ := hv
          exact (P.seedMaster_backFluxComponents hχ hz hA ha (hShear.differentiableAt (by simp))
            (hScalar.differentiableAt (by simp)) (hShift.of_le (by simp))
            (hLapse.differentiableAt (by simp)) (hClock.differentiableAt (by simp)) hFlux).2.2
    exact backClock_even_of_rate v P hχ hz H O hj ha hv hRate h01

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
