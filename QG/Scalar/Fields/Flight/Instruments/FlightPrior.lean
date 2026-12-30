import QG.Canonical.CarrierLabels
import QG.Canonical.EnergyLabels
import QG.Scalar.Measurements.Stations.Optics.StationEntranceSeed
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed

/-! The signed seed departures form a compact good family with one restart margin. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open private entranceSeedPlane entranceSeedParameters_continuous from QG.Scalar.Measurements.Stations.Optics.StationEntranceSeed
open private position_energyData velocity_energyData from QG.Canonical.EnergyLabels

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem flight_prior_good {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {p : Param}
    (B : SeedBox e hχ b τ p) {d : ℝ} (hd : 0 < d) (he : d < e.small)
    (hSize : ∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) ≤ d)
    (hTime : τ*d < e.time) (hτ : 0 < τ)
    (hData : ∀ m, ∃ C ≥ (0:ℝ), ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Icc (-τ) τ,
      uniformData m C (e.flow (energyData c (B.z θ)) t)) :
    Canonical.GoodFamily e
      ((fun q : Param × ℝ => [(B.z q.1, q.2)]) '' (Metric.closedBall p B.r ×ˢ Icc (-τ) τ)) := by
  left
  refine ⟨?_, ?_, ?_⟩
  · let K := Metric.closedBall p B.r ×ˢ Icc (-τ) τ
    let F : Param × ℝ → Fin 1 → Label × ℝ := fun q _ => (seedLabel c χ q.1, q.2)
    have hSeed : Continuous (seedLabel c χ) :=
      (entranceSeedPlane χ).continuous_of_finiteDimensional.comp (entranceSeedParameters_continuous c)
    have hF : Continuous F := continuous_pi fun _ =>
      (hSeed.comp continuous_fst).prodMk continuous_snd
    refine ⟨1, F '' K, ((isCompact_closedBall p B.r).prod isCompact_Icc).image hF, ?_⟩
    rw [Set.image_image]
    apply Set.image_congr
    intro q hq
    rw [B.label q.1 (B.covers hq.1)]
    rfl
  · let η := min (e.small - d) (e.time - τ*d)
    have hη : 0 < η := lt_min (sub_pos.mpr he) (sub_pos.mpr hTime)
    refine ⟨η, hη, ?_⟩
    rintro _ ⟨q, hq, rfl⟩ i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    have hRestart : Canonical.restart e [(B.z q.1, q.2)] 0 = energyData c (B.z q.1) := by
      simp [Canonical.restart, Canonical.follow]
    dsimp only [Fin.val_zero]
    rw [hRestart]
    refine ⟨Canonical.CarrierLabels.smoothLabels c _, d, hd, hSize q.1 hq.1, ?_, ?_⟩
    · have hMargin : η ≤ e.small - d := min_le_left _ _
      linarith only [hMargin]
    · have hMargin : η ≤ e.time - τ*d := min_le_right _ _
      have hDate : |q.2| * d ≤ τ*d := mul_le_mul_of_nonneg_right (abs_le.mpr hq.2) hd.le
      change |q.2| * d + η ≤ e.time
      linarith only [hMargin, hDate]
  · intro m
    obtain ⟨C, hC, hBound⟩ := hData m
    refine ⟨C, ?_⟩
    rintro _ ⟨q, hq, rfl⟩ h hMark
    rcases hMark with rfl | ⟨i, hi, s, hs, rfl⟩
    · have hp (j : ScalarModel.Component) : position (0 : Amp) j = 0 := by
        rw [← QG.Scalar.Geometry.energyData_zero c, position_energyData]
        simp
      have hv (j : ScalarModel.Component) : velocity (0 : Amp) j = 0 := by
        rw [← QG.Scalar.Geometry.energyData_zero c, velocity_energyData]
        simp
      simpa [Canonical.follow, uniformData, hp, hv, QG.Geometry.spatialDerivative_zero] using hC
    · have hi₀ : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      have hDate : |s*q.2| ≤ τ := by
        rw [abs_mul, abs_of_nonneg hs.1]
        calc
          _ ≤ s*τ := mul_le_mul_of_nonneg_left (abs_le.mpr hq.2) hs.1
          _ ≤ 1*τ := mul_le_mul_of_nonneg_right hs.2 hτ.le
          _ = τ := one_mul _
      simpa [prefixAt, Canonical.follow] using hBound q.1 hq.1 (s*q.2) (abs_le.mp hDate)

end QG.Scalar.Fields
