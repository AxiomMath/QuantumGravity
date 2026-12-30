import QG.Scalar.Measurements.Stations.Waves.StationWavePatch
import QG.Scalar.Measurements.Stations.Cells.StationRadialAdvanced
import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! Real advanced fields for the reduced equation on the closed wave cone. -/

open Set Filter QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWavePotential_principal from QG.Scalar.Measurements.Stations.Waves.StationWavePotential
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- A forced advanced solution is classical off the axis and has zero
axis value and zero trace on the future null face. -/
structure StationWaveAdvancedField (a b : ℝ) (V Y f : ℝ × ℝ → ℝ) : Prop where
  equation : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
    ContDiffAt ℝ 2 Y p ∧ stationWaveResidual V Y p = f p
  axis : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0
  trace : ∀ x ∈ Ioc 0 (b-a), Y (b-x,x) = 0

/-- Extend the regular part of the physical potential and solve the
advanced equation with its original centrifugal term. -/
theorem stationWaveAdvancedField {a b : ℝ} (ha : a < b) {Ω : Set (ℝ × ℝ)}
    (ho : IsOpen Ω) (hΩ : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (m : ModeIndex) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hn : ∀ p : ℝ × ℝ, p.2 < 0 → f p = 0) (hs : ∀ p : ℝ × ℝ, b ≤ p.1+p.2 → f p = 0) :
    ∃ Y, StationWaveAdvancedField a b (stationWavePotential id u v m) Y f := by
  obtain ⟨χ, _, _, _, hOne, hExtend⟩ := stationWavePatch ho hΩ
  let q (p : ℝ × ℝ) := χ p * (angular m * u p + v p)
  have hRegular : ContDiffOn ℝ ∞ (fun p => angular m * u p + v p) Ω :=
    (contDiffOn_const.mul hu).add hv
  obtain ⟨hq, hqc⟩ := hExtend _ hRegular
  obtain ⟨Y, hEquation, hAxis, hTrace⟩ := stationRadialAdvanced (d := 0) (q := q)
    m.degree ha (by simpa using hf) hfc (hq.of_le (by simp)) hqc hn hs
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro p hp hCone hx
    have hr : p.2 ≤ b-a := by linarith only [hp, hCone]
    obtain ⟨hReg, hEq⟩ := hEquation p hp hr hx
    have hχ : χ p = 1 := (hOne p hp hCone hx.le).eq_of_nhds
    have hV : stationWavePotential id u v m p = (m.degree:ℝ)*(m.degree+1)/p.2^2 + q p := by
      simp only [stationWavePotential, id, q, hχ, one_mul,
        stationWavePotential_principal _ _ _ hx.ne', angular, add_assoc]
    exact ⟨by simpa using hReg, by simpa only [stationWaveResidual, hV] using hEq⟩
  · intro s hs
    simpa only [stationWaveTime_zero] using hAxis s hs.1 0 (Nat.zero_le _)
  · intro x hx
    have hxa : a ≤ b-x := by linarith only [hx.2]
    simpa only [stationWaveTime_zero] using hTrace (b-x,x) hxa (by simp) hx.1.le 0 (Nat.zero_le _)

end QG.Scalar.Measurements.Stations
