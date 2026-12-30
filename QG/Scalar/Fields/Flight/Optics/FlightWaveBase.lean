import QG.Scalar.Measurements.Stations.Waves.StationWaveBase

/-! The causal field with the trace of the given retarded solution. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open private stationWaveResidual_sub from QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
open private stationWaveTime_slice stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem flight_wave_base {d : ℝ} {u v f Y R : ℝ × ℝ → ℝ} {m : ModeIndex}
    (hY : StationWaveAdvancedField 0 d (stationWavePotential id u v m) Y f)
    (hR : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
      ContDiffAt ℝ 2 R p ∧ stationWaveResidual (stationWavePotential id u v m) R p = f p)
    (hAxis : ∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 R (s,0) ∧ R (s,0) = 0)
    (hBase : ∀ x ∈ Ioc 0 (d-0), R (0,x) = 0 ∧ stationWaveTime R 1 (0,x) = 0) :
    StationWaveBase 0 d (stationWavePotential id u v m) Y
      (fun p => R p - Y p) (fun r => R (d-r,r)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro p ht hd hx
      simpa using (hR p ht hd hx).1.sub (hY.equation p ht hd hx).1
    · intro p ht hd hx i hi
      have hi₀ := Nat.eq_zero_of_le_zero hi
      subst i
      obtain ⟨hRReg, hREq⟩ := hR p ht hd hx
      obtain ⟨hYReg, hYEq⟩ := hY.equation p ht hd hx
      simp only [stationWaveTime_zero, stationWaveResidual_sub hRReg hYReg, hREq, hYEq, sub_self]
    · intro s hs i hi
      have hi₀ := Nat.eq_zero_of_le_zero hi
      subst i
      rw [stationWaveTime_zero]
      exact ⟨(hAxis s hs).1.sub (hY.axis s hs).1, by simp [(hAxis s hs).2, (hY.axis s hs).2]⟩
    · intro x hx i hi
      have hi₀ := Nat.eq_zero_of_le_zero hi
      subst i
      simp only [stationWaveTime_zero, hY.trace x hx, sub_zero]
  · intro x hx
    obtain ⟨hValue, hTime⟩ := hBase x hx
    have hCone : (0:ℝ)+x ≤ d := by simpa only [zero_add, sub_zero] using hx.2
    have hR₁ : ContDiffAt ℝ 1 R (0,x) := (hR (0,x) le_rfl hCone hx.1).1.of_le (by norm_num)
    have hY₁ : ContDiffAt ℝ 1 Y (0,x) :=
      (hY.equation (0,x) le_rfl hCone hx.1).1.of_le (by norm_num)
    refine ⟨by simp only [hValue, zero_sub], ?_⟩
    change iteratedDeriv 1 (fun s => R (s,x) - Y (s,x)) 0 = _
    rw [iteratedDeriv_fun_sub (stationWaveTime_slice (j := 1) hR₁)
      (stationWaveTime_slice (j := 1) hY₁)]
    change stationWaveTime R 1 (0,x) - stationWaveTime Y 1 (0,x) = _
    rw [hTime, zero_sub]

end QG.Scalar.Fields
