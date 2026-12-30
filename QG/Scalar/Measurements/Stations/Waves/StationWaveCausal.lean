import QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
import QG.Scalar.Measurements.Stations.Waves.StationWaveRetarded
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedField

/-! The retarded minus advanced field is homogeneous with Dirichlet trace. -/

open Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveResidual_sub from QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
open private stationWaveTime_slice stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem stationWaveCausal {a b : ℝ} (ha : a < b) {Ω : Set (ℝ × ℝ)}
    (ho : IsOpen Ω) (hΩ : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    {m : ModeIndex} {f Y : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hs : ∀ p ∈ tsupport f, a < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < b)
    (hY : StationWaveAdvancedField a b (stationWavePotential id u v m) Y f) :
    ∃ U : ℝ × ℝ → ℝ, ∃ k : ℝ → ℝ,
      StationWaveField b a 0 (stationWavePotential id u v m) U (fun _ => k) ∧
      (∀ x ∈ Ioc 0 (b-a), U (a,x) = -Y (a,x) ∧
        stationWaveTime U 1 (a,x) = -stationWaveTime Y 1 (a,x)) ∧
      (∀ x ∈ Icc 0 (b-a), ContDiffAt ℝ 1 k x) ∧ k 0 = 0 ∧ k (b-a) = 0 := by
  obtain ⟨R, hR, hAxis, hBase⟩ := stationWaveRetarded ha ho hΩ hu hv m f hf hfc hs
  let U (p : ℝ × ℝ) := R p - Y p
  let k (x : ℝ) := R (b-x,x)
  have hFace (x : ℝ) : (b-x)+x ≤ b := by simp
  have hFaceStart {x : ℝ} (hx : x ≤ b-a) : a ≤ b-x := by linarith
  have hField : StationWaveField b a 0 (stationWavePotential id u v m) U (fun _ => k) := by
    constructor
    · intro p ht hb hx
      simpa using (hR p ht hb hx).1.sub (hY.equation p ht hb hx).1
    · intro p ht hb hx i hi
      have hi₀ := Nat.eq_zero_of_le_zero hi
      subst i
      obtain ⟨hRReg, hREq⟩ := hR p ht hb hx
      obtain ⟨hYReg, hYEq⟩ := hY.equation p ht hb hx
      simp only [stationWaveTime_zero, U, stationWaveResidual_sub hRReg hYReg, hREq, hYEq, sub_self]
    · intro s hs i hi
      have hi₀ := Nat.eq_zero_of_le_zero hi
      subst i
      rw [stationWaveTime_zero]
      exact ⟨(hAxis s hs).1.sub (hY.axis s hs).1, by simp [U, (hAxis s hs).2, (hY.axis s hs).2]⟩
    · intro x hx i hi
      have hi₀ := Nat.eq_zero_of_le_zero hi
      subst i
      simp only [stationWaveTime_zero, U, hY.trace x hx, sub_zero, k]
  refine ⟨U, k, hField, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hValue, hTime⟩ := hBase x hx
    have hCone : a+x ≤ b := by linarith [hx.2]
    have hR₁ : ContDiffAt ℝ 1 R (a,x) := (hR (a,x) le_rfl hCone hx.1).1.of_le (by norm_num)
    have hY₁ : ContDiffAt ℝ 1 Y (a,x) :=
      (hY.equation (a,x) le_rfl hCone hx.1).1.of_le (by norm_num)
    refine ⟨by simp [U, hValue], ?_⟩
    change iteratedDeriv 1 (fun s => R (s,x) - Y (s,x)) a = _
    rw [iteratedDeriv_fun_sub (stationWaveTime_slice (j := 1) hR₁)
      (stationWaveTime_slice (j := 1) hY₁)]
    change stationWaveTime R 1 (a,x) - stationWaveTime Y 1 (a,x) = _
    rw [hTime, zero_sub]
  · intro x hx
    have hLine : ContDiff ℝ 1 (fun s : ℝ => (b-s,s)) :=
      (contDiff_const.sub contDiff_id).prodMk contDiff_id
    apply ContDiffAt.comp x ?_ hLine.contDiffAt
    rcases hx.1.eq_or_lt with hZero | hPos
    · rw [← hZero, sub_zero]
      exact (hAxis b ⟨ha.le, le_rfl⟩).1
    · exact (hR (b-x,x) (hFaceStart hx.2) (hFace x) hPos).1.of_le (by norm_num)
  · simpa only [k, sub_zero] using (hAxis b ⟨ha.le, le_rfl⟩).2
  · have hx : b-a ∈ Ioc 0 (b-a) := ⟨sub_pos.mpr ha, le_rfl⟩
    simpa only [k, sub_sub_cancel] using (hBase (b-a) hx).1

end QG.Scalar.Measurements.Stations
