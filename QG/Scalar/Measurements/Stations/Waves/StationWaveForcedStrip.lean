import QG.Scalar.Measurements.Stations.Waves.StationWaveForcedCut
import QG.Scalar.Measurements.Stations.Waves.StationWaveInterior
import QG.Scalar.Measurements.Stations.Waves.StationWaveFuture

/-! A uniform forced displacement estimate along the strip of interior cuts. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private shift shift_smooth shift_wave shift_control
  from QG.Scalar.Measurements.Stations.Waves.StationWaveInterior
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The squared forcing on the fixed strip rectangle bounds the
degree-weighted displacement on every cut of the strip. -/
theorem stationWaveForcedStrip {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ {a l b : ℝ}, a < l → l < b → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl b a B 0 u v → ∀ (m : ModeIndex) (Y f : ℝ × ℝ → ℝ),
      (∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
        ContDiffAt ℝ 2 Y p ∧ stationWaveResidual (stationWavePotential id u v m) Y p = f p) →
      (∀ s ∈ Icc a b, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) →
      (∀ x ∈ Ioc 0 (b-a), Y (b-x,x) = 0) →
      ContDiff ℝ 1 f → (∀ p : ℝ × ℝ, l ≤ p.1 → f p = 0) →
      ∀ s ∈ Icc a l, (1+(m.degree:ℝ))^2 * (∫ x in (0:ℝ)..(b-s), (Y (s,x))^2) ≤
        C * ∫ t in a..l, ∫ x in (0:ℝ)..(b-a), (f (t,x))^2 := by
  obtain ⟨C, hC, hCut⟩ := stationWaveForcedCut hB
  refine ⟨C, hC, ?_⟩
  intro a l b hal hlb u v hBox m Y f hY hAxis hTrace hf hZero s hs
  let R := b-s
  let P (p : ℝ × ℝ) := ∫ t in p.1..R, ((f ∘ shift s) (t,p.2))^2
  have hsb := hs.2.trans_lt hlb
  have hR : 0 < R := sub_pos.mpr hsb
  have hRad : R ≤ b-a := sub_le_sub_left hs.1 b
  have hShift : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
      ContDiffAt ℝ 2 (Y ∘ shift s) p ∧
        stationWaveResidual (stationWavePotential id (u ∘ shift s) (v ∘ shift s) m)
          (Y ∘ shift s) p = (f ∘ shift s) p := by
    intro p ht htx hx
    have h := hY (shift s p) (hs.1.trans (le_add_of_nonneg_left ht))
      (by dsimp only [shift]; dsimp only [R] at htx; linarith) hx
    refine ⟨h.1.comp p (shift_smooth s).contDiffAt, ?_⟩
    change stationWaveResidual (stationWavePotential id u v m ∘ shift s) (Y ∘ shift s) p =
      (f ∘ shift s) p
    rw [shift_wave]
    exact h.2
  have hAxisShift : ∀ t ∈ Icc 0 R, ContDiffAt ℝ 1 (Y ∘ shift s) (t,0) ∧
      (Y ∘ shift s) (t,0) = 0 := by
    intro t ht
    have h := hAxis (t+s) ⟨hs.1.trans (le_add_of_nonneg_left ht.1), le_sub_iff_add_le.mp ht.2⟩
    exact ⟨h.1.comp (t,0) (shift_smooth s).contDiffAt, h.2⟩
  have hTraceShift : ∀ x ∈ Ioc 0 R, (Y ∘ shift s) (R-x,x) = 0 := by
    intro x hx
    change Y (R-x+s,x) = 0
    rw [show R-x+s = b-x by dsimp only [R]; ring]
    exact hTrace x ⟨hx.1,hx.2.trans hRad⟩
  obtain ⟨hP, hP₀, hPt, hPI⟩ := stationWaveFuture hR (hf.comp (shift_smooth s))
  have hEstimate := hCut hR (shift_control hBox hs.1) m (Y ∘ shift s) (f ∘ shift s) P
    hShift hAxisShift hTraceShift hP hP₀ hPt
  let J (q t : ℝ) := ∫ x in (0:ℝ)..q, (f (t,x))^2
  have hCont {q : ℝ} (hq : 0 ≤ q) : Continuous (J q) := by
    simp only [J, intervalIntegral.integral_of_le hq, ← integral_Icc_eq_integral_Ioc]
    refine continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun t x => (f (t,x))^2) ?_ isCompact_Icc
    change Continuous (fun p : ℝ × ℝ => (f p)^2)
    exact hf.continuous.pow 2
  have hNonneg {q : ℝ} (hq : 0 ≤ q) (t : ℝ) : 0 ≤ J q t :=
    intervalIntegral.integral_nonneg_of_forall hq (fun _ => sq_nonneg _)
  have hSlice (t : ℝ) : Continuous (fun x => (f (t,x))^2) :=
    ((hf.continuous.comp (continuous_const.prodMk continuous_id))).pow 2
  have hWideCut : 0 ≤ b-a := hR.le.trans hRad
  calc
    _ ≤ C * ∫ t in (0:ℝ)..R, J R (t+s) := by
      change (∫ x in (0:ℝ)..R, P (0,x)) = ∫ t in (0:ℝ)..R, J R (t+s) at hPI
      rw [hPI] at hEstimate
      simpa only [R, Function.comp_apply, shift, zero_add] using hEstimate
    _ = C * ∫ t in s..b, J R t := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, show R+s = b by dsimp only [R]; ring]
    _ ≤ C * ∫ t in s..b, J (b-a) t := by
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hsb.le ((hCont hR.le).intervalIntegrable _ _)
          ((hCont hWideCut).intervalIntegrable _ _) (fun t _ => ?_)) hC.le
      exact intervalIntegral.integral_mono_interval le_rfl hR.le hRad
        (Eventually.of_forall fun _ => sq_nonneg _) ((hSlice t).intervalIntegrable _ _)
    _ ≤ C * ∫ t in a..b, J (b-a) t :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval hs.1 hsb.le le_rfl
          (Eventually.of_forall (hNonneg hWideCut)) ((hCont hWideCut).intervalIntegrable _ _)) hC.le
    _ = _ := by
      have hTail : (∫ t in l..b, J (b-a) t) = 0 := by
        calc
          _ = ∫ t in l..b, (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hlb.le] at ht
            simp only [J, hZero (t,_) ht.1, zero_pow (by decide : (2:ℕ) ≠ 0),
              intervalIntegral.integral_zero]
          _ = 0 := intervalIntegral.integral_zero
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hCont hWideCut).intervalIntegrable a l) ((hCont hWideCut).intervalIntegrable l b),
        hTail, add_zero]

end QG.Scalar.Measurements.Stations
