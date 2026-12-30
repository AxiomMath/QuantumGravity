import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveForcedStrip

/-! Angular gain for the two real parts of an advanced test. -/

open Set MeasureTheory QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- One bound for all harmonics, strip endpoints and smooth forcing
representatives on the controlled cone. The output path can include
a cutoff of absolute value at most one. -/
theorem stationWaveForcedNorm {B : ℝ} (hB : 1 ≤ B) :
    ∃ D > (0:ℝ), ∀ {a l b : ℝ}, a < l → l < b → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl b a B 0 u v → ∀ {m : ModeIndex} {Y Z f g : ℝ × ℝ → ℝ},
      StationWaveAdvancedField a b (stationWavePotential id u v m) Y f →
      StationWaveAdvancedField a b (stationWavePotential id u v m) Z g →
      ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ p ∈ tsupport f ∪ tsupport g, p.1 < l) →
      ∀ {U F : ℝ → Lp ℂ 2 (volume : Measure ℝ)}, Continuous U → Continuous F →
      (∀ s ∈ Icc a l, ‖U s‖^2 ≤ (∫ x in (0:ℝ)..(b-s), (Y (s,x))^2) +
        ∫ x in (0:ℝ)..(b-s), (Z (s,x))^2) →
      (∀ s ∈ Icc a l, (∫ x in (0:ℝ)..(b-a), (f (s,x))^2) ≤ ‖F s‖^2 ∧
        (∫ x in (0:ℝ)..(b-a), (g (s,x))^2) ≤ ‖F s‖^2) →
      (1+(m.degree:ℝ))^2 * (∫ s in a..l, ‖U s‖^2) ≤ D^2 * ∫ s in a..l, ‖F s‖^2 := by
  obtain ⟨C,hC,hStrip⟩ := stationWaveForcedStrip hB
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨Real.sqrt (B*(C+C)),by positivity,?_⟩
  intro a l b ha hl u v hBox m Y Z f g hY hZ hf hg hs U F hU hF hu hData
  let d := (1+(m.degree:ℝ))^2
  let Q := ∫ s in a..l, ‖F s‖^2
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg_of_forall ha.le fun _ => sq_nonneg _
  have hb : 0 < b-a := sub_pos.mpr (ha.trans hl)
  have hlen : l-a ≤ B := (sub_le_sub_right hl.le a).trans
    (hBox.bounds (a,b-a) le_rfl (by simp) hb.le).1
  have hPart {A k : ℝ × ℝ → ℝ}
      (hA : StationWaveAdvancedField a b (stationWavePotential id u v m) A k)
      (hk : ContDiff ℝ 1 k) (ht : ∀ p ∈ tsupport k, p.1 < l)
      (hCost : ∀ s ∈ Icc a l, (∫ x in (0:ℝ)..(b-a), (k (s,x))^2) ≤ ‖F s‖^2)
      (s : ℝ) (hs : s ∈ Icc a l) :
      d * (∫ x in (0:ℝ)..(b-s), (A (s,x))^2) ≤ C * Q := by
    have hc : Continuous (fun t => ∫ x in (0:ℝ)..(b-a), (k (t,x))^2) := by
      simp only [intervalIntegral.integral_of_le hb.le,← integral_Icc_eq_integral_Ioc]
      refine continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun t x => (k (t,x))^2) ?_ isCompact_Icc
      change Continuous (fun p : ℝ × ℝ => (k p)^2)
      exact hk.continuous.pow 2
    refine (hStrip ha hl hBox m A k hA.equation hA.axis hA.trace hk
      (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp.not_gt (ht p h))
      s hs).trans ?_
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha.le
      (hc.intervalIntegrable _ _) ((hF.norm.pow 2).intervalIntegrable _ _) hCost) hC.le
  have hBound (s) (ht : s ∈ Icc a l) : d * ‖U s‖^2 ≤ (C+C) * Q := by
    refine (mul_le_mul_of_nonneg_left (hu s ht) (sq_nonneg _)).trans ?_
    rw [mul_add,add_mul]
    exact add_le_add
      (hPart hY hf (fun p hp => hs p (Or.inl hp)) (fun t h => (hData t h).1) s ht)
      (hPart hZ hg (fun p hp => hs p (Or.inr hp)) (fun t h => (hData t h).2) s ht)
  change d * _ ≤ _ * Q
  rw [Real.sq_sqrt (by positivity),← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on ha.le
    (((hU.norm.pow 2).intervalIntegrable _ _).const_mul d)
    (intervalIntegrable_const (c := (C+C)*Q)) hBound).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_assoc B]
  exact mul_le_mul_of_nonneg_right hlen (mul_nonneg (add_nonneg hC.le hC.le) hQ)

end QG.Scalar.Measurements.Stations
