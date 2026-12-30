import QG.ScalarModel.NullProfiles
import QG.Scalar.Measurements.Stations.Cells.StationCellHalf

/-! Energy and half-order estimates for one harmonic of a station cell. -/

open MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A width estimate and radial derivative bounds control the full energy and
the half-order difference form of a single odd harmonic. -/
theorem stationCellMode {I : Band} {B w l L q : ℝ} (hb : 0 < B) (hw : 0 < w) (hI : I.B ≤ B)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ I.range)
    (hW : (∫ t in (0:ℝ)..B, (f t)^2) ≤ w^2 * ∫ t in (0:ℝ)..B, (deriv f t)^2)
    (hlo : l/w*q ≤ ∫ t in (0:ℝ)..B, (deriv f t)^2)
    (hhi : (∫ t in (0:ℝ)..B, (deriv f t)^2) ≤ L/w*q)
    (m : ModeIndex) (hOdd : m.type ≠ .odd → f = 0) :
    let n := (order true m : ℝ)
    let E := ∫⁻ t in Set.Ioo 0 B, ENNReal.ofReal ((deriv f t)^2 + n*(n+1)*(f t/t)^2)
    ENNReal.ofReal (l/w*q) ≤ E ∧
    E ≤ ENNReal.ofReal (L/w*q + L*w/I.A^2 * (angular m*q)) ∧
    ENNReal.ofReal (1/(2*Real.pi)) *
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((f z.1-f z.2)/(z.1-z.2))^2)) ≤ ENNReal.ofReal (2*L*q) := by
  intro n E
  let c := angular m / I.A^2
  let R (t : ℝ) := (deriv f t)^2
  let S (t : ℝ) := (f t)^2
  have hA : 0 < I.A := sub_pos.mpr I.inside.2
  have hSupport : tsupport f ⊆ Ioo 0 B := fun t ht =>
    ⟨hA.trans (hs ht).1, (hs ht).2.trans_le hI⟩
  have hAngular : 0 ≤ angular m := by unfold angular; positivity
  have hc : 0 ≤ c := div_nonneg hAngular (sq_nonneg _)
  have hAngularBound (t : ℝ) : n*(n+1)*(f t/t)^2 ≤ c * S t := by
    by_cases hm : m.type = .odd
    · by_cases ht : t ∈ tsupport f
      · have hDegree : 2 ≤ m.degree := m.high (by rw [hm]; decide)
        have hDegreeZero : m.degree ≠ 0 := by omega
        have hDegreeOne : m.degree ≠ 1 := by omega
        have hn : n*(n+1) = angular m := by simp [n, order, angular, hDegreeZero, hDegreeOne]
        rw [hn, div_pow]
        calc
          _ ≤ angular m * ((f t)^2 / I.A^2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hA)
                (pow_le_pow_left₀ hA.le (hs ht).1.le 2)) hAngular
          _ = c * S t := by
            dsimp only [c, S]
            ring
      · simp [image_eq_zero_of_notMem_tsupport ht, S]
    · simp [hOdd hm, S]
  have hInt {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g (Ioo 0 B) :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hSetInterval (g : ℝ → ℝ) :
      (∫ t in Ioo (0:ℝ) B, g t) = ∫ t in (0:ℝ)..B, g t := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  have hR : IntegrableOn R (Ioo 0 B) := hInt ((hf.continuous_deriv (by simp)).pow 2)
  have hS : IntegrableOn S (Ioo 0 B) := hInt (hf.continuous.pow 2)
  have hSW : (∫ t in (0:ℝ)..B, S t) ≤ w^2 * (L/w*q) :=
    hW.trans (mul_le_mul_of_nonneg_left hhi (sq_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ ENNReal.ofReal (∫ t in Ioo (0:ℝ) B, R t) :=
        ENNReal.ofReal_le_ofReal ((hSetInterval R).symm ▸ hlo)
      _ = ∫⁻ t in Ioo (0:ℝ) B, ENNReal.ofReal (R t) :=
        ofReal_integral_eq_lintegral_ofReal hR (ae_of_all _ fun _ => sq_nonneg _)
      _ ≤ E := by
        apply lintegral_mono
        intro t
        apply ENNReal.ofReal_le_ofReal
        exact le_add_of_nonneg_right (by dsimp only [n]; positivity)
  · calc
      E ≤ ∫⁻ t in Ioo (0:ℝ) B, ENNReal.ofReal (R t + c * S t) := by
        exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal
          (add_le_add le_rfl (hAngularBound t))
      _ = ENNReal.ofReal (∫ t in Ioo (0:ℝ) B, R t + c * S t) :=
        (ofReal_integral_eq_lintegral_ofReal (hR.add (hS.const_mul c))
          (ae_of_all _ fun _ => add_nonneg (sq_nonneg _) (mul_nonneg hc (sq_nonneg _)))).symm
      _ = ENNReal.ofReal ((∫ t in (0:ℝ)..B, R t) + c * ∫ t in (0:ℝ)..B, S t) := by
        rw [integral_add hR (hS.const_mul c), integral_const_mul, hSetInterval R, hSetInterval S]
      _ ≤ ENNReal.ofReal (L/w*q + c * (w^2 * (L/w*q))) :=
        ENNReal.ofReal_le_ofReal (add_le_add hhi (mul_le_mul_of_nonneg_left hSW hc))
      _ = _ := by
        congr 1
        dsimp only [c]
        field_simp [hw.ne', hA.ne']
  · refine (stationCellHalf hb hw hf hSupport).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ w⁻¹ * (w^2 * (L/w*q)) + w * (L/w*q) :=
        add_le_add (mul_le_mul_of_nonneg_left hSW (inv_nonneg.mpr hw.le))
          (mul_le_mul_of_nonneg_left hhi hw.le)
      _ = _ := by
        field_simp [hw.ne']
        ring

end QG.Scalar.Measurements.Stations
