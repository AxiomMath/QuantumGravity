import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFractionalPlancherel
import QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

/-! The real incident half norm in the physical angular-frequency convention. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ComplexConjugate ContDiff ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation

private abbrev stationComplexLine : Hilbert := .mk ℂ

private theorem station_transform_complexify {f : ℝ → ℝ} (hf : Integrable f) (p : ℝ) :
    TerminalSpectatorTail.transform (H := stationComplexLine) (fun x => (f x : ℂ)) p =
      transform1 f (-p) := by
  rw [TerminalSpectatorTail.transform, transform1_of_integrable hf]
  simp only [neg_neg, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

private theorem station_transform_reflect {f : ℝ → ℝ} (hf : Integrable f) (p : ℝ) :
    transform1 f (-p) = conj (transform1 f p) := by
  rw [transform1_of_integrable hf, transform1_of_integrable hf, map_div₀,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change cis (-(-p)*x) * (f x : ℂ) = conj (cis (-p*x) * (f x : ℂ))
    simp only [cis, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
      neg_neg, Complex.ofReal_mul, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
    congr 2
    ring

private theorem station_transform_weight_integrable {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (fun p => |p| * ‖transform1 f p‖^2) := by
  obtain ⟨F,hF⟩ := transform1_schwartz hf hs
  rw [← hF]
  have hInt := (F.integrable_pow_mul volume 1).const_mul ((SchwartzMap.seminorm ℝ 0 0) F)
  apply hInt.mono' (by fun_prop)
  exact ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg p) (sq_nonneg _)),
      pow_one, Real.norm_eq_abs]
    calc
      _ = ‖F p‖ * (|p| * ‖F p‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (F.norm_le_seminorm ℝ p)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))

/-- The normalized full difference form of a real compact smooth profile equals
the positive-frequency half norm. Both sides use Lebesgue measure. -/
theorem stationHalfFourier {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ENNReal.ofReal (1/(2*Real.pi)) *
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((f z.1-f z.2)/(z.1-z.2))^2)) =
      ENNReal.ofReal (2*(∫ ξ in Ioi (0:ℝ), ξ*‖transform1 f ξ‖^2)) := by
  let q : ℝ → stationComplexLine.E := fun t => (f t : ℂ)
  let W (p : ℝ) := |p| * ‖transform1 f p‖^2
  let A : ℝ := 2*Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hq : Continuous q := Complex.continuous_ofReal.comp hf.continuous
  have hqs : HasCompactSupport q := hs.comp_left Complex.ofReal_zero
  have hqi : Integrable q := Complex.ofRealCLM.integrable_comp hi
  have hq₂ : MemLp q 2 volume := hq.memLp_of_hasCompactSupport hqs
  have hDiff : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((f z.1-f z.2)/(z.1-z.2))^2)) =
      areaEnclosureFractionalEnergy q := by
    unfold areaEnclosureFractionalEnergy
    apply lintegral_congr
    intro z
    change ENNReal.ofReal (((f z.1-f z.2)/(z.1-z.2))^2) =
      ENNReal.ofReal (‖(f z.1 : ℂ) - (f z.2 : ℂ)‖^2 / (z.1-z.2)^2)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  have hWeight : Integrable W := station_transform_weight_integrable hf hs
  have hEven : Function.Even W := by
    intro p
    simp only [W, abs_neg, station_transform_reflect hi p, Complex.norm_conj]
  have hFold : (∫ p, W p) = 2 * ∫ p in Ioi (0 : ℝ), p * ‖transform1 f p‖^2 := by
    rw [← integral_add_compl measurableSet_Ioi hWeight, compl_Ioi, ← integral_comp_neg_Ioi,
      neg_zero, show (fun p => W (-p)) = W from funext hEven]
    have hPos : (∫ p in Ioi (0 : ℝ), W p) = ∫ p in Ioi (0 : ℝ), p * ‖transform1 f p‖^2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
      change |p| * ‖transform1 f p‖^2 = p * ‖transform1 f p‖^2
      rw [abs_of_pos (mem_Ioi.mp hp)]
    rw [hPos]
    ring
  have hForm : areaEnclosureFractionalEnergy q =
      ENNReal.ofReal (A * ∫ p, W p) := by
    rw [areaEnclosureFractional_plancherel hq.stronglyMeasurable hqi hq₂]
    simp_rw [show ∀ p, TerminalSpectatorTail.transform q p = conj (transform1 f p) from
      fun p => (station_transform_complexify hi p).trans (station_transform_reflect hi p),
      Complex.norm_conj]
    have hIntegrand (p : ℝ) :
        2*Real.pi*|p| * ‖transform1 f p‖^2 = A*W p := by
      dsimp [A,W]
      ring
    simp only [hIntegrand]
    rw [← ofReal_integral_eq_lintegral_ofReal (hWeight.const_mul A)
      (ae_of_all _ fun p => mul_nonneg hA.le (mul_nonneg (abs_nonneg _) (sq_nonneg _))),
      integral_const_mul]
  rw [hDiff,hForm,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(2*Real.pi))]
  change ENNReal.ofReal (1/A * (A*∫ p, W p)) = _
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hA.ne', one_mul, hFold]

end QG.Scalar.Measurements.Stations
