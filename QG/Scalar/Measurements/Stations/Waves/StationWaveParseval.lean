import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

/-! Real polarization of the Lebesgue-normalized clock-column Parseval identity. -/

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem clockColumnCoeffOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    Records.clockColumnCoeffOn hab (f + g) n =
      Records.clockColumnCoeffOn hab f n + Records.clockColumnCoeffOn hab g n := by
  let χ (t : ℝ) := fourier (-n) (t : AddCircle (b - a))
  have hχ : Continuous χ := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
  have hχf : IntervalIntegrable (fun t => χ t • f t) volume a b :=
    (hχ.smul hf).intervalIntegrable _ _
  have hχg : IntervalIntegrable (fun t => χ t • g t) volume a b :=
    (hχ.smul hg).intervalIntegrable _ _
  simp only [Records.clockColumnCoeffOn, fourierCoeffOn_eq_integral, Pi.add_apply, smul_add]
  rw [intervalIntegral.integral_add hχf hχg, smul_add, smul_add]

/-- The real part of the pairing of two continuous clock columns equals the
unconditional sum of the corresponding Lebesgue-normalized coefficient pairings. -/
theorem stationWaveParseval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : ℤ =>
      (⟪Records.clockColumnCoeffOn hab f n, Records.clockColumnCoeffOn hab g n⟫_ℂ).re)
      (∫ t in a..b, (⟪f t, g t⟫_ℂ).re) := by
  have hmem {u : ℝ → E} (hu : Continuous u) : MemLp u 2 (volume.restrict (Ioc a b)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hu.continuousOn
    exact MemLp.of_bound hu.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hC t (Ioc_subset_Icc_self ht))
  have hfSq := Records.hasSum_sq_clockColumnCoeffOn hab (hmem hf)
  have hgSq := Records.hasSum_sq_clockColumnCoeffOn hab (hmem hg)
  have hfgSq := Records.hasSum_sq_clockColumnCoeffOn hab ((hmem hf).add (hmem hg))
  have hpolar (x y : E) :
      (‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 = (⟪x, y⟫_ℂ).re := by
    rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
    ring
  have h := ((hfgSq.sub hfSq).sub hgSq).div_const 2
  have hterms (n : ℤ) :
      (‖Records.clockColumnCoeffOn hab (f + g) n‖ ^ 2 -
          ‖Records.clockColumnCoeffOn hab f n‖ ^ 2 -
          ‖Records.clockColumnCoeffOn hab g n‖ ^ 2) / 2 =
        (⟪Records.clockColumnCoeffOn hab f n, Records.clockColumnCoeffOn hab g n⟫_ℂ).re := by
    rw [clockColumnCoeffOn_add hab hf hg n, hpolar]
  have hfi : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b :=
    (hf.norm.pow 2).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a b :=
    (hg.norm.pow 2).intervalIntegrable _ _
  have hfgi : IntervalIntegrable (fun t => ‖(f + g) t‖ ^ 2) volume a b :=
    ((hf.add hg).norm.pow 2).intervalIntegrable _ _
  have hint :
      ((∫ t in a..b, ‖(f + g) t‖ ^ 2) - (∫ t in a..b, ‖f t‖ ^ 2) -
          (∫ t in a..b, ‖g t‖ ^ 2)) / 2 =
        ∫ t in a..b, (⟪f t, g t⟫_ℂ).re := by
    rw [← intervalIntegral.integral_sub hfgi hfi,
      ← intervalIntegral.integral_sub (hfgi.sub hfi) hgi]
    simp only [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simpa only [← div_eq_inv_mul, Pi.add_apply] using hpolar (f t) (g t)
  simpa only [hterms, hint] using h

end QG.Scalar.Measurements.Stations
