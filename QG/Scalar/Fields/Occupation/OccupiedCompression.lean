import QG.Scalar.Fields.Occupation.OccupiedReadbacks

/-! A bounded energy window sees only finitely many original slow
maximum blocks. Their local strong reads require no summability premise
across the maximum blocks. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Recognition Scattering OuterLowCountInstalled
open QG.Canonical.CellRegion
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private slowBand_measurable slowBand_perm from QG.Scalar.Fields.Occupation.OccupiedSlowSandwich
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants} {x : Realized c}

private theorem slowPhysicalFloor_tendsto (c : Constants) : Tendsto
    (fun R : ℝ => c.mass * (R * Real.exp (-(Real.log R ^ (5/8 : ℝ))))) atTop atTop := by
  have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 3/8 by norm_num)).comp Real.tendsto_log_atTop
  have hroot := (tendsto_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).const_mul_atTop
    (reached_prefix_mass_pos (c := c))
  apply tendsto_atTop.2
  intro D
  filter_upwards [tendsto_atTop.1 hroot D, tendsto_atTop.1 hpow 2,
    eventually_gt_atTop (1 : ℝ)] with R hD hp hR
  have hl := Real.log_pos hR
  have hsplit : Real.log R ^ (5/8 : ℝ) * Real.log R ^ (3/8 : ℝ) = Real.log R := by
    rw [← Real.rpow_add hl, show (5/8 : ℝ) + 3/8 = 1 by norm_num, Real.rpow_one]
  have hhalf : Real.log R ^ (5/8 : ℝ) ≤ Real.log R * (1/2 : ℝ) := by
    change 2 ≤ Real.log R ^ (3/8 : ℝ) at hp
    have h := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hl.le (5/8 : ℝ))
    rw [hsplit] at h
    linarith
  have he : R ^ (1/2 : ℝ) ≤ R * Real.exp (-(Real.log R ^ (5/8 : ℝ))) := by
    calc
      R ^ (1/2 : ℝ) = Real.exp (Real.log R * (1/2 : ℝ)) :=
        Real.rpow_def_of_pos (zero_lt_one.trans hR) _
      _ ≤ Real.exp (Real.log R - Real.log R ^ (5/8 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = R * Real.exp (-(Real.log R ^ (5/8 : ℝ))) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (zero_lt_one.trans hR)]
  exact hD.trans (mul_le_mul_of_nonneg_left he (reached_prefix_mass_pos (c := c)).le)

private theorem slowProjection_zero_of_energy (W : Canonical.RadialDelay.Windows) (start R : ℝ)
    {J : Set ℝ} (hJ : MeasurableSet J) {D : ℝ} (hCap : J ⊆ Iic D)
    (hGap : D < c.mass * (R * Real.exp (-(Real.log R ^ (5/8 : ℝ))))) (v : x.H.E) :
    slowBandProjection W start R (x.F.energy.P J v) = 0 := by
  apply wave_extensionality x.F
  intro n
  let S := slowBand (c := c) W start R
  let F : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  filter_upwards [shellSetProjection_wave x S (slowBand_measurable W start R)
    (slowBand_perm W start R) n (x.F.energy.P J v), energy_wave x hJ n v,
    Fields.wave_zero F n] with k hs hE hz
  change x.F.wave n (shellSetProjection x S (slowBand_measurable W start R)
    (slowBand_perm W start R) (x.F.energy.P J v)) k = x.F.wave n 0 k
  change x.F.wave n 0 k = 0 at hz
  rw [hs, hE, hz]
  by_cases h : k ∈ S n
  · have hLower := h.2.2.2.2.1
    have hEq : Canonical.RadialDelay.energy c k * c.mass = (freeTotal c.hbar k).1 :=
      div_mul_cancel₀ _ (reached_prefix_mass_pos (c := c)).ne'
    have hNo : (freeTotal c.hbar k).1 ∉ J := by
      intro hIn
      have hu := hCap hIn
      rw [← hEq] at hu
      have hLow := mul_le_mul_of_nonneg_right hLower (reached_prefix_mass_pos (c := c)).le
      rw [mul_comm _ c.mass] at hLow
      exact hGap.not_ge (hLow.trans hu)
    simp only [h, hNo, ite_true, ite_false]
  · simp only [h, ite_false]

/-- Each bounded physical window receives only finitely many terms of
the direct sum over the original maximum blocks. -/
theorem slowCompression_summable (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (near shell : ℕ → Op x.H)
    {J : Set ℝ} (hJ : MeasurableSet J) {D : ℝ} (hCap : J ⊆ Iic D) :
    Summable (slowCompressionTerm W start R near shell J) := by
  have hl := (slowPhysicalFloor_tendsto c).comp hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually_gt_atTop D)
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro j hj
  apply ContinuousLinearMap.ext
  intro v
  let P := slowBandProjection (x := x) W start (R j)
  let B := P * near j * P
  change x.F.energy.P J ((B * shell j) (P (near j (P (x.F.energy.P J v))))) = 0
  rw [slowProjection_zero_of_energy W start (R j) hJ hCap (hN j (by simpa using hj)) v]
  simp only [map_zero]

end QG.Scalar.Fields.OccupiedSandwich
