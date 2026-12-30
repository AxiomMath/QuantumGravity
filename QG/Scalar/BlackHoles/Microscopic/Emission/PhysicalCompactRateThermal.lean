import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCompactRateQuadrature
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Full continuum power at the actual stationary shell entropy rate. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalCompactRate

open QG.Scalar.Barriers
open private gamma_bound from QG.Scalar.BlackHoles.Barriers.Apertures.ThermalPointwise
open private degree_exp_sum_lt_top power_envelope_integrable from QG.Scalar.BlackHoles.Barriers.Apertures.Thermal

/-- At a positive frequency, increasing the entropy rate decreases the density. -/
theorem powerDensity_antitone (F : Barrier) (i : ModeIndex) {r₁ r₂ u : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hu : 0 < u) :
    powerDensity F r₂ i u ≤ powerDensity F r₁ i u := by
  have hd : 0 < Real.exp (2 * r₁ * u) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hde : Real.exp (2 * r₁ * u) - 1 ≤ Real.exp (2 * r₂ * u) - 1 := by
    gcongr
  unfold powerDensity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (transmission_bounds F i.high hu).1.le hd hde) hu.le)
    (by positivity)

private theorem envelope_at_two {u : ℝ} (hu : 0 < u) :
    (Real.exp (2 * (2 : ℝ) * u) - 1)⁻¹ ≤ Real.exp (-(2 * u)) / (4 * u) := by
  let t := 2 * u
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht.le
  have he : Real.exp (2 * (2 : ℝ) * u) - 1 = Real.exp t * (2 * Real.sinh t) := by
    rw [show 2 * (2 : ℝ) * u = t + t by dsimp [t]; ring,
      Real.exp_add, Real.sinh_eq, Real.exp_neg]
    field_simp
  have hd : Real.exp t * (2 * t) ≤ Real.exp (2 * (2 : ℝ) * u) - 1 := by
    rw [he]
    gcongr
  calc
    _ ≤ (Real.exp t * (2 * t))⁻¹ := inv_anti₀ (by positivity) hd
    _ = _ := by
      rw [mul_inv, ← Real.exp_neg, div_eq_mul_inv]
      congr 2
      dsimp [t]
      ring

private theorem density_envelope (F : Barrier) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ i : ModeIndex, ∀ {κ u : ℝ}, 2 ≤ κ →
      0 < u → ‖powerDensity F κ i u‖ ≤
        Real.exp (-c * i.degree) * (K * (Real.exp (-u) * (1 + u) ^ 2)) := by
  obtain ⟨c, hc, C, hC, hγ⟩ := evanescent F
  refine ⟨c, hc, (C + Real.exp c) / (8 * Real.pi), by positivity, ?_⟩
  intro i κ u hκ hu
  rw [Real.norm_of_nonneg (powerDensity_nonneg F (by linarith) i hu)]
  refine (powerDensity_antitone F i (by norm_num) hκ hu).trans ?_
  unfold powerDensity
  rw [div_eq_mul_inv (Γ F i.type i.degree u)]
  have hΓ := gamma_bound F hc hC hγ i hu
  have hbound := mul_le_mul hΓ (envelope_at_two hu)
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp (by positivity)))) (by positivity)
  calc
    _ ≤ u * (((C + Real.exp c) * (1 + u) ^ 2 *
      (Real.exp (-c * i.degree) * Real.exp u)) * (Real.exp (-(2 * u)) / (4 * u))) /
      (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hu.le) (by positivity)
    _ = _ := by
      rw [show -(2 * u) = -u + -u by ring, Real.exp_add, Real.exp_neg u]
      field_simp [hu.ne', Real.exp_ne_zero]
      ring

/-- Continuum power retaining every angular line and every positive frequency. -/
def fullPower (F : Barrier) (κ : ℝ) : ℝ :=
  ∑' i, ∫ u in Ioi (0 : ℝ), powerDensity F κ i u

private theorem density_aestronglyMeasurable (F : Barrier) {κ : ℝ} (hκ : 0 < κ)
    (i : ModeIndex) :
    AEStronglyMeasurable (powerDensity F κ i) (volume.restrict (Ioi 0)) :=
  (powerDensity_continuousOn F hκ i).aestronglyMeasurable measurableSet_Ioi

private theorem density_integral_envelope (F : Barrier) :
    ∃ H : ModeIndex → ℝ, Summable H ∧ ∀ κ ≥ 2, ∀ i,
      IntegrableOn (powerDensity F κ i) (Ioi 0) ∧
        ‖∫ u in Ioi (0 : ℝ), powerDensity F κ i u‖ ≤ H i := by
  obtain ⟨c, hc, K, _, hbound⟩ := density_envelope F
  let E (u : ℝ) := K * (Real.exp (-u) * (1 + u) ^ 2)
  have hE : IntegrableOn E (Ioi 0) := power_envelope_integrable K
  let H (i : ModeIndex) := Real.exp (-c * i.degree) * ∫ u in Ioi (0 : ℝ), E u
  have hsum : Summable (fun i : ModeIndex => Real.exp (-c * i.degree)) := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.summable_toReal (degree_exp_sum_lt_top hc).ne
  refine ⟨H, hsum.mul_right _, ?_⟩
  intro κ hκ i
  have hi := hE.const_mul (Real.exp (-c * i.degree))
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖powerDensity F κ i u‖ ≤ Real.exp (-c * i.degree) * E u :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => hbound i hκ hu
  refine ⟨hi.mono' (density_aestronglyMeasurable F (by linarith) i) hle, ?_⟩
  simpa only [H, integral_const_mul] using norm_integral_le_of_norm_le hi hle

/-- Discarding frequencies or angular lines can only reduce the retained power. -/
theorem retainedPower_le_fullPower (F : Barrier) {κ : ℝ} (hκ : 2 ≤ κ)
    (modes : Finset ModeIndex) {U : Set ℝ} (hU : U ⊆ Ioi 0) :
    (∑ i ∈ modes, ∫ u in U, powerDensity F κ i u) ≤ fullPower F κ := by
  obtain ⟨H, hH, hdom⟩ := density_integral_envelope F
  have hpos (i : ModeIndex) : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ powerDensity F κ i u :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hu =>
      powerDensity_nonneg F (by linarith) i hu
  have hsum := hH.of_norm_bounded (fun i => (hdom κ hκ i).2)
  refine (Finset.sum_le_sum fun i _ => setIntegral_mono_set (hdom κ hκ i).1 (hpos i)
    (Eventually.of_forall hU)).trans ?_
  exact hsum.sum_le_tsum modes (fun i _ => integral_nonneg_of_ae (hpos i))

private theorem hawkingDensity (F : Barrier) (i : ModeIndex) (u : ℝ) :
    powerDensity F (4 * Real.pi) i u = u * occupation F i u / (2 * Real.pi) := by
  simp only [powerDensity, occupation, thermal, div_eq_mul_inv,
    show 2 * (4 * Real.pi) * u = 8 * Real.pi * u by ring]

theorem fullPower_hawking (F : Barrier) : fullPower F (4 * Real.pi) = alpha F := by
  simpa only [fullPower, hawkingDensity] using (hasSum_power F).tsum_eq

/-- The continuum temperature correction is nonnegative below the Hawking rate. -/
theorem hawking_le_fullPower (F : Barrier) {κ : ℝ} (hκ : 2 ≤ κ) (ht : κ ≤ 4 * Real.pi) :
    alpha F ≤ fullPower F κ := by
  obtain ⟨H, hH, hdom⟩ := density_integral_envelope F
  have htwo := hκ.trans ht
  rw [← fullPower_hawking F]
  apply Summable.tsum_le_tsum
  · intro i
    apply integral_mono_ae (hdom _ htwo i).1 (hdom _ hκ i).1
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hu =>
      powerDensity_antitone F i (by linarith) ht hu
  · exact hH.of_norm_bounded (fun i => (hdom _ htwo i).2)
  · exact hH.of_norm_bounded (fun i => (hdom _ hκ i).2)

/-- Fixed-frequency and angular dominated convergence give the Hawking limit
even when the retained bands grow. -/
theorem tendsto_fullPower_hawking (F : Barrier) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {κ : ι → ℝ}
    (hκ : Tendsto κ l (𝓝 (4 * Real.pi))) :
    Tendsto (fun j => fullPower F (κ j)) l (𝓝 (alpha F)) := by
  have htwo : (2 : ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hκ₂ : ∀ᶠ j in l, 2 ≤ κ j :=
    (hκ.eventually (Ioi_mem_nhds htwo)).mono fun _ hj => (Set.mem_Ioi.mp hj).le
  obtain ⟨c, _, K, _, hbound⟩ := density_envelope F
  obtain ⟨H, hH, hdom⟩ := density_integral_envelope F
  have hline (i : ModeIndex) :
      Tendsto (fun j => ∫ u in Ioi (0 : ℝ), powerDensity F (κ j) i u) l
        (𝓝 (∫ u in Ioi (0 : ℝ), powerDensity F (4 * Real.pi) i u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => Real.exp (-c * i.degree) * (K * (Real.exp (-u) * (1 + u) ^ 2)))
      (hκ₂.mono fun j hj => density_aestronglyMeasurable F (by linarith) i) ?_
      ((power_envelope_integrable K).const_mul _) ?_
    · exact hκ₂.mono fun j hj => (ae_restrict_mem measurableSet_Ioi).mono
        fun _ hu => hbound i hj hu
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 0))]
          with u hu
      have hd : Continuous (fun k : ℝ => Real.exp (2 * k * u) - 1) := by fun_prop
      have hu' : 0 < u := hu
      have hne : Real.exp (2 * (4 * Real.pi) * u) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by positivity) hu'))).ne'
      have hc : ContinuousAt (fun k => powerDensity F k i u) (4 * Real.pi) := by
        unfold powerDensity
        exact ((continuousAt_const.mul (continuousAt_const.div hd.continuousAt hne)).div_const _)
      exact hc.tendsto.comp hκ
  have hlim := tendsto_tsum_of_dominated_convergence hH hline
    (hκ₂.mono fun j hj i => (hdom (κ j) hj i).2)
  change Tendsto (fun j => fullPower F (κ j)) l (𝓝 (fullPower F (4 * Real.pi))) at hlim
  rwa [fullPower_hawking F] at hlim

end QG.Scalar.Microscopic.PhysicalCompactRate
