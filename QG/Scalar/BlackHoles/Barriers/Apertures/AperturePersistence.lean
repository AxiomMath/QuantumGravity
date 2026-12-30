import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureEvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Every supplied travel law stays in the rate-control band on late blocks. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel massRange)
open scoped Topology

namespace QG.Scalar.Barriers

/-- The derivative on the closed density band rules out a first exit
during the supplied physical evolution interval. -/
theorem aperture_evolution_stays_in_band (d : Taper) {f : ℝ → ℝ}
    (hr : statRate d ∈ Ioo (0 : ℝ) 0.0001)
    (ha : discrepancy d (0.0001 * statRate d))
    (h₀ : f 0 = 1)
    (hd : ∀ y ∈ Icc (0 : ℝ) 200, HasDerivAt f (-accepted d (f y)) y) :
    ∀ y ∈ Icc (0 : ℝ) 200, f y ∈ Ioo (0.97 : ℝ) 1.01 := by
  let I := Icc (0 : ℝ) 200
  let V := Ioo (0.97 : ℝ) 1.01
  let bad := I ∩ f ⁻¹' Vᶜ
  have hCont : ContinuousOn f I := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hClosed : IsClosed bad :=
    hCont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl
  have hCompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hClosed inter_subset_left
  intro y hy
  by_contra hyV
  obtain ⟨z, hz⟩ := hCompact.exists_isLeast ⟨y, hy, hyV⟩
  have hzI : z ∈ Icc (0 : ℝ) 200 := hz.1.1
  have hZero : 0 ∉ bad := fun h => by
    have hf : f 0 ∉ Ioo (0.97 : ℝ) 1.01 := h.2
    rw [h₀] at hf
    exact hf (by norm_num)
  have hzPos : 0 < z := lt_of_le_of_ne hzI.1 (by rintro rfl; exact hZero hz.1)
  have hSub : Icc 0 z ⊆ I := Icc_subset_Icc_right hzI.2
  obtain ⟨v, hv, hMean⟩ := exists_deriv_eq_slope f hzPos (hCont.mono hSub)
    (fun v hv => (hd v (hSub (Ioo_subset_Icc_self hv))).differentiableAt.differentiableWithinAt)
  have hvI : v ∈ I := hSub (Ioo_subset_Icc_self hv)
  have hvV : f v ∈ V := by
    by_contra hn
    exact (not_le_of_gt hv.2) (hz.2 ⟨hvI, hn⟩)
  have hRate := aperture_rate_bounds d hr ha (Ioo_subset_Icc_self hvV)
  rw [(hd v hvI).deriv, h₀, sub_zero] at hMean
  have hDiff := (eq_div_iff hzPos.ne').mp hMean
  have hLow := mul_lt_mul_of_pos_right (neg_lt_neg hRate.2) hzPos
  have hLow' : (-0.00011 : ℝ) * 200 ≤ -0.00011 * z :=
    mul_le_mul_of_nonpos_left hzI.2 (by norm_num)
  have hHigh := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hRate.1) hzPos
  exact hz.1.2 (show f z ∈ V from ⟨by linarith only [hDiff, hLow, hLow'],
    by linarith only [hDiff, hHigh]⟩)

/-- The conclusion uses the supplied travel law and holds uniformly over
the entire interpolating mass range and time interval on late blocks. -/
theorem travel_band_eventually {F : Barrier} {E : Family F} {s : Schedule} (b : Travel E s) :
    ∀ᶠ j in atTop, ∀ c ∈ massRange j, ∀ y ∈ Icc (0 : ℝ) 200,
      b.density c y ∈ Ioo (0.97 : ℝ) 1.01 := by
  filter_upwards [eventually_ge_atTop s.floor, aperture_rate_ready E] with j hj hRate
  intro c hc
  obtain ⟨hr, ha⟩ := hRate c hc
  obtain ⟨h₀, hd⟩ := b.evolution j hj c hc
  exact aperture_evolution_stays_in_band _ hr ha h₀ hd

variable {F : Barrier} {E : Family F} {s : Schedule}

/-- Uniform approximation by the cubic law with the full luminosity on
every contributing dyadic block, including the interpolation intervals. -/
theorem travel_cube_limit (b : Travel E s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ c ∈ massRange j, ∀ y ∈ Icc (0:ℝ) 200,
      |b.density c y ^ 3 - (1 - 3*alpha F*y)| ≤ ε := by
  have hδ : 0 < ε/1500 := by positivity
  obtain ⟨C, hC⟩ := eventually_atTop.1 ((E.accuracy.2 _ hδ).and
    ((Metric.tendsto_nhds.mp E.accuracy.1) _ hδ))
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(hr.const_mul_atTop (by norm_num : (0:ℝ) < 0.45)).eventually_ge_atTop C,
    eventually_ge_atTop s.floor, travel_band_eventually b] with j hj hj₀ hb
  intro c hc y hy
  obtain ⟨ha, ht⟩ := hC c (hj.trans hc.1)
  rw [Real.dist_eq] at ht
  obtain ⟨h₀, hd⟩ := b.evolution j hj₀ c hc
  have h := apertureEvolution_cube_uniform ha h₀ (fun t h => ⟨hb c hc t h, hd t h⟩) hy
  have hrate : |statRate (E.design c) - alpha F| * y ≤ ε/1500 * 200 :=
    mul_le_mul ht.le hy.2 hy.1 hδ.le
  rw [← abs_of_nonneg hy.1, ← abs_mul] at hrate
  rw [abs_le] at hrate h ⊢
  constructor <;> linarith only [h.1, h.2, hrate.1, hrate.2, hε]

end QG.Scalar.Barriers
