import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMean
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCanonicalRates

/-! The original uncut first flight inherits the commuted cutoff mean bound. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

/-- Strong convergence on the comparison slab, together with the
uniform order-44 cylindrical bound, passes every covered pure ordinary
mean derivative to the uncut orbit, uniformly in date and spatial point. -/
theorem eventually_carrierCut_axis_mean_close_to_uncut {I : Set ℝ}
    {u : ℕ → ℝ → CylinderL2} {v : ℝ → CylinderL2}
    (hConv : TendstoUniformlyOn u v atTop I)
    {H : ℝ≥0∞} (hH : H < ∞)
    (hHigh : ∀ᶠ n : ℕ in atTop, ∀ t ∈ I,
      eLpNorm (cylinderWeightedMode 22 (fun l k => u n t (l,k))) 2 phaseFrequencyMeasure ≤ H)
    (hCut : ∀ᶠ n : ℕ in atTop, ∀ t ∈ I, cylinderCut n (u n t) = u n t)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ I, ∀ x i (d : ℕ), d ≤ 12 →
      ‖iteratedDeriv d (fun r : ℝ => carrierCutMeanReadout n (x + r • axis i) (u n t)) 0 -
        iteratedDeriv d (fun r : ℝ =>
          carrierMeanReadout (fun l k => v t (l,k)) (x + r • axis i)) 0‖ ≤ e := by
  obtain ⟨K,hK,hLoss⟩ := exists_developedSource_cylinderL2_constant
  let N := ‖(auxFourierNormalization : ℂ)‖
  let q := e / ((N+1)*(K.toReal+1))
  have hN₀ : 0 ≤ N := norm_nonneg _
  have hN₁ : 0 < N + 1 := by positivity
  have hK₁ : 0 < K.toReal + 1 := by positivity
  have hq : 0 < q := div_pos he (mul_pos hN₁ hK₁)
  have hV t (ht : t ∈ I) := cylinderWeightedNorm_le_of_tendsto 22 (hConv.tendsto_at ht)
    (hHigh.mono fun n hn => hn t ht)
  have hSmall := eventually_cylinderWeightedNorm_sub_lt_of_uniform hConv 14 8 (by decide)
    hH hHigh (ENNReal.ofReal q) (ENNReal.ofReal_pos.mpr hq)
  filter_upwards [hHigh,hCut,hSmall] with n hN hn hsmall
  intro t ht x i d hd
  let f : ModeDensity := fun l k => u n t (l,k)
  let g : ModeDensity := fun l k => v t (l,k)
  have hm (w : CylinderL2) (l : ℤ) : Measurable (fun k => w (l,k)) :=
    (Lp.stronglyMeasurable w).measurable.comp (measurable_const.prodMk measurable_id)
  have hMf : ∀ l, Measurable (f l) := hm _
  have hMg : ∀ l, Measurable (g l) := hm _
  have hMf₁ : modeSourceNorm d 1 f < ∞ :=
    (modeSourceNorm_order_mono hd 1 f).trans_lt
      ((developedSource_prices_finite_of_cylinderL2 12 hMf
        (((eLpNorm_weightedCylinder_mono 14 22 (by decide) (u n t)).trans (hN t ht)).trans_lt hH)).1)
  have hMg₁ : modeSourceNorm d 1 g < ∞ :=
    (modeSourceNorm_order_mono hd 1 g).trans_lt
      ((developedSource_prices_finite_of_cylinderL2 12 hMg
        (((eLpNorm_weightedCylinder_mono 14 22 (by decide) (v t)).trans (hV t ht)).trans_lt hH)).1)
  have hDiff t' : (fun k => (u n t - v t) (t',k)) =ᵐ[volume] (f - g) t' :=
    cylinder_ae_section (Lp.coeFn_sub (u n t) (v t)) t'
  have hD : modeSourceNorm d 1 (f-g) ≤ K * ENNReal.ofReal q := by
    refine (modeSourceNorm_order_mono hd 1 _).trans ?_
    rw [← modeSourceNorm_congr_ae hDiff]
    exact (le_max_left _ _).trans ((hLoss 12 (hm (u n t - v t))).trans
      (mul_le_mul_right (hsmall t ht).le _))
  have h := norm_iteratedDeriv_carrierMeanReadout_difference_le hMf hMg i d hMf₁ hMg₁
    (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top) hD x
  have hcost : N * (K * ENNReal.ofReal q).toReal ≤ e := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hq.le,← mul_assoc]
    calc
      N * K.toReal * q ≤ ((N+1)*(K.toReal+1)) * q := by gcongr <;> linarith
      _ = e := by dsimp only [q]; field_simp [hN₁.ne',hK₁.ne']
  simpa only [carrierCutMeanReadout_apply,hn t ht] using h.trans hcost

/-- A cutoff-independent cap for the ordinary physical phase-mean rate
passes to the exact old uncut comparison, before reopening. -/
theorem CarrierUncutComparison.axis_timeMean_le_of_commuted_cutoff
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B η : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (C : CarrierUncutComparison S B U u)
    (hOrd : ∀ᶠ n : ℕ in atTop, CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) (u n))
    {L : ℝ} (hCut : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      |(iteratedDeriv d (fun r : ℝ =>
        carrierCutMeanReadout n (x + r • axis i) (u n t (.inr (0,j)))) 0).re| ≤ L) :
    ∀ t ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      |(iteratedDeriv d (fun r : ℝ =>
        carrierMeanReadout (fun l k => U.state t (.inr (0,j)) (l,k)) (x + r • axis i)) 0).re| ≤ L := by
  intro t ht j x i d hd
  apply le_of_forall_pos_le_add
  intro e he
  have hConv := tendstoUniformlyOn_cylinderState_apply C.state_limit (.inr (0,j))
  have hSmall := eventually_carrierCut_axis_mean_close_to_uncut hConv ENNReal.ofReal_lt_top
    (hOrd.mono fun _ hn r hr => hn.rate r hr (0,j))
    (C.reached.mono fun _ hn r hr => (hn.2 r hr).1.support (.inr (0,j))) he
  obtain ⟨n,hn,hsmall⟩ := (hCut.and hSmall).exists
  let w := iteratedDeriv d (fun r : ℝ =>
    carrierCutMeanReadout n (x + r • axis i) (u n t (.inr (0,j)))) 0
  let z := iteratedDeriv d (fun r : ℝ =>
    carrierMeanReadout (fun l k => U.state t (.inr (0,j)) (l,k)) (x + r • axis i)) 0
  have hErr : |w.re-z.re| ≤ e := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hsmall t (Ioo_subset_Icc_self ht) x i d (hd.trans (by decide)))
  rw [show z.re = w.re - (w.re-z.re) by ring,sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hn t ht j x i d hd) (by rwa [abs_neg]))

end QG.Scalar.Geometry.AuxiliaryPrice
