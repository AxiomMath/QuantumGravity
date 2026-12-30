import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedOrbit
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCompressionBudget

/-! Higher ordinary readouts of the cutoff and mass inversion defects. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutDensity_measurable cutPrice_bound cutWeightBound cutWeightBound_nonneg
  cutPrice_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

/-- A common order-30 Fourier bound makes the projected and
unprojected flat forcing agree in weighted Fourier L¹ at order twelve.
The cutoff threshold is uniform in all profiles under the common cap. -/
theorem eventually_carrierCompressed_modeSource_defect_le {e : ℝ} (he : 0 < e)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : CylinderL1) (f g : CylinderL2),
      ‖a‖ ≤ 1 / 2 →
      eLpNorm (cylinderWeightedMode 15 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      eLpNorm (cylinderWeightedMode 15 (fun l k => (f-g) (l,k))) 2 phaseFrequencyMeasure ≤ G →
      let F := Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) - g
      let U := f-g
      modeSourceNorm 12 1 ((fun l k => cylinderCut n F (l,k)) - (fun l k => U (l,k))) ≤
        ENNReal.ofReal e := by
  obtain ⟨K,hK,hPrice⟩ := cutPrice_bound
  obtain ⟨J,hJ,hLoss⟩ := exists_developedSource_cylinderL2_constant
  let b (n : ℕ) : ℝ := 1+(n : ℝ)^2
  let A := K.toReal * (2:ℝ)^14 * G.toReal
  let B := J.toReal * G.toReal
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n => (A+B)*(b n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hb).const_mul (A+B)
  filter_upwards [hlim.eventually_lt_const he] with n hn
  intro a f g ha hf hfg F U
  let P := cylinderCut n
  let δ := Ring.inverse (cylinderTimeBlock n a) (P (f+cylinderConvolution a f)) - P f
  let W : ModeDensity := fun l k => U (l,k)
  let W₁ : ModeDensity := fun l k => P U (l,k)
  let W₂ : ModeDensity := fun l k => P F (l,k)
  have hb₁ : 0 < b n := by dsimp only [b]; positivity
  have hKδ : ‖δ‖ ≤ ((b n)^15)⁻¹ * G.toReal := by
    have hδ := (enorm_cylinderTimeBlock_inverse_undivided_sub_cut_le n 15 a ha f).trans
      (mul_le_mul_right hf _)
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne) hδ
    simpa only [δ,P,b,toReal_enorm,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ((1+(n : ℝ)^2)^15)⁻¹)] using h
  have hδ₂ : modeSourceNorm 12 1 ((fun l k => P δ (l,k))) ≤
      ENNReal.ofReal (A*(b n)⁻¹) := by
    refine (hPrice 12 n δ (Or.inl rfl)).trans ?_
    have hpoly : (1+2*(n : ℝ)^2)^14 ≤ (2:ℝ)^14 * (b n)^14 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by dsimp only [b]; linarith) 14
    have hCost : K.toReal * cutWeightBound 14 n * ‖δ‖ ≤ A*(b n)⁻¹ := by
      calc
        _ ≤ (K.toReal * ((2:ℝ)^14*(b n)^14)) * (((b n)^15)⁻¹*G.toReal) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly ENNReal.toReal_nonneg) hKδ
            (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [A]; field_simp [hb₁.ne']
    rw [← ENNReal.ofReal_toReal hK.ne,← ofReal_norm,← ofReal_norm,
      Real.norm_of_nonneg (cutWeightBound_nonneg 14 n),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (cutWeightBound_nonneg 14 n))]
    exact ENNReal.ofReal_le_ofReal hCost
  have hEq : P F - P U = P δ := by
    simp only [F,U,δ,P,map_sub,cylinderCut_idem]
    abel
  have hδW : ∀ l, (W₂-W₁) l =ᵐ[volume] ((fun l k => P δ (l,k))) l :=
    fun l => by
      have h := Lp.coeFn_sub (P F) (P U)
      rw [hEq] at h
      exact (cylinder_ae_section h l).symm
  have hW₂ : modeSourceNorm 12 1 (W₂-W₁) ≤ ENNReal.ofReal (A*(b n)⁻¹) := by
    rw [modeSourceNorm_congr_ae hδW]
    exact hδ₂
  have hm (w : CylinderL2) (l : ℤ) : Measurable (fun k => w (l,k)) :=
    (Lp.stronglyMeasurable w).measurable.comp (measurable_const.prodMk measurable_id)
  have hTail : modeSourceNorm 12 1 (W₁-W) ≤ ENNReal.ofReal (B*(b n)⁻¹) := by
    have hEq₁ : ∀ l, (W₁-W) l =ᵐ[volume] fun k => (P U - U) (l,k) :=
      fun l => (cylinder_ae_section (Lp.coeFn_sub (P U) U) l).symm
    rw [modeSourceNorm_congr_ae hEq₁]
    refine (le_max_left _ _).trans ((hLoss 12 (hm (P U - U))).trans ?_)
    have hW := (eLpNorm_cylinderWeightedMode_cut_sub_le n 14 1 U).trans (mul_le_mul_right hfg _)
    refine (mul_le_mul_right hW _).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hJ.ne,← ENNReal.ofReal_toReal hG.ne,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((1+(n : ℝ)^2)^1)⁻¹),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    dsimp only [B,b]
    rw [pow_one]
    ring
  change modeSourceNorm 12 1 (W₂-W) ≤ ENNReal.ofReal e
  rw [show W₂-W = (W₂-W₁)+(W₁-W) by abel]
  refine (modeSourceNorm_add_le 12 le_rfl _ _).trans ((add_le_add hW₂ hTail).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hA (by positivity)) (mul_nonneg hB (by positivity)),
    ← add_mul]
  exact ENNReal.ofReal_le_ofReal hn.le

/-- Every covered pure physical derivative has the same cutoff
comparison, with an arbitrary real error uniform in position. -/
theorem eventually_carrierCompressed_mean_axis_defect_le {e : ℝ} (he : 0 < e)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : CylinderL1) (f g : CylinderL2),
      ‖a‖ ≤ 1 / 2 →
      eLpNorm (cylinderWeightedMode 15 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      eLpNorm (cylinderWeightedMode 15 (fun l k => (f-g) (l,k))) 2 phaseFrequencyMeasure ≤ G →
      ∀ x i (d : ℕ), d ≤ 12 →
      let F := Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) - g
      let U := f-g
      ‖iteratedDeriv d (fun r : ℝ => carrierCutMeanReadout n (x+r • axis i) F) 0 -
        iteratedDeriv d (fun r : ℝ =>
          carrierMeanReadout (fun l k => U (l,k)) (x+r • axis i)) 0‖ ≤ e := by
  let N := ‖(auxFourierNormalization : ℂ)‖
  have hN : 0 < N+1 := by dsimp only [N]; positivity
  let q := e/(N+1)
  have hq : 0 < q := div_pos he hN
  filter_upwards [eventually_carrierCompressed_modeSource_defect_le hq hG] with n hn
  intro a f g ha hf hfg x i d hd F U
  have hD := (modeSourceNorm_order_mono hd 1 _).trans (hn a f g ha hf hfg)
  have hm (l : ℤ) : Measurable (fun k => U (l,k)) :=
    (Lp.stronglyMeasurable U).measurable.comp (measurable_const.prodMk measurable_id)
  have hU : modeSourceNorm d 1 (fun l k => U (l,k)) < ∞ :=
    (modeSourceNorm_order_mono hd 1 _).trans_lt
      (developedSource_prices_finite_of_cylinderL2 12 hm
        (((eLpNorm_weightedCylinder_mono 14 15 (by decide) U).trans hfg).trans_lt hG)).1
  have h := norm_iteratedDeriv_carrierMeanReadout_difference_le
    (cutDensity_measurable n F) hm i d (cutPrice_finite d n F).1 hU
    ENNReal.ofReal_lt_top hD x
  simp only [carrierCutMeanReadout_apply]
  refine h.trans ?_
  calc
    N * (ENNReal.ofReal q).toReal = N*q := by rw [ENNReal.toReal_ofReal hq.le]
    _ ≤ (N+1)*q := mul_le_mul_of_nonneg_right (by linarith) hq.le
    _ = e := by dsimp only [q]; field_simp [hN.ne']

end QG.Scalar.Geometry.AuxiliaryPrice
