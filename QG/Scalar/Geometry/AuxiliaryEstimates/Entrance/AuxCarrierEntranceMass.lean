import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePrices
import QG.Scalar.Geometry.Dirichlet.FieldFinite

/-! Quadratic control of the canonical mass readout on the original entrance. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.ADM QG.Geometry.SpatialSimilarity
open private rateEntry_continuousAt from QG.Scalar.Geometry.Dirichlet.FieldFinite
open private integral_sum_abs_le from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePrices

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private theorem integral_rate_product_le {b f g : Function3} {K T : ℝ}
    (hb : Continuous b) (hK₀ : 0 ≤ K) (hK : ∀ x, ‖b x‖ ≤ K)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfT : lpNorm f 2 volume ≤ T) (hgT : lpNorm g 2 volume ≤ T) :
    Integrable (fun x => b x * f x * g x) ∧ |∫ x, b x * f x * g x| ≤ K * T ^ 2 := by
  have hfg : Integrable (fun x => ‖f x‖ * ‖g x‖) := (spatial_holder_pair hf.norm hg.norm).1
  have hfgN : (∫ x, ‖f x‖ * ‖g x‖) ≤ T ^ 2 := by
    have h := (spatial_holder_pair hf.norm hg.norm).2
    simp only [Pi.mul_apply] at h
    rw [← Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg
      (norm_nonneg _) (norm_nonneg _))] at h
    rw [pow_two]
    simp only [lpNorm_norm hf.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable] at h
    exact h.trans (mul_le_mul hfT hgT lpNorm_nonneg (lpNorm_nonneg.trans hfT))
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc, Pi.mul_apply] using (hf.integrable_mul hg).bdd_mul
      hb.aestronglyMeasurable (Eventually.of_forall hK)
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hfg.const_mul K) (.of_forall fun x => ?_)).trans ?_
    · rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hfgN hK₀

/-- At fixed metric bound and positive determinant margin, the canonical
bulk readout is bounded quadratically by the maximum physical rate norm. -/
theorem exists_entranceBulk_integral_le (c : Constants) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y : Amp} {a : Aux} {Z : Development} {T : ℝ},
      CylinderInitialSlice c a y Z →
      (∀ x i j, ‖(baseDensityValues c y a x).metric i j‖ ≤ R) →
      (∀ i, MemLp (fun x => (baseDensityRates c y a x).entry i) 2 volume ∧
        lpNorm (fun x => (baseDensityRates c y a x).entry i) 2 volume ≤ T) →
      |∫ x, Energy.bulk c (Energy.data y) (Energy.potentials a) x| ≤ K * T ^ 2 := by
  let A := (Fintype.card RateIndex : ℝ)
  let S := Metric.closedBall (0 : ValueCoordinates) (max 0 R) ∩
    {v | 1 / 2 ≤ (DensityValues.ofCoords v).metric.det}
  let C (v : ValueCoordinates) (i j : RateIndex) := rateEntry c (DensityValues.ofCoords v) i j
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const valueCoord_det_continuous)
  have hC : ContinuousOn C S := fun v hv => (continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => rateEntry_continuousAt c i j
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hv.2)).continuousWithinAt
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn hC
  let J := max 0 K
  refine ⟨A ^ 2 * J, by positivity, ?_⟩
  intro y a Z T hs hR hD
  let H := fun x => noShiftValues (baseDensityValues c y a x) 0
  let D := fun x => noShiftRates (baseDensityRates c y a x) 0
  have hpos (x : Space3) : 0 < (H x).metric.det := (by norm_num : (0 : ℝ) < 1 / 2).trans
    (hs.margin x).1
  have hM (x : Space3) : (H x).coords ∈ S := by
    refine ⟨?_, (hs.margin x).1.le⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [H, noShiftValues, DensityValues.coords, Prod.norm_def, norm_zero, max_self]
    refine max_le ?_ (le_max_left _ _)
    refine (pi_norm_le_iff_of_nonneg (le_max_left 0 R)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (le_max_left 0 R)).2 fun j => (hR x i j).trans (le_max_right _ _)
  have hContinuous : Continuous (fun x => (H x).coords) := by
    refine (continuous_pi fun i => continuous_pi fun j => ?_).prodMk
      (continuous_const.prodMk continuous_const)
    change Continuous (fun x => spatialMetric c y a x i j)
    change Continuous (fun x => (1 + a.1.1 x) * kr i j + c.kappa * position y (tt i j) x)
    exact ((continuous_const.add (hs.regular _ (auxiliarySlot_mem a (false,none))).1.continuous).mul_const
      _).add ((Energy.position_smooth hs.smooth (tt i j)).continuous.const_mul _)
  have hD' (i : RateIndex) : MemLp (fun x => (D x).entry i) 2 volume ∧
      lpNorm (fun x => (D x).entry i) 2 volume ≤ T := by
    have hT : 0 ≤ T := lpNorm_nonneg.trans ((hD (.inl (0,0,0))).2)
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
    · exact hD (.inl (k,i,j))
    · exact hD (.inr (.inl (i,j)))
    · exact hD (.inr (.inr (.inl ())))
    · exact hD (.inr (.inr (.inr (.inl i))))
    · exact ⟨MemLp.zero, (lpNorm_zero 2 volume).trans_le hT⟩
    · exact ⟨MemLp.zero, (lpNorm_zero 2 volume).trans_le hT⟩
  let f (i j : RateIndex) : Function3 :=
    fun x => rateEntry c (H x) i j * (D x).entry i * (D x).entry j
  have hF (i j : RateIndex) : Integrable (f i j) ∧ |∫ x, f i j x| ≤ J * T ^ 2 := by
    apply integral_rate_product_le _ (le_max_left 0 K) _ (hD' i).1 (hD' j).1 (hD' i).2 (hD' j).2
    · apply continuous_iff_continuousAt.mpr
      intro x
      exact ContinuousAt.comp (f := fun x : Space3 => (H x).coords) (x := x)
        (rateEntry_continuousAt c i j (hpos x)) hContinuous.continuousAt
    · intro x
      exact (((norm_le_pi_norm (C (H x).coords i) j).trans
        (norm_le_pi_norm (C (H x).coords) i)).trans (hK _ (hM x))).trans (le_max_right _ _)
  simp_rw [bulk_eq_canonicalPart, canonicalBulkPart, densityRatePair_expand]
  change |∫ x, ∑ i, ∑ j, f i j x| ≤ _
  have hRow (i : RateIndex) := integral_sum_abs_le (fun j => (hF i j).1) (fun j => (hF i j).2)
  have hSum := integral_sum_abs_le
    (fun i => integrable_finsetSum _ fun j _ => (hF i j).1) hRow
  exact hSum.trans_eq (by change A * (A * (J * T ^ 2)) = _; ring)

private theorem entranceMetric_norm_le {c : Constants} {B L S Q : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) (hB : 0 ≤ B) (hS : 1 ≤ S) (hμ : weakScale S ≤ 1) (hL : 0 ≤ L)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (hzPrice : ‖z‖ ≤ L * weakScale S ^ 2)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) (x : Space3) (i j : Axis) :
    let a := reconstructedAux Q (fun k => graphDensity 45 (z k)) t
    let V := freeCarrierConstant c * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L
    ‖(baseDensityValues c (E.amplitude t) a x).metric i j‖ ≤
      1 + (‖(auxFourierNormalization : ℂ)‖ₑ * V).toReal := by
  dsimp only
  let a := reconstructedAux Q (fun k => graphDensity 45 (z k)) t
  let V := freeCarrierConstant c * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L
  let v : ValueIndex := .inl (i,j)
  let f := affineCarrierValues 45 (carrierFreeValues c u) z v
  have hμ₀ := weakScale_nonneg hS
  have hμ₂ : weakScale S ^ 2 ≤ 1 := pow_le_one₀ hμ₀ hμ
  have hzL : ‖z‖ ≤ L := hzPrice.trans (mul_le_of_le_one_right hL hμ₂)
  have hV : V < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hp : modeSourceNorm 45 1 f ≤ V := by
    apply (affineCarrierValues_bound z v).trans
    refine add_le_add (((CarrierInput_freeBudgets le_rfl c hu).1 v).trans ?_) ?_
    · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hB hμ₂)) _
    · rw [← ofReal_norm]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hzL) _
  have hm := affineCarrierValues_measurable (s := 45) (carrierFreeValues_measurable c u) z v
  have hval := (evalMode_enorm_le (s := 45) Q t x fun l => (hm l).aestronglyMeasurable).trans
    (mul_le_mul_right hp _)
  have he := (evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t
    (E.slice t).smooth (E.data t) x).1 v
  change evalMode Q f t x = (((baseDensityValues c (E.amplitude t) a x).metric i j - kr i j : ℝ) : ℂ)
    at he
  have hOff := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top hV).ne hval
  rw [toReal_enorm, he, Complex.norm_real] at hOff
  have hkr : ‖kr i j‖ ≤ 1 := by by_cases hij : i = j <;> simp [kr, hij]
  calc
    _ = ‖((baseDensityValues c (E.amplitude t) a x).metric i j - kr i j) + kr i j‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖(baseDensityValues c (E.amplitude t) a x).metric i j - kr i j‖ + ‖kr i j‖ :=
      norm_add_le _ _
    _ ≤ _ := (add_le_add hOff hkr).trans_eq (add_comm _ _)

/-- The original carrier graph has a canonical bulk mass bounded by
(K mathrm{weakScale}(S)^2), uniformly in slope, phase and carrier input. -/
theorem exists_CarrierEntranceSlice_bulk_weakScale_le (c : Constants) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {S Q : ℝ} {u : CarrierData} (_hu : CarrierInput S Q B u) (_hS : 1 ≤ S)
        (_hμ : weakScale S ≤ 1) {z : AuxiliaryModeGraph Q} (_hz : z ∈ RealAuxiliaryModeGraph 45 Q)
        (_hzPrice : ‖z‖ ≤ L * weakScale S ^ 2)
        (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j)))) (t : ℝ),
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
        |∫ x, Energy.bulk c (Energy.data (E.amplitude t)) (Energy.potentials a) x| ≤
          K * weakScale S ^ 2 := by
  let V := freeCarrierConstant c * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L
  let R := 1 + (‖(auxFourierNormalization : ℂ)‖ₑ * V).toReal
  let T := (freeCarrierConstant c).toReal * B + affineRateConstant.toReal * L
  obtain ⟨K,hK,h⟩ := exists_entranceBulk_integral_le c R
  refine ⟨K * T ^ 2, mul_nonneg hK (sq_nonneg T), ?_⟩
  intro S Q u hu hS hμ z hz hzPrice E t
  dsimp only
  have hMass := h (E.slice t) (fun x i j => entranceMetric_norm_le hu hB hS hμ hL hz hzPrice E t x i j)
    (E.rate_lpNorm_le hu hB hS hμ hL hz hzPrice t)
  exact hMass.trans_eq (by change K * (T * weakScale S) ^ 2 = _; ring)

end QG.Scalar.Geometry.AuxiliaryPrice
