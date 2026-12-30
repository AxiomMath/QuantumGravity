import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineRateTail

/-! The actual covariant Cauchy spatial jet differs from the spatial
derivative of the free configuration by a quadratic Fourier tail. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical
open QG.Geometry hiding metricRate
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private flatCarrierRateLoad from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineRateTail
open private metricCauchyRate rawMetricRate harmonicCorrectionRate assembledMetricRate
  shiftLowerRate metricRate lapseRate shiftRate from
    QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricCauchyRates
open private modeSourceNorm_zero' from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCanonicalCarrier
open private evalMode_zero' from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

private def flatSpatialRateIndex (d : Axis) (i j : Index) : RateIndex :=
  let lapse : RateIndex := .inr (.inr (.inr (.inr (.inl d))))
  let shift (k : Axis) : RateIndex := .inr (.inr (.inr (.inr (.inr (d,k)))))
  Fin.cases (Fin.cases lapse shift)
    (fun i => Fin.cases (shift i) (fun j => .inl (d,i,j))) i j

private def flatSpatialRateScale (i j : Index) : ℝ :=
  Fin.cases (Fin.cases (-2) (fun _ => 1)) (fun _ _ => 1) i j

set_option maxHeartbeats 1800000 in
private theorem metricCauchyCoefficient_flatSpatial (c : Constants) (d : Axis) (i j : Index)
    (r : RateIndex) :
    metricCauchyCoefficient c (d.succ,i,j) r 0 =
      if flatSpatialRateIndex d i j = r then flatSpatialRateScale i j else 0 := by
  have hFlat : perturbValues (valueCoordinateMap (0 : ValueIndex → ℝ)) = flatValues := by
    simp [flatValues]
  change metricCauchyRate c (perturbValues (valueCoordinateMap 0)) d.succ i j (Pi.single r 1) = _
  rw [hFlat]
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [metricCauchyRate, rawMetricRate, harmonicCorrectionRate, assembledMetricRate,
      shiftLowerRate, metricRate, lapseRate, shiftRate,
      flatValues, flatSpatialRateIndex,
      flatSpatialRateScale, Matrix.one_apply, Pi.single_apply]
  all_goals rfl

private theorem flatCarrierRateLoad_spatial_apply (c : Constants) (Q : ℝ) (u : CarrierData)
    (d : Axis) (i j : Index) :
    flatCarrierRateLoad c Q u (fun r => metricCauchyCoefficient c (d.succ,i,j) r 0) =
      (fun l ξ => (flatSpatialRateScale i j : ℂ) * carrierFreeRates c Q u
        (flatSpatialRateIndex d i j) l ξ) := by
  classical
  funext l ξ
  simp only [flatCarrierRateLoad, Finset.sum_apply, metricCauchyCoefficient_flatSpatial]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem flatCarrierRateLoad_ae_spatialDerivative (c : Constants)
    {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u)
    (d : Axis) (i j : Index) (l : ℤ) :
    flatCarrierRateLoad c Q u (fun r => metricCauchyCoefficient c (d.succ,i,j) r 0) l =ᵐ[volume]
      phaseModeDerivative Q d (carrierAffineFreeConfiguration c u (.inl (i,j))) l := by
  rw [flatCarrierRateLoad_spatial_apply]
  induction i using Fin.cases <;> induction j using Fin.cases
  · simp [flatSpatialRateIndex, carrierFreeRates, carrierAffineFreeConfiguration]
    exact .of_forall (fun ξ => (mul_zero (_ : ℂ)).symm)
  · simp [flatSpatialRateIndex, carrierFreeRates, carrierAffineFreeConfiguration]
    exact .of_forall (fun ξ => (mul_zero (_ : ℂ)).symm)
  · simp [flatSpatialRateIndex, carrierFreeRates, carrierAffineFreeConfiguration]
    exact .of_forall (fun ξ => (mul_zero (_ : ℂ)).symm)
  · simpa only [flatSpatialRateScale, flatSpatialRateIndex, Fin.cases_succ, Complex.ofReal_one, one_mul]
      using carrierFreeRates_ae_phaseModeDerivative_affineFree c hu d _ _ l

set_option maxRecDepth 4500 in
set_option maxHeartbeats 6000000 in
theorem eventually_carrierAffineSpatialDerivativeSplit (c : Constants) (B L : ℝ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity),
      (∀ k l, Measurable (G k l)) →
      (∀ k, modeSourceNorm 45 1 (G k) < ∞) →
      (∀ d j l, G (d.succ,j) l =ᵐ[volume] phaseModeDerivative Q d (V j) l) →
      (∀ θ, ∃ (y : Amp), SmoothEnergy y ∧
        (∀ i, position y i = alongCarrier Q θ (u.q i) ∧ velocity y i = alongCarrier Q θ (u.p i)) ∧
        ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) θ
          let H := baseDensityValues c y a x
          let D := baseDensityRates c y a x
          (∀ (d : Axis) i j, evalMode Q (G (d.succ,.inl (i,j))) θ x =
            (harmonicCauchyJet (liftMetric c y a x)⁻¹ (rawMetricCauchyJet c H D) d.succ i j : ℂ)) ∧
          (∀ d : Axis, evalMode Q (G (d.succ,.inr ())) θ x = (scalarGradient c y a x d.succ : ℂ))) →
      ∃ T : Axis → ReducedComponent → ModeDensity,
        (∀ d j l, Measurable (T d j l)) ∧
        (∀ d j p, p = 1 ∨ p = 2 →
          modeSourceNorm 45 p (T d j) ≤ K * ENNReal.ofReal (weakScale S^2)) ∧
        ∀ d j l, phaseModeDerivative Q d (V j) l =ᵐ[volume]
          (phaseModeDerivative Q d (carrierAffineFreeConfiguration c u j) + T d j) l := by
  obtain ⟨K, hK, hTail⟩ := eventually_initialCarrier_cauchyRateTail
    (metricCauchyCoefficient c) (analyticAt_metricCauchyCoefficient c) c B L
  refine ⟨K,hK,hTail.mono ?_⟩
  intro S hTail Q u hu z hz hZ V G hGm hGf hGrad hRead
  choose T hTm hTp hTr using hTail Q u hu z hz hZ
  let tail (d : Axis) (j : ReducedComponent) : ModeDensity :=
    j.elim (fun ij => T (d.succ,ij.1,ij.2)) (fun _ => 0)
  refine ⟨tail, ?_, ?_, ?_⟩
  · rintro d (ij | j) l
    · exact hTm (d.succ,ij.1,ij.2) l
    · exact measurable_const
  · rintro d (ij | j) p hp
    · exact hTp (d.succ,ij.1,ij.2) p hp
    · simp only [tail, Sum.elim_inr, modeSourceNorm_zero', zero_le]
  · intro d j
    let F := phaseModeDerivative Q d (carrierAffineFreeConfiguration c u j)
    have hFm := phaseModeDerivative_measurable Q d (carrierAffineFreeConfiguration_measurable c u j)
    have hF₁ : modeSourceNorm 0 1 F < ∞ := by
      refine (modeSourceNorm_phaseModeDerivative_le Q d 0
        (carrierAffineFreeConfiguration_measurable c u j)).trans_lt (ENNReal.mul_lt_top enorm_lt_top ?_)
      obtain ⟨hV₁,_,_⟩ := CarrierInput_freeBudgets (s := 1) (by decide) c hu
      rcases j with ⟨i,j⟩ | ⟨⟩
      · induction i using Fin.cases <;> induction j using Fin.cases
        all_goals
          simp only [carrierAffineFreeConfiguration, Fin.cases_zero, Fin.cases_succ,
            modeSourceNorm_zero', ENNReal.zero_lt_top]
        exact (hV₁ _).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top)
      · exact (modeSourceNorm_order_mono (by decide : 1 ≤ 45) 1 _).trans_lt
          (((modeSourceNorm_harmonic_le_aNorm 45 (Or.inl rfl) _).trans
            (le_self_add.trans (le_self_add.trans (hu.1.2.2.2.2 sc).1))).trans_lt ENNReal.ofReal_lt_top)
    have hG₀ := (modeSourceNorm_order_mono (Nat.zero_le 45) 1 _).trans_lt (hGf (d.succ,j))
    have hTm' : ∀ l, Measurable (tail d j l) := by
      rcases j with ij | j
      · exact hTm (d.succ,ij.1,ij.2)
      · exact fun _ => measurable_const
    have hT₀ : modeSourceNorm 0 1 (tail d j) < ∞ := by
      rcases j with ij | j
      · exact (modeSourceNorm_order_mono (Nat.zero_le 45) 1 _).trans_lt
          ((hTp (d.succ,ij.1,ij.2) 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top))
      · simp only [tail, Sum.elim_inr, modeSourceNorm_zero', ENNReal.zero_lt_top]
    have hSum : modeSourceNorm 0 1 (F + tail d j) < ∞ :=
      (modeSourceNorm_add_le 0 le_rfl _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hF₁,hT₀⟩)
    refine fun l => (hGrad d j l).symm.trans
      (evalMode_injective_ae Q (hGm (d.succ,j)) (fun l => (hFm l).add (hTm' l))
        hG₀ hSum (fun θ x => ?_) l)
    obtain ⟨y,hy,hyread,hyG⟩ := hRead θ
    change evalMode Q (G (d.succ,j)) θ x = evalMode Q (F + tail d j) θ x
    rw [evalMode_add Q θ x (fun l => (hFm l).aestronglyMeasurable)
      (fun l => (hTm' l).aestronglyMeasurable) hF₁ hT₀]
    rcases j with ⟨i,j⟩ | ⟨⟩
    · rw [(hyG x).1 d i j, add_comm]
      change _ = evalMode Q (T (d.succ,i,j)) θ x + evalMode Q F θ x
      have h := hTr (d.succ,i,j) θ y hy hyread x
      have hFlat := evalMode_congr_ae Q θ x (flatCarrierRateLoad_ae_spatialDerivative c hu d i j)
      dsimp only at h
      rw [hFlat, metricCauchyCoefficient_sum] at h
      exact h.symm
    · rw [(hyG x).2 d]
      have h := carrier_harmonic_modulationD_ae hu sc d
      change _ = evalMode Q (phaseModeDerivative Q d (harmonic (u.q sc))) θ x + evalMode Q 0 θ x
      rw [← evalMode_congr_ae Q θ x h]
      have hread := (evalMode_carrierFree_physical (s := 45) le_rfl c hu θ x hyread).2
        (.inr (.inr (.inr (.inl d))))
      change evalMode Q (harmonic (modulationD Q (u.q sc) d)) θ x = _ at hread
      rw [hread, evalMode_zero', add_zero]
      rfl

end QG.Scalar.Geometry.AuxiliaryPrice
