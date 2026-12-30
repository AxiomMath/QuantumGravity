import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutFieldReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutProductReadout

/-! Pointwise evaluation of the original undivided velocity row. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeSections_measurable modeSections_L1 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutProductReadout
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private cylinderMatrixRow_carrierRateBlock_inr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierFullMatrix
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private massTaylor_readout_mem_eball_of_fits from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart
open private cylinderMassTail_eval rateProduct_eval from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

private def carrierEval (Q θ : ℝ) (x : Space3) (w : CylinderL2) : ℂ :=
  evalMode Q (fun l k => w (l,k)) θ x

private theorem carrierEval_add (Q θ : ℝ) (x : Space3) (v w : CylinderL2)
    (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) (hw : MemLp (⇑w) 1 phaseFrequencyMeasure) :
    carrierEval Q θ x (v+w) = carrierEval Q θ x v + carrierEval Q θ x w := by
  let mv := (Lp.stronglyMeasurable v).measurable
  let mw := (Lp.stronglyMeasurable w).measurable
  exact (evalMode_congr_ae Q θ x (cylinder_ae_section (Lp.coeFn_add v w))).trans
    (evalMode_add Q θ x (fun l => (modeSections_measurable mv l).aestronglyMeasurable)
      (fun l => (modeSections_measurable mw l).aestronglyMeasurable)
      (modeSections_L1 mv hv) (modeSections_L1 mw hw))

private theorem carrierEval_smul (Q θ : ℝ) (x : Space3) (a : ℂ) (v : CylinderL2) :
    carrierEval Q θ x (a • v) = a * carrierEval Q θ x v :=
  (evalMode_congr_ae Q θ x (cylinder_ae_section (Lp.coeFn_smul a v))).trans
    (evalMode_const_mul Q θ x a _)

private theorem carrierEval_sum (Q θ : ℝ) (x : Space3)
    {ι : Type*} [Fintype ι] (v : ι → CylinderL2)
    (hv : ∀ i, MemLp (⇑(v i)) 1 phaseFrequencyMeasure) :
    carrierEval Q θ x (∑ i, v i) = ∑ i, carrierEval Q θ x (v i) := by
  let m i := (Lp.stronglyMeasurable (v i)).measurable
  have ha : ⇑(∑ i, v i) =ᵐ[phaseFrequencyMeasure] (fun p => ∑ i, v i p) := by
    exact Lp.coeFn_fun_finsetSum Finset.univ v
  unfold carrierEval
  rw [evalMode_congr_ae Q θ x (cylinder_ae_section ha)]
  have he : (fun l k => ∑ i, v i (l,k)) = (∑ i, fun l k => v i (l,k)) := by
    funext l k
    simp only [Finset.sum_apply]
  rw [he]
  exact (evalMode_sum (s := 0) (fun i l k => v i (l,k)) Q θ x
      (fun i l => (modeSections_measurable (m i) l).aestronglyMeasurable)
      (fun i => modeSections_L1 (m i) (hv i)))

private theorem carrierMemLp_sum {ι : Type*} [Fintype ι] (v : ι → CylinderL2)
    (hv : ∀ i, MemLp (⇑(v i)) 1 phaseFrequencyMeasure) :
    MemLp (⇑(∑ i, v i)) 1 phaseFrequencyMeasure :=
  (memLp_finsetSum Finset.univ fun i _ => hv i).ae_eq
    (Lp.coeFn_fun_finsetSum Finset.univ v).symm

private theorem carrierMemLp_add {v w : CylinderL2}
    (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) (hw : MemLp (⇑w) 1 phaseFrequencyMeasure) :
    MemLp (⇑(v+w)) 1 phaseFrequencyMeasure :=
  (hv.add hw).ae_eq (Lp.coeFn_add v w).symm

private theorem carrierMemLp_smul (a : ℂ) {v : CylinderL2}
    (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :
    MemLp (⇑(a • v)) 1 phaseFrequencyMeasure :=
  (hv.const_smul a).ae_eq (Lp.coeFn_smul a v).symm

private theorem carrierEval_scaledConvolution (Q θ : ℝ) (x : Space3)
    (s : ℕ) (a : HarmonicLp 1) (v : CylinderL2) (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :
    carrierEval Q θ x (cylinderConvolution (normalizedCylinderCoefficient s a) v) =
      evalMode Q (sourceDensity s a) θ x * carrierEval Q θ x v := by
  have h := evalMode_cylinderConvolution Q θ x (normalizedCylinderCoefficient s a) v hv
  rw [evalMode_congr_ae Q θ x (cylinder_ae_section (normalizedCylinderCoefficient_ae s a)),
    evalMode_const_mul] at h
  have hN : (auxFourierNormalization : ℂ) ≠ 0 := by
    unfold auxFourierNormalization
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) (-3 / 2 : ℝ)).ne'
  exact mul_left_cancel₀ hN (h.trans (mul_assoc _ _ _))

private theorem carrierEval_undividedTerm {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (Q θ : ℝ) (x : Space3)
    {A : ReducedComponent → HarmonicLp 1} (ha : P.Fits s A) (hm : M.Fits s A)
    (z : ReducedComponent → ℝ) (hread : ∀ j, evalMode Q (sourceDensity s (A j)) θ x = (z j : ℂ))
    (i : ReducedCoefficient) (hz : z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hzM : z ∈ eball (0 : ReducedComponent → ℝ) M.radius)
    (v : CylinderL2) (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :
    carrierEval Q θ x ((reducedCoefficient c i 0 : ℂ) • v +
      cylinderConvolution (normalizedCylinderCoefficient s (undividedCoefficientTail P M s A i)) v) =
      ((-reducedInverse z 0 0 * reducedCoefficient c i z : ℝ) : ℂ) * carrierEval Q θ x v := by
  rw [carrierEval_add Q θ x _ _ (carrierMemLp_smul _ hv) (cylinderConvolution_L1 _ _ hv),
    carrierEval_smul, carrierEval_scaledConvolution Q θ x s _ v hv, ← add_mul,
    evalMode_undividedCoefficientTail P M s Q θ x ha hm z hread i hz hzM]

private theorem carrierMemLp_acceleration (s : ℕ) (v : RateSource) :
    MemLp (⇑(accelerationToCylinder s v)) 1 phaseFrequencyMeasure :=
  (Lp.memLp (sourceToCylinderL1 s v.val.1)).ae_eq
    ((sourceToCylinderL1_ae s v.val.1).trans (accelerationToCylinder_ae s v).symm)

variable {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
  {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
  (U : CarrierUncutEvolution c P M Q ρ a v₀)

private theorem carrierUncut_state_modePrice {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (b : ReducedState) :
    modeSourceNorm 1 1 (fun l k => U.state t b (l,k)) < ∞ := by
  obtain ⟨H,hH,hBound⟩ := U.state_high
  exact (developedSource_prices_finite_of_cylinderL2 1
    (modeSections_measurable (Lp.stronglyMeasurable (U.state t b)).measurable)
    (((eLpNorm_weightedCylinder_mono 3 5 (by decide) (U.state t b)).trans
      (hBound t ht b)).trans_lt hH)).1

private theorem carrierUncut_derivative_memLp {t : ℝ} (ht : t ∈ Icc (-ρ) ρ) (b : ReducedState) :
    MemLp (⇑(U.derivative t b)) 1 phaseFrequencyMeasure := by
  obtain ⟨H,hH,hBound⟩ := U.derivative_high
  let m := modeSections_measurable (Lp.stronglyMeasurable (U.derivative t b)).measurable
  exact memLp_one_iff_integrable.mpr (phaseFrequencyIntegrable_of_modeNorm m
    (developedSource_prices_finite_of_cylinderL2 0 m ((hBound t ht b).trans_lt hH)).1)

private theorem carrierUncut_gradient_memLp {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (i : Axis) (b : ReducedState) :
    MemLp (⇑(U.gradient t i b)) 1 phaseFrequencyMeasure := by
  let m := modeSections_measurable (Lp.stronglyMeasurable (U.state t b)).measurable
  have h := phaseFrequency_firstMoment Q m (carrierUncut_state_modePrice U ht b)
  apply memLp_one_iff_integrable.mpr
  apply (h.mono' (cylinderDerivativeDensity_measurable Q i
    (Lp.stronglyMeasurable (U.state t b)).measurable).aestronglyMeasurable ?_).congr
    (U.gradient_density t ht i b).symm
  exact .of_forall fun p => by
    rw [cylinderDerivativeDensity, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_auxModeMultiplier_le Q i p.1 p.2) (norm_nonneg _)

private theorem CarrierUncutEvolution.configuration_eq_ofReal_re
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) {t : ℝ}
    (ht : t ∈ Icc (-ρ) ρ) (θ : ℝ) (x : Space3) (k : ReducedComponent) :
    let A := a k + U.increment t k
    evalMode Q (sourceDensity 2 A) θ x = ((evalMode Q (sourceDensity 2 A) θ x).re : ℂ) := by
  intro A
  have h₁ := evalMode_eq_ofReal_re (Q := Q) (ha k) θ x
  have h₂ := evalMode_eq_ofReal_re (Q := Q) ((cylinderRealityReflection_eq_iff _).mp (U.real t ht (.inl k))) θ x
  have he := U.configuration_readout ht k θ x
  rw [h₁,h₂] at he
  dsimp only [A]
  rw [he, ← Complex.ofReal_add, Complex.ofReal_re]

/-- The true inverse time coefficient is strictly negative at every phase
and point of the closed comparison slab. The uncut Fourier mass price
keeps it at least one half away from zero. -/
theorem CarrierUncutEvolution.inverse_time_neg
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) {t : ℝ}
    (ht : t ∈ Icc (-ρ) ρ) (θ : ℝ) (x : Space3) :
    let z k := (evalMode Q (sourceDensity 2 (a k + U.increment t k)) θ x).re
    reducedInverse z 0 0 ≤ -(1/2) := by
  intro z
  let A k := a k + U.increment t k
  obtain ⟨_,hM,hMass,_,_⟩ := U.equation t ht
  have hConfig k := U.configuration_eq_ofReal_re ha ht θ x k
  have hRadiusM := massTaylor_readout_mem_eball_of_fits M 2 A hM Q θ x
  have hMassEval : evalMode Q (sourceDensity 2
      ((sourceTaylorExpansion 2 (coordinateTaylorCoefficient M.series)).sum A)) θ x =
        (reducedMassPerturbation z : ℂ) := cylinderMassTail_eval M 2 Q θ x hM z hConfig hRadiusM
  let f := (sourceTaylorExpansion 2 (coordinateTaylorCoefficient M.series)).sum A
  let N : ℝ := auxFourierNormalization
  have hN : 0 < N := Real.rpow_pos_of_pos (by positivity) _
  have h := cylinderL1Readout_norm_le Q θ x (cylinderMassSource M 2 A)
  change ‖evalMode Q (fun l ξ => normalizedCylinderCoefficient 2 f (l,ξ)) θ x‖ ≤
    ‖N‖ * ‖cylinderMassSource M 2 A‖ at h
  rw [evalMode_congr_ae Q θ x (cylinder_ae_section (normalizedCylinderCoefficient_ae 2 f)),
    evalMode_const_mul] at h
  change ‖(N : ℂ) * evalMode Q (sourceDensity 2 f) θ x‖ ≤ _ at h
  rw [norm_mul, Complex.norm_real] at h
  have hb : ‖evalMode Q (sourceDensity 2 f) θ x‖ ≤ 1/2 :=
    ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr hN.ne')).mp h).trans hMass
  change ‖evalMode Q (sourceDensity 2
    ((sourceTaylorExpansion 2 (coordinateTaylorCoefficient M.series)).sum A)) θ x‖ ≤ 1/2 at hb
  rw [hMassEval, Complex.norm_real, Real.norm_eq_abs] at hb
  have hlo := (neg_le_abs (reducedMassPerturbation z)).trans hb
  unfold reducedMassPerturbation at hlo
  linarith only [hlo]

private theorem cylinderMatrixTimeVariable_zero_rate {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (A : ReducedComponent → HarmonicLp 1)
    (v : CylinderReducedState) (j : ReducedComponent) :
    cylinderMatrixTimeVariable (carrierRateBlock (cylinderUndividedTimeTail P M 2 A)) v (.inr (0,j)) =
      cylinderConvolution (cylinderMassSource M 2 A) (v (.inr (0,j))) := by
  rw [cylinderMatrixTimeVariable, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [carrierRateBlock, map_zero, zero_apply, Finset.sum_const_zero, zero_add]
  rw [Fin.sum_univ_succ]
  simp only [cylinderUndividedTimeTail, Fin.cases_zero, Fin.cases_succ, ite_self, map_zero,
    zero_apply, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

set_option maxHeartbeats 1300000 in
/-- The physical time-rate follows the original reduced acceleration.
All rates, the spatial-rate derivatives and the mass coefficient are
evaluated on the same uncut evolution and the same lifted phase. -/
theorem CarrierUncutEvolution.hasDerivAt_velocity_readout
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) {t : ℝ}
    (ht : t ∈ Ioo (-ρ) ρ) (θ : ℝ) (x : Space3) (j : ReducedComponent) :
    let z k := (evalMode Q (sourceDensity 2 (a k + U.increment t k)) θ x).re
    let w k := (evalMode Q (fun l k' => U.state t (.inr k) (l,k')) θ x).re
    let d i b := (evalMode Q (fun l k => U.gradient t i (.inr (b,j)) (l,k)) θ x).re
    HasDerivAt (fun τ => (evalMode Q (fun l k => U.state τ (.inr (0,j)) (l,k)) θ x).re)
      (reducedAcceleration c z j w d) t := by
  intro z w d
  let D := Icc (-ρ) ρ
  have hD : t ∈ D := Ioo_subset_Icc_self ht
  let A k := a k + U.increment t k
  let m := -reducedInverse z 0 0
  let L (k l : ReducedRate) := accelerationToCylinder 2 (rateProductL2 2 (U.rates t k) (U.rates t l))
  let V := U.derivative t (.inr (0,j))
  let F := cylinderMatrixRow cylinderUndividedSpaceFlat (cylinderUndividedSpaceTail P M 2 A)
    (fun i b => U.gradient t i (.inr (b,j))) 0
  let G := cylinderCarrierForcingOfRates P M 2 A (U.state t) (U.rates t) (.inr (0,j))
  obtain ⟨hP,hM,_,_,hEq⟩ := U.equation t hD
  have hRow : V + cylinderConvolution (cylinderMassSource M 2 A) V = F + G := by
    simpa only [cylinderMatrixTimeVariable_zero_rate, cylinderMatrixRow_carrierRateBlock_inr,
      V,F,G,A] using hEq (.inr (0,j))
  have hV := carrierUncut_derivative_memLp U hD (.inr (0,j))
  have hDens i b := carrierUncut_gradient_memLp U hD i (.inr (b,j))
  have hL k l := carrierMemLp_acceleration 2 (rateProductL2 2 (U.rates t k) (U.rates t l))
  have hConfig k := U.configuration_eq_ofReal_re ha hD θ x k
  have hw k : carrierEval Q θ x (U.state t (.inr k)) = (w k : ℂ) :=
    evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real t hD (.inr k))) θ x
  have hRadius i := reducedTaylor_readout_mem_eball_of_fits P 2 A hP Q θ x i
  have hRadiusM := massTaylor_readout_mem_eball_of_fits M 2 A hM Q θ x
  have hTerm (i : ReducedCoefficient) (v : CylinderL2) (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :=
    carrierEval_undividedTerm P M 2 Q θ x hP hM z hConfig i (hRadius i) hRadiusM v hv
  have hMassEval : evalMode Q (sourceDensity 2
      ((sourceTaylorExpansion 2 (coordinateTaylorCoefficient M.series)).sum A)) θ x =
        (reducedMassPerturbation z : ℂ) := cylinderMassTail_eval M 2 Q θ x hM z hConfig hRadiusM
  have hMassNonzero : m ≠ 0 := by
    have hn := U.inverse_time_neg ha hD θ x
    exact (show 0 < m by dsimp only [m]; linarith only [hn]).ne'
  have hFf (i : Axis) (b : Index) :
      MemLp (⇑((reducedPrincipal 0 i b : ℂ) • U.gradient t i (.inr (b,j)) +
        cylinderConvolution (normalizedCylinderCoefficient 2
          (undividedCoefficientTail P M 2 A (.inl (i,b)))) (U.gradient t i (.inr (b,j))))) 1
        phaseFrequencyMeasure :=
    carrierMemLp_add (carrierMemLp_smul _ (hDens i b)) (cylinderConvolution_L1 _ _ (hDens i b))
  have hFmem : MemLp (⇑F) 1 phaseFrequencyMeasure :=
    carrierMemLp_sum _ (fun i => carrierMemLp_sum _ (hFf i))
  have hGf (k l : ReducedRate) :
      MemLp (⇑((reducedQuadratic c 0 j k l : ℂ) • L k l + cylinderConvolution
        (normalizedCylinderCoefficient 2 (undividedCoefficientTail P M 2 A (.inr (j,k,l)))) (L k l))) 1
        phaseFrequencyMeasure :=
    carrierMemLp_add (carrierMemLp_smul _ (hL k l)) (cylinderConvolution_L1 _ _ (hL k l))
  have hGmem : MemLp (⇑G) 1 phaseFrequencyMeasure := by
    unfold G
    simp only [cylinderCarrierForcingOfRates, ↓reduceIte]
    exact carrierMemLp_sum _ (fun k => carrierMemLp_sum _ (hGf k))
  have hEvalL k l : carrierEval Q θ x (L k l) = (w k : ℂ) * (w l : ℂ) := by
    unfold L carrierEval
    rw [evalMode_congr_ae Q θ x (cylinder_ae_section (accelerationToCylinder_ae 2 _))]
    have h := rateProduct_eval 2 Q θ x (U.rates t k) (U.rates t l)
    change evalMode Q (intersectionDensity 2 (rateProductL2 2 (U.rates t k) (U.rates t l))) θ x =
      evalMode Q (intersectionDensity 2 (U.rates t k)) θ x *
        evalMode Q (intersectionDensity 2 (U.rates t l)) θ x at h
    rw [h, evalMode_congr_ae Q θ x (U.rate_density t hD k),
      evalMode_congr_ae Q θ x (U.rate_density t hD l)]
    exact congrArg₂ (· * ·) (hw k) (hw l)
  have hFval : (carrierEval Q θ x F).re = m * ∑ i, ∑ b, reducedPrincipal z i b * d i b := by
    unfold F cylinderMatrixRow cylinderUndividedSpaceFlat cylinderUndividedSpaceTail
    simp only [Fin.cases_zero]
    rw [carrierEval_sum Q θ x _ (fun i => carrierMemLp_sum _ (hFf i))]
    simp only [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [carrierEval_sum Q θ x _ (hFf i)]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact (congrArg Complex.re (hTerm (.inl (i,b)) _ (hDens i b))).trans (by
      simp only [reducedCoefficient, Sum.elim_inl, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, m, d, mul_assoc, carrierEval])
  have hGval : (carrierEval Q θ x G).re =
      m * ∑ k, ∑ l, reducedQuadratic c z j k l * (w k * w l) := by
    unfold G
    simp only [cylinderCarrierForcingOfRates, ↓reduceIte]
    rw [carrierEval_sum Q θ x _ (fun k => carrierMemLp_sum _ (hGf k))]
    simp only [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [carrierEval_sum Q θ x _ (hGf k)]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro l _
    have h := congrArg Complex.re (hTerm (.inr (j,k,l)) (L k l) (hL k l))
    rw [hEvalL] at h
    simpa only [reducedCoefficient, Sum.elim_inr, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, m, mul_assoc] using h
  have hRead := congrArg (fun f => (carrierEval Q θ x f).re) hRow
  change (carrierEval Q θ x (V + cylinderConvolution (cylinderMassSource M 2 A) V)).re =
    (carrierEval Q θ x (F+G)).re at hRead
  rw [carrierEval_add Q θ x V _ hV (cylinderConvolution_L1 _ _ hV),
    carrierEval_add Q θ x F G hFmem hGmem,
    show cylinderMassSource M 2 A = normalizedCylinderCoefficient 2
      ((sourceTaylorExpansion 2 (coordinateTaylorCoefficient M.series)).sum A) from rfl,
    carrierEval_scaledConvolution Q θ x 2 _ V hV, hMassEval] at hRead
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hFval, hGval] at hRead
  have hValue : (carrierEval Q θ x V).re = reducedAcceleration c z j w d := by
    apply mul_left_cancel₀ hMassNonzero
    unfold reducedAcceleration
    rw [mul_add, ← hRead]
    dsimp only [m, reducedMassPerturbation]
    ring
  exact (U.time_readout t ht (.inr (0,j)) θ x).congr_deriv hValue

end QG.Scalar.Geometry.AuxiliaryPrice
