import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity

/-! Continuous physical spatial derivatives of the actual shifted gradients. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private continuousOn_cylinder_evalMode_joint carrierSpatialCLM_apply from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence
open private cylinderCutDerivative_fixed_ae from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutDerivative

local notation "W[" s "]" => fun w : CylinderL2 => cylinderWeightedMode s (fun l k => w (l,k))

private theorem hasFDerivAt_evalMode_of_shiftedGradient (Q θ : ℝ) (x : Space3)
    (f : CylinderL2) (hf : MemLp (W[3] f) 2 phaseFrequencyMeasure)
    (g : Axis → CylinderL2)
    (hg : ∀ i, ⇑(g i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (⇑f)) :
    HasFDerivAt (fun y => (evalMode Q (fun l k => f (l,k)) θ y).re)
      (∑ i : Axis, (evalMode Q (fun l k => g i (l,k)) θ x).re •
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x := by
  have hm (l : ℤ) : Measurable (fun k => f (l,k)) :=
    (Lp.stronglyMeasurable f).measurable.comp (measurable_const.prodMk measurable_id)
  have hPrice := (developedSource_prices_finite_of_cylinderL2 1 hm hf).1
  have hI := phaseFrequencyIntegrable_of_modeNorm hm hPrice
  have hM := phaseFrequency_firstMoment Q hm hPrice
  let L := fderiv ℝ (evalMode Q (fun l k => f (l,k)) θ) x
  let Lr := Complex.reCLM.comp L
  have hD : HasFDerivAt (fun y => (evalMode Q (fun l k => f (l,k)) θ y).re) Lr x :=
    Complex.reCLM.hasFDerivAt.comp x (((contDiff_one_evalMode Q θ hm hI hM).differentiable one_ne_zero x).hasFDerivAt)
  have hLine (i : Axis) : Lr (axis i) = (evalMode Q (fun l k => g i (l,k)) θ x).re := by
    change (L (axis i)).re = _
    rw [show L (axis i) = _ from fderiv_evalMode_apply_axis Q θ x i hm hI hM,
      evalMode_congr_ae Q θ x (cylinder_ae_section (hg i))]
    rfl
  have hL := carrierSpatialCLM_apply Lr
  simp_rw [hLine] at hL
  rwa [hL]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 8000000 in
/-- The spatial gradient rows have actual Fréchet derivatives in position
and those derivatives are continuous jointly in time and position. The
bounded ordinary weight five on the original states suffices for both shifts. -/
theorem CarrierUncutComparison.exists_spatialFDeriv_gradient_readout
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u) (θ : ℝ) (i : Axis) (b : ReducedState) :
    let I := Icc (-ρ) ρ
    let G (p : Four) := (evalMode Q (fun l k => U.gradient p.1 i b (l,k)) θ p.2).re
    ∃ D : Four → Space3 →L[ℝ] ℝ, ContinuousOn D (I ×ˢ univ) ∧
      ∀ t ∈ I, ∀ x, HasFDerivAt (fun y => G (t,y)) (D (t,x)) x := by
  intro I G
  let C := ENNReal.ofReal (1 + |Q|)
  have hC : C < ⊤ := ENNReal.ofReal_lt_top
  obtain ⟨H,hH,hHigh⟩ := hU.state_high
  obtain ⟨H',hH',hHigh'⟩ := U.state_high
  have hCutTime : ∀ᶠ n in atTop, ContinuousOn (u n) I :=
    hU.reached.mono fun _ hn t ht => (hn.2 t ht).1.flow.continuousAt.continuousWithinAt
  have hCut : ∀ᶠ n in atTop, ∀ t ∈ I, cylinderCut n (u n t b) = u n t b :=
    hU.reached.mono fun _ hn t ht => (hn.2 t ht).1.support b
  let v (n : ℕ) (t : ℝ) := cylinderCutDerivative Q n i (u n t b)
  obtain ⟨d,hd,hdLim⟩ := exists_cylinderUncutDerivative_of_uniform Q i
    (tendstoUniformlyOn_cylinderState_apply hU.state_limit b) 4 (by decide) hH
    (hHigh.mono fun _ hn t ht => hn t ht b) hCut
  have he (t : ℝ) (ht : t ∈ I) : d t = U.gradient t i b :=
    Lp.ext ((hd t ht).trans (U.gradient_density t ht i b).symm)
  have hv4 : ∀ᶠ n in atTop, ∀ t ∈ I,
      eLpNorm (W[4] (v n t)) 2 phaseFrequencyMeasure ≤ C * H := by
    filter_upwards [hHigh,hCut] with n hn hc t ht
    exact (eLpNorm_cylinderWeightedDerivative_le Q i 4
      (cylinderCutDerivative_fixed_ae Q n i (u n t b) (hc t ht))).trans
      (mul_le_mul' le_rfl (hn t ht b))
  have hd4 (t : ℝ) (ht : t ∈ I) : eLpNorm (W[4] (d t)) 2 phaseFrequencyMeasure ≤ C * H' :=
    (eLpNorm_cylinderWeightedDerivative_le Q i 4 (hd t ht)).trans
      (mul_le_mul' le_rfl (hHigh' t ht b))
  have hvCut : ∀ᶠ n in atTop, ∀ t ∈ I, cylinderCut n (v n t) = v n t :=
    Eventually.of_forall fun n t _ => cylinderCut_cutDerivative Q n i (u n t b)
  have h₂ (j : Axis) := exists_cylinderUncutDerivative_of_uniform Q j
    (show TendstoUniformlyOn v d atTop I from hdLim) 3 (by decide)
    (ENNReal.mul_lt_top hC hH) hv4 hvCut
  choose g hg hgLim using h₂
  have hgC (j : Axis) : ContinuousOn (g j) I := by
    apply (hgLim j).continuousOn
    exact (hCutTime.mono fun n hn => (cylinderCutDerivative Q n j).continuous.comp_continuousOn
      ((cylinderCutDerivative Q n i).continuous.comp_continuousOn
        ((continuous_apply b).comp_continuousOn hn))).frequently
  have hg2 (j : Axis) (t : ℝ) (ht : t ∈ I) :
      eLpNorm (W[2] (g j t)) 2 phaseFrequencyMeasure ≤ C * (C * H') :=
    (eLpNorm_cylinderWeightedDerivative_le Q j 2 (hg j t ht)).trans
      (mul_le_mul' le_rfl ((eLpNorm_weightedCylinder_mono 3 4 (by decide) (d t)).trans (hd4 t ht)))
  let D (p : Four) := ∑ j : Axis, (evalMode Q (fun l k => g j p.1 (l,k)) θ p.2).re •
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ)
  have hD : ContinuousOn D (I ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (continuousOn_cylinder_evalMode_joint (hgC j)
      (ENNReal.mul_lt_top hC (ENNReal.mul_lt_top hC hH')) (hg2 j) Q θ).smul continuousOn_const
  refine ⟨D,hD,fun t ht x => ?_⟩
  have hd3 : MemLp (W[3] (d t)) 2 phaseFrequencyMeasure :=
    ((eLpNorm_weightedCylinder_mono 3 4 (by decide) (d t)).trans (hd4 t ht)).trans_lt
      (ENNReal.mul_lt_top hC hH')
  simpa only [G,D,he t ht] using hasFDerivAt_evalMode_of_shiftedGradient Q θ x (d t) hd3
    (fun j => g j t) (fun j => hg j t ht)

end QG.Scalar.Geometry.AuxiliaryPrice
