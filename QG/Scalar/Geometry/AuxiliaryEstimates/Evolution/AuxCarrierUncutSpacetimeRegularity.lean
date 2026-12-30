import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConfigurationSpatial
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Topology.Sequences

/-! Joint classical regularity on the open uncut spacetime slab. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderL1_readout_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
open private eLpNorm_weightedCylinder_mono from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

private theorem continuousOn_cylinder_evalMode_joint {J : Set ℝ} {w : ℝ → CylinderL2}
    (hw : ContinuousOn w J) {H : ℝ≥0∞} (hH : H < ⊤)
    (hwH : ∀ t ∈ J, eLpNorm (cylinderWeightedMode 2 (fun l ξ => w t (l,ξ))) 2 phaseFrequencyMeasure ≤ H)
    (Q θ : ℝ) :
    ContinuousOn (fun p : Four => (evalMode Q (fun l ξ => w p.1 (l,ξ)) θ p.2).re)
      (J ×ˢ (univ : Set Space3)) := by
  apply Complex.continuous_re.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun p => tendsto_nhds_iff_seq_tendsto.mpr ?_
  intro z hz
  have hz₁ : Tendsto (fun n => (z n).1.1) atTop (𝓝 p.1.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hz)
  have hz₂ : Tendsto (fun n => (z n).1.2) atTop (𝓝 p.1.2) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hz)
  have hw' : Tendsto (fun n => w (z n).1.1) atTop (𝓝 (w p.1.1)) :=
    (hw _ p.2.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz₁, Eventually.of_forall fun n => (z n).2.1⟩)
  have hUniform : TendstoUniformlyOn (fun (n : ℕ) (_ : ℝ) => w (z n).1.1)
      (fun _ => w p.1.1) atTop univ := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_atTop.mp hw' ε hε |> eventually_atTop.mpr] with n hn _ _
    exact dist_comm (w _ ) (w _) ▸ hn
  obtain ⟨v,V,hv,hV,hLim⟩ := exists_cylinderL1_of_tendstoUniformlyOn hUniform hH
    (Eventually.of_forall fun n _ _ => hwH _ (z n).2.1)
  let a := V 0
  have ha := hV 0 (mem_univ _)
  have hv₀ := hv.mono fun _ hn => hn 0 (mem_univ _)
  have hLim₀ : Tendsto (fun n => v n 0) atTop (𝓝 a) := hLim.tendsto_at (mem_univ _)
  have hContinuity : Continuous (fun x => cylinderL1Readout Q θ x a) := by
    simp only [cylinderL1Readout_apply]
    exact continuous_evalMode_of_integrable Q θ (cylinderL1_readout_measurable a)
      (memLp_one_iff_integrable.mp (Lp.memLp a))
  have hFixed := hContinuity.continuousAt.tendsto.comp hz₂
  have hError : Tendsto (fun n => cylinderL1Readout Q θ (z n).1.2 (v n 0 - a)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => cylinderL1Readout_norm_le Q θ (z n).1.2 (v n 0 - a))
      (by simpa only [mul_zero, sub_self, norm_zero] using (hLim₀.sub_const a).norm.const_mul ‖auxFourierNormalization‖)
  have hRead := hError.add hFixed
  change Tendsto _ _ (𝓝 (0 + cylinderL1Readout Q θ p.1.2 a)) at hRead
  rw [zero_add, cylinderL1Readout_apply, evalMode_congr_ae Q θ p.1.2 (cylinder_ae_section ha)] at hRead
  apply hRead.congr'
  filter_upwards [hv₀] with n hn
  simp only [Function.comp_apply, Set.domRestrict_apply, map_sub, sub_add_cancel]
  rw [cylinderL1Readout_apply, evalMode_congr_ae Q θ (z n).1.2 (cylinder_ae_section hn)]

private theorem carrierSpatialCLM_contDiffOn {J : Set Four} {n : WithTop ℕ∞} {F : Axis → Four → ℝ}
    (hF : ∀ i, ContDiffOn ℝ n (F i) J) :
    ContDiffOn ℝ n (fun p => ∑ i, F i p • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) J :=
  ContDiffOn.sum fun i _ => (hF i).smul contDiffOn_const

private theorem carrierSpatialCLM_apply (L : Space3 →L[ℝ] ℝ) :
    (∑ i : Axis, L (axis i) • EuclideanSpace.proj i) = L := by
  ext x
  change (∑ i : Axis, L (axis i) * x i) = L x
  calc
    _ = L (∑ i : Axis, x i • axis i) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [QG.Geometry.axis_sum]


private theorem carrierSpacetime_contDiffOn_of_partials {I : Set ℝ} (hI : IsOpen I)
    {F : Four → ℝ} {R : Index → Four → ℝ} {n : WithTop ℕ∞} (hn : n ≠ ω)
    (hR : ∀ k, ContDiffOn ℝ n (R k) (I ×ˢ (univ : Set Space3)))
    (hTime : ∀ t ∈ I, ∀ x, HasDerivAt (fun τ => F (τ,x)) (R 0 (t,x)) t)
    (hSpace : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun y => F (t,y)) x)
    (hLine : ∀ t ∈ I, ∀ x (i : Axis),
      HasLineDerivAt ℝ (fun y => F (t,y)) (R i.succ (t,x)) x (axis i)) :
    ContDiffOn ℝ (n+1) F (I ×ˢ (univ : Set Space3)) ∧
    ∀ p ∈ I ×ˢ (univ : Set Space3), ∀ k, d4 F k p = R k p := by
  let J : Set Four := I ×ˢ univ
  have hJ : IsOpen J := hI.prod isOpen_univ
  let D₁ (p : Four) : ℝ →L[ℝ] ℝ := R 0 p • ContinuousLinearMap.id ℝ ℝ
  let D₂ (p : Four) : Space3 →L[ℝ] ℝ := ∑ i : Axis, R i.succ p • EuclideanSpace.proj i
  let D (p : Four) : Four →L[ℝ] ℝ := (D₁ p).coprod (D₂ p)
  have hD₁ : ContDiffOn ℝ n D₁ J := (hR 0).smul contDiffOn_const
  have hD₂ : ContDiffOn ℝ n D₂ J := carrierSpatialCLM_contDiffOn fun i => hR i.succ
  let coprod : ((ℝ →L[ℝ] ℝ) × (Space3 →L[ℝ] ℝ)) ≃L[ℝ] (Four →L[ℝ] ℝ) :=
    ContinuousLinearMap.coprodEquivL ℝ
  have hD : ContDiffOn ℝ n D J := coprod.contDiff.comp_contDiffOn (hD₁.prodMk hD₂)
  have hF (p : Four) (hp : p ∈ J) : HasFDerivAt F (D p) p := by
    have dh₁ (q : Four) (hq : q ∈ J) : HasFDerivAt (fun t => F (t,q.2)) (D₁ q) q.1 := by
      have he : D₁ q = (ContinuousLinearMap.id ℝ ℝ).smulRight (R 0 q) := by
        apply ContinuousLinearMap.ext
        intro x
        simp [D₁, mul_comm]
      rw [he]
      exact (hTime q.1 hq.1 q.2).hasFDerivAt
    have dh₂ (q : Four) (hq : q ∈ J) : HasFDerivAt (fun y => F (q.1,y)) (D₂ q) q.2 := by
      let L := fderiv ℝ (fun y => F (q.1,y)) q.2
      have hL := (hSpace q.1 hq.1 q.2).hasFDerivAt
      have hEq (i : Axis) : L (axis i) = R i.succ q := by
        have h₁ : HasDerivAt (fun r : ℝ => F (q.1,q.2 + r • axis i)) (L (axis i)) 0 :=
          hL.hasLineDerivAt (axis i)
        exact h₁.unique (hLine q.1 hq.1 q.2 i)
      have he : D₂ q = L := by
        change (∑ i : Axis, R i.succ q • EuclideanSpace.proj i) = L
        simp_rw [← hEq]
        exact carrierSpatialCLM_apply L
      rw [he]
      exact hL
    have hh₁ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun t => F (t,q.2)) (D₁ q) q.1 :=
      (show ∀ᶠ q in 𝓝 p, q ∈ J from hJ.mem_nhds hp).mono fun q hq => dh₁ q hq
    have hh₂ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun y => F (q.1,y)) (D₂ q) q.2 :=
      (show ∀ᶠ q in 𝓝 p, q ∈ J from hJ.mem_nhds hp).mono fun q hq => dh₂ q hq
    exact (hasStrictFDerivAt_uncurry_coprod (f := fun t x => F (t,x))
      (f₁ := fun t x => D₁ (t,x)) (f₂ := fun t x => D₂ (t,x))
      hh₁ hh₂ (hD₁.continuousOn.continuousAt (hJ.mem_nhds hp))
      (hD₂.continuousOn.continuousAt (hJ.mem_nhds hp))).hasFDerivAt
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen hJ).mpr
    ⟨fun p hp => (hF p hp).differentiableAt.differentiableWithinAt, fun he => (hn he).elim,
      hD.congr fun p hp => (hF p hp).fderiv⟩, ?_⟩
  intro p hp k
  rw [d4, (hF p hp).fderiv]
  induction k using Fin.cases with
  | zero => simp [D, D₁, unit4, ContinuousLinearMap.coprod_apply]
  | succ i =>
    simp [D, D₁, D₂, unit4, ContinuousLinearMap.coprod_apply, axis]


set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
/-- The full uncut configuration is jointly C² in physical spacetime
at each fixed phase. Its d4 rows are the actual state rates and its
ordered second d4 rows are the actual cutoff-limit time derivative
and shifted spatial gradient of those rates. -/
theorem CarrierUncutComparison.configuration_contDiffOn_two
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (θ : ℝ) (j : ReducedComponent) :
    let J := Ioo (-ρ) ρ ×ˢ (univ : Set Space3)
    let F (p : Four) := (evalMode Q (sourceDensity 2 (a j + U.increment p.1 j)) θ p.2).re
    let R (k : Index) (p : Four) :=
      (evalMode Q (fun l ξ => U.state p.1 (.inr (k,j)) (l,ξ)) θ p.2).re
    let W (k b : Index) (p : Four) := Fin.cases
      ((evalMode Q (fun l ξ => U.derivative p.1 (.inr (b,j)) (l,ξ)) θ p.2).re)
      (fun i => (evalMode Q (fun l ξ => U.gradient p.1 i (.inr (b,j)) (l,ξ)) θ p.2).re) k
    ContDiffOn ℝ 2 F J ∧
    (∀ p ∈ J, ∀ k, d4 F k p = R k p) ∧
    (∀ p ∈ J, ∀ k b, d4 (d4 F b) k p = W k b p) := by
  intro J F R W
  let D := Icc (-ρ) ρ
  let I := Ioo (-ρ) ρ
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_univ
  have hCutContinuous : ∀ᶠ n in atTop, ContinuousOn (u n) D :=
    hU.reached.mono fun _ hn t ht => (hn.2 t ht).1.flow.continuousAt.continuousWithinAt
  have hVelocity : ContinuousOn U.derivative D := by
    apply hU.derivative_limit.continuousOn
    apply Eventually.frequently
    filter_upwards [hU.chart,hCutContinuous] with n hc hu t ht
    obtain ⟨hP,hM,hMass⟩ := hc t ht
    exact (contDiffAt_cylinderCompressedField P M 2 n Q a hP hM (hMass.trans (by norm_num))).continuousAt
      |>.comp_continuousWithinAt (hu t ht)
  obtain ⟨H,hH,hHigh⟩ := hU.state_high
  obtain ⟨V,hV,hVHigh⟩ := U.derivative_high
  obtain ⟨UHigh,hUHigh,hStateHigh⟩ := U.state_high
  have hW0 (k : Index) : ContinuousOn (W 0 k) J := by
    have hDer : ContinuousOn (fun t => U.derivative t (.inr (k,j))) D :=
      (continuous_apply _).comp_continuousOn hVelocity
    exact (continuousOn_cylinder_evalMode_joint hDer hV (fun t ht => hVHigh t ht _) Q θ).mono
      (fun _ hp => ⟨Ioo_subset_Icc_self hp.1,hp.2⟩)
  have hWi (k : Index) (i : Axis) : ContinuousOn (W i.succ k) J := by
    let b : ReducedState := .inr (k,j)
    obtain ⟨g,hg,hgLim,_,hgHigh,_⟩ := exists_cylinderUncutGradient_weightTwo_of_uniform Q i
      (tendstoUniformlyOn_cylinderState_apply hU.state_limit b) hH
      (hHigh.mono fun _ hn t ht => hn t ht b)
      (hU.reached.mono fun _ hn t ht => (hn.2 t ht).1.support b)
    have hgC : ContinuousOn g D := hgLim.continuousOn
      (hCutContinuous.mono fun n hn =>
        (cylinderCutDerivative Q n i).continuous.comp_continuousOn
          ((continuous_apply b).comp_continuousOn hn)).frequently
    have hReal := (continuousOn_cylinder_evalMode_joint hgC
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH) hgHigh Q θ).mono
        (show J ⊆ D ×ˢ (univ : Set Space3) from fun _ hp => ⟨Ioo_subset_Icc_self hp.1,hp.2⟩)
    refine hReal.congr fun p hp => ?_
    have he : g p.1 = U.gradient p.1 i b := Lp.ext
      ((hg p.1 (Ioo_subset_Icc_self hp.1)).trans
        (U.gradient_density p.1 (Ioo_subset_Icc_self hp.1) i b).symm)
    simp only [W, Fin.cases_succ]
    rw [he]
  have hRate (k : Index) : ContDiffOn ℝ 1 (R k) J ∧
      ∀ p ∈ J, ∀ b, d4 (R k) b p = W b k p := by
    have hCont (b : Index) : ContDiffOn ℝ 0 (W b k) J := contDiffOn_zero.mpr
      (Fin.cases (hW0 k) (hWi k) b)
    have hTime t (ht : t ∈ I) x :
        HasDerivAt (fun τ => R k (τ,x)) (W 0 k (t,x)) t :=
      U.time_readout t ht (.inr (k,j)) θ x
    have hSpatial t (ht : t ∈ I) x :
        DifferentiableAt ℝ (fun y => R k (t,y)) x := by
      let f : ModeDensity := fun l ξ => U.state t (.inr (k,j)) (l,ξ)
      have hf (l : ℤ) : Measurable (f l) :=
        (Lp.stronglyMeasurable (U.state t (.inr (k,j)))).measurable.comp
          (measurable_const.prodMk measurable_id)
      have h5 := hStateHigh t (Ioo_subset_Icc_self ht) (.inr (k,j))
      have h3 : MemLp (cylinderWeightedMode 3 f) 2 phaseFrequencyMeasure :=
        ((eLpNorm_weightedCylinder_mono 3 5 (by decide) (U.state t (.inr (k,j)))).trans h5).trans_lt hUHigh
      have hF := (developedSource_prices_finite_of_cylinderL2 1 hf h3).1
      have hDiff := (contDiff_one_evalMode Q θ hf (phaseFrequencyIntegrable_of_modeNorm hf hF)
        (phaseFrequency_firstMoment Q hf hF)).differentiable one_ne_zero x
      exact Complex.reCLM.differentiableAt.comp x hDiff
    simpa only [zero_add] using carrierSpacetime_contDiffOn_of_partials isOpen_Ioo
      (show (0 : WithTop ℕ∞) ≠ ω by simp) hCont hTime hSpatial
      (fun t ht x i => U.hasLineDerivAt_state_readout (Ioo_subset_Icc_self ht) (.inr (k,j)) i θ x)
  have hFullSpace t (_ht : t ∈ I) x :
      DifferentiableAt ℝ (fun y => F (t,y)) x := by
    let f := sourceDensity 2 (a j + U.increment t j)
    have hf := sourceDensity_measurable 2 (a j + U.increment t j)
    have hF : modeSourceNorm 1 1 f < ⊤ :=
      ((modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 f).trans_eq
        (modeSourceNorm_sourceDensity 2 _)).trans_lt enorm_lt_top
    have hD := (contDiff_one_evalMode Q θ hf (phaseFrequencyIntegrable_of_modeNorm hf hF)
      (phaseFrequency_firstMoment Q hf hF)).differentiable one_ne_zero x
    exact Complex.reCLM.differentiableAt.comp x hD
  obtain ⟨hFull,hD4⟩ := carrierSpacetime_contDiffOn_of_partials isOpen_Ioo
    (show (1 : WithTop ℕ∞) ≠ ω by simp) (fun k => (hRate k).1)
    (fun t ht x => U.hasDerivAt_configuration_readout ht j θ x) hFullSpace
    (fun t ht x i => U.hasLineDerivAt_configuration_readout (Ioo_subset_Icc_self ht) j i θ x (hEntrance i j))
  refine ⟨by simpa only [one_add_one_eq_two] using hFull, hD4, ?_⟩
  intro p hp k b
  have hEq : d4 F b =ᶠ[𝓝 p] R b :=
    (show ∀ᶠ q in 𝓝 p, q ∈ J from hJ.mem_nhds hp).mono fun q hq => hD4 q hq b
  rw [d4, hEq.fderiv_eq (𝕜 := ℝ)]
  exact (hRate b).2 p hp k

end QG.Scalar.Geometry.AuxiliaryPrice
