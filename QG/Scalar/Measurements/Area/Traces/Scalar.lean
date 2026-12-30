import QG.Scalar.Measurements.Area.Traces.Limits

/-! Recover every scalar coefficient on the whole ray from its physical
flux against independent annular probes and its zero value at the tip. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Cone Barriers
open private smoothList_mode_data from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

variable {c : Constants} {I : Band}

private theorem scalar_pair (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {J : Band} {G : Profile} (hG : smoothList G J.range) {j : ModeIndex} (hj : j.type = .scalar)
    (hg : Test (G j)) :
    c.hbar * (pairAmp z (modeAmp c I j (transformShape G j))).im =
      -(∫ t,flatScalarModeTrace c modes I z j t * deriv (G j) t) := by
  let f := flatScalarModeTrace c modes I z j
  have hd : Differentiable ℝ f := fun t => (flatScalarTrace_hasDeriv c I hz j t).differentiableAt
  obtain ⟨U,hU⟩ := annular_rays c I hz
  obtain ⟨hF,hP⟩ := markedModeInverse_scalarFlux_otherBand c I hz hU hG hj
  have he : EqOn (fun t => deriv (Canonical.FlatCone.profile c modes z U j) t *
      transformShape G j t) (fun t => deriv f t * G j t) (Ioi 0) := by
    intro t ht
    have h : Canonical.FlatCone.profile c modes z U j =ᶠ[𝓝 t] f := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact flatScalarModeTrace_eq_profile hz hU hj hr
    simp only [h.deriv_eq,transformShape,hj,ite_true]
  have hs : Function.support (fun t => deriv f t * G j t) ⊆ Ioi 0 :=
    (subset_tsupport _).trans (tsupport_mul_subset_right.trans hg.positive)
  have hi := (integrableOn_iff_integrable_of_support_subset hs).mp
    (hF.congr_fun he measurableSet_Ioi)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => (hd t).hasDerivAt)
    (fun t _ => (hg.smooth.differentiable (by simp) t).hasDerivAt)
    (hg.derivative.integrable_mul hd.continuous.continuousOn) hi
    (hg.integrable_mul hd.continuous.continuousOn)
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => not_not.mp
      (fun hn => hr (hs hn)))] at hP
  refine hP.symm.trans ?_
  change _ = -(∫ t,f t * deriv (G j) t)
  rw [hibp,neg_neg]

theorem scalar_read (c : Constants) (I : Band) : ScalarRead c I := by
  intro Y hY hy t ht j hj
  let f := flatScalarModeTrace c modes I (datum c I Y) j
  obtain ⟨z,hz,hp,hl⟩ := annular_approx ((markedModeInverse c I).finite hY).1 hy
  have hlim := scalar_limit I j hz hy hl
  have hfc : ContinuousOn f (Ici 0) := hlim.continuous
  have hYc := (hY.2.1 j 0).continuous
  have hD : ContinuousOn (fun r => f r - Y j r) (Ici 0) := hfc.sub hYc.continuousOn
  obtain ⟨C,h⟩ := weak_constant (hD.mono Ioi_subset_Ici_self) (by
    intro g hg
    obtain ⟨J,G,hIJ,hG,rfl⟩ := hg.profile I j
    have h₁ := (mode_pair_limit hY hIJ hG j hz hp).neg
    have h₂ := hlim.test hg.derivative
    have h₃ : (∫ r,f r * deriv (G j) r) = ∫ r,Y j r * deriv (G j) r := by
      rw [neg_neg] at h₁
      exact tendsto_nhds_unique h₂ (h₁.congr fun n => by rw [scalar_pair c I (hz n) hG hj hg, neg_neg])
    simp_rw [sub_mul]
    rw [integral_sub (hg.derivative.integrable_mul (hfc.mono Ioi_subset_Ici_self))
      (hg.derivative.integrable_mul hYc.continuousOn),h₃,sub_self])
  have hzero : f 0 - Y j 0 = 0 := by
    have hA := (smoothList_mode_data hY j).2.1 0 (sub_pos.mpr I.inside.2).le
    simp [f,flatScalarModeTrace,hA]
  have hv : Tendsto (fun r => f r - Y j r) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r => f r - Y j r) (𝓝[>] 0) (𝓝 (f 0 - Y j 0)) :=
      (hD 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    rwa [hzero] at h0
  have he : (fun _ => C) =ᶠ[𝓝[>] 0] fun r => f r - Y j r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h r hr).symm
  have hc : C = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' he) hv
  exact sub_eq_zero.mp ((h t ht).trans hc)

end QG.Scalar.Measurements.Area.Sky
