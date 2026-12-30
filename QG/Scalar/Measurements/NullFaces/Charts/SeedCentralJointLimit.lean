import QG.Scalar.Measurements.NullFaces.Charts.SeedCentralLinear

/-! Normalized central proper-time derivatives as joint limits in signed
scalar amplitude and the central ADM date. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory

open QG.Canonical QG.Scalar.Geometry PilotGrazingNewtonMargin
open private rimSignedSeedLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private centralProperJet_smooth centralProperJet_vacuum
  from QG.Scalar.Measurements.NullFaces.Charts.SeedCentralLinear

set_option autoImplicit false

private theorem centralRatio_tendsto {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F (0,0))
    (hVac : (fun t => F (0,t)) =ᶠ[𝓝 0] (fun _ => 0)) :
    Tendsto (fun a => F a / a.1) (𝓝[{a : ℝ × ℝ | 0 < a.1}] (0,0))
      (𝓝 (fderiv ℝ F (0,0) (1,0))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let P (a : ℝ × ℝ) := fderiv ℝ F a (1,0)
  have hP : ContinuousAt P (0,0) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have hClose : ∀ᶠ a in 𝓝 ((0,0) : ℝ × ℝ), dist (P a) (P (0,0)) < ε :=
    Metric.tendsto_nhds.mp hP.tendsto ε hε
  have hReg : ∀ᶠ a in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ 2 F a := hF.eventually (by simp)
  have hZ : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0), F (0,a.2) = 0 :=
    (continuous_snd.continuousAt (x := ((0,0) : ℝ × ℝ))).tendsto.eventually hVac
  obtain ⟨δ,hδ,hLocal⟩ := Metric.eventually_nhds_iff.mp (hClose.and (hReg.and hZ))
  have hBall : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0), dist a (0,0) < δ := Metric.ball_mem_nhds _ hδ
  filter_upwards [hBall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha ha₀
  have hStrength : (0 : ℝ) < a.1 := ha₀
  have hLine (s : ℝ) (hs : s ∈ Icc 0 a.1) : dist (s,a.2) (0,0) < δ := by
    have hDist : dist s 0 ≤ dist a.1 0 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hs.1, abs_of_nonneg hStrength.le] using hs.2
    exact (max_le_max_right (dist a.2 0) hDist).trans_lt (by simpa only [Prod.dist_eq] using ha)
  have hRate (s : ℝ) (hs : s ∈ Icc 0 a.1) : HasDerivAt (fun z => F (z,a.2)) (P (s,a.2)) s :=
    (((hLocal (hLine s hs)).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s a.2)))
  obtain ⟨s,hs,hSlope⟩ := exists_deriv_eq_slope (fun z => F (z,a.2)) hStrength
    (fun z hz => (hRate z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hRate z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hRate s (Ioo_subset_Icc_self hs)).deriv, (hLocal ha).2.2, sub_zero, sub_zero] at hSlope
  rw [← hSlope]
  exact (hLocal (hLine s (Ioo_subset_Icc_self hs))).1

private theorem centralRatio_tendsto_of_fixed_date {F : ℝ × ℝ → ℝ} {k : ℝ}
    (hF : ContDiffAt ℝ 2 F (0,0))
    (hVac : (fun t => F (0,t)) =ᶠ[𝓝 0] (fun _ => 0))
    (hRef : Tendsto (fun η => F (η,0) / η) (𝓝[≠] (0 : ℝ)) (𝓝 k)) :
    Tendsto (fun a => F a / a.1) (𝓝[{a : ℝ × ℝ | 0 < a.1}] (0,0)) (𝓝 k) := by
  have h := centralRatio_tendsto hF hVac
  have hLine : Tendsto (fun η : ℝ => (η,(0 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝[{a : ℝ × ℝ | 0 < a.1}] (0,0)) := by
    apply ContinuousWithinAt.tendsto_nhdsWithin
    · exact (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
    · exact fun _ hz => hz
  have h₀ : Tendsto (fun η => F (η,0) / η) (𝓝[>] (0 : ℝ)) (𝓝 k) :=
    hRef.mono_left (nhdsWithin_mono _ fun η hη => ne_of_gt hη)
  rw [tendsto_nhds_unique (h.comp hLine) h₀] at h
  exact h

variable {c : Constants} {x : Realized c}

/-- All signed central scalar and clock rates are smooth on a common
open neighbourhood, allowing the reference point to move along the axis. -/
theorem seedIncoming_centralProperJet_regular (e : QG.Canonical.Background x)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (χ : Test) (shape : ℝ) :
    let F (q : ℝ × ℝ) := seedIncoming_signedScalar e χ ((q.1,shape),q.2,0)
    let v (q : ℝ × ℝ) := -(seedIncoming_signedLapse e χ ((q.1,shape),q.2,0))⁻¹
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,0) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ v U := by
  dsimp only
  let q (a : ℝ × ℝ) : Param × ℝ × ℝ := ((a.1,shape),a.2,0)
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  obtain ⟨O,hO,hO₀,hΦ⟩ := seedIncoming_signedScalar_near e G hFlow χ shape
  obtain ⟨V,hV,hV₀,_,hN,_,_,hNpos,_⟩ :=
    seedIncoming_registeredProfiles e G hFlow hLift χ shape
  let U := q ⁻¹' (O ∩ V)
  have hFO : MapsTo q U O := fun _ ha => ha.1
  have hFV : MapsTo q U V := fun _ ha => ha.2
  exact ⟨U,(hO.inter hV).preimage hq.continuous,⟨hO₀,hV₀⟩,
    hΦ.comp hq.contDiffOn hFO,
    ((hN.comp hq.contDiffOn hFV).inv (fun a ha => (hNpos _ (hFV ha)).ne')).neg⟩

/-- The limits of the normalized proper-time scalar reads hold at joint
amplitude and date, so the actual tip date may vary with the mark. -/
theorem seedIncoming_centralProperJet_jointLimits (e : QG.Canonical.Background x)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) :
    let F (q : ℝ × ℝ) := seedIncoming_signedScalar e χ ((q.1,shape),q.2,0)
    let v (q : ℝ × ℝ) := -(seedIncoming_signedLapse e χ ((q.1,shape),q.2,0))⁻¹
    let J (n : ℕ) (q : ℝ × ℝ) := centralProperJet v F n q / q.1
    let l := 𝓝[{q : ℝ × ℝ | 0 < q.1}] (0,0)
    Tendsto (J 1) l (𝓝 (-1)) ∧ Tendsto (J 2) l (𝓝 0) ∧
      Tendsto (J 3) l (𝓝 (6 * shape)) := by
  dsimp only
  let F (q : ℝ × ℝ) := seedIncoming_signedScalar e χ ((q.1,shape),q.2,0)
  let v (q : ℝ × ℝ) := -(seedIncoming_signedLapse e χ ((q.1,shape),q.2,0))⁻¹
  obtain ⟨U,hU,hU₀,hΦ,hClock⟩ := seedIncoming_centralProperJet_regular e G hFlow hLift χ shape
  have hF : ContDiffAt ℝ ∞ F (0,0) := hΦ.contDiffAt (hU.mem_nhds hU₀)
  have hv : ContDiffAt ℝ ∞ v (0,0) := hClock.contDiffAt (hU.mem_nhds hU₀)
  have hFvac : (fun t : ℝ => F (0,t)) =ᶠ[𝓝 0] fun _ => 0 := by
    refine .of_forall fun t => ?_
    simp only [F, seedIncoming_signedScalar, rimSignedSeedLabel, mul_zero, zero_smul, zero_add]
    rw [(seedVacuum_waitFields (e := e)).2]
    rfl
  obtain ⟨h₁,h₂,h₃⟩ := seedIncoming_centralProperJet_limits e G hFlow hLift hχ shape
  have h (n : ℕ) {k : ℝ}
      (hk : Tendsto (fun η => centralProperJet v F n (η,0) / η) (𝓝[≠] (0 : ℝ)) (𝓝 k)) :=
    centralRatio_tendsto_of_fixed_date ((centralProperJet_smooth hv hF n).of_le (by simp))
      (centralProperJet_vacuum (v := v) hFvac n) hk
  exact ⟨h 1 h₁,h 2 h₂,h 3 h₃⟩

end QG.Scalar.Laboratory
