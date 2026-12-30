import QG.Scalar.Measurements.Survey.Rim.PilotRimFreeze
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimStationaryRank

/-! The seed box supplies the radial weights and their joint continuity. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Geometry QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 2400000

open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open scoped ContDiff
open private radial_metric_reads from QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients

private theorem rimFreeze_seedCoefficients {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (Z : SeedBox e hχ b τ center) (hτ : 0 < τ) {H : Harmonics} {C₀ : ℝ}
    (V : ∀ θ ∈ closedBall center Z.r, Canonical.Null.Inverse H (Z.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    let S := closedBall center Z.r ×ˢ Icc (b-b/2) (b+b/2)
    ContinuousOn (fun q : Param × ℝ => (Z.A q.1).lapse (0,q.2) / (Z.A q.1).ψ (0,q.2)^6) S ∧
    ContinuousOn (fun q : Param × ℝ => (Z.A q.1).lapse (0,q.2) * (Z.A q.1).ψ (0,q.2)^2) S := by
  let U := closedBall center Z.r
  let δ := b/2
  let S := U ×ˢ Icc (b-δ) (b+δ)
  let A (θ : Param) (t : ℝ) := (Z.A θ).lapse (0,t) / (Z.A θ).ψ (0,t)^6
  let B (θ : Param) (t : ℝ) := (Z.A θ).lapse (0,t) * (Z.A θ).ψ (0,t)^2
  have hb : 0 < b := Z.spans.1
  have hTime : (0:ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have hSeed (q : Param × ℝ) (hq : q ∈ S) : q.1 ∈ Z.V ∩ {θ : Param | 0 < θ.1} :=
    ⟨Z.covers hq.1,Z.pilot_positive hq.1⟩
  have hPositive (q : Param × ℝ) (hq : q ∈ S) : 0 < q.2 := (half_pos hb).trans_le (by
    have h := hq.2.1
    dsimp only [δ] at h
    linarith)
  have hRegion (q : Param × ℝ) : (0,q.2) ∈ (Z.A q.1).region := by
    rw [Z.pilot_region]
    exact ⟨hTime,mem_univ _⟩

  let sample (q : Param × ℝ) : Param × QG.ScalarModel.Four := (q.1,0,q.2 • axis 0)
  let metricEntry (q : Param × ℝ) := (Z.D q.1).g (sample q).2 1 1
  have hSample : ContDiff ℝ ∞ sample := by unfold sample; fun_prop
  have hMetric : ContinuousOn metricEntry S := by
    intro q hq
    have ht : (sample q).2.1 ∈ (Z.D q.1).slab := by rw [Z.slab]; exact hTime
    have h := (seed_fields_contDiffAt_joint (P := Z.prior hτ V I hI) E hLift hRadius
      (Z.opened.inter (isOpen_lt continuous_const continuous_fst))
      (fun _ h => h.2) (fun θ h => Z.label θ h.1) (hSeed q hq) ht).2 1 1
    exact (h.comp q hSample.contDiffAt).continuousAt.continuousWithinAt
  have hRead (q : Param × ℝ) (hq : q ∈ S) : metricEntry q = (Z.A q.1).ψ (0,q.2)^4 := by
    have hq₀ := hPositive q hq
    have hn : ‖q.2 • axis 0‖ = q.2 := by
      simp [norm_smul, Real.norm_of_nonneg hq₀.le, axis]
    have hd : grazingUnitRadius (q.2 • axis 0) = axis 0 := by
      rw [grazingUnitRadius, hn, smul_smul, inv_mul_cancel₀ hq₀.ne', one_smul]
    have hg := (Z.A q.1).metric 0 (q.2 • axis 0)
      (by rw [hn]; exact hRegion q) (by rwa [hn])
    rw [hn,hd] at hg
    simpa only [metricEntry,sample,hg] using
      (radial_metric_reads (ψ := (Z.A q.1).ψ (0,q.2))
        (α := (Z.A q.1).lapse (0,q.2)) (V := (Z.A q.1).shift (0,q.2))).1
  have hDen (q : Param × ℝ) (hq : q ∈ S) : metricEntry q ≠ 0 := by
    rw [hRead q hq]
    exact pow_ne_zero _ ((Z.A q.1).ψ_pos _ (hRegion q)).ne'

  obtain ⟨hv,_⟩ := Z.pilot_radial_contDiffOn hτ V hI E hLift hRadius
  let v (q : Param × ℝ) := (Z.A q.1).lightSpeed (0,q.2)
  have hV : ContinuousOn v S :=
    hv.continuousOn.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun q hq => ⟨hSeed q hq,hTime,hPositive q hq⟩)
  have hA : ContinuousOn (fun q : Param × ℝ => A q.1 q.2) S := by
    apply (hV.div hMetric hDen).congr
    intro q hq
    change A q.1 q.2 = v q / metricEntry q
    rw [hRead q hq]
    dsimp only [A,v,PilotRadialADM.lightSpeed]
    field_simp [((Z.A q.1).ψ_pos _ (hRegion q)).ne']
  have hB : ContinuousOn (fun q : Param × ℝ => B q.1 q.2) S := by
    apply (hV.mul hMetric).congr
    intro q hq
    change B q.1 q.2 = v q * metricEntry q
    rw [hRead q hq]
    dsimp only [B,v,PilotRadialADM.lightSpeed]
    field_simp [((Z.A q.1).ψ_pos _ (hRegion q)).ne']
  exact ⟨hA,hB⟩

private theorem rimFreeze_seedFace {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (Z : SeedBox e hχ b τ center) (θ : Param) :
    ScalarModel.Stations.faceSlopes (Z.D θ).g b =
      ((Z.A θ).lapse (0,b) / (Z.A θ).ψ (0,b)^6,
        (Z.A θ).lapse (0,b) * (Z.A θ).ψ (0,b)^2) := by
  let ψ := (Z.A θ).ψ (0,b)
  let n := (Z.A θ).lapse (0,b)
  have hψ : 0 < ψ := (Z.A θ).ψ_pos _ (Z.A θ).rim_mem
  have hn : 1-8*((1-n)*ψ/8)/ψ = n := by field_simp [hψ.ne']; ring
  rw [pilotRadialADM_faceSlopes (Z.A θ) Z.spans.1]
  change ((1-8*((1-n)*ψ/8)/ψ)/ψ^6,(1-8*((1-n)*ψ/8)/ψ)*ψ^2) = _
  rw [hn]

/-- The registered principal weights freeze to the two face slopes, uniformly on the seed box. -/
theorem SeedBox.pilotRimFreeze {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (Z : SeedBox e hχ b τ center) (hτ : 0 < τ) {H : Harmonics} {C₀ : ℝ}
    (V : ∀ θ ∈ closedBall center Z.r, Canonical.Null.Inverse H (Z.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus Z) (χrim : ContDiffBump (0 : Space3)) {k ρ C : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let K := k*(N:ℝ)^(25/24 : ℝ)
      let r := ρ/(N:ℝ)
      ∀ (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → b-‖y‖ ≤ C/(N:ℝ) →
      ‖p‖ = K → ⟪y,p⟫_ℝ = 0 → (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χrim.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)
      ∀ θ ∈ closedBall center Z.r,
      let A := fun t : ℝ => (Z.A θ).lapse (0,t) / (Z.A θ).ψ (0,t)^6
      let B := fun t : ℝ => (Z.A θ).lapse (0,t) * (Z.A θ).ψ (0,t)^2
      let slopes := ScalarModel.Stations.faceSlopes (Z.D θ).g b
      |(∫ q, A ‖q‖ * (∑ j : Axis, pilotRimDensity (sliceD j (f,0)) q))/K^2 - slopes.1| ≤ ε ∧
      |(∫ q, B ‖q‖ * pilotRimDensity (f,0) q) - slopes.2| ≤ ε := by
  let A (θ : Param) (t : ℝ) := (Z.A θ).lapse (0,t) / (Z.A θ).ψ (0,t)^6
  let B (θ : Param) (t : ℝ) := (Z.A θ).lapse (0,t) * (Z.A θ).ψ (0,t)^2
  have hb : 0 < b := Z.spans.1
  obtain ⟨hA,hB⟩ := rimFreeze_seedCoefficients Z hτ V hI E hLift hRadius
  intro ε hε
  have hEventually := QG.Scalar.Measurements.Stations.pilotRimFreeze χrim (C := C)
    J.posRadius hk hρ (isCompact_closedBall center Z.r) A B (half_pos hb) hA hB ε hε
  apply hEventually.mono
  intro N hN
  dsimp only at hN ⊢
  intro y p hy hb' hMargin hp hTan hr hAnn θ hθ
  have h := hN y p hy hb' hMargin hp hTan hr hAnn θ hθ
  have hFace := rimFreeze_seedFace Z θ
  rw [hFace]
  exact h

end QG.Scalar.Measurements.Stations
