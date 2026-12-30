import QG.Scalar.Fields.Slices.PhysicalSliceDual
import QG.Scalar.Geometry.Dirichlet.ActionSlope
import QG.Scalar.Geometry.Dirichlet.PhaseGradient

/-! The mixed stationary-action Hessian has a physical energy representative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem sliceAction_analyticAt {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : X 2 y) {p : Auxiliary 2}
    (hp : xNorm 2 y + ‖p‖ < 2 * B.radius) :
    AnalyticAt ℝ B.A (coordinates 2 y,p) := by
  apply B.action_analytic
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  exact (max_le ((coordinates_norm_le_xNorm hy).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt hp

private theorem sliceAction_free_fderiv_eq {A a : FieldInput → ℝ} {ε : ℝ}
    (hEq : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε → a (coordinates 2 y,p) = A (coordinates 2 y,p))
    {y v : Amp} (hys : SmoothEnergy y) (hvs : SmoothEnergy v) {p : Auxiliary 2}
    (hp : xNorm 2 y + ‖p‖ < ε)
    (hA : DifferentiableAt ℝ A (coordinates 2 y,p))
    (ha : DifferentiableAt ℝ a (coordinates 2 y,p)) :
    fderiv ℝ A (coordinates 2 y,p) (coordinates 2 v,0) =
      fderiv ℝ a (coordinates 2 y,p) (coordinates 2 v,0) := by
  let q : FieldInput := (coordinates 2 y,p)
  let V : FieldInput := (coordinates 2 v,0)
  let line := fun s : ℝ => q + s • V
  have hline : HasDerivAt line V 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add q
    rwa [one_smul] at h
  have h0 : line 0 = q := by simp [line]
  have hA' := hA.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm
  have ha' := ha.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm
  have hy : inBall (ε - ‖p‖) y := ⟨hys 2, lt_sub_iff_add_lt.mpr hp⟩
  have he : (a ∘ line) =ᶠ[𝓝 0] (A ∘ line) := by
    filter_upwards [energy_ray_ball hy (hvs 2)] with s hs
    have hcoords : line s = (coordinates 2 (y + s • v), p) := by
      apply Prod.ext
      · change coordinates 2 y + s • coordinates 2 v = coordinates 2 (y + s • v)
        rw [coordinates_add (hys 2) (x_smul s (hvs 2)), coordinates_smul s (hvs 2)]
      · change p + s • (0 : Auxiliary 2) = p
        simp
    change a (line s) = A (line s)
    rw [hcoords]
    exact hEq _ p (fun n => x_add (hys n) (x_smul s (hvs n))) (lt_sub_iff_add_lt.mp hs.2)
  exact (hA'.congr_of_eventuallyEq he).unique ha'

/-- Smooth family of mixed Hessian loads on a source-independent stationary ball. -/
theorem stationarySlice_mixed_load_family {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∃ Q : (Phase × Auxiliary 2) → (Phase →L[ℝ] ℝ),
      ContDiffOn ℝ ∞ Q (Metric.ball 0 r ×ˢ univ) ∧
      ∀ {y : Amp}, inBall r y → SmoothEnergy y → ∀ (a : Auxiliary 2) (z : Label),
        fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
          (sliceLabelPhase c z,0) (0,a) =
          2 * (pairAmp (energyData c z) (loadAmplitude (Q (coordinates 2 y,a)))).re := by
  obtain ⟨M,L,hM,hL,⟨ε,hε,hEq⟩,hD⟩ := actionSlope B
  let σ := min ε (2 * B.radius)
  have hσ : 0 < σ := lt_min hε (by positivity [B.positive])
  obtain ⟨δ,hδ,hData⟩ := Metric.eventually_nhds_iff.mp
    (hM.eventually_analyticAt.and (hL.eventually_analyticAt.and hD))
  have hw := B.graph_analytic 0 (Metric.mem_ball_self B.positive)
  let graph (p : Phase) : FieldInput := (p,B.w p)
  have hg : Tendsto graph (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_id.prod hw).continuousAt.tendsto
    simpa only [graph, id_eq, B.graph_zero, Prod.mk_zero_zero] using h
  obtain ⟨d,hd,hdN⟩ := Metric.eventually_nhds_iff.mp ((hg.eventually
    (Metric.ball_mem_nhds _ hδ)).and (hw.continuousAt.norm.tendsto.eventually_lt_const
      (show ‖B.w 0‖ < σ / 2 by simpa only [B.graph_zero,norm_zero] using half_pos hσ)))
  let r := min B.radius (min d (σ / 2))
  have hr : 0 < r := lt_min B.positive (lt_min hd (half_pos hσ))
  let Q (w : Phase × Auxiliary 2) := fderiv ℝ L (graph w.1) (0,w.2)
  refine ⟨r, hr, min_le_left .., Q, ?_, ?_⟩
  · intro w hw₀
    have hrw : dist w.1 0 < r := hw₀.1
    have hdw := hrw.trans_le ((min_le_right ..).trans (min_le_left ..))
    have hwB : w.1 ∈ Metric.ball 0 B.radius := hrw.trans_le (min_le_left ..)
    have hgr : ContDiffAt ℝ ∞ graph w.1 :=
      contDiffAt_id.prodMk (B.graph_analytic w.1 hwB).contDiffAt
    have hL₁ : ContDiffAt ℝ ∞ (fderiv ℝ L) (graph w.1) :=
      ((hData ((hdN hdw).1)).2.1.fderiv).contDiffAt
    have hF := hL₁.comp w (hgr.comp w contDiffAt_fst)
    have hb : ContDiffAt ℝ ∞ (fun w : Phase × Auxiliary 2 => ((0,w.2) : FieldInput)) w :=
      contDiffAt_const.prodMk contDiffAt_snd
    exact (hF.clm_apply hb).contDiffWithinAt
  intro y hy hys a z
  let q := coordinates 2 y
  let P := graph q
  have hq : dist q 0 < d := by
    rw [dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt
      (hy.2.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have hp := (hdN hq).1
  have hsmall : xNorm 2 y + ‖B.w q‖ < σ := (add_lt_add
    (hy.2.trans_le ((min_le_right ..).trans (min_le_right ..))) (hdN hq).2).trans_eq (add_halves σ)
  let V : FieldInput := (0,a)
  let line := fun s : ℝ => P + s • V
  have h0 : line 0 = P := by simp [line]
  have hline : HasDerivAt line V 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add P
    rwa [one_smul] at h
  have hsmall' : ∀ᶠ s : ℝ in 𝓝 0,
      xNorm 2 y + ‖B.w q + s • a‖ < σ := by
    have hcont : Continuous (fun s : ℝ => xNorm 2 y + ‖B.w q + s • a‖) := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hsmall))
  have hdata' : ∀ᶠ s in 𝓝 0, dist (line s) 0 < δ := by
    have hs := hline.continuousAt.tendsto
    rw [h0] at hs
    exact hs.eventually (Metric.isOpen_ball.mem_nhds hp)
  let u := loadAmplitude (fderiv ℝ L P V)
  let v := energyData c z
  have hvs : SmoothEnergy v := Canonical.CarrierLabels.smoothLabels c z
  let v₀ : FieldInput := (coordinates 2 v,0)
  let v₁ := coordinates 2 (smoothAmp v)
  have hA := sliceAction_analyticAt B hy.1 (hsmall.trans_le (min_le_right ..))
  have hA₂ : ContDiffAt ℝ 2 B.A P := hA.contDiffAt
  have hA₁ : ContDiffAt ℝ 1 (fderiv ℝ B.A) P := hA₂.fderiv_right le_rfl
  have hDA := (hA₁.differentiableAt one_ne_zero).hasFDerivAt
  have hDL : HasFDerivAt L (fderiv ℝ L P) P := ((hData hp).2.1).differentiableAt.hasFDerivAt
  have hDA' := HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ B.A)
    (l' := fderiv ℝ (fderiv ℝ B.A) P) (0 : ℝ) hDA hline h0.symm
  have hDL' := HasFDerivAt.comp_hasDerivAt_of_eq (l := L) (l' := fderiv ℝ L P)
    (0 : ℝ) hDL hline h0.symm
  have hAE : HasDerivAt (fun s => fderiv ℝ B.A (line s) v₀)
      (fderiv ℝ (fderiv ℝ B.A) P V v₀) 0 := by
    have h := hDA'.clm_apply (hasDerivAt_const (0 : ℝ) v₀)
    rwa [map_zero, add_zero] at h
  have hLE : HasDerivAt (fun s => L (line s) v₁) (fderiv ℝ L P V v₁) 0 := by
    have h := hDL'.clm_apply (hasDerivAt_const (0 : ℝ) v₁)
    rwa [map_zero, add_zero] at h
  have he : (fun s => L (line s) v₁) =ᶠ[𝓝 0] (fun s => fderiv ℝ B.A (line s) v₀) := by
    filter_upwards [hsmall',hdata'] with s hs hsD
    let b := B.w q + s • a
    have hcoords : line s = (q,b) := by
      apply Prod.ext
      · change q + s • (0 : Phase) = q
        simp
      · rfl
    obtain ⟨hMs,_,hDs⟩ := hData hsD
    rw [hcoords] at hMs hDs ⊢
    have hAs := sliceAction_analyticAt B hy.1 (hs.trans_le (min_le_right ..))
    rw [sliceAction_free_fderiv_eq hEq hys hvs (hs.trans_le (min_le_left ..))
      hAs.differentiableAt hMs.differentiableAt]
    exact (hDs v (hvs 2)).symm
  have hess := (hAE.congr_of_eventuallyEq he).unique hLE
  have hrep := loadAmplitude_pair (fderiv ℝ L P V) (hvs 2)
  change fderiv ℝ (fderiv ℝ B.A) P v₀ V = 2 * (pairAmp v u).re
  rw [(hA₂.isSymmSndFDerivAt (by simp)).eq v₀ V, hess, hrep,
    ← QG.Boson.pair_conj u v, Complex.conj_re]

end QG.Scalar.Fields
