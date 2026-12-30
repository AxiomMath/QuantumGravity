import QG.Geometry.Constraints.AnalyticSolve
import QG.Scalar.Geometry.Optical.EquatorPsiSeed
import QG.Scalar.Geometry.Optical.EquatorPsiShell
import QG.Scalar.Measurements.Stations.Cells.StationCellLift

/-! Analytic continuation of the actual equatorial conformal factor through the signed axis. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace QG.Scalar.Geometry.Optical

open ScalarModel ScalarModel.Null Canonical QG.Geometry
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Measurements.Stations
open private completionProfile_continuous completionProfile_compact from
  QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

private abbrev Cell := C(unitInterval, ℝ)
private abbrev Input := Param × ℝ

private def cellRadius : Cell := ⟨Subtype.val,continuous_subtype_val⟩

private def scaledCore (w : Input) : Cell :=
  (1 - (w.1.2 * w.2 ^ 2) • cellRadius ^ 2) ^ 2

private theorem scaledCore_at (w : Input) (t : unitInterval) :
    scaledCore w t = (1 - w.1.2 * (w.2 * t)^2)^2 := by
  change (1 - (w.1.2 * w.2 ^ 2) * (t:ℝ)^2)^2 = _
  ring

private theorem scaledCore_analytic : AnalyticAt ℝ scaledCore 0 := by
  have hs : AnalyticAt ℝ (fun w : Input => w.1.2 * w.2 ^ 2) 0 :=
    (analyticAt_snd.comp analyticAt_fst).fun_mul (analyticAt_snd.pow 2)
  exact ((analyticAt_const.sub (hs.smul analyticAt_const)).pow 2 : AnalyticAt ℝ scaledCore 0)

private theorem resized_mem {w : Input} {δ : ℝ} (hw : dist w 0 < δ) (t : unitInterval) :
    dist (w.1, |w.2| * t) (0 : Input) < δ := by
  rw [dist_zero_right, Prod.norm_def, max_lt_iff] at hw ⊢
  refine ⟨hw.1, ?_⟩
  rw [Real.norm_eq_abs] at hw
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) t.2.1)]
  exact (mul_le_of_le_one_right (abs_nonneg _) t.2.2).trans_lt hw.2

theorem analytic_equatorial_psi {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} (hχ : Completion χ) (G : EinsteinFlow c) (hFlow : e.flow = G.flow)
    (hLift : e.lift = G.base.lift) :
    ∃ ψ : Param × ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = 1 ∧
      ∀ᶠ w in 𝓝 (0 : Param × ℝ), 0 ≤ w.1.1 → ψ w = seedIncoming_signedPsi e χ (w.1,0,w.2) := by
  obtain ⟨center,hCenter,hCenter₀,hSeed⟩ := equatorPsi_seed hχ G hFlow hLift
  have hInv : AnalyticAt ℝ (fun y : ℝ => (y ^ 7)⁻¹) 1 :=
    (analyticAt_id.pow 7).inv (by norm_num)
  obtain ⟨A,hA,hAPoint⟩ := stationCellLift (X := unitInterval) hInv
  let offset (q : Input × Cell) : Cell := ContinuousMap.const _ (center q.1.1 - 1) + q.2
  have hCenterInput : AnalyticAt ℝ (fun q : Input × Cell => center q.1.1) 0 :=
    hCenter.comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl
  have hOffset : AnalyticAt ℝ offset 0 :=
    (((ContinuousLinearMap.const ℝ (M := ℝ) unitInterval).analyticAt _).comp
      (hCenterInput.fun_sub analyticAt_const)).fun_add analyticAt_snd
  have hOffset₀ : offset 0 = 0 := by simp [offset, hCenter₀]
  let b (w : Input) := Real.pi * c.G * w.1.1 ^ 2
  let scale (q : Input × Cell) := b q.1 * q.1.2 ^ 2
  have hB : AnalyticAt ℝ (fun q : Input × Cell => b q.1) 0 :=
    analyticAt_const.fun_mul ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).pow 2)
  have hRadius : AnalyticAt ℝ (fun q : Input × Cell => q.1.2 ^ 2) 0 :=
    (analyticAt_snd.comp analyticAt_fst).pow 2
  have hScale : AnalyticAt ℝ scale 0 := hB.fun_mul hRadius
  have hdScale : HasFDerivAt scale (0 : Input × Cell →L[ℝ] ℝ) 0 := by
    change HasFDerivAt ((fun q : Input × Cell => b q.1) * fun q => q.1.2 ^ 2) _ _
    simpa [scale,b] using
      hB.differentiableAt.hasFDerivAt.mul hRadius.differentiableAt.hasFDerivAt
  let back (q : Input × Cell) := equatorShell (scaledCore q.1 * A (offset q))
  have hBack : AnalyticAt ℝ back 0 := (equatorShell.analyticAt _).comp
    ((scaledCore_analytic.comp_of_eq analyticAt_fst rfl).mul (hA.comp_of_eq hOffset hOffset₀))
  let F (q : Input × Cell) := scale q • back q
  have hF : AnalyticAt ℝ F 0 := hScale.smul hBack
  have hF₀ : F 0 = 0 := by simp [F,scale,b]
  have hdF : HasFDerivAt F (0 : Input × Cell →L[ℝ] Cell) 0 := by
    change HasFDerivAt (scale • back) _ _
    simpa [F,scale,b] using hdScale.smul hBack.differentiableAt.hasFDerivAt
  obtain ⟨V,hV₀,hV,_,hUnique⟩ := analytic_fixed_point hF hF₀ hdF
  let ψ (w : Input) := center w.1 + V w 1
  have hψ : AnalyticAt ℝ ψ 0 := (hCenter.comp_of_eq analyticAt_fst rfl).fun_add
    ((ContinuousMap.evalCLM ℝ (M := ℝ) (1 : unitInterval)).analyticAt _ |>.comp hV)
  refine ⟨ψ,hψ,by simp [ψ,hCenter₀,hV₀],?_⟩
  have hAP : ∀ᶠ q : Input × Cell in 𝓝 0, ∀ t : unitInterval,
      A (offset q) t = ((1 + offset q t) ^ 7)⁻¹ := by
    have ht : Tendsto offset (𝓝 0) (𝓝 0) := hOffset₀ ▸ hOffset.continuousAt.tendsto
    exact ht.eventually hAPoint
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp (hUnique.and hAP)
  obtain ⟨R,hR,hCore⟩ := completionProfile_core hχ
  obtain ⟨S,hS⟩ := (completionProfile_compact hχ).bddAbove
  have hZero (s : ℝ) (hs : S < s) : completionProfile χ s = 0 := by
    by_contra hn
    exact (not_le_of_gt hs) (hS (subset_tsupport (f := completionProfile χ) hn))
  let actual (w : Input) := seedIncoming_signedPsi e χ (w.1,0,w.2)
  obtain ⟨O,hO,hO₀,hSmooth,_,_,_,_,_⟩ := seedIncoming_registeredProfiles e G hFlow hLift χ 0
  have hActual : ContinuousAt actual 0 :=
    (hSmooth.continuousOn.continuousAt (hO.mem_nhds hO₀)).comp_of_eq
      (show ContinuousAt (fun w : Input => (w.1,(0:ℝ),w.2)) 0 by fun_prop) rfl
  have hActual₀ : actual 0 = 1 := by
    obtain ⟨u,_,_,hU₀,hU,_⟩ := hSeed.self_of_nhds (show 0 ≤ (0 : Param).1 from le_rfl)
    change seedIncoming_signedPsi e χ ((0 : Param),0,0) = 1
    simpa only [abs_zero,hU₀,hCenter₀] using hU 0
  obtain ⟨ε,hε,hAct⟩ := Metric.eventually_nhds_iff.mp
    (hActual.eventually (Metric.ball_mem_nhds (actual 0) (show 0 < δ/4 by positivity)))
  have hCent : ∀ᶠ w : Input in 𝓝 0, |center w.1 - 1| < δ / 4 := by
    have hc : ContinuousAt (fun w : Input => center w.1) 0 :=
      hCenter.continuousAt.comp_of_eq continuous_fst.continuousAt rfl
    have h := hc.eventually
      (Metric.ball_mem_nhds (center 0) (show 0 < δ/4 by positivity))
    simpa only [Metric.mem_ball, Real.dist_eq, hCenter₀] using h
  have hSeedInput : ∀ᶠ w : Input in 𝓝 0, 0 ≤ w.1.1 → _ :=
    (continuous_fst.continuousAt (x := (0 : Input))).eventually hSeed
  filter_upwards [hSeedInput, hCent, Metric.ball_mem_nhds (0 : Input) hδ,
    Metric.ball_mem_nhds (0 : Input) hε, Metric.ball_mem_nhds (0 : Input) hR]
    with w hSeedW hCentW hwδ hwε hwR hw₀
  obtain ⟨u,hu,huPos,hu₀,huRead,huShell⟩ := hSeedW hw₀
  let r := |w.2|
  let v : Cell := ⟨fun t => u (r*t) - center w.1,
    (hu.comp (continuous_const.mul continuous_subtype_val)).sub continuous_const⟩
  have hRead (t : unitInterval) : actual (w.1,r*t) = u (r*t) := by
    have hPos : 0 ≤ r * (t:ℝ) := mul_nonneg (abs_nonneg _) t.2.1
    exact (huRead _).trans (by rw [abs_of_nonneg hPos])
  have hvBound : ‖v‖ ≤ δ / 2 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    have ht := hAct (resized_mem hwε t)
    change dist (actual (w.1,r*t)) (actual 0) < δ/4 at ht
    rw [hRead t,hActual₀,Real.dist_eq] at ht
    change ‖u (r*t) - center w.1‖ ≤ δ/2
    rw [Real.norm_eq_abs]
    calc
      |u (r*t) - center w.1| = |(u (r*t) - 1) - (center w.1 - 1)| := by ring_nf
      _ ≤ |u (r*t) - 1| + |center w.1 - 1| := abs_sub _ _
      _ ≤ δ/2 := by linarith only [ht,hCentW]
  have hWV : dist (w,v) (0 : Input × Cell) < δ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hwδ,
      hvBound.trans_lt (half_lt_self hδ)⟩
  obtain ⟨hFix,hPoint⟩ := hNear hWV
  let f (s : ℝ) := b w * radialSource χ w.1.2 s / u s ^ 7
  have hf : Continuous f := by
    unfold f radialSource
    exact (continuous_const.mul (((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).mul
      ((completionProfile_continuous χ).pow 2))).div (hu.pow 7) (fun s => pow_ne_zero _ (huPos s).ne')
  have hSupp (s : ℝ) (hs : S < s) : f s = 0 := by simp [f,radialSource,hZero s hs]
  let g : Cell := ⟨fun t => f (r*t), hf.comp (continuous_const.mul continuous_subtype_val)⟩
  have hg : g = b w • (scaledCore w * A (offset (w,v))) := by
    ext t
    have hRadiusMem : r * (t:ℝ) ∈ Ioo (-R) R := by
      have ht := resized_mem hwR t
      rw [dist_zero_right, Prod.norm_def, max_lt_iff,
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) t.2.1)] at ht
      exact ⟨(neg_lt_zero.mpr hR).trans_le (mul_nonneg (abs_nonneg _) t.2.1),ht.2⟩
    have hOff : 1 + offset (w,v) t = u (r*t) := by
      change 1 + (center w.1 - 1 + (u (r*t) - center w.1)) = _
      ring
    change f (r*t) = b w * (scaledCore w t * A (offset (w,v)) t)
    rw [hPoint t,hOff,scaledCore_at]
    simp only [f,radialSource,hCore _ hRadiusMem,one_pow,mul_one,r,mul_pow,sq_abs]
    rw [div_eq_mul_inv]
    ring
  have heq : F (w,v) = v := by
    ext t
    change scale (w,v) * equatorShell (scaledCore w * A (offset (w,v))) t = u (r*t) - center w.1
    rw [← hu₀,equatorShell_rescale hf hSupp huShell (abs_nonneg w.2) t]
    change _ = r^2 * equatorShell g t
    rw [hg, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    simp only [scale,r,sq_abs]
    ring
  have hv := hFix heq
  rw [huRead]
  change center w.1 + V w 1 = u r
  rw [← hv]
  change center w.1 + (u (r * 1) - center w.1) = u r
  rw [mul_one]
  ring

end QG.Scalar.Geometry.Optical
