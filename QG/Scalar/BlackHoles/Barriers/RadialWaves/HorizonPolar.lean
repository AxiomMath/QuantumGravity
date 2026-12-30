import QG.Scalar.BlackHoles.Barriers.RadialWaves.HorizonSeries

/-! The Darboux transformation transports analytic horizon factors to the
polar equation in the incoming normalization. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Barriers

namespace HorizonFactor

theorem differentiableAt_exterior {s : Species} {l : ℕ} {k r : ℝ}
    {u : Jost s l k} (F : HorizonFactor u) (hr : 2 < r) :
    DifferentiableAt ℝ F.value r := by
  let phase (r' : ℝ) := cis (k * tortoise r')
  have hphase (r' : ℝ) : phase r' ≠ 0 := by
    rw [← norm_ne_zero_iff, show ‖phase r'‖ = 1 from norm_cis _]
    exact one_ne_zero
  have hd := (hasDerivAt_tortoise hr).differentiableAt
  have hphased : DifferentiableAt ℝ phase r :=
    (hasDerivAt_cis k (tortoise r)).differentiableAt.comp r hd
  have hu : DifferentiableAt ℝ (fun r' => u.χ (tortoise r')) r :=
    (u.equation.1.differentiable (by decide) (tortoise r)).comp r hd
  apply (hu.div hphased (hphase r)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with r' hr'
  change F.value r' = u.χ (tortoise r') / phase r'
  symm
  apply (div_eq_iff (hphase r')).mpr
  exact (F.exterior r' hr').trans (mul_comm _ _)

theorem deriv_exterior {s : Species} {l : ℕ} {k r : ℝ}
    {u : Jost s l k} (F : HorizonFactor u) (hr : 2 < r) :
    deriv u.χ (tortoise r) = cis (k * tortoise r) *
      (Complex.I * k * F.value r + ((1 - 2 / r : ℝ) : ℂ) * deriv F.value r) := by
  have hd (x : ℝ) := ((F.differentiableAt_exterior (radius_gt x)).hasDerivAt.scomp x
    (hasDerivAt_radius x))
  have h := (hasDerivAt_cis k (tortoise r)).mul (hd (tortoise r))
  have he : (fun x => cis (k * x) * F.value (radius x)) = u.χ := by
    funext x
    simpa only [tortoise_radius] using (F.exterior (radius x) (radius_gt x)).symm
  change HasDerivAt (fun x => cis (k * x) * F.value (radius x)) _ _ at h
  rw [he] at h
  rw [h.deriv]
  simp only [Function.comp_apply, radius_tortoise hr, Complex.real_smul]
  ring

end HorizonFactor

private def radialDarbouxW (l : ℕ) (r : ℝ) : ℝ :=
  darbouxConstant l + 3 * (1 - 2 * r⁻¹) * r⁻¹ ^ 2 / (darbouxMu l + 3 * r⁻¹)

private theorem radialDarbouxW_eq {l : ℕ} {r : ℝ} (hr : 2 < r) :
    radialDarbouxW l r = darbouxW l (tortoise r) := by
  rw [darbouxW, radius_tortoise hr]
  rfl

private theorem radialDarbouxW_analyticAt {l : ℕ} (hl : 2 ≤ l) {r : ℝ} (hr : 0 < r) :
    AnalyticAt ℝ (radialDarbouxW l) r := by
  have hInv : AnalyticAt ℝ (fun t : ℝ => t⁻¹) r := analyticAt_id.inv hr.ne'
  have hμ := darbouxMu_pos hl
  have hden : darbouxMu l + 3 * r⁻¹ ≠ 0 := by positivity
  unfold radialDarbouxW
  exact analyticAt_const.add (((analyticAt_const.mul (analyticAt_const.sub
    (analyticAt_const.mul hInv))).mul (hInv.pow 2)).div
    (analyticAt_const.add (analyticAt_const.mul hInv)) hden)

theorem horizonFactor_exists_polar {l : ℕ} {k : ℝ} (hl : 2 ≤ l) (hk : 0 < k)
    (u : Jost .polar l k) : Nonempty (HorizonFactor u) := by
  let f := directJost (s := .odd) (by decide) l hk
  obtain ⟨F⟩ := horizonFactor_exists_nonpolar (by decide) hk f
  obtain ⟨g, _, _, hg⟩ := polarJost_wave hl hk f
  let c : ℂ := ((darbouxConstant l : ℂ) + Complex.I * k)⁻¹
  let v (r : ℝ) := c * ((Complex.I * k + (radialDarbouxW l r : ℂ)) * F.value r +
    ((1 - 2 / r : ℝ) : ℂ) * deriv F.value r)
  refine ⟨⟨v, ?_, ?_⟩⟩
  · intro r hr
    have hr0 : 0 < r := (by norm_num : (0 : ℝ) < 1.98).trans hr.1
    have hW : AnalyticAt ℝ (fun r : ℝ => (radialDarbouxW l r : ℂ)) r :=
      (Complex.ofRealCLM.analyticAt _).comp (radialDarbouxW_analyticAt hl hr0)
    have hb : AnalyticAt ℝ (fun r : ℝ => ((1 - 2 / r : ℝ) : ℂ)) r :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.sub
        (analyticAt_const.div analyticAt_id hr0.ne'))
    have hF := F.analytic r hr
    exact analyticAt_const.mul (((analyticAt_const.add hW).mul hF).add (hb.mul hF.deriv))
  · intro r hr
    rw [(jost_unique hk u g).1, hg]
    change c * (deriv f.χ (tortoise r) + (darbouxW l (tortoise r) : ℂ) * f.χ (tortoise r)) = _
    rw [F.deriv_exterior hr, F.exterior r hr, ← radialDarbouxW_eq hr]
    dsimp [v]
    ring

theorem horizonFactor_exists {s : Species} {l : ℕ} {k : ℝ}
    (hs : validMode s l) (hk : 0 < k) (u : Jost s l k) : Nonempty (HorizonFactor u) := by
  cases s with
  | scalar => exact horizonFactor_exists_nonpolar (by decide) hk u
  | odd => exact horizonFactor_exists_nonpolar (by decide) hk u
  | polar => exact horizonFactor_exists_polar (hs (by decide)) hk u

end QG.Scalar.Barriers
