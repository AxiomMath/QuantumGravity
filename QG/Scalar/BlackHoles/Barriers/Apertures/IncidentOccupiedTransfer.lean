import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentOccupied

/-! Identify the target of the actual transfer test and compare the
reapplied return chart with the working output. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.ReleasedColumn
open QG.Canonical.IncidentCalibration
open QG.ScalarModel.BH (Barrier Δ clockSpeed selected total r)
open QG.Canonical.BH (analysed)
open scoped ENNReal Topology Classical

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F}
variable {a : QG.Canonical.BH.Inputs B}

/-- With a square-integrable untruncated input, the budget in the transfer
test holds for the installed release of that very input. -/
theorem transfer_budget_of_incidentInput (R : ℝ) (hR : 0 < R)
    (t : ℝ) (v : x.H.E) (m : ℕ)
    (hInput : MemLp (incidentTransferInput a R t v) 2
      ((a.released.placement R).labelMeasure.prod volume))
    (hTransfer : a.released.transfers R hR t v m) :
    let P := a.released.placement R
    let stopped := f.stopped.symm v
    let p := P.output.read (P.working stopped)
    let target := a.released.whole R hR t true (hInput.toLp (incidentTransferInput a R t v))
    let μ := P.labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))
    (∫⁻ z in incidentGoodSet, ENNReal.ofReal (‖p z-target z‖^2) ∂μ) +
      (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖p z‖^2) ∂μ) +
      (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖target z‖^2) ∂μ) +
      ENNReal.ofReal (‖stopped-P.working stopped‖^2) ≤ ENNReal.ofReal ((R^m)⁻¹) := by
  dsimp only
  let P := a.released.placement R
  let W := a.released.releasedField R hR t true
  let g (p : ReleaseIndex) := W.fibre p (incidentTransferInput a R t v p)
  have hg : MemLp g 2 (P.labelMeasure.prod volume) := W.apply_memLp hInput
  have hLift : W.lift (P.labelMeasure.prod volume) (hInput.toLp (incidentTransferInput a R t v)) =
      hg.toLp g := by
    apply Lp.ext
    exact (W.lift_section hInput).trans hg.coeFn_toLp.symm
  have hWhole : a.released.whole R hR t true (hInput.toLp (incidentTransferInput a R t v)) =
      a.released.fourier R true (hg.toLp g) := congrArg (a.released.fourier R true) hLift
  have hCut (N : ℕ) : (transferCut N).indicator g = fun p : ReleaseIndex =>
      let q := p.1
      let u := p.2.1
      let X := p.2.2
      let l := atAge q t u X
      if QG.Canonical.BH.valid B.clock.s l ∧
          3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*u ∧
          selected l ∧ q.2.1 = true ∧ |u| ≤ N ∧ ‖X‖ ≤ N then
        let entered := analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (a.released.line R t v l.1) u
        W.fibre p (P.residual.pair
          (a.released.spatial.read l.1 (total l) l.2.2.1 (a.read.vac entered) (q, X)) x.o)
      else 0 := by
    funext p
    dsimp only
    by_cases hp : p ∈ transferCut N
    · rw [indicator_of_mem hp]
      simp only [g, incidentTransferInput, hp.1, hp.2, and_true]
      split <;> simp [P]
    · rw [indicator_of_notMem hp]
      rw [ite_eq_right (fun h => hp ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)]
  have hLimit := releasedFourier_transferCut_limit a R hg
  dsimp only at hLimit
  rw [← hWhole] at hLimit
  simp_rw [hCut] at hLimit
  obtain ⟨target, hTarget, _, hOldLimit, hBudget⟩ := hTransfer
  let out := a.released.whole R hR t true (hInput.toLp (incidentTransferInput a R t v))
  have hOld := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun N => (hLimit.1 N).1)
    target hTarget).2 hOldLimit
  have hNew := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun N => (hLimit.1 N).1)
    (⇑out) (Lp.memLp out)).2 hLimit.2
  have hEq : hTarget.toLp target = out := by
    simpa only [Lp.toLp_coeFn] using tendsto_nhds_unique hOld hNew
  have hAE : target =ᵐ[P.labelMeasure.prod volume] ⇑out := by
    rw [← hEq]
    exact hTarget.coeFn_toLp.symm
  have hGood : (∫⁻ z in incidentGoodSet,
      ENNReal.ofReal (‖P.output.read (P.working (f.stopped.symm v)) z - target z‖^2)
      ∂(P.labelMeasure.prod volume)) =
    ∫⁻ z in incidentGoodSet,
      ENNReal.ofReal (‖P.output.read (P.working (f.stopped.symm v)) z - out z‖^2)
      ∂(P.labelMeasure.prod volume) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hAE] with z hz
    rw [hz]
  have hBad : (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖target z‖^2)
      ∂(P.labelMeasure.prod volume)) =
    ∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖out z‖^2)
      ∂(P.labelMeasure.prod volume) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hAE] with z hz
    rw [hz]
  change (∫⁻ z in incidentGoodSet,
      ENNReal.ofReal (‖P.output.read (P.working (f.stopped.symm v)) z - out z‖^2)
      ∂(P.labelMeasure.prod volume)) + _ +
    (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖out z‖^2)
      ∂(P.labelMeasure.prod volume)) + _ ≤ _
  rw [← hGood, ← hBad]
  exact hBudget

end QG.Scalar.Barriers
