import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentTransfersCutoff

/-! The actual input section and the canonical released transfer test. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.ReleasedColumn
open QG.ScalarModel.BH (Barrier Δ clockSpeed selected total)
open scoped ENNReal Topology Classical

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The admitted positive input to the whole released isometry, before
applying the release fibre and before truncating age and centre. -/
def incidentTransferInput (a : QG.Canonical.BH.Inputs B) (R t : ℝ) (v : x.H.E)
    (p : ReleaseIndex) : x.H.E :=
  let q := p.1
  let u := p.2.1
  let X := p.2.2
  let l := atAge q t u X
  if QG.Canonical.BH.valid B.clock.s l ∧ 3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*u ∧
      selected l ∧ q.2.1 = true then
    let entered := QG.Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1
      (a.released.line R t v l.1) u
    (a.released.placement R).residual.pair
      (a.released.spatial.read l.1 (total l) l.2.2.1 (a.read.vac entered) (q, X)) x.o
  else 0

def incidentGoodSet : Set JointIndex :=
  {p | selected p.1.1 ∧ p.1.2.1 = true ∧ workingFrequencies p.1.1.1 p.2.1 p.2.2.1}

/-- Square integrability on the admitted input section supplies the compact
Fourier limit in the transfer test. Its target is the whole installed
isometry applied to that very section. -/
theorem transfers_of_incidentInput (a : QG.Canonical.BH.Inputs B) (R : ℝ) (hR : 0 < R)
    (t : ℝ) (v : x.H.E) (m : ℕ)
    (hInput : MemLp (incidentTransferInput a R t v) 2
      ((a.released.placement R).labelMeasure.prod volume))
    (hBound :
      let P := a.released.placement R
      let stopped := f.stopped.symm v
      let p := P.output.read (P.working stopped)
      let target := a.released.whole R hR t true (hInput.toLp (incidentTransferInput a R t v))
      let μ := P.labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))
      (∫⁻ z in incidentGoodSet, ENNReal.ofReal (‖p z-target z‖^2) ∂μ) +
        (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖p z‖^2) ∂μ) +
        (∫⁻ z in incidentGoodSetᶜ, ENNReal.ofReal (‖target z‖^2) ∂μ) +
        ENNReal.ofReal (‖stopped-P.working stopped‖^2) ≤ ENNReal.ofReal ((R^m)⁻¹)) :
    a.released.transfers R hR t v m := by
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
        let entered := QG.Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (a.released.line R t v l.1) u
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
  unfold OnSystem.transfers
  exact ⟨_, Lp.memLp _, hLimit.1, hLimit.2, hBound⟩


/-- The working-cut error measured in the transfer test gives the norm
error needed for recovery at half the inverse-power order. -/
theorem working_error_le_of_transfers (a : QG.Canonical.BH.Inputs B) (R : ℝ)
    (hR : 0 < R) (t : ℝ) (v : x.H.E) (m : ℕ)
    (h : a.released.transfers R hR t v (2*m)) :
    ‖f.stopped.symm v - (a.released.placement R).working (f.stopped.symm v)‖ ≤ (R^m)⁻¹ := by
  obtain ⟨_, _, _, _, hBudget⟩ := h
  have hSq : ENNReal.ofReal
      (‖f.stopped.symm v - (a.released.placement R).working (f.stopped.symm v)‖^2) ≤
      ENNReal.ofReal ((R^(2*m))⁻¹) := (le_add_of_nonneg_left bot_le).trans hBudget
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hSq
  have hPow : ((R^m)⁻¹)^2 = (R^(2*m))⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm m 2]
  rw [← hPow] at hSq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).1 hSq

end QG.Scalar.Barriers
