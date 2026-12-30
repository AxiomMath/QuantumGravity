import QG.Canonical.RadialProduct
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedVelocityChart
import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalExchange
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellReserve

/-! The reference comparison used in the fitted annular chart, and the
protected active leg of the installed radial comparison. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}
  (R : RadialProduct.Data p A f)

/-- Volume I `sp:I:qu:frames`, in the particle coordinates of the installed radial product.
The fitted map acts first. -/
def frameReference : Unitary x.H x.H :=
  R.upper.fit.map.trans R.low.apply

private theorem lower_apply_cell (j : ℕ) (v : x.H.E) :
    R.low.apply (cellProjection x R.M j v) = cellProjection x R.M j v := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let E := (Ioo 0 (c.mass * R.M.B))ᶜ
  have hsub : UpperClock.cellEvent c R.M j ⊆ E := by
    intro e he hlow
    have hb : R.M.B ≤ R.M.edge j := R.M.first ▸ R.M.ordered.monotone (Nat.zero_le j)
    have h : R.M.B * c.mass ≤ e := (le_div_iff₀ hm).mp (hb.trans he.1)
    exact (not_lt_of_ge (by simpa only [mul_comm] using h)) hlow.2
  have hE : x.F.energy.P E (cellProjection x R.M j v) = cellProjection x R.M j v := by
    have h := congrArg (fun T : Op x.H => T v)
      (x.F.energy.inter E (UpperClock.cellEvent c R.M j) measurableSet_Ioo.compl
        (UpperClock.cellEvent_measurable c R.M j))
    rw [inter_eq_right.mpr hsub] at h
    exact h.symm
  obtain ⟨hs, hi⟩ := R.lowOutside (cellProjection x R.M j v)
  change R.low.shift.run 1 (x.F.energy.P E (cellProjection x R.M j v)) = _ at hs
  change R.low.insert.run 1 (x.F.energy.P E (cellProjection x R.M j v)) = _ at hi
  rw [hE] at hs hi
  change R.low.insert.run 1 (R.low.shift.run 1 (cellProjection x R.M j v)) = _
  exact (congrArg (R.low.insert.run 1) hs).trans hi

private theorem lower_cell_apply (j : ℕ) (v : x.H.E) :
    cellProjection x R.M j (R.low.apply v) = cellProjection x R.M j v := by
  let P := cellProjection x R.M j
  let L := R.low.apply
  have hfix : unitaryOp L.symm * P = P := by
    ext w
    exact L.symm_apply_eq.mpr (lower_apply_cell R j w).symm
  have h := congrArg star hfix
  rw [star_mul, (UpperClock.cellProjection_selfAdjoint x R.M j).star_eq,
    ContinuousLinearMap.star_eq_adjoint,
    show (unitaryOp L.symm).adjoint = unitaryOp L from L.symm.adjoint_eq_symm] at h
  exact DFunLike.congr_fun h v

/-- The reference unitary transports the installed fitted trial cell
projection to the physical free cell on the original Hilbert space. -/
theorem frameReference_matching (j : ℕ) (v : x.H.E) :
    frameReference R (UpperClock.fittedCell R.upper.fit.flat R.M j v) =
      cellProjection x R.M j (frameReference R v) := by
  change R.low.apply (R.upper.fit.map (UpperClock.fittedCell R.upper.fit.flat R.M j v)) =
    cellProjection x R.M j (R.low.apply (R.upper.fit.map v))
  rw [R.upper.fit.matching, lower_apply_cell R, lower_cell_apply R]

private theorem upper_insert_fixes_active_cell (j : ℕ) {u : x.H.E}
    (hCell : cellProjection x R.M j u = u) (hActive : R.upper.frame.Pa u = u) :
    R.upper.insert.run 1 u = u := by
  let F := R.upper.frame
  have hPair : F.Pb * F.Pa = 0 := by
    have h := congrArg star F.orthogonalPair.2
    simpa only [star_mul, F.activeProjection.1.star_eq, F.pairProjection.1.star_eq, star_zero] using h
  have hp : F.Pb u = 0 := by
    rw [← hActive]
    exact DFunLike.congr_fun hPair u
  have hn : numberAt x 3 u = u := by
    have h := DFunLike.congr_fun F.activeCount u
    change numberAt x 3 (F.Pa u) = F.Pa u at h
    rwa [hActive] at h
  have hrOp : R.V.R j * numberAt x 3 = 0 := by
    have h := congrArg star (UpperClock.reserve_numberAt_zero R.V j 3 (by decide))
    have hN : IsSelfAdjoint (numberAt x 3) := x.F.number.symm _ (measurableSet_singleton _)
    simpa only [star_mul, hN.star_eq, (R.V.projection j).1.star_eq, star_zero] using h
  have hr : R.V.R j u = 0 := by
    rw [← hn]
    exact DFunLike.congr_fun hrOp u
  have hProtected : UpperClock.protectedSpace R.V F j u = u := by
    change cellProjection x R.M j (F.Pa u + F.Pb u) + R.V.R j u = u
    rw [hActive, hp, hr, add_zero, add_zero, hCell]
  have h := R.upper.fixed j u
  change R.upper.insert.run 1 (UpperClock.protectedSpace R.V F j u) = _ at h
  rwa [hProtected] at h

/-- On a source packet in one upper cell, undo the fit and pulse at the
input. The full radial product then returns the physical swap image. -/
theorem radial_preimage_source_cell (j : ℕ) (v : x.H.E) :
    let u := R.upper.frame.Qa (cellProjection x R.M j v)
    f.radial (R.pulse.apply.symm ((frameReference R).symm u)) = R.upper.frame.swap u := by
  let F := R.upper.frame
  let P := cellProjection x R.M j
  let u := F.Qa (P v)
  let w := F.swap u
  have hQ : P u = u := by
    have h := DFunLike.congr_fun (F.cells j).1.eq.symm (P v)
    change P (F.Qa (P v)) = F.Qa (P (P v)) at h
    exact h.trans (congrArg F.Qa (DFunLike.congr_fun (UpperClock.cellProjection_idempotent x R.M j) v))
  have hP : P w = w := by
    have h := DFunLike.congr_fun (F.cells j).2.2.2.eq.symm u
    change P w = F.swap (P u) at h
    rwa [hQ] at h
  have hA : F.Pa w = w := by
    change F.Pa (F.swap (F.Qa (P v))) = F.swap (F.Qa (P v))
    rw [F.swap_source]
    exact DFunLike.congr_fun F.image_source (P v)
  change f.radial (R.pulse.apply.symm ((frameReference R).symm u)) = w
  rw [R.product, R.pulse.apply.apply_symm_apply]
  change R.upper.insert.run 1 (F.swap (frameReference R ((frameReference R).symm u))) = w
  rw [(frameReference R).apply_symm_apply]
  exact upper_insert_fixes_active_cell R j hP hA

variable (hFloor : 0 < R.upper.frame.massFloor)

local notation "Kphys" => physicalVelocityChart x R.ϑ hFloor

/-- The physical free cell on the incoming chart is the actual fitted cell
projection on the decoded coefficients. -/
theorem ae_fittedFrameChart_cell (j : ℕ) (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure,
      fittedVelocityChart (Kphys) (frameReference R) (cellProjection x R.M j v) u =
        UpperClock.fittedCell R.upper.fit.flat R.M j
          (fittedVelocityChart (Kphys) (frameReference R) v u) := by
  let Y := frameReference R
  let K := Kphys
  let E := UpperClock.cellEvent c R.M j
  have hE := UpperClock.cellEvent_measurable c R.M j
  have hP : cellProjection x R.M j = x.F.charge.P (Prod.fst ⁻¹' E) :=
    x.F.totalEnergy E hE
  have h := K.chartCharge (Prod.fst ⁻¹' E) (measurable_fst hE) v
  rw [← hP] at h
  filter_upwards [ae_fittedVelocityChart K Y (cellProjection x R.M j v),
    ae_fittedVelocityChart K Y v, h] with u h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  apply Y.injective
  rw [Y.apply_symm_apply, frameReference_matching R, Y.apply_symm_apply]

variable (W : AnnularProfile) (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C)
  (starts : (2 : ℝ)^(W.firstLayer + 1) ≤ R.upper.frame.high)

local notation "Jphys" => physicalAnnularInjection x R.ϑ hFloor R.upper.frame.high W C hC starts

/-- The source-to-active leg in reference coordinates is the coefficientwise
inverse reference comparison of the exact physical annular spectral section. -/
theorem fittedFrameExchange_section
    (hInjection : R.upper.frame.Jw * R.upper.frame.Qa = (Jphys).map * R.upper.frame.Qa)
    (v : x.H.E) :
    fittedVelocityChart (Kphys) (frameReference R) (R.upper.frame.swap (R.upper.frame.Qa v)) =
      annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry
        (spectralSection x R.upper.frame.massFloor R.upper.frame.high W C hC starts
          (R.upper.frame.Qa v)) := by
  rw [physicalAnnularExchange_apply R.upper.frame R.ϑ hFloor W C hC starts hInjection]
  unfold fittedVelocityChart
  change annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry
    ((Kphys).chart (injectionMap (Kphys) R.upper.frame.high W C hC starts (R.upper.frame.Qa v))) = _
  exact congrArg (annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry)
    (chart_value (Kphys) R.upper.frame.high W C hC starts (R.upper.frame.Qa v))

/-- The same exact section reads the full radial map on each protected
source packet pulled back through the prefix of the radial product. -/
theorem fittedRadial_source_cell_section
    (hInjection : R.upper.frame.Jw * R.upper.frame.Qa = (Jphys).map * R.upper.frame.Qa)
    (j : ℕ) (v : x.H.E) :
    let u := R.upper.frame.Qa (cellProjection x R.M j v)
    fittedVelocityChart (Kphys) (frameReference R)
        (f.radial (R.pulse.apply.symm ((frameReference R).symm u))) =
      annularMapLp velocityMeasure (frameReference R).symm.toLinearIsometry
        (spectralSection x R.upper.frame.massFloor R.upper.frame.high W C hC starts u) := by
  dsimp only
  rw [radial_preimage_source_cell R j v]
  exact fittedFrameExchange_section R hFloor W C hC starts hInjection (cellProjection x R.M j v)

end QG.Scalar.Scattering.AnnularFrame
