import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentRecovery
import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentTransfers

/-! The nonlive recovery loss from the decoded label law. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration
open QG.ScalarModel.BH (Barrier Tag)
open scoped InnerProductSpace

namespace QG.Scalar.Barriers

def incidentLiveSet : Set Tag := {l | l.2.2.2.2.2.1 = true}

theorem measurableSet_incidentLiveSet : MeasurableSet incidentLiveSet := by
  exact measurableSet_eq_fun (by fun_prop) measurable_const

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- The part omitted by the live projection is measured by the deficit
of the actual label law on the nonempty residual system. -/
theorem incident_nonlive_error_sq (T : TerminalDecoder a) (R t : ℝ) (v : x.H.E) :
    ‖T.decode R t v - T.live (T.decode R t v)‖^2 =
      ‖v‖^2 - (B.Y.μ t v).real incidentLiveSet := by
  let O := T.original
  let Q := T.labels.P incidentLiveSet
  let W := Q * O
  let y := T.decode R t v
  have hQ : Q * Q = Q := by
    dsimp only [Q]
    rw [← T.labels.inter _ _ measurableSet_incidentLiveSet measurableSet_incidentLiveSet, inter_self]
  have hComm : O * Q = Q * O := (T.compatible _ measurableSet_incidentLiveSet).eq
  have hIdem : W * W = W := calc
    _ = Q * (O * Q) * O := by dsimp only [W]; noncomm_ring
    _ = (Q * Q) * (O * O) := by rw [hComm]; noncomm_ring
    _ = W := by rw [hQ, T.originalProjection.2]
  have hSelf : IsSelfAdjoint W := by
    change star (Q * O) = Q * O
    rw [star_mul, T.originalProjection.1.star_eq,
      (T.labels.symm _ measurableSet_incidentLiveSet).star_eq, hComm]
  have hWy : W (W y) = W y := DFunLike.congr_fun hIdem y
  have hOrth : ⟪y-W y, W y⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.isSelfAdjoint_iff'.1 hSelf,
      map_sub, hWy, sub_self, inner_zero_left]
  have hPyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y-W y) (W y) hOrth
  rw [sub_add_cancel] at hPyth
  have hMass : (B.Y.μ t v).real incidentLiveSet = ‖W y‖^2 := by
    rw [T.weights R t v]
    exact T.labels.mass (O y) _ measurableSet_incidentLiveSet
  have hNorm : ‖y‖ = ‖v‖ := (T.decode R t).norm_map v
  change ‖y - W y‖^2 = _
  rw [hMass, ← hNorm]
  nlinarith only [hPyth]

/-- An inverse-power live-label deficit gives the corresponding nonlive
norm bound with half the order. -/
theorem incident_nonlive_error_le (T : TerminalDecoder a) (R t : ℝ) (hR : 0 < R)
    (v : x.H.E) (m : ℕ)
    (hMass : ‖v‖^2 - (B.Y.μ t v).real incidentLiveSet ≤ (R^(2*m))⁻¹) :
    ‖T.decode R t v - T.live (T.decode R t v)‖ ≤ (R^m)⁻¹ := by
  have hSq := (incident_nonlive_error_sq T R t v).trans_le hMass
  have hPow : ((R^m)⁻¹)^2 = (R^(2*m))⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm m 2]
  rw [← hPow] at hSq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).1 hSq


/-- The transfer test already controls the omitted working component, and
the live label mass controls the omitted decoder component. This leaves
only the reapplied norm comparison in the recovery test. -/
theorem returnChart_recovers_of_transfer_and_live_mass {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 4 ≤ R) (v : x.H.E) (m : ℕ)
    (hTransfer : a.released.transfers R hR t v (2*(m+1)))
    (hMass : ‖v‖^2 - (B.Y.μ t v).real incidentLiveSet ≤ (R^(2*(m+1)))⁻¹)
    (hReapply :
      let P := a.released.placement R
      let stopped := f.stopped.symm v
      let returned := T.decode R t v
      let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
      let U := a.released.whole R hR t true
      ‖U (C.pre returned) - out‖ ≤ (R^(m+1))⁻¹) :
    C.recovers hR v m :=
  returnChart_recovers_of_next_order C hR hLarge v m
    ⟨hReapply, incident_nonlive_error_le T R t hR v (m+1) hMass,
      working_error_le_of_transfers a R hR t v (m+1) hTransfer⟩

end QG.Scalar.Barriers
