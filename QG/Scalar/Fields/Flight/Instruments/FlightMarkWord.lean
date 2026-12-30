import QG.Scalar.Fields.Flight.Instruments.FlightDataRun
import QG.Scalar.Fields.Flight.Instruments.FlightLabLift
import QG.Scalar.Measurements.Stations.Writing.StationBankInvariantEvolution

/-! A measured field observable after the driven prefix and the free tail. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Recognition Witness QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_mark_word {c : Constants} {x : Realized c} (w : Field x) (z : Label)
    (lab : Apparatus x) {K I Y : Hilbert} (J : Split lab.H K Y) (Q : Split x.H I Y)
    (hQ : ∀ X, Q.left.pull X = J.left.pull (lab.split.left.pull X))
    (l b t : ℝ) (U : ℝ → Unitary lab.H lab.H) (X : Op x.H) :
    let E := stationPrefixIdleLift lab.split (entrance w z l)
    let V := (E.trans (U (l*b))).trans (lab.free (l*(t-b)))
    pullOp (flightDataRun w z lab J l 0 U b)
      (Q.left.pull ((QG.Scalar.Laboratory.faceFlight w z l t).pull X)) =
      J.left.pull (pullOp V (lab.split.left.pull X)) := by
  intro E V
  let R (s : ℝ) := stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
  let W := stationPrefixIdleLift lab.split (x.wait (l*(t-b)))
  let B := stationCopyBattery lab l 0 b
  let A := ((R 0).trans (U (l*b))).trans (B.trans (R b)).symm
  have hField (F : Unitary x.H x.H) (u : x.H.E) (v : lab.equipment.E) :
      stationPrefixIdleLift lab.split F (lab.split.pair u v) = lab.split.pair (F u) v := by
    change unitaryOp (stationPrefixIdleLift lab.split F) (lab.split.pair u v) = _
    rw [stationPrefixIdleLift_op, lab.split.first]
    rfl
  have hEquipment (a s : ℝ) (u : x.H.E) (v : lab.equipment.E) :
      stationCopyBattery lab l a s (lab.split.pair u v) =
        lab.split.pair u (lab.A.bounded (forward c.hbar (l*(s-a))) v) := by
    change unitaryOp (stationCopyBattery lab l a s) (lab.split.pair u v) = _
    rw [stationCopyBattery_op, lab.split.second]
    rfl
  have hStart : R 0 = E := by
    have hZero (u : x.H.E) : x.wait 0 u = u := by
      apply (x.wait 0).injective
      simpa only [Realized.wait, zero_add] using x.D.S.wait_add 0 0 u
    have hEntrance : (entrance w z l).trans (x.wait (l*0)) = entrance w z l := by
      apply LinearIsometryEquiv.ext
      intro u
      rw [LinearIsometryEquiv.trans_apply, mul_zero, hZero]
    exact congrArg (stationPrefixIdleLift lab.split) hEntrance
  have hWait (u : x.H.E) : x.wait (l*(t-b)) (x.wait (l*b) u) = x.wait (l*t) u := by
    have hh : x.wait (l*(t-b)) (x.wait (l*b) u) = x.wait (l*(t-b) + l*b) u :=
      x.D.S.wait_add (l*(t-b)) (l*b) u
    rw [hh, show l*(t-b) + l*b = l*t by ring]
  have hClock : (B.trans (R b)).trans W = (R t).trans B := by
    apply unitaryOnTotal (pairTotal lab.split)
    rintro ⟨u, v⟩
    simp only [R, W, B, LinearIsometryEquiv.trans_apply, hField, hEquipment, hWait]
  have hFree : lab.free (l*(t-b)) = W.trans (stationCopyBattery lab l b t) := by
    apply unitaryOnTotal (pairTotal lab.split)
    rintro ⟨u, v⟩
    dsimp only [W]
    rw [lab.action, LinearIsometryEquiv.trans_apply, hField, hEquipment]
  have hWord : (A.trans (R t)).trans B = ((E.trans (U (l*b))).trans W) := by
    apply LinearIsometryEquiv.ext
    intro v
    change ((R t).trans B) ((B.trans (R b)).symm (U (l*b) (R 0 v))) = _
    rw [← hClock]
    change W ((B.trans (R b)) ((B.trans (R b)).symm (U (l*b) (R 0 v)))) =
      W (U (l*b) (E v))
    rw [LinearIsometryEquiv.apply_symm_apply, hStart]
  have hBattery (a s : ℝ) : pullOp (stationCopyBattery lab l a s) (lab.split.left.pull X) =
      lab.split.left.pull X := by
    apply stationPullOp_of_commutes
    rw [stationCopyBattery_op]
    exact Records.split_commute lab.split _ _
  have hTrans (F G : Unitary lab.H lab.H) (Z : Op lab.H) :
      pullOp F (pullOp G Z) = pullOp (F.trans G) Z :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [hQ]
  change pullOp (stationPrefixIdleLift J A)
    (J.left.pull (lab.split.left.pull ((rotation ((entrance w z l).trans (x.wait (l*t)))).pull X))) =
      J.left.pull (pullOp V (lab.split.left.pull X))
  rw [flight_idle_pull, rotationPull, ← flight_idle_pull lab.split]
  apply congrArg J.left.pull
  change pullOp A (pullOp (R t) (lab.split.left.pull X)) = pullOp V (lab.split.left.pull X)
  rw [hTrans A (R t)]
  calc
    _ = pullOp ((A.trans (R t)).trans B) (lab.split.left.pull X) := by
      rw [← hTrans (A.trans (R t)) B, hBattery 0 b]
    _ = pullOp ((E.trans (U (l*b))).trans W) (lab.split.left.pull X) := by rw [hWord]
    _ = _ := by
      dsimp only [V]
      rw [hFree, LinearIsometryEquiv.trans_assoc (E.trans (U (l*b))) W,
        ← hTrans ((E.trans (U (l*b))).trans W) (stationCopyBattery lab l b t), hBattery b t]

end QG.Scalar.Fields
