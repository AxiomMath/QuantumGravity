import QG.Canonical.FactorBounds

/-! The right insertion from Volume II’s “One fixed wait” is set to zero angle for both
principal assignments and the cut placement. -/

namespace QG.Canonical.ExtraRotation
open QG.ScalarModel

variable {c : Constants} {x : Realized c}

def zeroRotation (x : Realized c) : Unitary x.H x.H :=
  LinearIsometryEquiv.refl ℂ x.H.E

def finalWith (f : Factors x) (R : Unitary x.H x.H) : Unitary x.H x.H :=
  R.trans f.finalMap

def stoppedWith (f : Factors x) (R : Unitary x.H x.H) : Unitary x.H x.H :=
  R.trans f.stopped

def placementWith (f : Factors x) (R : Unitary x.H x.H) : Unitary x.H x.H :=
  R.trans f.placement

structure Principal (f : Factors x) : Prop where
  placementLow : ∀ v, f.placement (x.F.number.P (Set.Iic 2) v) = x.F.number.P (Set.Iic 2) v
  placementIdentity : placementWith f (zeroRotation x) = f.placement
  finalIdentity : x.J = finalWith f (zeroRotation x)
  stoppedIdentity : stoppedWith f (zeroRotation x) = f.stopped

variable {f : Factors x} {R : Unitary x.H x.H}

theorem Principal.finalAssigned (h : Principal f) : x.J = f.finalMap := by
  ext v
  rw [h.finalIdentity]
  rfl

private theorem fixes_of_trans_eq {A : Unitary x.H x.H} (h : R.trans A = A) (v : x.H.E) :
    R v = v := A.injective (congrArg (fun U : Unitary x.H x.H => U v) h)

theorem Principal.final_forces_identity (h : Principal f) (hR : finalWith f R = x.J)
    (v : x.H.E) : R v = v :=
  fixes_of_trans_eq (hR.trans h.finalAssigned) v

theorem stopped_forces_identity (hR : stoppedWith f R = f.stopped) (v : x.H.E) : R v = v :=
  fixes_of_trans_eq hR v

theorem placement_forces_identity (hR : placementWith f R = f.placement) (v : x.H.E) : R v = v :=
  fixes_of_trans_eq hR v

theorem Principal.stoppedAssigned (h : Principal f) {y : Realized c} {U : Unitary y.H x.H}
    (hy : StoppedComparison x y f U) (v : y.H.E) :
    U (y.J v) = stoppedWith f (zeroRotation x) (U v) := by
  rw [h.stoppedIdentity]
  exact hy.1 v

end QG.Canonical.ExtraRotation
