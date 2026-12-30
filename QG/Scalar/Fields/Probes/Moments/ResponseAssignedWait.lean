import QG.Scalar.Fields.Probes.Moments.ResponseSignedPlacement

/-! The complete assigned factor chain in a signed physical wait. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel

/-- In the final assigned field-to-spectral map the two adjacent particle
    maps cancel. The binding, placement, and later factors keep their
    installed orientations and act on the whole carrier. -/
theorem response_assigned_cut_to_spectral {c : Constants} {x : Realized c}
    (f : Factors x) (h : Assigned x f) :
    x.J.trans x.energyMap =
      ((((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans
        f.placement).trans f.regular).trans f.radial) := by
  rw [h.1, h.2.1]
  ext v
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The actual signed wait in the assigned cut frame applies the complete
    chain, free flight, and then the inverse chain. -/
theorem response_assigned_cut_wait {c : Constants} {x : Realized c}
    (f : Factors x) (h : Assigned x f) (t : ℝ) (v : x.H.E) :
    let U := ((((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans
      f.placement).trans f.regular).trans f.radial)
    x.J.symm (x.wait t (x.J v)) = U.symm (x.F.free t (U v)) := by
  rw [response_cut_wait_spectral, response_assigned_cut_to_spectral f h]

end QG.Scalar.Fields
