import QG.Scalar.Laboratory.Communication.Probes.FlatAssembly
import QG.Scalar.Laboratory.Communication.Probes.SplitEntry
import QG.Scalar.Laboratory.Communication.Probes.PhysicalSupply
import QG.Scalar.Measurements.Laboratory.MarkedLaboratory
import QG.Scalar.Fields.SplitStress.LabSplitOrdered

/-! The remaining estimate can be supplied in the ordinary cut,
before registration. The experiments below keep a single choice of
patterns, apparatus, timings, shots and stress comparisons. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness Boson Fields Canonical.AppliedStress

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- Apply the ordinary spatial estimates and the four Wick estimates
to the same ordered products at the physical offset. -/
theorem splitSupply_of_wickPrice (hf : Assigned x f) (a : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (hd : Dense (fifth x : Set x.H.E)) (prices : ∀ R, WickPrice a S b R) (R : Smoothing) :
    ∃ B ≥ (0 : ℝ), SplitSupply x R B := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨Y,V,T,hVc,hY,hV,hTc,_,hPair⟩ := labSplitOrdered hf a S b hx
  refine splitSupply_of_entryPrice hf a S b hx Y V T hVc hY hV hTc hPair hd (fun R' => ?_) R
  apply entryPrice_of_flat hf a S b hx Y V T hVc hY hV hTc hPair hd R'
  exact flat_of_entries a S b hF V T hVc hTc hPair R' (prices R')
    (split_entry hf a S b hx Y V T hVc hY hV hTc hPair R')

/-- The laboratory on the prescribed field after placing the announced
lists. The order test is supplied by the marked installation below. -/
theorem laboratory_of_wickPrice (w : Field x) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f)
    (placement : (announceStages w a S b hx hF orders ha).Placement)
    (prices : ∀ R, WickPrice a S b R) :
    Canonical.Laboratory w :=
  laboratory w a S b hx hF orders ha placement
    (splitSupply_of_wickPrice ha a S b hx
      (dense_fifth_of_registeredCutOrders orders S hF) prices smoothing)

/-- Both conclusions at the realization. The prices depend only on the elementary law,
independently of every placement and frame. -/
theorem ElementaryPlan.Installed.laboratory_of_wickPrice
    {P Q : ℕ → JointPrice} {Y : ElementaryPlan c P Q} {r : Registration c}
    (h : Y.Installed r) (prices : ∀ R, WickPrice (lateShear c) completedSectors whiteBasis R) :
    Canonical.Laboratory r.field ∧ ∀ rule, h.placement.experiment.access rule →
      Canonical.NativeLab.Laboratory r.field rule :=
  h.laboratory (splitSupply_of_wickPrice r.assigned (lateShear c) completedSectors whiteBasis rfl
    (dense_fifth_of_registeredCutOrders h.orders completedSectors rfl) prices smoothing)

end QG.Scalar.Measurements.Laboratory
