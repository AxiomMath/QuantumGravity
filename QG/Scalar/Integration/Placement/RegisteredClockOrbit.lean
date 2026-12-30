import QG.Scalar.Integration.Choices
import QG.Scalar.BlackHoles.Microscopic.Emission.InstalledOrbit
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection

/-! The full late clock sum on the paired registered cuts. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null Witness Boson QG.Approximation

private theorem placedClockOrbit {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {barrier : Barrier} {B : Canonical.BH.System w f J barrier}
    {radius : Radius} {cal : Body.Calibration radius} {Y : Body.Assignment f cal}
    {T : Canonical.BH.IdleLaw.Table B} (D : Canonical.BH.IdleLaw.Placement Y T)
    (A : Canonical.BH.Occupation B) (i : Bool) {R : ℝ} (hR : A.first ≤ R) (t : ℝ) (v : Letters.E)
    (a b z : x.H.E) (ha : f.stopped a = Canonical.BH.IdleLaw.actualAt A i hR t v)
    (hb : b = D.oldImage.image a) (hz : x.J.symm (f.stopped b) = z) :
    HasSum (fun j => Canonical.BH.IdleLaw.component D A i hR j t v) z ∧
      ‖Canonical.BH.IdleLaw.actualAt A i hR t v - x.J z‖ = ‖a - b‖ := by
  let u := Canonical.BH.IdleLaw.actualAt A i hR t v
  have hu : ScalarModel.BH.IdleLaw.lateInput f u = f.occupied a := by
    apply f.occupied.symm.injective
    apply f.stopped.injective
    rw [QG.Scalar.Microscopic.stopped_occupied_inverse, f.occupied.symm_apply_apply, ha]
  have hProj : HasSum (fun j => Canonical.BH.IdleLaw.late D A i hR j t v) (f.occupied b) := by
    change HasSum (fun j => D.Q j (ScalarModel.BH.IdleLaw.lateInput f u)) (f.occupied b)
    simpa only [hu, f.occupied.symm_apply_apply, hb] using
      D.oldImage.original (ScalarModel.BH.IdleLaw.lateInput f u)
  have hTarget : x.J.symm (f.stopped (f.occupied.symm (f.occupied b))) = z := by
    rw [f.occupied.symm_apply_apply, hz]
  have hSum := QG.Scalar.Microscopic.installed_orbit_components D A i hR t v hProj
  have hRemainder := (QG.Scalar.Microscopic.installed_component_sum D hProj).2
  rw [hTarget] at hSum hRemainder
  rw [hu] at hRemainder
  refine ⟨hSum, hRemainder.trans ?_⟩
  simpa only [dist_eq_norm] using f.occupied.dist_map a b

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)

private theorem registeredStopped_apply (v : completedHilbert.E) :
    ((stoppedCut F q s).J v : completedHilbert.E) = (registeredFactors F p o).stopped v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hStopped, _⟩ := registerPair F p q o s
  let y := stoppedCut F q s
  let f := registeredFactors F p o
  have hFirst : (f.stopped.symm (y.J v) : completedHilbert.E) = y.J.symm (y.J v) :=
    (hStopped (y.J v)).symm
  have hSecond : (y.J.symm (y.J v) : completedHilbert.E) = v := y.J.symm_apply_apply v
  have hThird : (f.stopped.symm (f.stopped v) : completedHilbert.E) = v := f.stopped.symm_apply_apply v
  exact f.stopped.symm.injective (hFirst.trans (hSecond.trans hThird.symm))

/-- The actual field maps give the same relative map on every stopped input.
It applies occupation and clock rotation, followed by inverse occupation and
inverse emission. -/
theorem registeredStoppedToFinal (v : completedHilbert.E) :
    let x := finalCut F p o
    let y := stoppedCut F q s
    let f := registeredFactors F p o
    (x.J.symm (y.J v) : completedHilbert.E) = F.relative.map v ∧
      F.relative.map v = f.emission.symm (f.occupied.symm (f.clockRotation (f.occupied v))) := by
  intro x y f
  obtain ⟨hAssigned, _, _, _, _, _, _, _, _, _, _, _, hRelative⟩ := registerPair F p q o s
  have hJ : x.J = f.finalMap := hAssigned.2.2.2.1
  have hPost : (x.J.symm (f.stopped v) : completedHilbert.E) = F.relative.map v := by
    rw [hJ]
    exact hRelative v
  have hOrder : (x.J.symm (f.stopped v) : completedHilbert.E) =
      f.emission.symm (f.occupied.symm (f.clockRotation (f.occupied v))) := QG.Scalar.Microscopic.stopped_to_final hJ v
  exact ⟨(congrArg (fun z : completedHilbert.E => (x.J.symm z : completedHilbert.E))
    (registeredStopped_apply F p q o s v)).trans hPost, hPost.symm.trans hOrder⟩

variable {C : RegisteredCollapseChoices F p o}

section Placement

variable {radius : Radius} {cal : Body.Calibration radius}
    {M : Body.Assignment (registeredFactors F p o) cal}
    {T : Canonical.BH.IdleLaw.Table C.collapse}

/-- The installed placement uses the canonical late projection on the full
high-clock block. -/
theorem registeredLateProjection_eqOnPlacement (D : Canonical.BH.IdleLaw.Placement M T) (j : ℕ) :
    D.Q j = QG.Scalar.Microscopic.lateProjection C.collapse.clock j := by
  ext v
  exact (D.fullLate j v).trans (QG.Scalar.Microscopic.lateProjection_apply C.collapse.clock j v).symm

/-- The full family of late projections sums strongly to the installed old
image, transported into the occupied coordinates. -/
theorem registeredLateProjection_hasSumOnPlacement (D : Canonical.BH.IdleLaw.Placement M T) (v : completedHilbert.E) :
    let f := registeredFactors F p o
    HasSum (fun j => QG.Scalar.Microscopic.lateProjection C.collapse.clock j v)
      (f.occupied (D.oldImage.image (f.occupied.symm v))) := by
  simpa only [← registeredLateProjection_eqOnPlacement F p o D] using D.oldImage.original v

/-- On the actual occupied input, the installed two-component sum is the
relative image of the projected stopped coordinate. Its norm remainder is
exactly the piece omitted by the old-image projection. -/
theorem registeredClockOrbitOnPlacement (D : Canonical.BH.IdleLaw.Placement M T) (i : Bool) {R : ℝ} (hR : C.A.first ≤ R)
    (t : ℝ) (v : Letters.E) :
    let x := finalCut F p o
    let y := stoppedCut F q s
    let u : completedHilbert.E := Canonical.BH.IdleLaw.actualAt C.A i hR t v
    let a : completedHilbert.E := y.J.symm u
    let b : completedHilbert.E := D.oldImage.image a
    HasSum (fun j => Canonical.BH.IdleLaw.component D C.A i hR j t v)
        (F.relative.map b) ∧
      ‖Sub.sub u (x.J (F.relative.map b))‖ = ‖a - b‖ := by
  intro x y u a b
  let f := registeredFactors F p o
  have hStopped (z : completedHilbert.E) : (y.J z : completedHilbert.E) = f.stopped z :=
    registeredStopped_apply F p q o s z
  have hReturn : (y.J a : completedHilbert.E) = u := y.J.apply_symm_apply u
  have ha : (f.stopped a : completedHilbert.E) = u := (hStopped a).symm.trans hReturn
  have hz : (x.J.symm (f.stopped b) : completedHilbert.E) = F.relative.map b :=
    (congrArg (fun z : completedHilbert.E => (x.J.symm z : completedHilbert.E)) (hStopped b).symm).trans
      (registeredStoppedToFinal F p q o s b).1
  exact placedClockOrbit D C.A i hR t v a b (F.relative.map b) ha rfl hz

end Placement

theorem registeredLateProjection_eq (D : InstalledChoices C) (j : ℕ) :
    D.placement.Q j = QG.Scalar.Microscopic.lateProjection C.collapse.clock j :=
  registeredLateProjection_eqOnPlacement F p o D.placement j

theorem registeredLateProjection_hasSum (D : InstalledChoices C) (v : completedHilbert.E) :
    let f := registeredFactors F p o
    HasSum (fun j => QG.Scalar.Microscopic.lateProjection C.collapse.clock j v)
      (f.occupied (D.placement.oldImage.image (f.occupied.symm v))) :=
  registeredLateProjection_hasSumOnPlacement F p o D.placement v

theorem registeredClockOrbit (D : InstalledChoices C) (i : Bool) {R : ℝ} (hR : C.A.first ≤ R)
    (t : ℝ) (v : Letters.E) :
    let x := finalCut F p o
    let y := stoppedCut F q s
    let u : completedHilbert.E := Canonical.BH.IdleLaw.actualAt C.A i hR t v
    let a : completedHilbert.E := y.J.symm u
    let b : completedHilbert.E := D.placement.oldImage.image a
    HasSum (fun j => Canonical.BH.IdleLaw.component D.placement C.A i hR j t v)
        (F.relative.map b) ∧
      ‖Sub.sub u (x.J (F.relative.map b))‖ = ‖a - b‖ :=
  registeredClockOrbitOnPlacement F p q o s D.placement i hR t v

end QG.Scalar.Integration
