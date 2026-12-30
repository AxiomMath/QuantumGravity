import QG.Scalar.Scattering.UpperClock.Operators.FieldPhysicalThreshold
import QG.Scalar.Scattering.UpperClock.Operators.FieldInstalledPolar
import QG.Scalar.Scattering.AnnularFrames.FieldAfterFit

/-! One actual fitted map transports every split column at both ends. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock LogMass

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}

set_option maxHeartbeats 700000 in
/-- Choose the polar threshold after the two trial decisions. On this
same fit the finite-count estimate and the split and radial output
estimates hold simultaneously for both signs. -/
theorem exists_fieldComparisonFit (d : Design c M)
    (C : CellReserve.Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres)
    (A : CellRegion.Data x d.windows C.a C.trialPower) (E : Spectral x.H Four)
    (hcell : ∀ j out, FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedCell E M j))
    (hany : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ F : Fit d (physicalReserveData x C ϑ hres),
      F.region = A ∧ F.flat = E ∧ PhysicalFittedMatch F α ∧ FittedCountBound F) :
    let V := physicalReserveData x C ϑ hres
    ∃ α ∈ Ioo (1/3 : ℝ) (2/3), ∃ F : Fit d V,
      F.region = A ∧ F.flat = E ∧ PhysicalFittedMatch F α ∧ FittedCountBound F ∧
        ∀ out, FieldAction out (fieldFamilies x) (fieldFittedTarget V) (unitaryOp F.map) := by
  intro V
  obtain ⟨α,hα,F,hA,hE,hmatch,hcount,hpolar⟩ :=
    exists_fieldPhysicalThreshold (d := d) (V := V) A E hcell hany
  have ha : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1/3).trans hα.1, hα.2.trans (by norm_num)⟩
  refine ⟨α,hα,F,hA,hE,hmatch,hcount,fun out => ?_⟩
  apply fieldFittedSum F hmatch.toFittedClassMatch hmatch.carrier
  intro j m hj hm
  obtain ⟨hT,hU,hB⟩ := hpolar j m
  exact fieldInstalledPolar x d C ϑ hres F.region F.flat j m hj hm ha _
    (hmatch.polar j m hj hm) hT hU out (hB out)

end QG.Scalar.Scattering
