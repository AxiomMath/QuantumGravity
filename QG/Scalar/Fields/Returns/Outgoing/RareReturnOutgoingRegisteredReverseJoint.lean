import QG.Scalar.Integration.Placement.RegisteredProductOrders

/-! The reverse joint graph of the literal pre-radial registration. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral QG.Approximation

variable {c : Constants}

/-- The two-sided registered joint graphs supply the reverse graph on the
exact six maps, with the inverse clock rotation in the forward word. -/
theorem rareReturn_registered_pre_radial_reverse_joint
    (F : FactorFamily (elementaryBoundary c)) (hF : QG.Scalar.Integration.RegisteredProductOrders F)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :
      let x := QG.Scalar.Integration.finalCut F plan o
      let factors := QG.Scalar.Integration.registeredFactors F plan o
      let V := (((((factors.emission.trans factors.occupied).trans
        factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
      Canonical.DS.jointPowers x.F V.symm := by
  intro x factors V
  have he := hF.numbers F.emission.map (by simp)
  have ho := hF.numbers F.occupied.map (by simp)
  have hr := hF.numbers F.clockRotation.map (by simp)
  have hb := hF.numbers F.binding.map (by simp)
  have hp := hF.numbers F.placement.map (by simp)
  have hz := hF.numbers F.regular.map (by simp)
  exact (((((he.compose ho).compose hr.inverse).compose hb).compose hp).compose hz).2

end QG.Scalar.Fields
