import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPhysicalPlane

/-! Joint integrability of the Cartesian contact kernel, including spectators. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

abbrev RegularWickShellCoordinates (m : ℕ) := Modes m × (Space3 × RegularPairFibre)

def relativeEntry_wickShellMeasure (m : ℕ) : Measure (RegularWickShellCoordinates m) :=
  (dm m).prod (volume.prod regularPairFibreMeasure)

instance (m : ℕ) : SigmaFinite (relativeEntry_wickShellMeasure m) := by
  unfold relativeEntry_wickShellMeasure
  infer_instance

private def wickShellPairChart (m : ℕ) : RegularWickShellCoordinates m ≃ᵐ Modes 2 × Modes m :=
  MeasurableEquiv.prodComm.trans (regularPairChart.prodCongr (MeasurableEquiv.refl _))

private theorem wickShellPairChart_preserving (m : ℕ) :
    MeasurePreserving (wickShellPairChart m) (relativeEntry_wickShellMeasure m) ((dm 2).prod (dm m)) :=
  (regularPairChart_preserving.prod (MeasurePreserving.id (dm m))).comp Measure.measurePreserving_swap

private def wickShellFibreChart (m : ℕ) : RegularWickShellCoordinates m ≃ᵐ
    (Modes m × Space3) × RegularPairFibre := MeasurableEquiv.prodAssoc.symm

private theorem wickShellFibreChart_preserving (m : ℕ) :
    MeasurePreserving (wickShellFibreChart m) (relativeEntry_wickShellMeasure m)
      (((dm m).prod volume).prod regularPairFibreMeasure) :=
  (measurePreserving_prodAssoc (dm m) (volume : Measure Space3) regularPairFibreMeasure).symm _

/-- The contact matrix element before integration on the Cartesian plane. -/
def relativeEntry_wickShellKernel {m : ℕ} (f g h : Amp) (u : Sector (2+m))
    (v : Sector (1+m)) (p : RegularWickShellCoordinates m) : ℂ :=
  conj (regularPairProbe f g (regularPairChart p.2) * raw u (regularPairChart p.2) p.1) *
    relativeEntry_wickSingleProfile h v (p.1,p.2.1)

end QG.Scalar.Fields
