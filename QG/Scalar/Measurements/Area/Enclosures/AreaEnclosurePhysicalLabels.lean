import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalWhite
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMembership

/-! Master, shaped and cutoff-white labels in the same standard real
Gaussian enlargement of the physical screen. -/

noncomputable section

open Filter MeasureTheory Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null

namespace QG.Scalar.Laboratory

open Enlargement

/-- All three labels belong to the same sum at the same tip date and cutoff.
The Cauchy labels keep the original scalar and two tensor copies. -/
theorem areaEnclosurePhysicalLabels_in_enlargement {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    {a b h : ℝ} (hab : a < b) (hA : I.A = -1+h) (hB : I.B = 2*b+1+h)
    (z : Label) (hQ : SliceSupport z.1 (closedBall 0 a))
    (hP : SliceSupport z.2 (closedBall 0 a))
    (R : ℝ) (u : QG.Boson.realFrameSpace)
    (hu : ∀ᵐ k ∂volume, R < ‖k‖ → QG.Boson.frameRep (u : QG.Boson.RealFrameAmbient) k = 0) :
    let K := screenInterval B (b+h) ⊔ screenWhiteBand R
    areaEnclosureCauchyPoint c.quantum z ∈ K ∧
      areaEnclosureShapePoint hab c.quantum z hQ hP ∈ K ∧
      whiteConfigurationScreen u ∈ K := by
  dsimp only
  have ⟨hm, hs⟩ := areaEnclosureCauchy_both_in_realLogit B hab hA hB z hQ hP
  exact ⟨Submodule.mem_sup_left hm, Submodule.mem_sup_left hs,
    Submodule.mem_sup_right (screenWhiteBand_mem_iff.2 ⟨u,rfl,hu⟩)⟩

end QG.Scalar.Laboratory
