import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

/-! Identify the frame measures used by the raw and installed openings. -/

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH

set_option autoImplicit false

/-- Both uniform frame laws are the pushforward of the same normalized Haar probability. -/
theorem uniformFrames_unique {μ ν : Measure Mat3}
    (hμ : uniformFrames μ) (hν : uniformFrames ν) : μ = ν :=
  (QG.Scalar.Microscopic.partnerUniformFrames_eq_map hμ).trans (QG.Scalar.Microscopic.partnerUniformFrames_eq_map hν).symm

end QG.Scalar.Integration
