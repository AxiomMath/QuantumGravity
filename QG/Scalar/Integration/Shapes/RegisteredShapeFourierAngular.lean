import QG.Scalar.Integration.Shapes.RegisteredShapeFourier
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

/-! The recoil Fourier transform commutes with the residual sign and proper
rest rotation in the original product measure. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (RecoilTransform)
open QG.Scalar.Binding

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private recoil_action recoilTurn recoilTurn_preserving jointTurn
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions
open private inverseRotation rotMatrix rotFrame_preserving
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation

set_option autoImplicit false

variable {c : Constants} (x : Realized c) (μ : Measure Mat3) (T : RecoilTransform x.H)
  {U V : Signal x μ}

private theorem frameFourier_action (D : Op x.H)
    (gMap : Mat3 → Mat3) (kMap : Space3 ≃ₗᵢ[ℝ] Space3)
    (hg : MeasurePreserving gMap μ μ)
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four),
      V q = D (U (gMap q.1, recoilTurn kMap q.2))) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four),
      frameFourier x μ T V q = D (frameFourier x μ T U (gMap q.1, recoilTurn kMap q.2)) := by
  let hk := (recoilTurn_preserving kMap).quasiMeasurePreserving
  let left := frameFourier x μ T V
  let right (q : Mat3 × Four) := D (frameFourier x μ T U (gMap q.1, recoilTurn kMap q.2))
  let : MeasurableSpace x.H.E := borel x.H.E
  let : BorelSpace x.H.E := ⟨rfl⟩
  have hLeft : Measurable (⇑left) := (Lp.stronglyMeasurable left).measurable
  have hRight : Measurable right := D.continuous.measurable.comp
    ((Lp.stronglyMeasurable (frameFourier x μ T U)).measurable.comp
      ((hg.measurable.comp measurable_fst).prodMk (hk.measurable.comp measurable_snd)))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hLeft hRight)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod h, frameFourier_section x μ T V,
    hg.quasiMeasurePreserving.ae (frameFourier_section x μ T U)] with g hInput hV hU
  obtain ⟨v, hv, hvFourier⟩ := hV
  obtain ⟨u, hu, huFourier⟩ := hU
  have hSections : ∀ᵐ q : Four ∂volume, v q = D (u (recoilTurn kMap q)) := by
    filter_upwards [hInput, hv, hk.ae hu] with q hq hvq huq
    exact hvq.trans (hq.trans (congrArg D huq.symm))
  filter_upwards [hvFourier, recoil_action T D kMap hSections, hk.ae huFourier]
    with q hvq hq huq
  exact hvq.trans (hq.trans (congrArg D huq.symm))

/-- The frame recoil transform preserves the scalar sign equation. -/
theorem frameFourier_sign
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four),
      V q = x.θ.boundary.symmetry.sign (U q)) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four),
      frameFourier x μ T V q = x.θ.boundary.symmetry.sign (frameFourier x μ T U q) :=
  frameFourier_action x μ T x.θ.boundary.symmetry.sign.toLinearIsometry.toContinuousLinearMap
    id (LinearIsometryEquiv.refl ℝ Space3) (MeasurePreserving.id μ) h

/-- The frame recoil transform preserves the inverse rest rotation equation. -/
theorem frameFourier_rotation (hμ : uniformFrames μ) (L : Lorentz)
    (hL : L.L (1, 0) = (1, 0))
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four),
      V q = x.F.boost L (U (jointTurn (inverseRotation (vacancyLorentzRotation L hL)) q))) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four),
      frameFourier x μ T V q = x.F.boost L
        (frameFourier x μ T U (jointTurn (inverseRotation (vacancyLorentzRotation L hL)) q)) := by
  let I := inverseRotation (vacancyLorentzRotation L hL)
  exact frameFourier_action x μ T (x.F.boost L).toLinearIsometry.toContinuousLinearMap
    (fun g => rotMatrix I * g) I.val (rotFrame_preserving I hμ) h

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
