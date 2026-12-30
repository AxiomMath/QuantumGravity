import QG.Scalar.Measurements.Area.Exterior.Projection

/-! Physical Cartesian support of the original real white frequency mask. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

theorem whiteInfraredCut_screen (β : ℝ) (u : realFrameSpace) :
    whiteScreenInclusion (whiteInfraredCut β u) =
      areaEnclosureScreenMomentum.P (Iic β) (whiteScreenInclusion u) := by
  apply (areaEnclosureScreenCoordinates 0).injective
  apply lp.ext
  funext j
  apply Lp.ext
  have hCut := radialCut_ae β (whiteRadialEquiv u j)
  rw [← whiteInfraredCut_coordinate] at hCut
  have hOrig := whiteRadial_screen u j
  have hProj := whiteRadial_screen (whiteInfraredCut β u) j
  have hMask := areaEnclosureScreenCoordinates_mask 0 (whiteScreenInclusion u)
    (Iic β) measurableSet_Iic j
  filter_upwards [hCut, hOrig, hProj, hMask] with p hc ho hp hm
  rw [hp, hm]
  rw [← whiteRadialEquiv_apply (whiteInfraredCut β u), hc]
  by_cases hb : p.val ≤ β
  · rw [ite_eq_left hb, indicator_of_mem (show p ∈ Subtype.val ⁻¹' Iic β from hb)]
    rw [ho, whiteRadialEquiv_apply]
  · rw [ite_eq_right hb, indicator_of_notMem (show p ∉ Subtype.val ⁻¹' Iic β from hb)]
    simp

/-- The white infrared cutoff is exactly the Cartesian physical momentum
mask, with no change of species, phase, or spectral measure. -/
theorem whiteInfraredCut_frameRep (β : ℝ) (u : realFrameSpace) :
    frameRep (whiteInfraredCut β u) =ᵐ[volume]
      {k : Space3 | ‖k‖ ≤ β}.indicator (frameRep u) := by
  change frameRep (whiteScreenInclusion (whiteInfraredCut β u) : RealFrameAmbient) =ᵐ[volume] _
  rw [whiteInfraredCut_screen, areaEnclosureScreenMomentum_mask _ measurableSet_Iic]
  exact dialScreenMask_rep (continuous_norm.measurable measurableSet_Iic) (whiteScreenInclusion u)

theorem whiteInfraredCut_eq_self_iff_rowSupport (β : ℝ) (u : realFrameSpace) :
    whiteInfraredCut β u = u ↔ ∀ j, ∀ᵐ p ∂areaRadialMeasure, β < p.val → whiteRadialEquiv u j p = 0 := by
  constructor
  · intro h j
    have hRow := radialCut_ae β (whiteRadialEquiv u j)
    rw [← whiteInfraredCut_coordinate, h] at hRow
    filter_upwards [hRow] with p hp hβ
    simpa only [ite_eq_right (not_le_of_gt hβ)] using hp
  · intro h
    apply whiteRadialEquiv.injective
    apply lp.ext
    funext j
    apply Lp.ext
    rw [whiteInfraredCut_coordinate]
    filter_upwards [radialCut_ae β (whiteRadialEquiv u j), h j] with p hp hs
    by_cases hb : p.val ≤ β
    · simpa only [ite_eq_left hb] using hp
    · rw [hp, ite_eq_right hb, hs (lt_of_not_ge hb)]

theorem whiteInfraredCut_eq_self_iff_physicalSupport (β : ℝ) (u : realFrameSpace) :
    whiteInfraredCut β u = u ↔ ∀ᵐ k ∂volume, β < ‖k‖ → frameRep u k = 0 := by
  constructor
  · intro h
    have hMask := whiteInfraredCut_frameRep β u
    rw [h] at hMask
    filter_upwards [hMask] with k hk hβ
    simpa only [indicator_of_notMem (show k ∉ {k : Space3 | ‖k‖ ≤ β} from not_le_of_gt hβ)] using hk
  · intro h
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [whiteInfraredCut_frameRep β u, h] with k hk hs
    by_cases hb : ‖k‖ ≤ β
    · simpa only [indicator_of_mem (show k ∈ {k : Space3 | ‖k‖ ≤ β} from hb)] using hk
    · rw [hk, indicator_of_notMem (show k ∉ {k : Space3 | ‖k‖ ≤ β} from hb), hs (lt_of_not_ge hb)]

/-- Radius support in every normalized row is equivalent to the Cartesian
support statement on the actual white frame. -/
theorem whiteRadial_support_iff_physical (β : ℝ) (u : realFrameSpace) :
    (∀ j, ∀ᵐ p ∂areaRadialMeasure, β < p.val → whiteRadialEquiv u j p = 0) ↔
      ∀ᵐ k ∂volume, β < ‖k‖ → frameRep u k = 0 :=
  (whiteInfraredCut_eq_self_iff_rowSupport β u).symm.trans
    (whiteInfraredCut_eq_self_iff_physicalSupport β u)

end QG.Scalar.Measurements.Area.Exterior
