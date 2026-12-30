import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShear

/-! The ordered mixed pair as an incident wave with a Lebesgue spectator. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private SplitPlane incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private pairSpinLp pairSpinLp_ae pairMomenta_symm_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private pairMomenta from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private physicalUnit_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates

variable {H : Hilbert}

/-- The ordered tensor-first incident coordinate has norm at most the
norm of the original shear-pair vector, before the Wick factor. -/
theorem rareReturn_ordered_physicalShearInput_norm (S : Sectors H) (b : H.E)
    (i j : Axis) : ‖pairSpinLp S i j b‖ ≤ ‖b‖ := by
  rw [show ‖pairSpinLp S i j b‖ = ‖spinCoord S 2 ![tt i j,sc] b‖ from
    (Lp.compMeasurePreservingₗᵢ ℂ _ pairMomenta_symm_preserving).norm_map _]
  exact le_of_sq_le_sq (le_hasSum (S.coordinate_sum b) ⟨2,![tt i j,sc]⟩ (fun _ _ => sq_nonneg _))
    (norm_nonneg _)

/-- The same two-leg ceiling holds on the input measure used by the
two-to-three tensor-daughter operators. -/
theorem rareReturn_ordered_physicalShearInput_support (S : Sectors H) (c : Constants)
    (cut : ShearCut) {L r M : ℝ} (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ M)
    {f : Amp} (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)
    {b : H.E} (hb : S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f)
    (i j : Axis) :
    let R := 2*(1+M)*rareReturn_annularLog r L
    ∀ᵐ x ∂incidentMeasure (volume : Measure Space3),
      pairSpinLp S i j b x ≠ 0 → ‖x.1‖ ≤ R/L ∧ ‖x.2‖ ≤ R/L := by
  intro R
  let U := (physicalUnit_preserving (α := SplitPlane)).quasiMeasurePreserving
  have hs := U.ae (rareReturn_ordered_physicalShear_support S c cut hL hr hM hf hb i j)
  have hg := U.ae (rareReturn_ordered_physicalPairCoord_ae S i j b)
  have he := U.ae (Lp.coeFn_smul (Real.sqrt 2 : ℂ) (rareReturn_ordered_physicalPairCoord S i j b))
  have hp := pairSpinLp_ae S i j b
  have hvol : (volume : Measure SplitPlane) = incidentMeasure (volume : Measure Space3) :=
    Measure.volume_eq_prod Space3 Space3
  have hm : ae (incidentMeasure (volume : Measure Space3)) ≤ ae (volume : Measure SplitPlane) :=
    le_of_eq (congrArg ae hvol.symm)
  filter_upwards [hs.filter_mono hm, hg.filter_mono hm, he.filter_mono hm, hp]
    with z hz hcoord hsmul hpair hn
  apply hz
  change rareReturn_ordered_physicalShearCoord S b i j (z,()) ≠ 0
  change rareReturn_ordered_physicalShearCoord S b i j (z,()) =
    (Real.sqrt 2 : ℂ) * rareReturn_ordered_physicalPairCoord S i j b (z,()) at hsmul
  change rareReturn_ordered_physicalPairCoord S i j b (z,()) =
    S.wave 2 b ![z.1,z.2] ![tt i j,sc] at hcoord
  change pairSpinLp S i j b z = S.wave 2 b ![z.1,z.2] ![tt i j,sc] at hpair
  rw [hsmul, hcoord, ← hpair]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne') hn

end QG.Scalar.Fields
