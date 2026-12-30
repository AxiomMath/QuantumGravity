import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMerge
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialPairs

/-! The actual laboratory shear opening supplies the occupied mixed-pair
coordinates with both momentum bounds on the unchanged Lebesgue measure. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private SplitPlane splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private physicalPair physicalPair_preserving physicalUnitEquiv physicalUnit_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates
open private incident_pair_ae from QG.Scalar.Fields.Returns.Gap.RareReturnGapAnnular
open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

variable {H : Hilbert}

theorem rareReturn_ordered_physicalShearCoord_kernel (S : Sectors H) (c : Constants)
    (cut : ShearCut) (f : Amp) {b : H.E}
    (hb : S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f)
    (i j : Axis) :
    rareReturn_ordered_physicalShearCoord S b i j =ᵐ[splitMeasure spectator] fun z =>
      rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f z.1 i j := by
  have hf := rareReturn_ordered_physicalPairCoord_ae S i j b
  have hw := (physicalPair_preserving.symm physicalPair).quasiMeasurePreserving.ae_eq_comp hb
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℂ) (rareReturn_ordered_physicalPairCoord S i j b),
    hf, hw] with z h hz hwz
  have hz' := congrFun hwz ![tt i j,sc]
  change S.wave 2 b ![z.1.1,z.1.2] ![tt i j,sc] =
      rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f z.1 i j / (Real.sqrt 2 : ℂ) at hz'
  change ((Real.sqrt 2 : ℂ) • rareReturn_ordered_physicalPairCoord S i j b :
    Lp ℂ 2 (splitMeasure spectator)) z = _
  have hroot : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  rw [h, Pi.smul_apply, smul_eq_mul, hz, hz', mul_div_left_comm, div_self hroot, mul_one]

/-- Every physical shear-pair component has the same two-leg logarithmic
ceiling, so both the split input and its spectator satisfy the required
hypotheses of the upward shell estimates. -/
theorem rareReturn_ordered_physicalShear_support (S : Sectors H) (c : Constants) (cut : ShearCut)
    {L r M : ℝ} (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ M) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)
    {b : H.E}
    (hb : S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f)
    (i j : Axis) :
    let R := 2*(1+M)*rareReturn_annularLog r L
    ∀ᵐ z ∂splitMeasure spectator, rareReturn_ordered_physicalShearCoord S b i j z ≠ 0 →
      ‖z.1.1‖ ≤ R/L ∧ ‖z.1.2‖ ≤ R/L := by
  intro R
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hf
  have hs : ∀ᵐ z : SplitPlane ∂volume,
      rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f z i j ≠ 0 →
        ‖z.1‖ ≤ R/L ∧ ‖z.2‖ ≤ R/L := by
    filter_upwards [incident_pair_ae hf, incident_pair_ae hneg] with z h₁ h₂ hK
    have hcut : rareShearFilter cut 1 z ≠ 0 := fun h => hK (by simp [rareReturn_openingPairKernel, h])
    have hleg : r/L ≤ ‖planeTriple z 2‖ ∧ ‖planeTriple z 2‖ ≤ M/L := by
      rw [show planeTriple z 2 = -(z.1+z.2) by change -z.1-z.2 = _; abel]
      by_cases hp : f (z.1+z.2) sc = 0
      · apply h₂
        intro hz
        apply hK
        have hsum : -z.2 + -z.1 = -(z.1+z.2) := by abel
        have hz' : f (-z.2 + -z.1) sc = 0 := (congrArg (fun p => f p sc) hsum).trans hz
        simp [rareReturn_openingPairKernel, hp, hz']
      · simpa only [norm_neg] using h₁ hp
    have hw : cut.weight (planeTriple z) ≠ 0 := by simpa [rareShearFilter] using hcut
    exact ⟨(rareReturn_cutoff_annular_scale cut hr hM hL (planeTriple z) hw 2 hleg 0).2,
      (rareReturn_cutoff_annular_scale cut hr hM hL (planeTriple z) hw 2 hleg 1).2⟩
  have hmp := (physicalUnit_preserving (α := SplitPlane)).symm (physicalUnitEquiv SplitPlane)
  filter_upwards [rareReturn_ordered_physicalShearCoord_kernel S c cut f hb i j,
    hmp.quasiMeasurePreserving.ae hs] with z hz hs hz'
  change rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f z.1 i j ≠ 0 → _ at hs
  exact hs (hz ▸ hz')

theorem rareReturn_ordered_physicalShearCoord_norm (S : Sectors H) (u : H.E) (i j : Axis) :
    ‖rareReturn_ordered_physicalShearCoord S u i j‖ ≤ Real.sqrt 2 * ‖u‖ := by
  rw [rareReturn_ordered_physicalShearCoord, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [show ‖rareReturn_ordered_physicalPairCoord S i j u‖ = ‖spinCoord S 2 ![tt i j,sc] u‖
    from (Lp.compMeasurePreservingₗᵢ ℂ _ (physicalPair_preserving.symm physicalPair)).norm_map _]
  exact le_of_sq_le_sq (le_hasSum (S.coordinate_sum u) ⟨2,![tt i j,sc]⟩ (fun _ _ => sq_nonneg _))
    (norm_nonneg _)

end QG.Scalar.Fields
