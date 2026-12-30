import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorRegularProduct
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleGeometry
import QG.Scalar.Scattering.AnnularFrames.CellAnnularWindowIntertwiner

/-! Orthogonal real regular classes with two physical scalar spectators. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding

open private halfTurn_sq from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpinChart

local instance : MeasurableSpace Component := ⊤
local instance : MeasurableSingletonClass Component := ⟨fun _ => trivial⟩
local instance : IsFiniteMeasure tripleLabelMeasure :=
  ⟨tripleLabelMeasure_univ.trans_lt (by norm_num)⟩

private abbrev scalarPair : Spins 2 × Spins 3 := (fun _ => sc, fun _ => sc)

private def scalarMultiplicityWindow (b : Bool) (s : Set (sortedTriplePieceLengths b)) :
    Set (OrderedTripleTwoSpectatorMultiplicity b) :=
  (orderedTripleTwoSpectatorWindow ×ˢ (s ×ˢ univ)) ×ˢ {scalarPair}

private theorem measurableSet_scalarMultiplicityWindow (b : Bool)
    {s : Set (sortedTriplePieceLengths b)} (hs : MeasurableSet s) :
    MeasurableSet (scalarMultiplicityWindow b s) :=
  (isOpen_orderedTripleTwoSpectatorWindow.measurableSet.prod (hs.prod MeasurableSet.univ)).prod
    (measurableSet_singleton _)

private theorem scalarMultiplicityWindow_pos (b : Bool)
    {s : Set (sortedTriplePieceLengths b)} (hs : 0 < sortedTriplePieceLengthMeasure b s) :
    0 < orderedTripleTwoSpectatorMultiplicityMeasure b (scalarMultiplicityWindow b s) := by
  rw [scalarMultiplicityWindow, orderedTripleTwoSpectatorMultiplicityMeasure, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, tripleLabelMeasure_univ,
    ← singleton_prod_singleton, Measure.prod_prod]
  simp only [Measure.count_singleton, mul_one]
  exact pos_iff_ne_zero.mpr (mul_ne_zero orderedTripleTwoSpectatorWindow_pos.ne'
    (mul_ne_zero hs.ne' (by norm_num)))

private abbrev μmult (b : Bool) := orderedTripleTwoSpectatorMultiplicityMeasure b

private def rawScalarWindow (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) : Lp ℂ 2 (μmult b) :=
  indicatorConstLp 2 (measurableSet_scalarMultiplicityWindow b hs) (measure_ne_top _ _) 1

private theorem rawScalarWindow_norm_pos (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    0 < ‖rawScalarWindow b hs‖ := by
  have hm : 0 < (μmult b).real (scalarMultiplicityWindow b s) :=
    ENNReal.toReal_pos (scalarMultiplicityWindow_pos b hp).ne' (measure_ne_top _ _)
  rw [rawScalarWindow, norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
  positivity

private def unitScalarWindow (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) : Lp ℂ 2 (μmult b) :=
  ((‖rawScalarWindow b hs‖⁻¹ : ℝ) : ℂ) • rawScalarWindow b hs

private theorem unitScalarWindow_norm (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    ‖unitScalarWindow b hs‖ = 1 := by
  have hn := rawScalarWindow_norm_pos b hs hp
  rw [unitScalarWindow, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']

private def scalarWindowValue (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) : OrderedTripleTwoSpectatorMultiplicity b → ℂ :=
  (scalarMultiplicityWindow b s).indicator (fun _ => ((‖rawScalarWindow b hs‖⁻¹ : ℝ) : ℂ))

private theorem ae_unitScalarWindow (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) :
    ⇑(unitScalarWindow b hs) =ᵐ[μmult b] scalarWindowValue b hs := by
  filter_upwards [Lp.coeFn_smul ((‖rawScalarWindow b hs‖⁻¹ : ℝ) : ℂ) (rawScalarWindow b hs),
    indicatorConstLp_coeFn (hs := measurableSet_scalarMultiplicityWindow b hs)
      (hμs := measure_ne_top (μmult b) (scalarMultiplicityWindow b s)) (p := 2) (c := (1 : ℂ))]
    with z h₁ h₂
  change (((‖rawScalarWindow b hs‖⁻¹ : ℝ) : ℂ) • rawScalarWindow b hs) z = scalarWindowValue b hs z
  rw [h₁, Pi.smul_apply, show rawScalarWindow b hs z = _ from h₂]
  by_cases hz : z ∈ scalarMultiplicityWindow b s <;>
    simp [scalarWindowValue, hz, smul_eq_mul]

private def multiplicityRegularCopy (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    RotationWaves ℂ →ₗᵢ[ℂ] Lp ℂ 2 (vacancySO3Haar.prod (μmult b)) :=
  (regularScalarProductEmbedding (unitScalarWindow b hs) (unitScalarWindow_norm b hs hp)).comp
    (regularReversalPhase vacancyFrameHalfTurn halfTurn_sq).toLinearIsometry

private theorem ae_multiplicityRegularCopy (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) (f : RotationWaves ℂ) :
    ⇑(multiplicityRegularCopy b hs hp f) =ᵐ[vacancySO3Haar.prod (μmult b)] fun z =>
      regularReversalPhase vacancyFrameHalfTurn halfTurn_sq f z.1 * scalarWindowValue b hs z.2 := by
  let w := regularReversalPhase vacancyFrameHalfTurn halfTurn_sq f
  filter_upwards [ae_regularScalarProductEmbedding (unitScalarWindow b hs)
    (unitScalarWindow_norm b hs hp) w, Measure.quasiMeasurePreserving_snd.ae (ae_unitScalarWindow b hs)]
    with z h₁ h₂
  change regularScalarProductEmbedding (unitScalarWindow b hs) (unitScalarWindow_norm b hs hp) w z =
    w z.1 * scalarWindowValue b hs z.2
  rw [h₁, h₂]

/-- A regular class in the original physical cut and its original full spin count. -/
def orderedTripleTwoSpectatorRegularCopy (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    RotationWaves ℂ →ₗᵢ[ℂ] Lp ℂ 2 (orderedTripleCutSpinMeasure b 2 (1,0)) :=
  (orderedTripleOccupationSpinLpEquiv b 2 (1,0)).symm.toLinearIsometry.comp
    ((Lp.compMeasurePreservingₗᵢ ℂ _ (orderedTripleTwoSpectatorProductChart_measurePreserving b)).comp
      (multiplicityRegularCopy b hs hp))

private theorem multiplicityRegularCopy_orthogonal (b : Bool)
    {s t : Set (sortedTriplePieceLengths b)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hps : 0 < sortedTriplePieceLengthMeasure b s) (hpt : 0 < sortedTriplePieceLengthMeasure b t)
    (hdisj : Disjoint s t) (f g : RotationWaves ℂ) :
    ⟪multiplicityRegularCopy b hs hps f, multiplicityRegularCopy b ht hpt g⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_multiplicityRegularCopy b hs hps f, ae_multiplicityRegularCopy b ht hpt g]
    with z hf hg
  rw [hf, hg]
  by_cases hm : z.2 ∈ scalarMultiplicityWindow b s
  · have hn : z.2 ∉ scalarMultiplicityWindow b t := fun hn =>
      (Set.disjoint_left.mp hdisj) hm.1.2.1 hn.1.2.1
    simp [scalarWindowValue, hn]
  · simp [scalarWindowValue, hm]

theorem exists_orderedTripleTwoSpectatorRegularCopies (b : Bool) :
    ∃ F : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] Lp ℂ 2 (orderedTripleCutSpinMeasure b 2 (1,0)),
      OrthogonalFamily ℂ (fun _ : ℕ => RotationWaves ℂ) F := by
  obtain ⟨s, hs, hp, hd⟩ := exists_sortedTripleLength_windows b
  let I := (orderedTripleOccupationSpinLpEquiv b 2 (1,0)).symm.toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (orderedTripleTwoSpectatorProductChart_measurePreserving b))
  let F (n : ℕ) := orderedTripleTwoSpectatorRegularCopy b (hs n) (hp n)
  refine ⟨F, ?_⟩
  intro i j hij x y
  change ⟪I (multiplicityRegularCopy b (hs i) (hp i) x),
    I (multiplicityRegularCopy b (hs j) (hp j) y)⟫_ℂ = 0
  rw [I.inner_map_map]
  exact multiplicityRegularCopy_orthogonal b _ _ _ _ (hd hij) x y

end QG.Scalar.Scattering.AnnularFrame
