import QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleInverse
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularWindows
import QG.Scalar.Scattering.AnnularFrames.CellAnnularDiffuseCuts

/-! Nonzero finite invariant spectator coefficients in the unit-rest measure. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding

open private activeTripleWeight measurable_activeTripleWeight
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleSpectators
open private measurable_onShell from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

/-- The exact spectator marginal before its independent ordered-triple factor. -/
abbrev orderedTripleSpectatorMomentumMeasure (n : ℕ) (P : Four) : Measure (Shell n) :=
  (spectatorMomentumMeasure n).withDensity (activeTripleWeight n P)

private theorem orderedTripleMeasure_univ_pos (b : Bool) : 0 < orderedTripleMeasure b univ := by
  obtain ⟨s, _, hs, _⟩ := exists_sortedTripleLength_windows b
  have hlen : 0 < sortedTriplePieceLengthMeasure b univ :=
    (hs 0).trans_le (measure_mono (subset_univ _))
  rw [orderedTripleMeasure, ← univ_prod_univ, Measure.prod_prod, tripleLabelMeasure_univ,
    tripleCoefficientMeasure, ← univ_prod_univ, Measure.prod_prod, vacancySO3Haar_univ, one_mul]
  positivity

theorem orderedTripleSpectatorMomentumMeasure_finite (n : ℕ) (P : Four) :
    IsFiniteMeasure (orderedTripleSpectatorMomentumMeasure n P) := by
  let := occupationFibreMeasure_finite (1+n) P
  let μ := orderedTripleSpectatorMomentumMeasure n P
  let ν := orderedTripleMeasure true
  have h := (orderedTripleOccupationMap_measurePreserving true n P).measure_preimage
    (MeasurableSet.univ.nullMeasurableSet)
  rw [preimage_univ] at h
  have hprod : (μ.prod ν) univ < ⊤ := h.trans_lt (measure_lt_top _ _)
  refine ⟨lt_top_iff_ne_top.mpr fun htop => ?_⟩
  rw [← univ_prod_univ, Measure.prod_prod, show μ univ = ⊤ from htop,
    ENNReal.top_mul (orderedTripleMeasure_univ_pos true).ne'] at hprod
  exact (lt_irrefl _ hprod)

/-- Both spectator energies lie between two fixed positive fractions of the
unit mass. This window is invariant under all spatial orthogonal maps. -/
def orderedTripleTwoSpectatorWindow : Set (Shell 2) :=
  {k | ∀ i, (1 / 16 : ℝ) < ‖k i‖ ∧ ‖k i‖ < (1 / 8 : ℝ)}

theorem isOpen_orderedTripleTwoSpectatorWindow : IsOpen orderedTripleTwoSpectatorWindow := by
  have h (i : Fin 2) : Continuous (fun k : Shell 2 => ‖k i‖) :=
    continuous_norm.comp (continuous_apply i)
  rw [show orderedTripleTwoSpectatorWindow = ⋂ i : Fin 2,
      (fun k : Shell 2 => ‖k i‖) ⁻¹' Ioo (1/16 : ℝ) (1/8) from by
        ext k
        simp [orderedTripleTwoSpectatorWindow]]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (h i)

private theorem orderedTripleTwoSpectatorWindow_nonempty : orderedTripleTwoSpectatorWindow.Nonempty := by
  refine ⟨fun _ => (3/32 : ℝ) • axis 0, fun _ => ?_⟩
  have haxis : ‖axis 0‖ = (1 : ℝ) := by
    change ‖EuclideanSpace.single 0 (1 : ℝ)‖ = 1
    simp
  rw [norm_smul, haxis, Real.norm_eq_abs]
  norm_num

private theorem future_orderedTripleTwoSpectatorWindow {k : Shell 2}
    (hk : k ∈ orderedTripleTwoSpectatorWindow) :
    ((1,0) : Four) - total k ∈ futureCone := by
  have hs : ‖k 0‖ + ‖k 1‖ < (1/4 : ℝ) := by
    linarith [(hk 0).2, (hk 1).2]
  change ‖(((1,0) : Four) - total k).2‖ < (((1,0) : Four) - total k).1
  simp only [Prod.snd_sub, Prod.fst_sub, total, nullVec, zero_sub, norm_neg, Fin.sum_univ_two,
    Prod.fst_add, Prod.snd_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem orderedTripleTwoSpectatorDensity_pos {k : Shell 2}
    (hk : k ∈ orderedTripleTwoSpectatorWindow) :
    0 < ENNReal.ofReal (onShell k) * activeTripleWeight 2 (1,0) k := by
  have hleg (i : Fin 2) : 0 < legMeasure (k i) := by
    unfold legMeasure
    have := (hk i).1
    positivity
  have h := future_orderedTripleTwoSpectatorWindow hk
  simp only [activeTripleWeight, indicator_of_mem h, restFibreWeight]
  have hmass := invariantMass_pos_of_future _ h
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => hleg i)).ne'
    (ENNReal.ofReal_pos.mpr (pow_pos hmass _)).ne')

/-- The invariant spectator window has strictly positive exact coarea mass. -/
theorem orderedTripleTwoSpectatorWindow_pos :
    0 < orderedTripleSpectatorMomentumMeasure 2 (1,0) orderedTripleTwoSpectatorWindow := by
  let S := orderedTripleTwoSpectatorWindow
  have hS : MeasurableSet S := isOpen_orderedTripleTwoSpectatorWindow.measurableSet
  have hvol : 0 < (volume : Measure (Shell 2)) S :=
    isOpen_orderedTripleTwoSpectatorWindow.measure_pos volume orderedTripleTwoSpectatorWindow_nonempty
  apply pos_iff_ne_zero.mpr
  intro hz
  change ((volume.withDensity (fun k : Shell 2 => ENNReal.ofReal (onShell k))).withDensity
    (activeTripleWeight 2 (1,0))) S = 0 at hz
  rw [withDensity_apply (activeTripleWeight 2 (1,0)) hS] at hz
  rw [restrict_withDensity hS _, lintegral_withDensity_eq_lintegral_mul _
    (measurable_onShell 2) (measurable_activeTripleWeight 2 (1,0))] at hz
  have hzero := (setLIntegral_eq_zero_iff hS ((measurable_onShell 2).mul
    (measurable_activeTripleWeight 2 (1,0)))).mp hz
  have hzero' : ∀ᵐ k ∂(volume : Measure (Shell 2)).restrict S,
      ENNReal.ofReal (onShell k) * activeTripleWeight 2 (1,0) k = 0 :=
    (ae_restrict_iff' hS).mpr hzero
  have hfalse : ∀ᵐ k ∂(volume : Measure (Shell 2)).restrict S, False := by
    filter_upwards [hzero', ae_restrict_mem hS] with k hk hmem
    exact (orderedTripleTwoSpectatorDensity_pos hmem).ne' hk
  exact hvol.ne' (by
    have hnull := ae_iff.mp hfalse
    simpa [Measure.restrict_apply MeasurableSet.univ] using hnull)

theorem orderedTripleTwoSpectatorWindow_orthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 2) :
    R ∘ k ∈ orderedTripleTwoSpectatorWindow ↔ k ∈ orderedTripleTwoSpectatorWindow := by
  simp [orderedTripleTwoSpectatorWindow]

end QG.Scalar.Scattering.AnnularFrame
