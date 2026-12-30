import QG.Scalar.Scattering.UpperClock.TrialRows.FieldIntertwines
import QG.Scalar.Scattering.UpperClock.Operators.RetainedAxialPolar
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

/-! The installed good-overlap projection and fitted partial isometry
intertwine when the induced overlap has no atom at the cutoff. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped BoundedContinuousFunction CStarAlgebra InnerProductSpace

namespace QG.Scalar.Scattering

open QG.Canonical
open QG.Canonical.UpperClock (goodOverlap fittedPartial)
open QG.Scalar.Binding.BoundedBlockSpectrum
open private overlap_selfAdjoint overlapResolution overlapResolution_coordinate overlapEvent
  overlapEvent_measurable overlapInverseRoot from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private spectralContinuousHom spectralContinuousHom_continuous
  from QG.Scalar.Scattering.UpperClock.Operators.RetainedAxialPolar
open private jointEvent_compl from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

set_option autoImplicit false

variable {H : Hilbert}

/-- A resolution on the complex spectrum with the prescribed coordinate
has the same real-label bounded calculus as the canonical spectrum. -/
private theorem bounded_eq_boundedSpectrum (T : Op H) (hT : IsSelfAdjoint T)
    (S : Spectral H (spectrum ℂ T)) (hS : S.bounded Subtype.val = T)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    S.bounded (f ∘ fun z => z.val.re) = (boundedSpectrum T hT).bounded f := by
  let : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  let label : spectrum ℂ T → ℝ := fun z => z.val.re
  have hl : Measurable label := Complex.measurable_re.comp measurable_subtype_coe
  let R := (marginal S hl).spectral
  have hC : cfcHom hT.isStarNormal = spectralContinuousHom S :=
    cfcHom_eq_of_continuous_of_map_id _ _ (spectralContinuousHom_continuous S) hS
  have hTest (s : ℝ) : R.bounded (wave s) = (boundedSpectrum T hT).bounded (wave s) := by
    have hc : Continuous (wave s) := by unfold wave; fun_prop
    let g : C(spectrum ℝ T, ℂ) := ⟨wave s ∘ Subtype.val, hc.comp continuous_subtype_val⟩
    let k : C(spectrum ℂ T, ℂ) :=
      ⟨wave s ∘ label, hc.comp (Complex.continuous_re.comp continuous_subtype_val)⟩
    rw [show R.bounded (wave s) = S.bounded (wave s ∘ label) from marginalBounded S hl (waveBB s),
      boundedSpectrum, marginalBounded _ measurable_subtype_coe (waveBB s)]
    change spectralContinuousHom S k = (continuousSpectrum (continuousCalculus T hT)).bounded g
    rw [continuousSpectrum_bounded, ← hC]
    rfl
  have hLaw (v : H.E) : R.law v = (boundedSpectrum T hT).law v := by
    let : IsFiniteMeasure (R.law v) := R.finite v
    let : IsFiniteMeasure ((boundedSpectrum T hT).law v) := (boundedSpectrum T hT).finite v
    apply waveDetermines
    intro s
    rw [← boundedDiag R (waveBB s), ← boundedDiag _ (waveBB s), hTest s]
  change S.bounded (f ∘ label) = _
  rw [← marginalBounded S hl hf]
  apply operatorDiag
  intro v
  rw [boundedDiag R hf, boundedDiag _ hf, hLaw v]

/-- The installed good-overlap projector is the canonical closed upper cut. -/
theorem goodOverlap_eq_boundedSpectrum_Ici (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (hT : IsSelfAdjoint (X * Z * X)) (a : ℝ) :
    goodOverlap X Z hX hZ a = (boundedSpectrum (X * Z * X) hT).P (Ici a) := by
  let S := overlapResolution X Z hX hZ
  have hf : ind (overlapEvent (T := X * Z * X) a) =
      ind (Ici a) ∘ fun z : spectrum ℂ (X * Z * X) => z.val.re := rfl
  change S.P (overlapEvent a) = _
  rw [← boundedInd S (overlapEvent_measurable _ _), hf,
    bounded_eq_boundedSpectrum _ hT S (overlapResolution_coordinate X Z hX hZ)
      (indBB measurableSet_Ici), boundedInd _ measurableSet_Ici]

/-- The inverse square root with its argument clipped below at the positive cutoff. -/
def clippedOverlapInverseRoot {a : ℝ} (ha : 0 < a) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => ((Real.sqrt (max a t))⁻¹ : ℝ))
    (by
      apply Complex.continuous_ofReal.comp
      exact (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀
        fun t => (Real.sqrt_pos_of_pos (ha.trans_le (le_max_left a t))).ne')
    (Real.sqrt a)⁻¹ (fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos_of_pos ha) (Real.sqrt_le_sqrt (le_max_left a t)))

/-- The installed multiplier factors as the clipped continuous inverse
square root times the canonical closed upper cut. -/
private theorem overlapInverseRoot_eq_boundedSpectrum (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (hT : IsSelfAdjoint (X * Z * X)) {a : ℝ} (ha : 0 < a) :
    (overlapResolution X Z hX hZ).bounded (overlapInverseRoot a) =
      (boundedSpectrum (X * Z * X) hT).bounded (clippedOverlapInverseRoot ha) *
        (boundedSpectrum (X * Z * X) hT).P (Ici a) := by
  let g := clippedOverlapInverseRoot ha
  let S := boundedSpectrum (X * Z * X) hT
  have hg : IsBoundedBorel (g : ℝ → ℂ) :=
    ⟨g.continuous.measurable, ‖g‖, BoundedContinuousFunction.norm_coe_le_norm g⟩
  have hInd : IsBoundedBorel (ind (Ici a)) := indBB measurableSet_Ici
  have hSymbol : overlapInverseRoot (T := X * Z * X) a =
      ((g : ℝ → ℂ) * ind (Ici a)) ∘ fun z => z.val.re := by
    funext z
    by_cases hz : a ≤ z.val.re
    · have hz' : z ∈ overlapEvent a := hz
      rw [overlapInverseRoot, ite_eq_left hz']
      simp [ind, hz, clippedOverlapInverseRoot, g]
    · have hz' : z ∉ overlapEvent a := hz
      rw [overlapInverseRoot, ite_eq_right hz']
      simp [ind, hz]
  change _ = S.bounded g * S.P (Ici a)
  rw [hSymbol, bounded_eq_boundedSpectrum _ hT _ (overlapResolution_coordinate X Z hX hZ)
    (bbMul hg hInd)]
  apply ContinuousLinearMap.ext
  intro v
  rw [← boundedInd S measurableSet_Ici]
  exact (boundedMul S hg hInd v).symm

/-- Express the installed fitted partial isometry using the canonical
bounded spectrum of the overlap. -/
theorem fittedPartial_eq_boundedSpectrum (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (hT : IsSelfAdjoint (X * Z * X)) {a : ℝ} (ha : 0 < a) :
    fittedPartial X Z hX hZ a = Z * X *
      ((boundedSpectrum (X * Z * X) hT).bounded (clippedOverlapInverseRoot ha) *
        (boundedSpectrum (X * Z * X) hT).P (Ici a)) := by
  rw [fittedPartial, overlapInverseRoot_eq_boundedSpectrum X Z hX hZ hT ha]

namespace PhaseRealization

variable {ι : Type*} {l : Filter ι} {G : Hilbert} {J : PhaseRealization l G H}
    {X Z : Op H} {Y W : Op G}

/-- Intertwining the cell projections transports the good-overlap projector
and fitted partial isometry at a cutoff with zero induced point projection. -/
theorem Intertwines.polar (h : J.Intertwines J X Y) (k : J.Intertwines J Z W)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hY : CellFrame.IsProjection Y) (hW : CellFrame.IsProjection W)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hYw : IsSelfAdjoint (Y * W * Y))
    (hAtom : (boundedSpectrum (Y * W * Y) hYw).P {a} = 0) :
    J.Intertwines J (goodOverlap X Z hX hZ a) (goodOverlap Y W hY hW a) ∧
      J.Intertwines J (fittedPartial X Z hX hZ a) (fittedPartial Y W hY hW a) := by
  have hXz := overlap_selfAdjoint X Z hX hZ
  have hOverlap := (h.mul k).mul h
  have hCut := J.intertwines_one.sub (hOverlap.boundedSpectrum_Iio hXz hYw a hAtom)
  have hUpper (L : Hilbert) (S : Spectrum L) : S.P (Ici a) = 1 - S.P (Iio a) := by
    rw [← compl_Iio, jointEvent_compl S measurableSet_Iio]
  rw [← hUpper, ← hUpper] at hCut
  rw [goodOverlap_eq_boundedSpectrum_Ici X Z hX hZ hXz,
    goodOverlap_eq_boundedSpectrum_Ici Y W hY hW hYw,
    fittedPartial_eq_boundedSpectrum X Z hX hZ hXz ha.1,
    fittedPartial_eq_boundedSpectrum Y W hY hW hYw ha.1]
  exact ⟨hCut, (k.mul h).mul
    ((hOverlap.boundedSpectrum_continuous hXz hYw (clippedOverlapInverseRoot ha.1)).mul hCut)⟩

end PhaseRealization
end QG.Scalar.Scattering
