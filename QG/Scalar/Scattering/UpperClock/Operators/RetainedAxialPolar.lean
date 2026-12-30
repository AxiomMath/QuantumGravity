import QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

/-! Reduction of the exact retained overlap polar by a physical class
projection commuting with the two cell ranges. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition
open scoped Classical Topology InnerProductSpace CompactlySupported

namespace QG.Canonical.UpperClock

open private boundedAdd boundedSmul from QG.Spectral.Continuous
open private overlapResolution overlapResolution_coordinate overlap_selfAdjoint overlapEvent
  overlapEvent_measurable overlapInverseRoot overlapInverseRoot_bb
  from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar

variable {H : Hilbert} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

private theorem continuousSymbol_bounded (f : C(Y, ℂ)) : IsBoundedBorel (⇑f) :=
  ⟨f.continuous.measurable, ‖f‖, fun y => ContinuousMap.norm_coe_le_norm f y⟩

private def spectralContinuousHom (S : Spectral H Y) : C(Y, ℂ) →⋆ₐ[ℂ] Op H where
  toFun f := S.bounded f
  map_one' := ContinuousLinearMap.ext (boundedOne S)
  map_zero' := ContinuousLinearMap.ext fun v => by
    change S.bounded (0 : Y → ℂ) v = 0
    simpa only [zero_smul] using boundedSmul S 0 bbOne v
  map_mul' f g := ContinuousLinearMap.ext fun v =>
    (boundedMul S (continuousSymbol_bounded f) (continuousSymbol_bounded g) v).symm
  map_add' f g := ContinuousLinearMap.ext fun v =>
    boundedAdd S (continuousSymbol_bounded f) (continuousSymbol_bounded g) v
  commutes' z := by
    apply ContinuousLinearMap.ext
    intro v
    have hf : (⇑(algebraMap ℂ C(Y, ℂ) z) : Y → ℂ) = z • (1 : Y → ℂ) := by
      ext y
      simp [Algebra.algebraMap_eq_smul_one]
    change S.bounded (algebraMap ℂ C(Y, ℂ) z) v = z • v
    rw [hf, boundedSmul S z bbOne, boundedOne]
  map_star' f := (boundedAdj S (continuousSymbol_bounded f)).symm

private theorem spectralContinuousHom_continuous (S : Spectral H Y) :
    Continuous (spectralContinuousHom S) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact boundedNorm S (continuousSymbol_bounded (f-g)) (norm_nonneg _) (fun _ =>
    ContinuousMap.norm_coe_le_norm (f-g) _)

/-- Every Borel multiplier of the installed overlap calculus commutes with a
projection reducing the original overlap operator. -/
private theorem overlapMultiplier_commutes (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (Q : Op H) (hQ : IsStarProjection Q)
    (hTQ : Commute (X * Z * X) Q) {f : spectrum ℂ (X * Z * X) → ℂ} (hf : IsBoundedBorel f) :
    Commute ((overlapResolution X Z hX hZ).bounded f) Q := by
  let T := X * Z * X
  let S := overlapResolution X Z hX hZ
  have hT : IsSelfAdjoint T := overlap_selfAdjoint X Z hX hZ
  let : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) T)
  let φ := cfcHom (R := ℂ) hT.isStarNormal
  have hφS : φ = spectralContinuousHom S :=
    cfcHom_eq_of_continuous_of_map_id _ _ (spectralContinuousHom_continuous S)
      (overlapResolution_coordinate X Z hX hZ)
  let J := Q + Q - 1
  have hJ : IsSelfAdjoint J := (hQ.isSelfAdjoint.add hQ.isSelfAdjoint).sub
    (show star (1 : Op H) = 1 from star_one _)
  have hJinv : J * J = 1 := by
    dsimp only [J]
    simp only [sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add]
    rw [show Q * Q = Q from hQ.isIdempotentElem]
    abel
  have hTJ : Commute T J :=
    (hTQ.add_right hTQ).sub_right (Commute.one_right T)
  have hCalc (g : C(spectrum ℂ T, ℂ)) : Commute (φ g) J :=
    Commute.cfcHom hT.isStarNormal hTJ (by rwa [hT.star_eq]) g
  have hiso (v w : H.E) : ⟪J v, J w⟫_ℂ = ⟪v, w⟫_ℂ := by
    rw [← J.adjoint_inner_right, show J.adjoint = J from hJ.star_eq]
    change ⟪v, (J * J) w⟫_ℂ = _
    rw [hJinv, one_apply_eq_self]
  have hLaw (v : H.E) : S.law (J v) = S.law v := by
    let : IsFiniteMeasure (S.law (J v)) := S.finite (J v)
    let : IsFiniteMeasure (S.law v) := S.finite v
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    let f : C(spectrum ℂ T, ℂ) := ⟨fun t => (g t : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hc : Commute (S.bounded f) J := by
      have hEq : φ f = S.bounded f := congrArg (fun F => F f) hφS
      exact hEq ▸ hCalc f
    have he : S.bounded f (J v) = J (S.bounded f v) := DFunLike.congr_fun hc.eq v
    have hi : ⟪J v, S.bounded f (J v)⟫_ℂ = ⟪v, S.bounded f v⟫_ℂ := by rw [he, hiso]
    rw [boundedDiag S (continuousSymbol_bounded f), boundedDiag S (continuousSymbol_bounded f)] at hi
    have hr := congrArg Complex.re hi
    change (∫ t, (g t : ℂ) ∂S.law (J v)).re = (∫ t, (g t : ℂ) ∂S.law v).re at hr
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using hr
  let B := S.bounded f
  have hJBJ : J * B * J = B := by
    apply operatorDiag
    intro v
    change ⟪v, J (B (J v))⟫_ℂ = ⟪v, B v⟫_ℂ
    rw [← J.adjoint_inner_left, show J.adjoint = J from hJ.star_eq]
    change ⟪J v, S.bounded f (J v)⟫_ℂ = ⟪v, S.bounded f v⟫_ℂ
    rw [boundedDiag S hf, boundedDiag S hf, hLaw]
  have hh : B * J = J * B := calc
    B * J = J * (J * B * J) := by
      rw [← mul_assoc J (J * B) J, ← mul_assoc J J B, hJinv, one_mul]
    _ = J * B := by rw [hJBJ]
  change B * (Q + Q - 1) = (Q + Q - 1) * B at hh
  rw [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, sub_left_inj] at hh
  show B * Q = Q * B
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun U : Op H => U v) hh
  change (B * Q) v + (B * Q) v = (Q * B) v + (Q * B) v at hv
  rw [← two_smul ℝ, ← two_smul ℝ] at hv
  exact smul_right_injective H.E (by norm_num : (2 : ℝ) ≠ 0) hv

/-- The exact retained initial projector and the exact overlap partial
isometry both preserve the class reducing the two cell ranges. -/
theorem fittedPartial_commutes_class (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) (Q : Op H) (hQ : IsStarProjection Q)
    (hXQ : Commute X Q) (hZQ : Commute Z Q) {a : ℝ} (ha : 0 < a) :
    Commute (goodOverlap X Z hX hZ a) Q ∧ Commute (fittedPartial X Z hX hZ a) Q := by
  have hTQ := (hXQ.mul_left hZQ).mul_left hXQ
  have hE := overlapEvent_measurable (X*Z*X) a
  refine ⟨?_, ?_⟩
  · unfold goodOverlap
    rw [← boundedInd _ hE]
    exact overlapMultiplier_commutes X Z hX hZ Q hQ hTQ (indBB hE)
  · exact (hZQ.mul_left hXQ).mul_left
      (overlapMultiplier_commutes X Z hX hZ Q hQ hTQ (overlapInverseRoot_bb ha))

end QG.Canonical.UpperClock
