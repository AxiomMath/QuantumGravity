import QG.Scalar.Scattering.PhaseSpace.PairTripleConservation
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHilbertSchmidt

/-! The marked squared kernel on the conserving measure is the integral of its common-total fibres. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

/-- Restricting the common total commutes with the exact pair--triple fibre
integration. Each fibre has both angular measures and one marked-leg measure. -/
theorem lintegral_originalMark_on_total_set (A : CollisionData) (c : Constants)
    {S : Set Four} (hS : MeasurableSet S) (hSF : S ⊆ futureCone) (i j : Axis) :
    (∫⁻ z in pairTripleBranch ∩ (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S,
      ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) ∂conservingMeasure 2 3) =
      ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
        ∫⁻ P in S, originalMarkComponentSquare A c P i j := by
  let U := (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S
  let f := fun z : Shell 2 × Shell 3 => ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2)
  have hU : MeasurableSet U := by
    have hT : Measurable (fun z : Shell 2 × Shell 3 => total z.1) := by
      unfold total nullVec
      fun_prop
    exact hT hS
  have hf : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_originalMark A c 2 i j).pow_const 2)
  change (∫⁻ z in pairTripleBranch ∩ U, f z ∂conservingMeasure 2 3) = _
  rw [inter_comm pairTripleBranch U, ← Measure.restrict_restrict hU, ← lintegral_indicator hU,
    lintegral_conservingMeasure_pairTriple_branch (hf.indicator hU)]
  congr 1
  rw [← show (volume.restrict futureCone).restrict S = volume.restrict S by
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr hSF], ← lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
  have ht (u : Angle) (k : Space3) (n : Angle) :
      pairTripleFibreMap (P, u, k, n) ∈ U ↔ P ∈ S := by
    change total (pairTripleFibreMap (P, u, k, n)).1 ∈ S ↔ _
    rw [pairTripleFibreMap_apply, total_boostedRestPair P hP]
  by_cases hp : P ∈ S
  · rw [indicator_of_mem hp]
    unfold originalMarkComponentSquare
    refine lintegral_congr (μ := phaseTwo) fun u => ?_
    refine lintegral_congr (μ := (volume : Measure Space3).restrict (threeBodySoftDomain P)) fun k => ?_
    refine lintegral_congr (μ := phaseTwo) fun n => ?_
    rw [indicator_of_mem ((ht u k n).mpr hp), pairTripleFibreMap_apply]
    unfold f markedTripleAtTotal
    rw [ENNReal.ofReal_mul (by unfold legMeasure; positivity)]
  · rw [indicator_of_notMem hp]
    have hz (u : Angle) (k : Space3) (n : Angle) :
        U.indicator f (pairTripleFibreMap (P, u, k, n)) = 0 :=
      indicator_of_notMem (fun hx => hp ((ht u k n).mp hx)) f
    simp [hz]

/-- The exact marked-branch coarea law transfers the squared bound after any
measurable localization of the common total to the soft-window range. -/
theorem lintegral_originalMark_on_total_set_le (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) {S : Set Four} (hS : MeasurableSet S) (hSF : S ⊆ futureCone)
    (hSt : ∀ P ∈ S, invariantMass P / c.mass ∈ Ioo (0 : ℝ) (1/2)) (i j : Axis) :
    (∫⁻ z in pairTripleBranch ∩ (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S,
      ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) ∂conservingMeasure 2 3) ≤
      ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
        ∫⁻ P in S, originalMarkSquareBound A c (invariantMass P) P.1 := by
  rw [lintegral_originalMark_on_total_set A c hS hSF i j]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with P hP
  exact originalMarkComponentSquare_le A c hA (hSF hP) (hSt P hP) i j

end QG.Scalar.Scattering
