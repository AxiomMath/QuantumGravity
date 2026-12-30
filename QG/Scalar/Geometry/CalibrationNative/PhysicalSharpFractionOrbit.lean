import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberOrbitGraph
import QG.Scalar.Geometry.CalibrationNative.NativeFractionPairNormPrice

/-! Exact number-orbit derivatives of the physical sharp pair. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalSharpFractionOrbit
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open NativeCountPair NativeTranslatedPairFit PhysicalFractionNumberPhase PhysicalNumberOrbitGraph
open private translatedPairFit from QG.Scalar.Fields.Energy.Traces.RegularCoherentFit
open private conjugate_graph_one from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberOrbitGraph
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

variable {H : Hilbert} {ι : Type*} [Fintype ι]

/-- The exact sharp pair is bounded and complex-linear in its middle operator. -/
def pairMiddle (U : Space3 → Unitary H H) (hU : ∀ v, Continuous fun y => U y v)
    (A : RegularCutPairAnalysis H ι) : Op H →L[ℂ] Op H := by
  let K := ∑ i, ∑ k, ‖A i k‖ ^ 2
  refine LinearMap.mkContinuous
    { toFun := fun M => fractionPairOperator M U hU A
      map_add' := fun M N => ?_
      map_smul' := fun a M => ?_ } K (fun M => ?_)
  · simp only [fractionPairOperator, translatedPairFit, ContinuousLinearMap.add_compLpL,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, Finset.sum_add_distrib]
  · simp only [fractionPairOperator, translatedPairFit, ContinuousLinearMap.smul_compLpL,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← Finset.smul_sum,
      RingHom.id_apply]
  · change ‖fractionPairOperator M U hU A‖ ≤ K * ‖M‖
    rw [mul_comm K]
    simpa only [K, ← Finset.mul_sum] using fractionPairOperator_norm_le M U hU A

private theorem phase_symm {hbar : ℝ} (F : Fock H hbar) (t : ℝ) :
    (numberPhase F t).symm = numberPhase F (-t) := by
  apply LinearIsometryEquiv.ext
  intro v
  change F.number.bounded (star (wave t)) v = F.number.bounded (wave (-t)) v
  rw [waveNeg]

variable {hbar : ℝ} (F : Fock H hbar) {cap r₀ : ℝ} {probe : ι → Amp}
    {A : RegularCutPairAnalysis H ι}

private theorem sharp_covariance
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic cap)) r₀ probe A)
    (M : Op H) (t : ℝ) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let P := pairMiddle U (spatialTranslation_cont S hbar) A
    conjugate (numberPhase F t) (P M) = P (conjugate (numberPhase F t) M) := by
  let S := NativeAntiWickOperator.sectors F
  let U := spatialTranslation S hbar
  let hU := spatialTranslation_cont S hbar
  have h := fraction_pair_number_conj F (F.number.P (Iic cap)) hA
    (count_projection_phase F measurableSet_Iic) M (-t)
  change (numberPhase F (-t)).symm.toContinuousLinearEquiv.toContinuousLinearMap *
    fractionPairOperator M U hU A * (numberPhase F (-t)).toContinuousLinearEquiv.toContinuousLinearMap =
    fractionPairOperator ((numberPhase F (-t)).symm.toContinuousLinearEquiv.toContinuousLinearMap * M *
      (numberPhase F (-t)).toContinuousLinearEquiv.toContinuousLinearMap) U hU A at h
  rw [phase_symm, neg_neg, ← phase_symm F t] at h
  exact h

/-- A bounded derivative of the middle gives exactly the same sharp pair
with the derivative in the middle. The sector charge factors cancel. -/
theorem sharp_pair_hasDerivAt
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic cap)) r₀ probe A)
    {M C : Op H} (hM : HasDerivAt (fun t => conjugate (numberPhase F t) M) C 0) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let P := pairMiddle U (spatialTranslation_cont S hbar) A
    HasDerivAt (fun t => conjugate (numberPhase F t) (P M)) (P C) 0 := by
  intro S U P
  have hD := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hM
  change HasDerivAt (fun t => P (conjugate (numberPhase F t) M)) (P C) 0 at hD
  rwa [show (fun t => P (conjugate (numberPhase F t) M)) =
    (fun t => conjugate (numberPhase F t) (P M)) from
      funext fun t => (sharp_covariance F hA M t).symm] at hD

/-- The first shifted number graph identity on the original sharp pair. -/
theorem sharp_pair_graph_one
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic cap)) r₀ probe A)
    {M C : Op H} (hM : HasDerivAt (fun t => conjugate (numberPhase F t) M) C 0)
    {v w : H.E} (hv : Graph (F.number.power 1) v w) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let P := pairMiddle U (spatialTranslation_cont S hbar) A
    Graph (F.number.power 1) (P M v) (P M w - Complex.I • P C v) :=
  conjugate_graph_one (stoneOfGroup F.number fun _ _ => rfl) (sharp_pair_hasDerivAt F hA hM) hv

/-- At any integer order the ordinary sharp fraction has the same graph order.
The cap affects the overall analysis norm and has no per-order power here. -/
theorem sharp_pair_number_graph
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors F) (F.number.P (Iic cap)) r₀ probe A)
    (m : ℕ) {M : ℕ → Op H} {C : ℝ} (hM : ∀ k ≤ m, ‖M k‖ ≤ C)
    (hD : ∀ k < m, HasDerivAt (fun t => conjugate (numberPhase F t) (M k)) (M (k+1)) 0)
    {v w : H.E} (hv : Graph (F.number.power m) v w) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let hU := spatialTranslation_cont S hbar
    F.number.graphBound m (fractionPairOperator (M 0) U hU A v)
      (2^m * (C * (∑ i, ∑ k, ‖A i k‖ ^ 2)) * ‖w‖) := by
  intro S U hU
  let P := pairMiddle U hU A
  apply physical_number_graph_of_orbit_derivatives F m (B := fun k => P (M k)) (h := hv)
  · intro k hk
    calc
      ‖P (M k)‖ ≤ ‖M k‖ * (∑ i, ∑ k, ‖A i k‖ ^ 2) := by
        change ‖fractionPairOperator (M k) U hU A‖ ≤ _
        simpa only [← Finset.mul_sum] using fractionPairOperator_norm_le (M k) U hU A
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM k hk) (by positivity)
  · intro k hk
    exact sharp_pair_hasDerivAt F hA (hD k hk)

end QG.Scalar.Geometry.PhysicalSharpFractionOrbit
