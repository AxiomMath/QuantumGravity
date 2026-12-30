import QG.Scalar.Measurements.Stations.Optics.StationLaunchRows
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSumSource
import QG.Scalar.Measurements.Stations.Variation.StationEquatorSource
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
import QG.Scalar.Fields.Flight.Instruments.FlightLines

/-! Finite sums of compact duals in the same launch collar. -/

noncomputable section

open Set QG.ScalarModel
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson Canonical.Null
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private launch_pair_sum from QG.Scalar.Measurements.Stations.Optics.StationLaunchSumSource

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Finite sums preserve the launch collar, zero spherical mean, and label pairing. -/
theorem stationLaunchOrigin_sum {ι : Type} [Fintype ι] {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}
    (E : StationEquatorFamily D) {I : Canonical.StationPlacement.Cell} {Y : Function3}
    {N : ℕ} (f : ι → Amp) (hf : ∀ i, StationLaunchOrigin D I Y N (f i))
    (hZ : ∀ i, Fields.FlightZeroMean (f i)) :
    StationLaunchOrigin D I Y N (∑ i, f i) ∧ Fields.FlightZeroMean (∑ i, f i) ∧
      ∀ w : Label, 2 * (pairAmp (amplitude c.hbar w) (∑ i, f i)).im =
        ∑ i, 2 * (pairAmp (amplitude c.hbar w) (f i)).im := by
  classical
  have hAmp (i : ι) : Amplitude (f i) := (hf i).1
  have hSum (s : Finset ι) : Amplitude (∑ i ∈ s, f i) := by
    simpa only [one_smul] using stationLaunch_amplitude_sum hAmp (fun _ => (1 : ℝ)) s
  choose J hComplete hDual hNear using fun i => (hf i).2
  refine ⟨⟨hSum Finset.univ, ∑ i, J i, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [one_smul] using stationLaunch_complete_sum (fun _ => (1 : ℝ)) hComplete
  · let M : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have hMetric : ContinuousOn D.g (Prod.fst ⁻¹' D.slab) :=
      M.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => continuousOn_pi.mpr
        fun j => (wardBackground_smooth D i j).continuousOn)
    have hWard (w : Label) :
        ContinuousOn (launchWardDirection D w).1 (Prod.fst ⁻¹' D.slab) ∧
        ContinuousOn (launchWardDirection D w).2 (Prod.fst ⁻¹' D.slab) :=
      ⟨((E.ward w).1 0).1.continuousOn, ((E.ward w).1 0).2.continuousOn⟩
    simpa only [one_smul] using
      stationLaunch_initialDual_sum hMetric hWard hComplete hAmp hDual (fun _ => (1 : ℝ))
  · have hClosed (i : ι) : IsClosed (locus (J i)) :=
      (isClosed_tsupport _).union (isClosed_tsupport _)
    have hTensor : (∑ i, J i).1 = fun p => ∑ i, (J i).1 p := by
      funext p
      change ((LinearMap.fst ℝ Tensor ℝ).comp (launchSourceAt p)) (∑ i, J i) = _
      rw [map_sum]
      rfl
    have hScalar : (∑ i, J i).2 = fun p => ∑ i, (J i).2 p := by
      funext p
      change ((LinearMap.snd ℝ Tensor ℝ).comp (launchSourceAt p)) (∑ i, J i) = _
      rw [map_sum]
      rfl
    have hLocus : locus (∑ i, J i) ⊆ ⋃ i, locus (J i) := by
      unfold locus at ⊢
      rw [hTensor, hScalar]
      exact union_subset
        (launch_tsupport_sum_subset _ _ hClosed fun _ _ hp => Or.inl hp)
        (launch_tsupport_sum_subset _ _ hClosed fun _ _ hp => Or.inr hp)
    exact hLocus.trans (iUnion_subset hNear)
  · intro a ha hSpherical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [pairAmp]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, pair_add_right (hAmp i) (hSum s) ha,
        hZ i a ha hSpherical, ih, add_zero]
  · intro w
    have hPair := launch_pair_sum hAmp (amplitude_valid c.quantum w)
      (fun _ => (1 : ℝ)) Finset.univ
    simp only [one_smul, one_mul] at hPair
    rw [hPair, Finset.mul_sum]

end QG.Scalar.Measurements.Stations
