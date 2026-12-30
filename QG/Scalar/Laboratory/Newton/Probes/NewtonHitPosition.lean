import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFourier
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourierRead
import QG.Scalar.Integration.LocalTests.RegisteredHitLift

/-! The coherent-sector read in the labelled Cartesian position coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Integration.RegisteredNearby Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private toShell toShell_preserving momentumCoord positionCoord from QG.Canonical.RadialDelay
open private momentumCoord_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer
open private flatTensor flatTensor_ae flatTensor_fourierInv from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourierRead
open private hitMomentumLeg hitMomentumLeg_ae from QG.Scalar.Laboratory.Newton.Probes.NewtonHitFourier

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hitCoordMap_exponential {c : Constants} (x : Realized c) (n : ℕ)
    {f : Amp} (hf : Amplitude f) :
    hitCoordMap x n (x.F.expVec f) =
      (Real.sqrt n.factorial : ℂ)⁻¹ • hitProduct (fun _ : Fin n => newtonHitPosition f) := by
  rw [hitCoordMap_apply]
  apply PiLp.ext
  intro s
  let w := momentumCoord x s (x.F.expVec f)
  let u (i : Fin n) := hitMomentumLeg f (s i)
  let b := (Real.sqrt n.factorial : ℂ)⁻¹
  let W := Lp.compMeasurePreserving toShell (toShell_preserving n) w
  have hWave : ⇑w =ᵐ[volume] fun k => b * ∏ i, f (k i) (s i) := by
    filter_upwards [momentumCoord_ae x s (x.F.expVec f),
      x.F.exponential f hf n] with k hk he
    rw [hk, he, exponentialSector, div_eq_mul_inv, mul_comm]
  have hMomentum : W = b • flatTensor u := by
    apply Lp.ext
    have hW := (Lp.coeFn_compMeasurePreserving w (toShell_preserving n)).trans
      ((toShell_preserving n).quasiMeasurePreserving.ae hWave)
    filter_upwards [hW, flatTensor_ae u (fun i => hitMomentumLeg_ae hf (s i)),
      Lp.coeFn_smul b (flatTensor u)] with z hWz hu hScale
    rw [hWz, hScale]
    exact congrArg (b * ·) hu.symm
  have hProduct : flatTensor (fun i => 𝓕⁻ (u i)) =
      hitProduct (fun _ : Fin n => newtonHitPosition f) s := by
    apply Lp.ext
    exact (flatTensor_ae (fun i => 𝓕⁻ (u i)) (fun _ => EventuallyEq.rfl)).trans
      (hitProduct_ae (fun _ : Fin n => newtonHitPosition f) s).symm
  change (Lp.fourierTransformₗᵢ (Position n) ℂ).symm W =
    b • hitProduct (fun _ : Fin n => newtonHitPosition f) s
  rw [hMomentum, map_smul]
  exact congrArg (b • ·) ((flatTensor_fourierInv u).trans hProduct)

/-- Every spin coordinate of the coherent vector is the product of the
one-particle position waves with the canonical factorial normalization. -/
theorem newton_hit_position_coherent (c : Constants) (n : ℕ) {f : Amp} (hf : Amplitude f) :
    hitCoordMap (base c) n (completedSectors.expVec f) =
      (Real.sqrt n.factorial : ℂ)⁻¹ • hitProduct (fun _ : Fin n => newtonHitPosition f) :=
  hitCoordMap_exponential (base c) n hf

end QG.Scalar.Laboratory
