import QG.Scalar.Fields.Flight.Corrections.FlightFrameHighMatrix
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotateScreen
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotateConvolution

/-! Orthogonal changes of coordinates for arbitrary separated
matrices. The input momentum in the integral can vary with η. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

open Metric QG.Scalar.Binding.PressureFillingGateCovariance

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ

variable {ι : Type} [Fintype ι]

open private componentRotation_adjoint componentRotation_columns
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private rotateConvolution_conj from QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotateConvolution

private theorem rotate_integral (U : Rot) (f : Space3 → Fibre) :
    (∫ x, (componentRotation U).mulVec (f x)) =
      (componentRotation U).mulVec (∫ x, f x) := by
  have hh (V : Rot) (w : Fibre) :
      (componentRotation V.symm).mulVec ((componentRotation V).mulVec w) = w := by
    have hV : (componentRotation V).conjTranspose * componentRotation V = 1 := by
      ext i j
      simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply]
        using componentRotation_columns V i j
    rw [Matrix.mulVec_mulVec,← componentRotation_adjoint,hV,Matrix.one_mulVec]
  let A : Fibre ≃ₗ[ℂ] Fibre :=
    { (componentRotation U).mulVecLin with
      invFun := (componentRotation U.symm).mulVec
      left_inv := hh U
      right_inv := hh U.symm }
  exact A.toContinuousLinearEquiv.integral_comp_comm f

theorem flight_frame_rotate_integral (U : Rot) (i j : ι → Component) (a d : ι → Space3 → ℂ)
    (h : ∀ᵐ η ∂volume, ∀ k w,
      flightFrameEntrySum i j a (fun n => d n (U η)) (U k) ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec (flightFrameEntrySum i j a (fun n => d n η) k w))
    {f g : Amp} (hfg : g =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U f) :
    let T := fun (u : Amp) (k : Space3) => radialMeshFibreProjection k
      ((radialAngularFactor : ℂ) • ∫ η : Space3, ∑ n, (Pi.single (i n)
        (d n η * conj (a n (-(k-η)) * u (-(k-η)) (j n))) : Fibre))
    T g =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (T f) := by
  intro T
  let A := componentRotation U
  let J := fun (u : Amp) (k η : Space3) => ∑ n, (Pi.single (i n)
    (d n η * conj (a n (-(k-η)) * u (-(k-η)) (j n))) : Fibre)
  have hJ (u : Amp) (k η : Space3) :
      J u k η = flightFrameEntrySum i j a (fun n => d n η) (k-η)
        (fun s => conj (u (-(k-η)) s)) := by
    simp only [J,flightFrameEntrySum,map_mul,mul_assoc]
  have hConj (w : Fibre) : (fun s => conj (A.mulVec w s)) = A.mulVec (fun s => conj (w s)) := by
    funext s
    simp only [A,Matrix.mulVec_apply_eq_sum,map_sum,map_mul,rotateConvolution_conj]
  have hPull (k : Space3) : (fun η => J g (U k) (U η)) =ᵐ[volume] (fun η => A.mulVec (J f k η)) := by
    have hChange : MeasurePreserving (fun η : Space3 => U η - U k) volume volume :=
      (measurePreserving_sub_right volume (U k)).comp U.measurePreserving
    filter_upwards [h,hChange.quasiMeasurePreserving.ae hfg] with η hη hg
    have he : g (-(U k-U η)) = A.mulVec (f (-(k-η))) := by
      simpa only [QG.Scalar.Laboratory.facePastRotateAmp,neg_sub,map_sub,U.symm_apply_apply,A] using hg
    rw [hJ,hJ,he,hConj,← map_sub]
    exact hη _ _
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0:Space3)] with z hz
  have hk : U.symm z ≠ 0 := fun he => hz (U.symm.injective (he.trans (map_zero _).symm))
  have hEq (k : Space3) :
      (∫ η, J g (U k) η) = A.mulVec (∫ η, J f k η) := by
    rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (J g (U k)),
      integral_congr_ae (hPull k),rotate_integral]
  change radialMeshFibreProjection z ((radialAngularFactor : ℂ) • ∫ η, J g z η) =
    A.mulVec (radialMeshFibreProjection (U.symm z) ((radialAngularFactor : ℂ) • ∫ η, J f (U.symm z) η))
  have he := hEq (U.symm z)
  rw [U.apply_symm_apply] at he
  rw [he,← Matrix.mulVec_smul,← QG.Scalar.Measurements.Stations.pilotGrazingRotateScreen U hk,U.apply_symm_apply]

end QG.Scalar.Fields
