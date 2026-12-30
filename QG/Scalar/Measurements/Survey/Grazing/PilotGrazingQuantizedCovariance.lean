import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedAction
import QG.Scalar.Fields.Flight.Corrections.FlightFrameHighMatrix

/-! Rotation covariance of the factors in a supplied matrix quantization. -/

noncomputable section

open Filter MeasureTheory Metric Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Fields QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance
open QG.Scalar.Laboratory (facePastRotateAmp)
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp

theorem pilotGrazingQuantizedCovariance {I : Set (Time)} (hI : IsOpen I)
    {n : ℕ} (hn : 1 ≤ n) {F : Time → Space3 → Space3 → Mat}
    {g : Param → ℝ → Factor} (hg : FlightFrameQuantizedMatrix I I n F g)
    {θ : Param} {t : ℝ} (ht : (θ,t) ∈ I) (U : Rot)
    (hU : ∀ x, ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
      (F (θ,t) (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec ((F (θ,t) x k).mulVec w)) :
    ∀ u v : amplitudeSpace, frameRep v.val =ᵐ[volume] facePastRotateAmp U (frameRep u.val) →
      frameRep ((g θ t).1 v).val =ᵐ[volume] facePastRotateAmp U (frameRep ((g θ t).1 u).val) := by
  obtain ⟨ι, hι, i, j, p, a, q, hp, ha, _, hChart⟩ := hg
  let : Fintype ι := hι
  obtain ⟨hSum, _, _, hQuantized, hEntry⟩ := hChart θ t ht
  change g θ t = ∑ r, q r (θ,t) at hSum
  let A (r : ι) := flightFrameAngularHigh (a r) n
  have hSphere : sphere (0 : Space3) 1 ⊆ {0}ᶜ := by
    intro k hk hzero
    have hz : k = 0 := hzero
    simpa [hz] using mem_sphere_zero_iff_norm.mp hk
  have hA (r : ι) : Measurable (A r) ∧ ∃ C : ℝ, ∀ k, ‖A r k‖ ≤ C := by
    obtain ⟨hm, ⟨C, _, hC⟩, _⟩ := flight_frame_angular_high ((ha r).continuousOn.mono hSphere)
      hn (le_refl (0 : ℝ))
    exact ⟨hm, C, fun k => by simpa only [zero_mul, add_zero, one_mul] using hC k⟩
  have hSpectrum (r : ι) : ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      ∀ x, radialAngularInverse d x = (p r (θ,t) x : ℂ) := by
    obtain ⟨_, _, hMoments⟩ := (hp r).moments hI isCompact_singleton
      (singleton_subset_iff.mpr ht) 0
    obtain ⟨d, hd, hi, he, _⟩ := hMoments (θ,t) (mem_singleton _)
    exact ⟨d, hd, hi, he⟩
  choose d hd hi he using hSpectrum
  have hSeparated (r : ι) := (hQuantized r).1 (d r) (hd r) (hi r) (he r)
  have hRot (x k : Space3) (w : Fibre) :
      flightFrameEntrySum i j A (fun r => p r (θ,t) (U x)) (U k) ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec (flightFrameEntrySum i j A (fun r => p r (θ,t) x) k w) := by
    have hr := flight_frame_high_rotation n U hU x k w
    rw [(hEntry (U x) (U k) ((componentRotation U).mulVec w)).1, (hEntry x k w).1] at hr
    exact hr
  have hKernel := flight_frame_separated_kernel (fun r => ⟨hd r, hi r⟩) hA hSeparated
  intro u v huv
  have hEquiv := flight_frame_rotate_integral U i j A d
    (flight_frame_rotate_entries U i j A hi he hRot) huv
  rw [hSum]
  exact EventuallyEq.trans (hKernel v)
    (hEquiv.trans (rotate_ae U (EventuallyEq.symm (hKernel u))))

end QG.Scalar.Measurements.Stations
