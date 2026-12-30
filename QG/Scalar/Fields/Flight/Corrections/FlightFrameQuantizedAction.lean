import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateEntries
import QG.Scalar.Fields.Flight.Screen.FlightFrameSeparatedKernel
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientMoments
import QG.Scalar.Fields.Flight.Screen.FlightFrameQuantizedSum

/-! Exact symmetric antilinear projection and rotation covariance
of one physical correction before exponentiation. -/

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

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

open private rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

theorem flight_frame_quantized_action (hI : IsOpen I) {t : E} (ht : t ∈ I)
    {i j : ι → Component} {a : ι → Space3 → ℂ} {p : ι → E → Function3} {q : ι → Factor}
    (hp : ∀ r, FlightFrameCoefficient I (p r)) (ha : ∀ r, ContDiffOn ℝ ∞ (a r) {0}ᶜ)
    {n : ℕ} (hn : 1 ≤ n)
    (hq : ∀ r, FlightFrameQuantized (i r) (j r) (flightFrameAngularHigh (a r) n) (p r t) (q r))
    {F : Space3 → Space3 → Mat}
    (hF : ∀ x k, k ≠ 0 → ∀ w, (F x k).mulVec w =
      flightFrameEntrySum i j a (fun r => p r t x) k w) :
    flightFramePart (∑ r, q r) = (1/2:ℝ) • (∑ r, ((q r).1 + (q r).2)) ∧
    ∀ U : Rot, (∀ x, ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
      (F (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec ((F x k).mulVec w)) →
    ∀ u v : amplitudeSpace, frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep ((∑ r, q r).1 v).val =ᵐ[volume]
        QG.Scalar.Laboratory.facePastRotateAmp U (frameRep ((∑ r, q r).1 u).val) := by
  let A := fun r => flightFrameAngularHigh (a r) n
  have hA (r) : Measurable (A r) ∧ ∃ C : ℝ, ∀ k, ‖A r k‖ ≤ C := by
    have hsub : sphere (0:Space3) 1 ⊆ {0}ᶜ := by
      intro k hk hzero
      have : k = 0 := hzero
      simpa [this] using mem_sphere_zero_iff_norm.mp hk
    obtain ⟨hm,⟨C,_,hC⟩,_⟩ := flight_frame_angular_high ((ha r).continuousOn.mono hsub) hn
      (le_refl (0:ℝ))
    exact ⟨hm,C,fun k => by simpa only [zero_mul,add_zero,one_mul] using hC k⟩
  have hSpec (r) : ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      ∀ x, radialAngularInverse d x = (p r t x : ℂ) := by
    obtain ⟨_,_,h⟩ := (hp r).moments hI isCompact_singleton (singleton_subset_iff.mpr ht) 0
    obtain ⟨d,hd,hi,he,_⟩ := h t (mem_singleton _)
    exact ⟨d,hd,hi,he⟩
  choose d hd hi he using hSpec
  have hq' (r) := hq r (d r) (hd r) (hi r) (he r)
  refine ⟨flight_frame_separated_part Finset.univ (fun r _ => hq' r),?_⟩
  intro U hU u v huv
  have hRot (x k w) :
      flightFrameEntrySum i j A (fun r => p r t (U x)) (U k) ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec (flightFrameEntrySum i j A (fun r => p r t x) k w) := by
    have h := flight_frame_high_rotation n U hU x k w
    rw [flight_frame_high_matrix (hF (U x)),flight_frame_high_matrix (hF x)] at h
    exact h
  have hKernel := flight_frame_separated_kernel (fun r => ⟨hd r,hi r⟩) hA hq'
  have hEquiv := flight_frame_rotate_integral U i j A d
    (flight_frame_rotate_entries U i j A hi he hRot) huv
  exact EventuallyEq.trans (hKernel v) (hEquiv.trans (rotate_ae U (EventuallyEq.symm (hKernel u))))

end QG.Scalar.Fields
