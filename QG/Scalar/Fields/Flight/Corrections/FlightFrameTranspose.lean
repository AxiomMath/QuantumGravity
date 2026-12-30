import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenDual
import QG.Scalar.Fields.Flight.Columns.FlightFramePrincipalAdjoint
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolar

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
open Metric

theorem flight_frame_transpose {d : ℝ} {R : E → ℝ → Block} {C : E → Space3 → Space3 → Mat}
    (hI : IsOpen I) (hC : FlightFrameMatrix I d R C 0)
    (hR : ∀ t ∈ I, ∀ l, 2 ≤ l →
      S * R t l * S = R t l ∧ (R t l)ᴴ.map flightFrameFlip = R t l) :
    (∀ t ∈ I, ∀ x, ∀ k ∈ sphere (0:Space3) 1, (C t x (-k))ᵀ = C t x k) ∧
    ∀ t ∈ I, ∀ x k, k ≠ 0 → flightFrameProjector k * C t x k * flightFrameProjector k = C t x k := by
  have hAdjoint (t : E) (ht : t ∈ I) (l : ℝ) (hl : 2 ≤ l) :
      (R t l)ᴴ = (R t l).map flightFrameFlip := by
    have h := (hR t ht l hl).2
    rw [flight_frame_matrix_flip_star] at h
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (congrArg Matrix.conjTranspose h).symm
  constructor
  · intro t ht x k hk
    have hNorm : ‖k‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hk
    have hNonzero : k ≠ 0 := norm_ne_zero_iff.mp (by rw [hNorm]; exact one_ne_zero)
    apply Matrix.ext
    intro i j
    obtain ⟨_, hU, hU₀⟩ := hC i j
    obtain ⟨_, hV, hV₀⟩ := (hC.flip hI) j i
    have hPair (l : ℝ) (hl : 2 ≤ l) (u v : FourierLp) :
        ⟪R t l i j u,v⟫_ℂ = ⟪u,flightFrameFlip (R t l j i) v⟫_ℂ := by
      have hEntry : star (R t l i j) = flightFrameFlip (R t l j i) :=
        congrArg (fun M : Block => M j i) (hAdjoint t ht l hl)
      rw [← hEntry, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h := hU.adjoint hV hI ht hPair k hNorm x
    rw [hU₀ t ht x k hNonzero, hV₀ t ht x k hNonzero] at h
    change star (C t x k i j) = star (C t x (-k) j i) at h
    exact (star_injective h).symm
  · have hProjector : FlightFrameMatrix I 0 (fun _ _ => S)
        (fun _ _ => flightFrameProjector) flightFrameProjector :=
      flight_frame_screen_matrix hI
    have hProjected : FlightFrameMatrix I d (fun t l => S * R t l * S)
        (fun t x k => flightFrameProjector k * C t x k * flightFrameProjector k) (fun _ => 0) := by
      simpa only [zero_add, add_zero, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul] using
        ((hProjector.mul hC hI).mul hProjector hI)
    intro t ht x k hk
    apply Matrix.ext
    intro i j
    obtain ⟨_, hU, hU₀⟩ := (hProjected.sub hC hI) i j
    have hSub : {t} ⊆ I := singleton_subset_iff.mpr ht
    have hError : FlightFrameApproximation {t} 1
        (fun s l => (S * R s l * S - R s l) i j) 0 := by
      apply FlightFrameApproximation.of_eq
      intro s hs l hl
      rw [(hR s (hSub hs) l hl).1, sub_self]
      rfl
    have h := hU.unique_zero hI zero_lt_one isCompact_singleton hSub hError (mem_singleton t) x k hk
    rw [hU₀ t ht x k hk] at h
    change (flightFrameProjector k * C t x k * flightFrameProjector k) i j - C t x k i j = 0 at h
    exact sub_eq_zero.mp h

end QG.Scalar.Fields
