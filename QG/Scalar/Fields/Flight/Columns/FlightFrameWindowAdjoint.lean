import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionProduct
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionSum
import QG.Scalar.Fields.Flight.Columns.FlightFrameSepHomogeneous
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionExpansion
import QG.Scalar.Fields.Flight.Columns.FlightFrameOpAdjoint

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

theorem FlightFrameDegree.window_adjoint (h : FlightFrameDegree I d F a)
    (hI : IsOpen I) :
    ∃ Y : ℕ → E → Symbol, FlightFrameExpansion I d (fun t l => star (W (F t) l))
      Y (fun k => conj (a k)) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → Y 0 t x k = conj (F t x k) := by
  classical
  obtain ⟨ι, hι, p, c, b, hp, hb, hd, hF, ha⟩ := h.sep.homogeneous h.hom h.flat
  let q (i : ι) (k : Space3) := conj (b i k)
  have hq (i : ι) : ContDiffOn ℝ ∞ (q i) {0}ᶜ :=
    Complex.conjCLE.contDiff.comp_contDiffOn (hb i)
  have hqd (i : ι) : FlightFrameHomogeneous d (q i) := by
    intro r hr k hk
    dsimp only [q]
    rw [hd i r hr k hk]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hReal (k : Space3) : conj (flightFrameWindow k) = flightFrameWindow k := by
    rw [flightFrameWindow, Complex.conj_ofReal]
  let P (i : ι) (t : E) := flightFramePositionOp (fun x => (p i t x : ℂ))
  let M (i : ι) (l : ℝ) := W (fun _ => q i) l
  have hPAdj (i : ι) (t : E) (ht : t ∈ I) : star (P i t) = P i t := by
    obtain ⟨_, _, hBounds⟩ := (hp i).multiplier hI isCompact_singleton (singleton_subset_iff.mpr ht)
    obtain ⟨_, hm, hC, _⟩ := hBounds t (mem_singleton t)
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    simpa only [P, Complex.conj_ofReal] using flight_frame_position_adjoint hm hC u v
  have hMAdj (i : ι) (l : ℝ) : star (W (fun _ => b i) l) = M i l := by
    let m : Space3 → ℂ := fun k => (flightFrameWindow * b i) ((l ^ 2)⁻¹ • k)
    have hSymbol : (fun k => conj (m k)) =
        fun k => (flightFrameWindow * q i) ((l ^ 2)⁻¹ • k) := by
      funext k
      simp only [m, Pi.mul_apply, map_mul, hReal, q]
    obtain ⟨hSmooth, hSupport⟩ := flight_frame_window_smooth (hb i)
    obtain ⟨_, _, hBounds⟩ := flight_frame_scaled_multiplier hSmooth hSupport
    obtain ⟨hm, hC, _, _⟩ := hBounds (l ^ 2)⁻¹
    dsimp only [M]
    rw [flight_frame_window_momentum (hb i), flight_frame_window_momentum (hq i),
      ← hSymbol, ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact flight_frame_momentum_adjoint hm hC u v
  have hAdj (t : E) (ht : t ∈ I) (l : ℝ) :
      star (W (F t) l) = ∑ i, M i l ∘L P i t := by
    rw [(flight_frame_window_entry hI hp hb ht (H := F t) (hF t ht) l).window,
      ContinuousLinearMap.star_eq_adjoint, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (P i t ∘L flightFrameMomentumOp
      (fun k => (flightFrameWindow * b i) ((l ^ 2)⁻¹ • k))).adjoint = M i l ∘L P i t
    rw [← flight_frame_window_momentum (hb i), ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      hMAdj, hPAdj i t ht]
  have hComponent (i : ι) : ∃ Z : Coefficients,
      FlightFrameExpansion I d (fun t l => M i l ∘L P i t) Z (fun k => q i k * (c i : ℂ)) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → Z 0 t x k = q i k * (p i t x : ℂ) := by
    have hMomentum := (FlightFrameDegree.momentum (I := I) (hq i) (hqd i)).window hI
    obtain ⟨Z, hZ, hLead⟩ := hMomentum.compose ((hp i).expansion hI) hI
    refine ⟨Z, ?_, fun t ht x k hk => ?_⟩
    · change FlightFrameExpansion I (d + 0) (fun t l => M i l ∘L P i t) Z
        (fun k => q i k * (c i : ℂ)) at hZ
      simpa only [add_zero] using hZ
    · simpa [flightFrameLeading] using hLead t ht x k hk
  choose Z hZ hLead using hComponent
  have hSum := FlightFrameExpansion.sum Finset.univ hI (fun i _ => hZ i)
  refine ⟨fun j t x k => ∑ i, Z i j t x k,
    hSum.congr (fun t ht l _ => hAdj t ht l) (fun _ _ _ _ _ _ => rfl) ?_, ?_⟩
  · intro k hk
    rw [ha k hk]
    simp only [map_sum, map_mul, Complex.conj_ofReal, q]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro t ht x k hk
    rw [hF t ht x k hk]
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun i _ => (hLead i t ht x k hk).trans (mul_comm _ _)

end QG.Scalar.Fields
