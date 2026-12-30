import QG.Scalar.Fields.Flight.Columns.FlightFrameAngularHigh
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableVector
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance

/-! Read the chosen Cartesian multipliers on a plane wave. The
rotation and scaling laws are identities of the entire matrix,
independent of the particular finite separation. -/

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

def flightFrameEntrySum (i j : ι → Component) (a : ι → Space3 → ℂ)
    (p : ι → ℂ) (k : Space3) (w : Fibre) : Fibre :=
  ∑ r, Pi.single (i r) (p r * conj (a r (-k)) * w (j r))

def flightFrameHighMatrix (n : ℕ) (F : Space3 → Mat) (k : Space3) : Mat :=
  if 1 ≤ ‖k‖ then ((‖k‖ : ℂ)^n)⁻¹ • F (‖k‖⁻¹ • k) else 0

theorem flight_frame_high_matrix {F : Space3 → Mat} {i j : ι → Component}
    {a : ι → Space3 → ℂ} {p : ι → ℂ}
    (h : ∀ k : Space3, k ≠ 0 → ∀ w, (F k).mulVec w = flightFrameEntrySum i j a p k w)
    (n : ℕ) (k : Space3) (w : Fibre) :
    (flightFrameHighMatrix n F k).mulVec w =
      flightFrameEntrySum i j (fun r => flightFrameAngularHigh (a r) n) p k w := by
  by_cases hk : 1 ≤ ‖k‖
  · have h₀ : 0 < ‖k‖ := zero_lt_one.trans_le hk
    have hn : ‖k‖⁻¹ • k ≠ 0 :=
      smul_ne_zero (inv_ne_zero h₀.ne') (norm_pos_iff.mp h₀)
    rw [flightFrameHighMatrix,ite_eq_left hk,Matrix.smul_mulVec,h _ hn]
    simp only [flightFrameEntrySum,Finset.smul_sum,flightFrameAngularHigh,norm_neg,ite_eq_left hk,
      smul_neg,map_div₀,map_pow,Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Pi.single_smul',smul_eq_mul]
    congr 1
    ring
  simp [flightFrameHighMatrix,flightFrameEntrySum,flightFrameAngularHigh,hk]

theorem flight_frame_high_scale (n : ℕ) (F : Space3 → Mat) {r : ℝ} (hr : 0 < r)
    (k : Space3) (hk : 1 ≤ r * ‖k‖) :
    flightFrameHighMatrix n F (r • k) =
      ((r : ℂ)⁻¹ ^ n) • (((‖k‖ : ℂ)^n)⁻¹ • F (‖k‖⁻¹ • k)) := by
  have hNorm : ‖r • k‖ = r * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hDirection : ‖r • k‖⁻¹ • (r • k) = ‖k‖⁻¹ • k := by
    rw [hNorm,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
  rw [flightFrameHighMatrix,ite_eq_left (show 1 ≤ ‖r • k‖ by rwa [hNorm]),hDirection,
    hNorm,Complex.ofReal_mul,mul_pow,mul_inv,inv_pow,smul_smul]

theorem flight_frame_high_rotation {F : Space3 → Space3 → Mat} (n : ℕ) (U : Rot)
    (h : ∀ x, ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
      (F (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec ((F x k).mulVec w)) (x k : Space3) (w : Fibre) :
    (flightFrameHighMatrix n (F (U x)) (U k)).mulVec ((componentRotation U).mulVec w) =
      (componentRotation U).mulVec ((flightFrameHighMatrix n (F x) k).mulVec w) := by
  simp only [flightFrameHighMatrix,U.norm_map,← map_smul]
  by_cases hk : 1 ≤ ‖k‖
  · have hnorm : ‖k‖⁻¹ • k ∈ sphere (0:Space3) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
        inv_mul_cancel₀ (zero_lt_one.trans_le hk).ne']
    rw [ite_eq_left hk,ite_eq_left hk,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,h x _ hnorm]
  simp [hk]

end QG.Scalar.Fields
