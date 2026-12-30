import QG.Scalar.Fields.Flight.Columns.FlightFrameOrbit

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open Metric

def flightFrameAngularHigh (a : Space3 → ℂ) (j : ℕ) (k : Space3) : ℂ :=
  if 1 ≤ ‖k‖ then a (‖k‖⁻¹ • k) / (‖k‖ : ℂ)^j else 0

theorem flight_frame_angular_high {a : Space3 → ℂ}
    (ha : ContinuousOn a (sphere 0 1)) {j : ℕ} (hj : 1 ≤ j) {b : ℝ} (hb : 0 ≤ b) :
    Measurable (flightFrameAngularHigh a j) ∧
    (∃ M ≥ (0:ℝ), ∀ k, (1+b*‖k‖) * ‖flightFrameAngularHigh a j k‖ ≤ M) ∧
    ∀ {r : ℝ}, 0 < r → ∀ k : Space3, 1 ≤ r * ‖k‖ →
      flightFrameAngularHigh a j (r • k) = (r : ℂ)⁻¹ ^ j * (a (‖k‖⁻¹ • k) / (‖k‖ : ℂ)^j) := by
  let S : Set Space3 := {k | 1 ≤ ‖k‖}
  have hS : IsClosed S := isClosed_le continuous_const continuous_norm
  have hPos (k : Space3) (hk : k ∈ S) : 0 < ‖k‖ := zero_lt_one.trans_le hk
  have hSphere : MapsTo (fun k : Space3 => ‖k‖⁻¹ • k) S (sphere 0 1) := by
    intro k hk
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hPos k hk).ne']
  have hDir : ContinuousOn (fun k : Space3 => ‖k‖⁻¹ • k) S :=
    (continuous_norm.continuousOn.inv₀ (fun k hk => (hPos k hk).ne')).smul continuousOn_id
  have hDen : Continuous (fun k : Space3 => (‖k‖ : ℂ) ^ j) :=
    (Complex.continuous_ofReal.comp continuous_norm).pow j
  have hHigh : ContinuousOn (fun k : Space3 => a (‖k‖⁻¹ • k) / (‖k‖ : ℂ) ^ j) S :=
    (ha.comp hDir hSphere).div hDen.continuousOn (fun k hk =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hPos k hk).ne'))
  refine ⟨?_, ?_, ?_⟩
  · have hm := hHigh.measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const
      hS.measurableSet
    convert hm using 1
    funext k
    by_cases hk : 1 ≤ ‖k‖ <;> simp [flightFrameAngularHigh, S, Set.piecewise, hk]
  · obtain ⟨A, hA⟩ := (isCompact_sphere (0 : Space3) 1).exists_bound_of_continuousOn ha
    let K := max 0 A
    have hK : 0 ≤ K := le_max_left _ _
    have hM : 0 ≤ (1 + b) * K := mul_nonneg (by positivity) hK
    refine ⟨(1 + b) * K, hM, fun k => ?_⟩
    by_cases hk : 1 ≤ ‖k‖
    · rw [flightFrameAngularHigh, ite_eq_left hk, norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg k), ← mul_div_assoc]
      have hPow : ‖k‖ ≤ ‖k‖ ^ j := by
        simpa only [pow_one] using pow_le_pow_right₀ hk hj
      apply (div_le_iff₀ (pow_pos (hPos k hk) _)).mpr
      have hWeight : 1 + b * ‖k‖ ≤ (1 + b) * ‖k‖ := by
        rw [add_mul, one_mul]
        exact add_le_add hk le_rfl
      have hBound : ‖a (‖k‖⁻¹ • k)‖ ≤ K :=
        (hA _ (hSphere hk)).trans (le_max_right _ _)
      calc
        _ ≤ ((1 + b) * ‖k‖) * K :=
          mul_le_mul hWeight hBound (norm_nonneg _) (by positivity)
        _ = ((1 + b) * K) * ‖k‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow hM
    · rw [flightFrameAngularHigh, ite_eq_right hk, norm_zero, mul_zero]
      exact hM
  · intro r hr k hk
    have hNorm : ‖r • k‖ = r * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hDirection : ‖r • k‖⁻¹ • (r • k) = ‖k‖⁻¹ • k := by
      rw [hNorm, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    rw [flightFrameAngularHigh, ite_eq_left (show 1 ≤ ‖r • k‖ by rwa [hNorm]), hDirection,
      hNorm, Complex.ofReal_mul, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring

end QG.Scalar.Fields
