import QG.Scalar.Measurements.Stations.Pulses.StationMomentControl
import QG.Scalar.Measurements.Stations.Pulses.StationPulseTail

/-! Count tails after a unitary pullback of the centred quadratic. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Canonical.StationFlags

set_option autoImplicit false

/-- The true count gap converts a full order of moment control into a
power of the ratio of centred cost to gap. -/
theorem stationMomentTail {H K Y Z : Hilbert} {ι κ : Type} [Fintype ι]
    (T : Columns H κ) (J : Split H K Y) (n : κ → ℕ) (cap : ℕ)
    {E : Submodule ℂ Z.E} {R : AxisIndex ι → Module.End ℂ Z.E}
    {W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ} (V : Unitary Z Y)
    (M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (hM : Mᵀ = M) (θ : ℝ)
    (h : ∀ u ∈ E, ∀ i a b, ⟪J.pair (T.V i a) b, V (stationMomentShift R M θ u)⟫_ℂ =
      (n i:ℂ) * ⟪J.pair (T.V i a) b, V u⟫_ℂ)
    {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (hgap : d ≤ (cap:ℝ) - ((M*W).trace-θ))
    (hcost : stationMomentCost W M (M*W).trace ≤ d*r)
    {m : ℕ} {v : Z.E} {b : ℝ} (hv : StationMomentControl E R W m v b) :
    let P := J.left.pull (stationColumnProjection T {i | n i ≤ cap})
    ‖P (V v) - V v‖ ≤ b * r^m := by
  let μ := (M*W).trace - θ
  let Q := stationMomentShift R M (M*W).trace
  let cost := stationMomentCost W M (M*W).trace
  have hShift (u : Z.E) : Q u = stationMomentShift R M θ u - (μ:ℂ) • u := by
    simp only [Q, μ, stationMomentShift, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Complex.ofReal_sub, sub_smul]
    abel
  have hCentered (u : Z.E) (hu : u ∈ E) (i : κ) (a : T.rem.E) (β : K.E) :
      ⟪J.pair (T.V i a) β, V (Q u)⟫_ℂ =
        (((n i:ℝ)-μ:ℝ):ℂ) * ⟪J.pair (T.V i a) β, V u⟫_ℂ := by
    have hCast : (((n i:ℝ)-μ:ℝ):ℂ) = (n i:ℂ) - (μ:ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
    rw [hShift, map_sub, map_smul, inner_sub_right, inner_smul_right, h u hu,
      hCast, sub_mul]
  have hPower (k : ℕ) {u : Z.E} {B : ℝ} (hu : StationMomentControl E R W k u B) :
      ∃ w : Z.E, ‖w‖ ≤ B * cost^k ∧ ∀ i a β,
        ⟪J.pair (T.V i a) β, V w⟫_ℂ =
          ((((n i:ℝ)-μ)^k:ℝ):ℂ) * ⟪J.pair (T.V i a) β, V u⟫_ℂ := by
    induction k generalizing u B with
    | zero =>
      refine ⟨u, ?_, fun i a β => ?_⟩
      · simpa only [pow_zero, mul_one] using hu.base.2
      · rw [pow_zero, Complex.ofReal_one, one_mul]
    | succ k ih =>
      obtain ⟨w, hw, hrow⟩ := ih (hu.step M (M*W).trace hM)
      refine ⟨w, hw.trans_eq ?_, fun i a β => ?_⟩
      · rw [pow_succ]; ring
      · rw [hrow, hCentered u hu.base.1, pow_succ, Complex.ofReal_mul, mul_assoc]
  obtain ⟨w, hw, hrow⟩ := hPower m hv
  let gap := (cap:ℝ) - μ
  have hgap₀ : 0 < gap := hd.trans_le hgap
  have hTail := stationPulseTail T J n cap m μ (sub_pos.mp hgap₀) (V v) (V w) hrow
  let P := J.left.pull (stationColumnProjection T {i | n i ≤ cap})
  change ‖P (V v) - V v‖ ≤ b * r^m
  apply le_of_mul_le_mul_left _ (pow_pos hgap₀ m)
  have hcost₀ : 0 ≤ cost := add_nonneg (norm_nonneg M) (abs_nonneg _)
  have hcost' : cost ≤ gap*r := hcost.trans (mul_le_mul_of_nonneg_right hgap hr)
  have hb : 0 ≤ b := (norm_nonneg v).trans hv.base.2
  calc
    gap^m * ‖P (V v) - V v‖ ≤ ‖V w‖ := hTail
    _ ≤ b * cost^m := by rwa [V.norm_map]
    _ ≤ b * (gap*r)^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcost₀ hcost' m) hb
    _ = gap^m * (b * r^m) := by rw [mul_pow]; ring

end QG.Scalar.Measurements.Stations
