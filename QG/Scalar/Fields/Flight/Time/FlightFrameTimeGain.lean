import QG.Scalar.Fields.Flight.Time.FlightFrameTimeInterpolate
import QG.Scalar.Fields.Flight.Screen.FlightFrameHessian

/-! Transfer the uniform energy error of the restored time velocity to the
physical amplitude norm. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem flight_frame_time_gain {c : Constants} (F : EinsteinFlow c)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K) {z : (ℝ × ℝ) × ℝ → Amp}
    (hBall : ∀ q ∈ K, inBall F.gradient.radius (z q))
    (hZ : ContinuousOn (coordinates 2 ∘ z) K) :
    ∃ A ≥ (1:ℝ), ∀ q ∈ K, ∀ n : ℕ, ∀ {l L : ℝ}, 2 ≤ l → 0 ≤ L →
      ∀ {v w : amplitudeSpace}, ‖v‖ ≤ L → ‖w‖ ≤ L*l^2 →
      let d := flightFrameRestore c l w -
        vectorField (F.gradient.linearization (z q) (flightFrameRestore c l v))
      normAmp d ≤ L*(l⁻¹)^(2*n+2) →
      Amplitude (toAmp c d) ∧ normAmp (toAmp c d) ≤ A*L*(l⁻¹)^n := by
  obtain ⟨J, hJ, hHessian⟩ := flight_frame_hessian F hK hBall hZ
  let B := max 1 ((Real.sqrt c.hbar)⁻¹ + c.hbar⁻¹ * (J * Real.sqrt c.hbar))
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨Real.sqrt B, Real.one_le_sqrt.mpr hB, ?_⟩
  intro q hq n l L hl hL v w hv hw d hd
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  obtain ⟨hvAmp, hvPoint⟩ := flight_frame_rep v
  have hvNorm : normAmp (frameRep v.val) = ‖v‖ :=
    (ampLp_norm hvAmp).symm.trans (congrArg norm (congrArg Subtype.val hvPoint))
  have hvRestore : SmoothEnergy (flightFrameRestore c l v) ∧
      normAmp (flightFrameRestore c l v) ≤ Real.sqrt c.hbar * l^2 * ‖v‖ := by
    rw [← hvNorm]
    exact (flight_frame_plane c hl₁).1 hvAmp
  let G := F.gradient.linearization (z q)
  let g := G (flightFrameRestore c l v)
  have hg : X 2 g := F.gradient.linearization_X _ _
  have hZero : G 0 =ᵐ[volume] 0 := by
    apply QG.Canonical.SmallBranch.ae_eq_of_coordinates_eq (F.gradient.linearization_X _ _) (x_zero 2)
    rw [F.gradient.coordinates_linearization (hBall q hq), coordinates_zero, map_zero]
  have hgNorm : normAmp g ≤ J * (Real.sqrt c.hbar * l^2 * L) := by
    have hDiff := (hHessian q hq).2 (hvRestore.1 2) (x_zero 2)
    change normAmp (g - G 0) ≤ J * normAmp (flightFrameRestore c l v - 0) at hDiff
    have hUnweighted : normAmp g ≤ J * normAmp (flightFrameRestore c l v) := by
      simpa only [DifferenceProof.normCongr ((EventuallyEq.rfl (f := g)).sub hZero), sub_zero]
        using hDiff
    exact hUnweighted.trans (mul_le_mul_of_nonneg_left
      (hvRestore.2.trans (mul_le_mul_of_nonneg_left hv (by positivity))) (zero_le_one.trans hJ))
  obtain ⟨hdAmp, hSquare⟩ := flight_frame_time_interpolate c hl₁ w hg
  have hLl : 0 ≤ L*l^2 := mul_nonneg hL (sq_nonneg l)
  have hCoeff : (Real.sqrt c.hbar)⁻¹ * ‖w‖ + c.hbar⁻¹ * normAmp g ≤ B * (L*l^2) := by
    calc
      _ ≤ (Real.sqrt c.hbar)⁻¹ * (L*l^2) +
          c.hbar⁻¹ * (J * (Real.sqrt c.hbar * l^2 * L)) :=
        add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
          (mul_le_mul_of_nonneg_left hgNorm (inv_nonneg.mpr c.quantum.le))
      _ = ((Real.sqrt c.hbar)⁻¹ + c.hbar⁻¹ * (J * Real.sqrt c.hbar)) * (L*l^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hLl
  have hPower : l^2 * (l⁻¹)^(2*n+2) = ((l⁻¹)^n)^2 := by
    rw [Nat.mul_comm 2 n, Nat.add_comm (n * 2) 2, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hl₀.ne', one_pow, one_mul, pow_mul]
  refine ⟨hdAmp, le_of_sq_le_sq ?_ (by positivity)⟩
  calc
    normAmp (toAmp c d)^2 ≤
        ((Real.sqrt c.hbar)⁻¹ * ‖w‖ + c.hbar⁻¹ * normAmp g) * normAmp d := hSquare
    _ ≤ (B * (L*l^2)) * (L*(l⁻¹)^(2*n+2)) :=
      mul_le_mul hCoeff hd (Real.sqrt_nonneg _) (mul_nonneg hB₀ hLl)
    _ = B * L^2 * (l^2 * (l⁻¹)^(2*n+2)) := by ring
    _ = (Real.sqrt B * L * (l⁻¹)^n)^2 := by
      rw [hPower, mul_pow, mul_pow, Real.sq_sqrt hB₀]

end QG.Scalar.Fields
