import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowGenerator

/-! Separate the carrier phase and generator remainder in the scalar time derivative. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false

local notation "Slots" => Component → FourierLp

theorem flight_frame_time_chain {l h t D B C R : ℝ} (hD : 0 ≤ D)
    (ht : |t| ≤ R) {ω : ℝ} {z d w P : Slots}
    {s : ℝ} {u : ℝ → ℂ} {Z : (Slots) →L[ℂ] ℂ} (hZ : ‖Z‖ ≤ D)
    (hP : ‖P - (((l:ℂ)^2 * (ω:ℂ)) • z + (l:ℂ) • w)‖ ≤ B)
    (hz : u s = Z z)
    (hder : ∃ e : ℂ, ‖e‖ ≤ C ∧ HasDerivAt u
      (Z ((-Complex.I * ((l^2 * h : ℝ):ℂ)) • z + (l:ℂ) • d +
        t • (Complex.I • P)) + (t:ℂ) * e) s) :
    ∃ e : ℂ, ‖e‖ ≤ R * (D * B + C) ∧ HasDerivAt u
      (Complex.I * ((l^2 * (t * ω - h) : ℝ):ℂ) * u s +
        (l:ℂ) * Z (d + (t:ℂ) • (Complex.I • w)) + e) s := by
  obtain ⟨e₀, he₀, hu⟩ := hder
  let approx : Slots := (((l : ℂ)^2 * (ω : ℂ)) • z + (l : ℂ) • w)
  let residual := P - approx
  let e : ℂ := (t : ℂ) * (Complex.I * Z residual + e₀)
  have hResidual : ‖residual‖ ≤ B := hP
  have hProjection : ‖Z residual‖ ≤ D * B :=
    (Z.le_opNorm residual).trans (mul_le_mul hZ hResidual (norm_nonneg _) hD)
  have hError : ‖Complex.I * Z residual + e₀‖ ≤ D * B + C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    exact add_le_add hProjection he₀
  refine ⟨e, ?_, hu.congr_deriv ?_⟩
  · change ‖(t : ℂ) * (Complex.I * Z residual + e₀)‖ ≤ R * (D * B + C)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ht hError (norm_nonneg _) ((abs_nonneg t).trans ht)
  · have hSplit : approx + residual = P := by
      dsimp only [residual]
      abel
    have hGenerator : Z P =
        ((l : ℂ)^2 * (ω : ℂ)) * Z z + (l : ℂ) * Z w + Z residual := by
      calc
        Z P = Z (approx + residual) := congrArg Z hSplit.symm
        _ = _ := by simp only [approx, map_add, map_smul, smul_eq_mul]
    rw [hz]
    simp only [map_add, map_smul, Z.map_smul_of_tower t, Complex.real_smul, smul_eq_mul]
    rw [hGenerator]
    dsimp only [e]
    push_cast
    ring

end QG.Scalar.Fields
