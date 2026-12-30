import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowLocalization
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingAttainedRange
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

/-! The coherent bound on the dilated relative bank passes to the same
coefficients in the literal attained shell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

namespace QG.Scalar.Microscopic.PhysicalFillingWindowTransfer

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open QG.Scalar.Binding.PressureFillingDilation (momentumDilation)
open QG.Scalar.Binding.PressureFillingWindowLocalization (windowOp_read_bound)
open QG.Scalar.Binding.PressureFillingFinalWindow (windowOp)
open QG.Scalar.Binding.PressureFillingWindowFourier (windowKernel)
open QG.Scalar.Binding.PressureFillingNeutralSpectral (translation)

variable {c : Constants} {H : Hilbert} (x : Realized c)

/-- This is the only exterior estimate needed on the normalized dilated
input. It uses the full coherent coefficient space with one common orbit. -/
def ShortFlight (V : Iso H x.H) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (r A ρ ε : ℝ) : Prop :=
  ∀ (u : H.E) (t : ℝ) (y : Space3), |t| < ρ → ‖y‖ < ρ →
    ‖test x ha r n (translation x (A • y) (x.F.free (-(A * c.length * t)) (V u)))‖
      ≤ ε * ‖u‖

/-- The dimension-free coefficient estimate keeps both the actual spectral
window and the given bounded polar inverse. -/
theorem shell_test {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (p : ℕ) :
    ∃ C ≥ 0, ∀ {R A σ a : ℝ}, 1 ≤ R → 0 < A → 0 < σ → R ^ δ ≤ A * σ →
      ∀ (ha : 0 < a) (n : ℕ) (r e : ℝ) (V W : Iso H x.H) (P : Op H) {B ε : ℝ},
        ‖P‖ ≤ B → 0 ≤ ε →
        (∀ u, W u = windowOp x e σ (V (P u))) →
        ShortFlight x V ha n r A ρ ε →
        ∀ u, ‖test x ha r n (W u)‖ ≤
          (((∫ z, ‖windowKernel z‖) * ε + C / R ^ p) * B) * ‖u‖ := by
  obtain ⟨C, hC, hRead⟩ := windowOp_read_bound x hδ hρ p
  refine ⟨C, hC, ?_⟩
  intro R A σ a hR hA hσ hWidth ha n r e V W P B ε hP hε hW hShort u
  have hBound := hRead hR hA hσ hWidth (test x ha r n) e (V (P u))
    (ε * ‖V (P u)‖) (mul_nonneg hε (norm_nonneg _))
    (fun t y ht hy => by simpa only [V.norm_map] using hShort (P u) t y ht hy)
  rw [hW u]
  have hT := QG.Scalar.Binding.PressureFillingOccupationLocalization.test_norm x ha r n
  have hTail : 0 ≤ C / R ^ p := div_nonneg hC (pow_nonneg (zero_le_one.trans hR) _)
  have hCoef : 0 ≤ (∫ z, ‖windowKernel z‖) * ε + C / R ^ p :=
    add_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hε) hTail
  calc
    _ ≤ ((∫ z, ‖windowKernel z‖) * ε + ‖test x ha r n‖ * (C / R ^ p)) * ‖V (P u)‖ := by
      simpa only [add_mul, mul_assoc] using hBound
    _ ≤ ((∫ z, ‖windowKernel z‖) * ε + C / R ^ p) * ‖P u‖ := by
      rw [V.norm_map]
      refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hTail
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (P.le_of_opNorm_le hP u) hCoef

/-- The actual common restoration preserves every prior support test,
including the fixed degree and the original strict charge window. -/
theorem restore_supported {v : x.H.E} {profile : ∀ n, Shell n → Spins n → Prop}
    (hv : Supported x v profile) (X : Space3) :
    Supported x (restore x 0 X v) profile := by
  intro n
  filter_upwards [PhysicalRecoilMomentum.restore_wave_momentum X v n, hv n] with k hX hV σ hσ
  exact hV σ fun hz => hσ (by rw [hX, hz, mul_zero])

theorem wave_off_of_supported {n : ℕ} {v : x.H.E}
    {profile : ∀ m, Shell m → Spins m → Prop}
    (hv : Supported x v profile) (hDegree : ∀ m k σ, profile m k σ → m = n) :
    ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0 := by
  intro m hm
  filter_upwards [hv m] with k hk
  funext σ
  exact not_not.mp fun h => hm (hDegree m k σ (hk σ h))

end QG.Scalar.Microscopic.PhysicalFillingWindowTransfer
