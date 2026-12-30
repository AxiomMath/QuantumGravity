import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadStrictCone
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

/-! The first-order energy profile gives a strict cone defect in a free frame. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein QG.Scalar.Laboratory
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xNorm_zero_eq_normAmp)
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false

theorem broad_energy_nonzero (c : Constants) {u : Amp} (hne : ¬ u =ᵐ[volume] 0) :
    ¬ toEnergy c u =ᵐ[volume] 0 := by
  intro hZero
  apply hne
  filter_upwards [toAmp_toEnergy c u, hZero] with k hk hEnergy
  rw [← hk]
  simp only [toAmp, weightedAmp, hEnergy, Pi.zero_apply, smul_zero]

private theorem flux_free_flight (t : ℝ) (y : Amp) : flux (freeFlight t y) = flux y := by
  unfold flux
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    simp [ScalarModel.sq, freeFlight, Complex.norm_exp, Complex.mul_re]

theorem broad_rotated_strict {c : Constants} {W : Canonical.RadialDelay.Windows}
    {δ a : ℝ} {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {s : ℕ → ℝ} {T : ℝ}
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a)
    (hx : BroadEntry c L b x) (hu : Annular u) (hne : ¬ u =ᵐ[volume] 0)
    (hFirst : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      xNorm 0 (toEnergy c (freeFlight (T-s n) (x n)) - b n • freeFlight T (toEnergy c u)) ≤
        C * (broadShareCost W δ a L b n * (b n)^2)) :
    ∃ η > (0:ℝ), ∀ᶠ n in atTop,
      η * (b n)^2 ≤ xNorm 0 (toEnergy c (x n))^2 - ‖flux (toEnergy c (x n))‖ := by
  let y (n : ℕ) := freeFlight (T-s n) (toEnergy c (x n))
  let Y := freeFlight T (toEnergy c u)
  let D := broadShareCost W δ a L b
  have hy (n : ℕ) : Amplitude (y n) :=
    freeFlight_valid _ (amplitude_norm_of_order
      (newton_energy_label c 0 (hx.input.valid n) (hx.input.weighted n 1)).1).1
  have hY : Amplitude Y := freeFlight_valid T (amplitude_norm_of_order
    (newton_energy_label c 0 hu.1 (response_annular_label_weight hu 1)).1).1
  have hYne : ¬ Y =ᵐ[volume] 0 := by
    intro hZero
    apply broad_energy_nonzero c hne
    filter_upwards [hZero] with k hk
    funext i
    have hi := congrFun hk i
    change Complex.exp (-Complex.I * (T * ‖k‖ : ℝ)) * toEnergy c u k i = 0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (Complex.exp_ne_zero _)
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  obtain ⟨C, hC, hSize⟩ := hFirst
  have hClose : Tendsto (fun n => normAmp ((b n)⁻¹ • y n - Y)) atTop (𝓝 0) := by
    have hDecay := (broad_share_rate (W := W) hδ ha hs).const_mul C
    apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) _
      (by simpa only [D, mul_zero] using hDecay)
    filter_upwards [hb, hSize] with n hbn hSizeN
    let r := y n - b n • Y
    have hr : Amplitude r := amplitude_sub (hy n) (line_valid hY _)
    have hBound : normAmp r ≤ C * (D n * (b n)^2) := by
      simpa only [r, y, Y, D, xNorm_zero_eq_normAmp, toEnergy_flight] using hSizeN
    have hDiff : (b n)⁻¹ • y n - Y = (b n)⁻¹ • r := by
      dsimp only [r]
      rw [smul_sub, inv_smul_smul₀ hbn]
    have hD : 1 ≤ D n := broad_share_cost W δ a L b n
    have hSquare : D n ≤ (D n)^2 := by
      simpa only [pow_two] using le_mul_of_one_le_left (zero_le_one.trans hD) hD
    calc
      _ = |(b n)⁻¹| * normAmp r := by
        change normAmp ((b n)⁻¹ • y n - Y) = _
        rw [hDiff]
        exact normAmp_real_smul _ hr
      _ ≤ |(b n)⁻¹| * (C * (D n * (b n)^2)) :=
        mul_le_mul_of_nonneg_left hBound (abs_nonneg _)
      _ = C * (D n * |b n|) := by
        rw [abs_inv, ← sq_abs (b n)]
        field_simp [abs_ne_zero.mpr hbn]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSquare (abs_nonneg _)) hC
  obtain ⟨η, hη, hTail⟩ := broad_strict_tail hb hy hY hYne hClose
  exact ⟨η, hη, hTail.mono fun n hn => by
    simpa only [y, newton_free_flight_xNorm, flux_free_flight] using hn⟩

end QG.Scalar.Dynamics.Radiation
