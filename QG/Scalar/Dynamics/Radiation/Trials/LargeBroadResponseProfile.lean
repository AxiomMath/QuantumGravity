import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcFirst
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetStep
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

/-! The rotating-frame profile gives the normalized free ray on the whole signed interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein Canonical.BH.RegularFlow
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_smul x_smul)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newton_free_flight_xNorm)
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private flight_sub_smul from QG.Scalar.Dynamics.Radiation.Counting.PulseJetStep
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false

theorem broad_response_profile {c : Constants} {T : ℝ} {y : ℕ → ℝ → Amp} {u : Amp}
    {L b : ℕ → ℝ} {W : Canonical.RadialDelay.Windows} {δ a : ℝ}
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a)
    (hu : SmoothEnergy (toEnergy c u))
    (hy : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, SmoothEnergy (y n s))
    (hf : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      xNorm m (toEnergy c (freeFlight (T-s) (toAmp c (y n s))) -
        b n • freeFlight T (toEnergy c u)) ≤ C * (broadShareCost W δ a L b n * (b n)^2)) :
    ∀ m, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      xNorm m ((b n)⁻¹ • y n s - freeFlight s (toEnergy c u)) ≤ ε := by
  intro m ε hε
  obtain ⟨C, hC, hProfile⟩ := hf m
  let G := broadShareCost W δ a L b
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hRate : Tendsto (fun n => C * ((G n)^2 * |b n|)) atTop (𝓝 0) := by
    simpa only [G, mul_zero] using ((broad_share_rate (W := W) hδ ha hs).const_mul C)
  filter_upwards [hb, hy, hProfile, hRate.eventually_le_const hε] with n hbn hSmooth hProfile hSmall s hs₀
  let d := y n s - b n • freeFlight s (toEnergy c u)
  have hd : X m d := x_sub (hSmooth s hs₀ m) (x_smul (b n) (freeFlight_X s (hu m)))
  have hRotate : freeFlight (T-s) d = freeFlight (T-s) (y n s) -
      b n • freeFlight T (toEnergy c u) := by
    rw [show d = y n s - b n • freeFlight s (toEnergy c u) from rfl,
      flight_sub_smul, ← freeFlight_add_time, show s + (T-s) = T by ring]
  have hEq : toEnergy c (freeFlight (T-s) (toAmp c (y n s))) -
      b n • freeFlight T (toEnergy c u) =ᵐ[volume] freeFlight (T-s) d := by
    rw [toEnergy_flight, hRotate]
    exact (flight_congr _ (toEnergy_toAmp c (y n s))).sub EventuallyEq.rfl
  have hNorm : xNorm m d ≤ C * (G n * (b n)^2) := by
    rw [← newton_free_flight_xNorm m (T-s) d, ← xNorm_eq_of_ae m hEq]
    exact hProfile s hs₀
  have hScale : (b n)⁻¹ • d = (b n)⁻¹ • y n s - freeFlight s (toEnergy c u) := by
    rw [show d = y n s - b n • freeFlight s (toEnergy c u) from rfl,
      smul_sub, smul_smul, inv_mul_cancel₀ hbn, one_smul]
  have hG : 1 ≤ G n := broad_share_cost W δ a L b n
  have hG₂ : G n ≤ (G n)^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (zero_le_one.trans hG) hG
  rw [← hScale, xNorm_smul _ hd, abs_inv]
  calc
    _ ≤ |b n|⁻¹ * (C * (G n * (b n)^2)) :=
      mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr (abs_nonneg _))
    _ = C * (G n * |b n|) := by
      rw [← sq_abs (b n)]
      field_simp [abs_ne_zero.mpr hbn]
    _ ≤ C * ((G n)^2 * |b n|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG₂ (abs_nonneg _)) hC
    _ ≤ ε := hSmall

end QG.Scalar.Dynamics.Radiation
