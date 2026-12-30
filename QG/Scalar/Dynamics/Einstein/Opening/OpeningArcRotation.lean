import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArc
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFloor
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquare

/-! Rotation and physical energy bounds for the retained opening arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Geometry
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The approximation by the exact sheared launch persists along the signed arc. -/
theorem OpeningArc.rotation {c : Constants} {N : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ}
    {z : Bool} {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    (h : OpeningArc C w δ a j z L x f) (hx : MiddleInput b x) (hb : ∀ n, 0 < b n)
    {hp : ∀ n, 0 < L n} {u : ℕ → Label}
    (hr : OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (x n)))
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (-1 : ℝ) 1) :
    OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (f n (s n))) := by
  let F (n : ℕ) := f n (s n)
  let p (n : ℕ) := toEnergy c (F n)
  let p₀ (n : ℕ) := toEnergy c (x n)
  let g (n : ℕ) := responseLargeKickCenterLabel (lateShear c) (hp n)
    (amplitude c.hbar (b n • u n))
  have hF (n : ℕ) : Amplitude (F n) := h.valid n (s n)
  have hAe (n : ℕ) : toAmp c (p n) =ᵐ[volume] F n := toAmp_toEnergy c (F n)
  have hP (n : ℕ) : Amplitude (toAmp c (p n)) := (amplitude_congr (hAe n)).mpr (hF n)
  have hG (n : ℕ) := newtonFittedCenter_amplitudes (lateShear c) (hp n)
    (amplitude_valid c.quantum (b n • u n)) (fun m => weighted_amplitude_valid m c.quantum _)
  have hDiff (n : ℕ) : Amplitude (F n - x n) := amplitude_sub (hF n) (hx.valid n)
  have hDiffW (n m : ℕ) : Amplitude (weightAmp (labelWeight m) (F n - x n)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (h.weighted n (s n) m) (hx.weighted n m)
  refine ⟨fun n m => (newton_energy_label c m (hF n) (h.weighted n (s n) (m+1))).1,
    hP, ?_, ?_⟩
  · intro m ε hε
    have hRoot := Real.sqrt_pos.2 c.quantum
    have hHalf := half_pos hε
    filter_upwards [h.relative hx hb (m+1) (div_pos hHalf hRoot),
      hr.2.2.1 m (ε/2) hHalf] with n hDrift hClose
    have hSub : toEnergy c (F n - x n) = p n - p₀ n := by
      funext k
      exact smul_sub _ _ _
    obtain ⟨hX, hNorm⟩ := newton_energy_label c m (hDiff n) (hDiffW n (m+1))
    rw [hSub] at hX hNorm
    have hPrice : xNorm m (p n - p₀ n) ≤ ε/2 * b n := by
      calc
        _ ≤ Real.sqrt c.hbar * (((ε/2) / Real.sqrt c.hbar) * b n) :=
          hNorm.trans (mul_le_mul_of_nonneg_left (hDrift _ (hs n)) hRoot.le)
        _ = _ := by field_simp [hRoot.ne']
    have hLaunch : X m (toEnergy c (g n)) :=
      (newton_energy_label c m (hG n).1 ((hG n).2.2.1 (m+1))).1
    change xNorm m (p n - toEnergy c (g n)) ≤ ε * b n
    calc
      _ = xNorm m ((p n - p₀ n) + (p₀ n - toEnergy c (g n))) := by rw [sub_add_sub_cancel]
      _ ≤ _ := xNorm_add_le hX (x_sub (hr.1 n m) hLaunch)
      _ ≤ ε/2 * b n + ε/2 * b n := add_le_add hPrice hClose
      _ = _ := by ring
  · obtain ⟨K, hK, hClose⟩ := hr.2.2.2
    refine ⟨1 + K, add_nonneg zero_le_one hK, ?_⟩
    filter_upwards [h.relative hx hb 0 zero_lt_one, hClose] with n hDrift hClose
    have hSub := (hAe n).sub (toAmp_toEnergy c (x n))
    have hPrice : normAmp (toAmp c (p n) - toAmp c (p₀ n)) ≤ 1 * b n := by
      rw [normAmp_congr hSub]
      exact (bare_norm_le_weighted (hDiff n) 0 (hDiffW n 0)).trans (hDrift _ (hs n))
    change normAmp (toAmp c (p n) - g n) ≤ (1 + K) * b n
    calc
      _ = normAmp ((toAmp c (p n) - toAmp c (p₀ n)) + (toAmp c (p₀ n) - g n)) := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le_amp (amplitude_sub (hP n) (hr.2.1 n))
        (amplitude_sub (hr.2.1 n) (hG n).1)
      _ ≤ 1 * b n + K * b n := add_le_add hPrice hClose
      _ = _ := (add_mul _ _ _).symm

/-- The rotated centre has physical energy within one thousandth of the meeting scale. -/
theorem OpeningRotation.meeting {c : Constants} {A : Shear c} {L b : ℕ → ℝ}
    {u : ℕ → Label} {p : ℕ → Amp} {hp : ∀ n, 0 < L n}
    (h : OpeningRotation A hp b u p) {m : ℕ} (z : Fin m → Label)
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) :
    ∀ᶠ n in atTop, |L n * normAmp (p n)^2 - L n * (b n)^2| ≤ L n * (b n)^2 / 1000 := by
  have hSquare := opening_norm_square (fun n => (hu n).2.2) (fun n => (hu n).2.1)
    h.1 (h.close z hb hu 0)
  filter_upwards [hSquare.2 (1/1000) (by norm_num)] with n hn
  rw [← mul_sub, abs_mul, abs_of_pos (hp n)]
  exact (mul_le_mul_of_nonneg_left hn (hp n).le).trans_eq (by ring)

/-- Above the installed opening radius, the meeting scale grows and stays between
the stated power of the dilation and the dilation itself. -/
theorem opening_meeting_scale (W : Canonical.RadialDelay.Windows) {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n) :
    Tendsto (fun n => L n * (b n)^2) atTop atTop ∧
      ∀ᶠ n in atTop, (L n)^(9999/10000 : ℝ) ≤ L n * (b n)^2 ∧ L n * (b n)^2 ≤ L n := by
  have hZero : subpower atTop L (fun _ => 0) 0 := by
    intro ε _
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ)] with n hn
    simpa only [abs_zero, zero_add] using Real.rpow_nonneg (zero_le_one.trans hn) ε
  have hBounds : ∀ᶠ n in atTop,
      (L n)^(9999/10000 : ℝ) ≤ L n * (b n)^2 ∧ L n * (b n)^2 ≤ L n := by
    filter_upwards [opening_floor_prices W hρ hL hZero, hL.eventually_ge_atTop 1,
      hb.eventually_lt_const zero_lt_one] with n hFloor hLn hb₁
    have hLn₀ := zero_lt_one.trans_le hLn
    have hb₀ := (opening_radius_pos W hρ (L n)).trans (hr n)
    have hLower := (hFloor (hr n)).2.1.trans (show (b n / 2)^2 ≤ (b n)^2 by
      nlinarith only [sq_nonneg (b n)])
    constructor
    · calc
        _ = L n * (L n)^(-1/10000 : ℝ) := by
          rw [show (9999/10000 : ℝ) = -1/10000 + 1 by norm_num, Real.rpow_add_one hLn₀.ne']
          exact mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hLower hLn₀.le
    · exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hb₀.le hb₁.le) hLn₀.le).trans_eq (mul_one _)
  refine ⟨tendsto_atTop_mono' atTop (hBounds.mono fun _ h => h.1) ?_, hBounds⟩
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9999/10000)).comp hL

end QG.Scalar.Dynamics.Einstein
