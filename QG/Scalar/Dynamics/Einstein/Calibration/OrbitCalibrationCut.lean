import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFinite
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSquare
import QG.Scalar.Dynamics.Einstein.Transport.OrbitGridMargin
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabBand
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadGridInput
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadDensity

/-! At a positive unit-strength centre the empirical energy band,
the total squared-frequency cut and the grid exclusion hold on one
rapid approximant of the original laboratory column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open scoped Classical
set_option maxRecDepth 4096
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp amplitude_norm_of_order)
open Canonical.RadialDelay (energy)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    {L : ℕ → ℝ} {x : ℕ → Amp} {v : ℕ → completedHilbert.E}
variable {η : ℝ}

private theorem orbit_calibration_bands (c : Constants) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ {e : ℝ}, η ≤ e → e ≤ 1 → ∀ {m} {k : Shell m},
      (freeTotal c.hbar k).1 ∈ Icc (l*e-l^(9/10:ℝ)) (l*e+l^(9/10:ℝ)) →
      η/2*l ≤ (freeTotal c.hbar k).1 ∧ (freeTotal c.hbar k).1 ≤ 2*l ∧
      9*(l*(e/c.mass))/10 ≤ energy c k ∧ energy c k ≤ l^(101/100:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_le_const
      (by positivity : 0 < η/10),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (2/c.mass)]
    with l hl hWidth hTop
  intro e he h₁ m k hb
  have hl₀ := zero_lt_one.trans_le hl
  have hLo : l^(9/10:ℝ) ≤ η/10*l := by
    rw [show (9/10:ℝ) = -(1/10)+1 by norm_num, Real.rpow_add_one hl₀.ne']
    exact mul_le_mul_of_nonneg_right hWidth hl₀.le
  have hel : η*l ≤ l*e := (mul_le_mul_of_nonneg_right he hl₀.le).trans_eq (mul_comm _ _)
  have hUpper : (freeTotal c.hbar k).1 ≤ 2*l := by
    have hd := Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (9/10:ℝ) ≤ 1)
    rw [Real.rpow_one] at hd
    linarith only [hb.2,hd,mul_le_of_le_one_right hl₀.le h₁]
  refine ⟨by linarith only [hb.1,hLo,hel,mul_pos hη hl₀],hUpper,?_,?_⟩
  · rw [energy, show 9*(l*(e/c.mass))/10 = (9*(l*e)/10)/c.mass by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hb.1,hLo,hel]) (mass_pos c).le
  · calc
      energy c k ≤ 2*l/c.mass := div_le_div_of_nonneg_right hUpper (mass_pos c).le
      _ = 2/c.mass*l := by ring
      _ ≤ l^(1/100:ℝ)*l := mul_le_mul_of_nonneg_right hTop hl₀.le
      _ = l^(101/100:ℝ) := by rw [← Real.rpow_add_one hl₀.ne']; norm_num

private theorem orbit_calibration_centre (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hCap : xNorm 2 y ≤ 1) (hD : 4*c.hbar ≤ D^2) :
    xNorm 0 y ^ 2 ≤ 1 ∧ c.hbar^2 * responseCoherentSquareCenter (toAmp c y) ≤ D^2/4 := by
  have h₀ := (amplitude_norm_of_order (hy 2)).2.trans hCap
  refine ⟨?_,?_⟩
  · rw [xNorm_zero_eq_normAmp]
    exact pow_le_one₀ (Real.sqrt_nonneg _) h₀
  calc
    _ ≤ c.hbar^2 * (normAmp y * xNorm 2 y / c.hbar) :=
      mul_le_mul_of_nonneg_left (broad_square_center c hy) (sq_nonneg _)
    _ = c.hbar * (normAmp y * xNorm 2 y) := by field_simp [c.quantum.ne']
    _ ≤ c.hbar := mul_le_of_le_one_right c.quantum.le
      ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hCap).trans h₀)
    _ ≤ _ := by linarith only [hD]

theorem orbit_calibration_cut (W : Windows) (start : ℝ) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x)
    (hη : 0 < η) (hPos : ∀ᶠ n in atTop, η ≤ xNorm 0 (toEnergy c (x n))^2)
    (hCap : ∀ᶠ n in atTop, xNorm 2 (toEnergy c (x n)) ≤ 1)
    (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ (L n)^(-p) ∧
        OrbitCalibrationCut c W start D (η/2) (L n) z := by
  let y n := toEnergy c (x n)
  obtain ⟨hy,hLabels,hIntervals⟩ := orbit_entry_labels W hL hx
  have hInput := broad_joint_inputs c hL hv
  have hp' : 0 < p+2 := by positivity
  have hCentre := hCap.mono fun n hn => orbit_calibration_centre c (hy.smooth n) hn hLarge
  have hStage : Tendsto (fun n => 1+(W.stage (L n):ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop.comp (W.unbounded.comp hL))
  have hBig : ∀ᶠ n in atTop, 1/(1+(W.stage (L n):ℝ))^3 ≤ normAmp (y n) := by
    filter_upwards [hPos, (tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp hStage).inv_tendsto_atTop
        |>.eventually_le_const (Real.sqrt_pos.mpr hη)] with n hn hs
    rw [one_div]
    refine hs.trans ?_
    rw [xNorm_zero_eq_normAmp] at hn
    exact (Real.sqrt_le_sqrt hn).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
  filter_upwards [hL.eventually_ge_atTop 4, hPos, hBig, hCentre,
    hL.eventually (orbit_calibration_bands c hη),
    orbit_calibration_square hL hx hv hD (hCentre.mono fun _ h => h.2) hp',
    orbit_lab_band hL hLabels hInput hp', hLabels.fixed_margin hL hIntervals hInput start hp']
    with n hl hPosn hBigN hG hBands hSquare hBand hGrid
  intro u
  let l := L n
  let e := xNorm 0 (y n)^2
  let d := l*(e/c.mass)
  let t := l*d/8
  let I := Icc (l*e-l^(9/10:ℝ)) (l*e+l^(9/10:ℝ))
  let P : Op completedHilbert := (base c).F.energy.P I
  have hI : MeasurableSet I := measurableSet_Icc
  have hP : BroadWaveMask (fun _ k => (freeTotal c.hbar k).1 ∈ I) P := broad_wave_energy c hI
  obtain ⟨a,ha,hsq⟩ := hSquare
  obtain ⟨b,hb,_,hFix⟩ := hBand
  obtain ⟨g,hMeas,hg,hTest,hOut⟩ := hGrid hBigN
  simp only [← xNorm_zero_eq_normAmp] at hTest hOut
  obtain ⟨hNear,_,hWave⟩ := hP.join ha hb (broad_wave_band_fixed c hI hFix)
  obtain ⟨z,_,hz,hSupport⟩ := broad_grid_join c l t (broadGridWindows l) hMeas u (P a) g hTest
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 4).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  refine ⟨z,hz.trans ((add_le_add hg hNear).trans ?_),fun m => ?_⟩
  · let δ := l^(-(p+2))
    have hδ : 0 ≤ δ := Real.rpow_nonneg hl₀.le _
    change δ*l+(δ+2*(δ*l)) ≤ l^(-p)
    calc
      _ ≤ 4*(δ*l) := by linarith only [le_mul_of_one_le_right hδ hl₁]
      _ ≤ l*(δ*l) := mul_le_mul_of_nonneg_right hl (mul_nonneg hδ hl₀.le)
      _ = _ := by
        dsimp only [δ]
        rw [mul_comm l,← Real.rpow_add_one hl₀.ne',← Real.rpow_add_one hl₀.ne',
          show -(p+2)+1+1 = -p by ring]
  · have ht : 0 ≤ t := by
      have hm := mass_pos c
      unfold t d e
      positivity
    filter_upwards [hSupport m,hWave m,hsq m] with k hs hw hq hk
    obtain ⟨hGridK,hPk⟩ := hs hk
    obtain ⟨hEk,hAk⟩ := hw hPk
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hBands hPosn hG.1 hEk
    exact ⟨h₀,h₁,hq hAk,hOut k h₂ h₃ fun s h => (hGridK s h).trans
      (show t ≤ 71*t/40 by linarith only [ht])⟩

end QG.Scalar.Dynamics.Einstein
