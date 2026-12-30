import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJet
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationColumn

/-! The whole-colour generator defect on joint core columns. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.ParticleCalibration (Calibration Table)
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
local notation "Ical" => uIcc 0 (-1 : ℝ)

/-- The generator output on the physical graph is fixed independently
of the precision used to approximate the scaled defect. -/
theorem orbit_calibration_defect {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    (cal : Calibration c W start D first F) (i : ℕ) (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {y : ℕ → ℝ → Amp}
    (hTrack : OrbitCalibrationTrack c Ical L y) {τ : ℕ → Amp → ℝ} {B Q : ℕ → ℝ → EndJ}
    {P : ℕ → ℕ → ℝ → EndJ} {loss : ℕ}
    (h : OrbitCalibrationJet c Ical L y (fun n => orbitCalibrationSum c W start D first F i (L n))
      τ B Q P loss) : OrbitCalibrationDefect cal i L y τ B Q := by
  intro s hs v hv
  let f (n : ℕ) := toAmp c (y n (s n))
  let V (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) (s n))
  let T (n : ℕ) : Op completedHilbert := orbitCalibrationSum c W start D first F i (L n)
  let G : PartialOp completedHilbert := (cal.colour i).spectrum.operator
  have hx := hTrack.moving s hs
  have hFrame (n : ℕ) : pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L f n) = V n := by
    have hf : Amplitude (f n) := hx.entry.input.valid n
    have hRound := toAmp_toEnergy c (f n)
    have hDisp := completedSectors.displacement_congr
      (line_valid ((amplitude_congr hRound).mpr hf) (L n)) (line_valid hf (L n))
      (hRound.const_smul (L n))
    change (completedSectors.displacement (L n • toAmp c (toEnergy c (f n)))).trans
      (completedSectors.scaling (L n)) = (completedSectors.displacement (L n • f n)).trans
      (completedSectors.scaling (L n))
    rw [hDisp]
  have hGenerator (a : ℝ) (ha : 0 < a) : ∀ᶠ n in atTop,
      ∃ z : completedHilbert.E, Graph G (V n (v n).val) z ∧
        ‖z - T n (V n (v n).val)‖ ≤ (L n)^(-a) := by
    filter_upwards [hx.generator cal i hD hLarge hL hv ha] with n hn
    change ∃ z : completedHilbert.E,
      Graph G (pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L f n) (v n).val) z ∧
      ‖z - T n (pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L f n) (v n).val)‖ ≤ _ at hn
    rwa [hFrame n] at hn
  choose! z hz using fun n (hn : ∃ z : completedHilbert.E, Graph G (V n (v n).val) z) => hn
  let x (n : ℕ) := (V n).symm (z n)
  have hGraph : ∀ᶠ n in atTop, Graph G (V n (v n).val) (V n (x n)) := by
    filter_upwards [hGenerator 1 one_pos] with n hn
    have h := hz n (by obtain ⟨w, hw, _⟩ := hn; exact ⟨w, hw⟩)
    simpa only [x, LinearIsometryEquiv.apply_symm_apply] using h
  refine ⟨x, hGraph, ?_⟩
  intro p hp
  have hp₂ : 0 < p+2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (max (3:ℝ) (p+2+(loss:ℝ)))
  have hk₃ : 3 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk)
  have hkLoss : p+2+(loss:ℝ) ≤ k := (le_max_right _ _).trans hk
  let R (n : ℕ) (q : ℝ) : EndJ :=
    let e : ℂ := ((L n)⁻¹:ℝ)
    P n k q - ((τ n (toAmp c (y n q)):ℂ) • 1 + e • B n q + e^2 • Q n q)
  let w (n : ℕ) := ((L n:ℂ)^3) • (R n (s n) (v n)).val
  have hw : JointColumn J L w :=
    orbit_calibration_column_scaled (h.order k hk₃) (Eventually.of_forall hs) hL hv
  refine ⟨w, hw, ?_⟩
  filter_upwards [hGraph, hGenerator (p+2) hp₂, h.compare s hs hx v hv (p+2) hp₂ k hkLoss,
    hL.eventually_ge_atTop 2] with n hGraph hGen hJet hl
  obtain ⟨z', hz', hGen⟩ := hGen
  have hl₀ : 0 < L n := (by norm_num : (0:ℝ) < 2).trans_le hl
  have hNear : ‖x n - (L n:ℂ)^2 • (P n k (s n) (v n)).val‖ ≤ (L n)^(-(p+1)) := by
    rw [← (V n).norm_map, map_sub, map_smul, graphUnique hGraph hz']
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T n (V n (v n).val)) _).trans
      ((add_le_add hGen hJet).trans ?_)
    simpa only [show p+1+1 = p+2 by ring] using (broadVacuum_error_sum (a := p+1) hl)
  let b := τ n (toAmp c (y n (s n)))
  let lead := orbitCalibrationLeading (L n) b (B n (s n)) (Q n (s n)) (v n)
  have hLne : (L n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₀.ne'
  have hLinear : (L n:ℂ)^2 * (L n:ℂ)⁻¹ = (L n:ℂ) := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hLne, mul_one]
  have hQuadratic : (L n:ℂ)^2 * ((L n:ℂ)⁻¹)^2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hLne, one_pow]
  have hLeading : (L n:ℂ)^2 •
      (((b:ℂ) • 1 + (((L n)⁻¹:ℝ):ℂ) • B n (s n) + ((((L n)⁻¹:ℝ):ℂ)^2) • Q n (s n)) (v n)).val =
      lead := by
    simp only [lead, orbitCalibrationLeading, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, smul_smul, Complex.ofReal_inv,
      hLinear, hQuadratic, one_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  have hRemainder : (L n:ℂ)^2 • (R n (s n) (v n)).val = (L n:ℂ)^2 • (P n k (s n) (v n)).val - lead := by
    dsimp only [R]
    rw [LinearMap.sub_apply, Submodule.coe_sub, smul_sub, hLeading]
  have hScaled : w n = (L n:ℂ) • ((L n:ℂ)^2 • (P n k (s n) (v n)).val - lead) := by
    dsimp only [w]
    rw [show (L n:ℂ)^3 = (L n:ℂ) * (L n:ℂ)^2 from pow_succ' _ 2, ← smul_smul, hRemainder]
  change ‖(L n:ℂ) • (x n - lead) - w n‖ ≤ _
  rw [hScaled, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
  calc
    _ ≤ L n * (L n)^(-(p+1)) := mul_le_mul_of_nonneg_left hNear hl₀.le
    _ = _ := by
      nth_rw 1 [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hl₀, show (1:ℝ) + -(p+1) = -p by ring]

end QG.Scalar.Dynamics.Einstein
