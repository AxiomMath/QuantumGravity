import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockLoss
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalFlow
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! Polynomial energy graph bounds for the signed local turn between broad centres. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private softLabel_size softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private theorem response_turn_label_bound (c : Constants) (m : ℕ) (M : ℕ → ℝ)
    {l : ℝ} (hl : 1 ≤ l) {f y : Amp} (hy : SmoothEnergy y)
    (hyM : ∀ j, xNorm j y ≤ M j) (hyAmp : Amplitude (toAmp c y)) (hf : f = l • toAmp c y) :
    let K := 1 + (M 0)^2 + ((2 : ℝ)^m * M m)^2
    let ρ := K * l^2
    Amplitude f ∧ 1 + (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re ≤ ρ ∧
      Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
      normAmp (weightAmp (softConcentrationWeight c m) f) ≤ Real.sqrt ρ := by
  intro K ρ
  have hl₀ := zero_le_one.trans hl
  rw [hf]
  refine ⟨line_valid hyAmp l, ?_, ?_⟩
  · rw [softLabel_size c hy hl₀]
    have hZero := hyM 0
    rw [Geometry.Dirichlet.xNorm_zero_eq_normAmp] at hZero
    calc
      _ ≤ l^2 + l^2 * (M 0)^2 := add_le_add (one_le_pow₀ hl)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hZero 2) (sq_nonneg l))
      _ = (1 + (M 0)^2) * l^2 := by ring
      _ ≤ ρ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg l)
  · obtain ⟨hw, hwNorm⟩ := softLabel_unscaled c hy m
    rw [weightAmp_real_smul]
    refine ⟨line_valid hw l, ?_⟩
    rw [amp_real_smul, normAmp_smul_eq hw, Complex.norm_real, Real.norm_of_nonneg hl₀]
    refine (mul_le_mul_of_nonneg_left (hwNorm.trans
      (mul_le_mul_of_nonneg_left (hyM m) (by positivity))) hl₀).trans ?_
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, mul_comm (l^2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg l)

/-- Moving between broad coherent frames costs a fixed power of the large
scale at each energy order, uniformly for the signed local flow. -/
theorem response_turn_polynomial {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (z : Bool) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) {s : ResponseScale} {a g : ℕ → Amp}
    (ha : BroadCentre c s.L a) (hg : BroadCentre c s.L g)
    {v : ℕ → completedHilbert.E} (hv : ScaleColumn (base c).F.energy s 1 v) :
    let D := fun n f => pulseLabFrame (base c) completedSectors (s.L n) f
    ∀ j : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop,
      (base c).F.energy.graphBound j
        ((D n (g n)).symm ((F z).flow ((-1/c.hbar)*t) (D n (a n) (v n)))) ((s.L n)^k) := by
  intro D j
  obtain ⟨Ma, _, ha⟩ := ha
  obtain ⟨Mg, _, hg⟩ := hg
  let M (i : ℕ) := max (Ma i) (Mg i)
  let K := 1 + (M 0)^2 + ((2 : ℝ)^(j+2) * M (j+2))^2
  have hK : 1 ≤ K := by dsimp [K]; linarith [sq_nonneg (M 0), sq_nonneg ((2:ℝ)^(j+2)*M (j+2))]
  obtain ⟨C, hC, hDisp⟩ := softBall_displacement (c := c) completedSectors j
  obtain ⟨Q, hQ, hFlow⟩ := broad_registered_local_power hF z j
  refine ⟨2*j+2, ?_⟩
  filter_upwards [s.range, hv.unit_bound j one_pos, ha 1 one_pos, hg 1 one_pos,
    s.large.eventually_ge_atTop (C*(Q*C)*K^j)] with n hn hv ha hg hLarge
  obtain ⟨ya, hya, hyaM, hyaAmp, _, ha⟩ := ha
  obtain ⟨yg, hyg, hygM, hygAmp, _, hg⟩ := hg
  let l := s.L n
  let ρ := K*l^2
  let B := Q*C*l
  let E := (completedSectors.fock c.hbar).energy
  have hl : 1 ≤ l := hn.1.trans hn.2
  have hlpos := zero_lt_one.trans_le hl
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hl)
  have hlρ : l ≤ ρ := calc
    _ ≤ l^2 := by rw [pow_two]; exact le_mul_of_one_le_left hlpos.le hl
    _ ≤ ρ := le_mul_of_one_le_left (sq_nonneg l) hK
  obtain ⟨haAmp, haMean, haWeight, haNorm⟩ := response_turn_label_bound c (j+2) M hl hya
    (fun i => (hyaM i).trans (le_max_left ..)) hyaAmp ha
  obtain ⟨hgAmp, hgMean, hgWeight, hgNorm⟩ := response_turn_label_bound c (j+2) M hl hyg
    (fun i => (hygM i).trans (le_max_right ..)) hygAmp hg
  have hvNorm : ‖v n‖ ≤ l := by
    have hvNorm := hv.1
    rw [Real.rpow_one] at hvNorm
    exact hvNorm
  have hvGraph : E.graphBound j (v n) (l*ρ^j) := by
    obtain ⟨w, hw, hNorm⟩ := hv.2
    rw [Real.rpow_one] at hNorm
    exact ⟨w, hw, hNorm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hn.1) (hn.2.trans hlρ) j) hlpos.le)⟩
  obtain ⟨w, hw, hwNorm⟩ := (hDisp hρ haAmp haMean haWeight haNorm hvNorm hvGraph).1
  let u := broadLocalFlow (F z) l t (completedSectors.displacement (a n) (v n))
  obtain ⟨y, hy, hyNorm⟩ := broad_local_scale (F z) hFlow l hlpos t ht hw
  have huGraph : E.graphBound j u (B*ρ^j) :=
    ⟨y, hy, (hyNorm.trans (mul_le_mul_of_nonneg_left hwNorm (zero_le_one.trans hQ))).trans_eq
      (by dsimp only [B]; ring)⟩
  have huNorm : ‖u‖ ≤ B := by
    simp only [u, LinearIsometryEquiv.norm_map]
    exact hvNorm.trans (le_mul_of_one_le_left hlpos.le (one_le_mul_of_one_le_of_one_le hQ hC))
  have hResult := (hDisp hρ hgAmp hgMean hgWeight hgNorm huNorm huGraph).2
  have hPrice : C*B*ρ^j ≤ l^(2*j+2) := calc
    _ = (C*(Q*C)*K^j) * l * (l^2)^j := by dsimp only [B, ρ]; rw [mul_pow]; ring
    _ ≤ l * l * (l^2)^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLarge hlpos.le) (pow_nonneg (sq_nonneg l) j)
    _ = _ := by rw [pow_add, pow_mul, pow_two l]; ring
  change E.graphBound j ((completedSectors.displacement (g n)).symm u) (l^(2*j+2))
  exact bound_enlarge hResult hPrice

end QG.Scalar.Dynamics.Einstein
