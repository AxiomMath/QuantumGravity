import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.MovingFrames.DilatedQuadratic
import QG.Scalar.Integration.Propagation.RegisteredJointDilation

/-! The quadratic part of an exact fitted displacement preserves joint
control. Polynomial graph propagation allows any fixed loss, however
small, on the entries of its comoving Wick form. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields QG.Spectral
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {H : Hilbert} {L : ℕ → ℝ} {y : ℕ → Amp}

private theorem action_cost {s T p ε : ℝ} {m : ℕ} (hs : 0 < s)
    (hε : ε * (6*(m : ℝ)+1) = p) :
    (4 * (T * (s^ε)^2)^3 * Real.exp 2)^m * s^ε =
      (4 * T^3 * Real.exp 2)^m * s^p := by
  rw [show 4 * (T * (s^ε)^2)^3 * Real.exp 2 =
    (4 * T^3 * Real.exp 2) * (s^ε)^6 by ring,
    mul_pow, mul_assoc, ← pow_mul, ← pow_succ, ← Real.rpow_natCast (s^ε),
    ← Real.rpow_mul hs.le]
  push_cast
  rw [hε]

theorem FittedCentre.action (hy : FittedCentre c L y) (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    {v : ℕ → H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v) (t : ℝ) :
    JointColumn (S.jointEnergy c.hbar 1) L (fun n =>
      (responseLargeKickQuadratic A (hp n) (toAmp c (y n))).action S B t (v n)) := by
  intro m p hP
  let ε := p / (6*(m : ℝ)+1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * (6*(m : ℝ)+1) = p := div_mul_cancel₀ p (by positivity)
  obtain ⟨C,hC,hControl⟩ := joint_dilated_quadratic_control A S B hε
  obtain ⟨D,hD,hV⟩ := hv m ε hε
  let indices := Finset.range (m+1)
  let M := ∑ j ∈ indices, C j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => (hC j).le
  let T := 3*(1+M)*|t| + 5
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨(4*T^3*Real.exp 2)^m * D,by positivity,?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hV,
    (eventually_all_finset indices).mpr (fun j _ => hy.weight_size hL (2*(j+1)+2) ε hε)]
    with n hn hInput hSize
  let f := toAmp c (y n)
  let g := (L n : ℂ) • f
  let Q := responseLargeKickQuadratic A (hp n) f
  let R := L n ^ ε
  have hR : 1 ≤ R := Real.one_le_rpow hn hε.le
  have hR₀ := zero_le_one.trans hR
  have hR₂ : 1 ≤ R^2 := one_le_pow₀ hR
  have hg : Amplitude g := amplitude_smul _ (hy.valid n)
  have hWeight (j : ℕ) : Amplitude (weightAmp (jointLabelWeight j) g) := by
    rw [show g = (L n : ℂ) • f from rfl, weighted_amp_smul]
    exact amplitude_smul _ (hy.weighted n j)
  let K (j : ℕ) := C j * (R / L n) * normAmp (weightAmp (jointLabelWeight (2*(j+1)+2)) g)
  have hK : Q.GraphControl S B (S.jointEnergy c.hbar 1) K := hControl hn hg hWeight
  obtain ⟨w,hw,hwN⟩ := hInput
  obtain ⟨z,hz,hzN⟩ := QG.Scalar.Integration.wickPowerPolynomial_of_scalarThirdDifference S B Q
    (S.joint_nonnegative c.quantum zero_le_one) hK
    (QG.Scalar.Integration.RegisteredQuiet.joint_pullback_thirdScalar A S B (hp n)
      (shift (dilate (L n) g)) hK) m t hw
  have hSum : (∑ j ∈ indices, K j) ≤ M * R^2 := by
    dsimp only [M]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hl := hp n
    dsimp only [K, g, f]
    rw [weighted_amp_smul, normAmp_smul_eq (hy.weighted n _), Complex.norm_real,
      Real.norm_of_nonneg hl.le]
    calc
      _ ≤ C j * (R / L n) * (L n * R) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hSize j hj) hl.le) (by positivity [hC j])
      _ = _ := by field_simp
  have hPrice : 3*(1+∑ j ∈ indices, K j)*|t| + 5 ≤ T * R^2 := by
    have hBase : 1 + ∑ j ∈ indices, K j ≤ (1+M)*R^2 := by
      rw [add_mul, one_mul]
      exact add_le_add hR₂ hSum
    calc
      _ ≤ 3*((1+M)*R^2)*|t| + 5*R^2 := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBase (by norm_num)) (abs_nonneg t))
        (le_mul_of_one_le_right (by norm_num) hR₂)
      _ = _ := by unfold T; ring
  have hSum₀ : 0 ≤ ∑ j ∈ indices, K j := Finset.sum_nonneg fun j _ => hK.nonneg j
  refine ⟨z,hz,hzN.trans ?_⟩
  calc
    _ ≤ (4 * (T * R^2)^3 * Real.exp 2)^m * (D * R) := by
      change (4 * (3*(1+∑ j ∈ indices, K j)*|t| + 5)^3 * Real.exp 2)^m * ‖w‖ ≤ _
      gcongr
    _ = _ := by
      rw [mul_left_comm _ D R, action_cost (hp n) he, mul_left_comm,
        ← mul_assoc]

end QG.Scalar.Dynamics.Einstein
