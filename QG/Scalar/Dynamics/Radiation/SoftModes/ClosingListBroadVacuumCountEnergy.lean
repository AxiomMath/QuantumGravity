import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJoint
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftReachedEnergy

/-! Laboratory energy prices for joint columns displaced about broad centres. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein Recognition Fields QG.Spectral
open private softLabel_energy_ae from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private graphBound_to_norm_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L : ℕ → ℝ}

private theorem broadWait_weighted_centre (c : Constants) {y : Amp}
    (hy : SmoothEnergy y) {l : ℝ} (hl : 0 ≤ l) :
    let a := l • toAmp c y
    let ω (k : Space3) := c.hbar * ‖k‖
    Amplitude (weightAmp ω a) ∧
      normAmp (weightAmp ω a) ≤ l * (Real.sqrt c.hbar * xNorm 1 y) := by
  intro a ω
  have hW (k : Space3) : |Real.sqrt (ω k)| ≤ Real.sqrt c.hbar * bracket k := by
    dsimp only [ω, bracket]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (‖k‖ - 1/2)])) (Real.sqrt_nonneg _)
  obtain ⟨hAmp, hNorm⟩ := Geometry.weighted_amplitude_of_X (hy 1)
    (w := fun k => Real.sqrt (ω k)) (by dsimp only [ω]; fun_prop)
    (fun k => by simpa only [pow_one] using hW k)
  have hEq : weightAmp ω (toAmp c y) =ᵐ[volume] weightedAmp y (fun k => Real.sqrt (ω k)) := by
    filter_upwards [softLabel_energy_ae c y] with k hk
    change Real.sqrt (ω k) • toAmp c y k = y k at hk
    change ω k • toAmp c y k = Real.sqrt (ω k) • y k
    calc
      _ = Real.sqrt (ω k) • (Real.sqrt (ω k) • toAmp c y k) := by
        rw [smul_smul, Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))]
      _ = _ := by rw [hk]
  have hValid : Amplitude (weightAmp ω (toAmp c y)) := (amplitude_congr hEq).mpr hAmp
  rw [show a = l • toAmp c y from rfl, weightAmp_real_smul, amp_real_smul]
  refine ⟨amplitude_smul _ hValid, ?_⟩
  rw [normAmp_smul_eq hValid, Complex.norm_real, Real.norm_of_nonneg hl, normAmp_congr hEq]
  exact mul_le_mul_of_nonneg_left hNorm hl

/-- After the physical dilation, every fixed laboratory energy graph costs
subpower times the corresponding power of one plus the coherent amplitude. -/
theorem broadWait_laboratory_energy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) {a : ℕ → Amp} (ha : BroadCentre c L a)
    (v : ℕ → x.H.E) (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (m : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, x.F.energy.graphBound m (pulseLabFrame x S (L n) (a n) (v n))
      ((L n)^ξ * (1 + normAmp (a n))^m) := by
  obtain ⟨M, hM, hCentre⟩ := ha
  obtain ⟨C, hC, hDisp⟩ := softBall_displacement (c := c) S m
  let η := ξ / (4*((m:ℝ)+1))
  let K := 1 + Real.sqrt c.hbar * M 1
  let D := (2:ℝ)^m * (1 + C*K^m)
  have hK : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (hM 1))
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηm : η*(m:ℝ) ≤ ξ/4 := by
    calc
      _ ≤ η*((m:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = _ := by dsimp only [η]; field_simp
  have hξ₄ : 0 < ξ/4 := by positivity
  have hAbsorb := ((tendsto_rpow_atTop hξ₄).comp hL).eventually_ge_atTop D
  filter_upwards [hL.eventually_ge_atTop 1, hCentre 1 one_pos, hAbsorb,
    hL.eventually (softLabel_radius c M hM (m+2) hη),
    jointColumn_energy v S hL hv 0 (ξ/4) hξ₄, jointColumn_energy v S hL hv m (ξ/4) hξ₄]
    with n hn ⟨y, hy, hY, hAmp, _, ha⟩ hAbsorb hLabel hN hTop
  let l := L n
  let r := 1 + normAmp (a n)
  let A := l^(ξ/4)
  let d := 1 + l^2 * normAmp y^2
  let R := d*l^η
  let ω (k : Space3) := c.hbar * ‖k‖
  have hl : 0 < l := zero_lt_one.trans_le hn
  have hd : 1 ≤ d := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hd (Real.one_le_rpow hn hη.le)
  have hr : 1 ≤ r := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hA : 0 ≤ A := Real.rpow_nonneg hl.le _
  obtain ⟨haAmp, hPair, hWeight, hWeightN⟩ := hLabel hy hY hAmp
  rw [← ha] at haAmp hPair hWeight hWeightN
  obtain ⟨hω, hωN⟩ := broadWait_weighted_centre c hy hl.le
  change Amplitude (weightAmp ω (l • toAmp c y)) at hω
  change normAmp (weightAmp ω (l • toAmp c y)) ≤ l * (Real.sqrt c.hbar * xNorm 1 y) at hωN
  rw [← ha] at hω hωN
  have hMean : d ≤ K*l*r := by
    change 1 + (pairAmp (a n) (weightAmp ω (a n))).re = d at hPair
    have hPairN := (Complex.re_le_norm _).trans (pair_bound haAmp hω)
    have hωN' : normAmp (weightAmp ω (a n)) ≤ l * (Real.sqrt c.hbar * M 1) :=
      hωN.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hY 1) (by positivity)) hl.le)
    have hMass := mul_le_mul_of_nonneg_left hωN' (show 0 ≤ normAmp (a n) from Real.sqrt_nonneg _)
    rw [← hPair]
    dsimp only [K, r]
    nlinarith [mul_nonneg (show 0 ≤ normAmp (a n) from Real.sqrt_nonneg _)
      (show 0 ≤ l by positivity), mul_nonneg hl.le (mul_nonneg (Real.sqrt_nonneg c.hbar) (hM 1))]
  have hRadius : l⁻¹ * R ≤ K*l^η*r := by
    dsimp only [R]
    calc
      _ ≤ l⁻¹ * (K*l*r*l^η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMean (by positivity)) (by positivity)
      _ = (l⁻¹*l) * (K*l^η*r) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hl.ne', one_mul]
  have hvN : ‖v n‖ ≤ A := by
    apply graphBound_to_norm_rare (x := x)
    simpa only [hF, Nat.cast_zero] using hN
  have hvTop : (S.fock c.hbar).energy.graphBound m (v n) (A * R^m) :=
    graphBound_mono_carry _ hTop (le_mul_of_one_le_right hA (one_le_pow₀ hR))
  have hPairBound : 1 + (pairAmp (a n) (weightAmp ω (a n))).re ≤ R := by
    rw [hPair]
    exact le_mul_of_one_le_right (zero_le_one.trans hd) (Real.one_le_rpow hn hη.le)
  obtain ⟨z, hz, hzN⟩ := (hDisp hR haAmp hPairBound hWeight hWeightN hvN hvTop).1
  obtain ⟨w, hw, hwN⟩ := outgoing_scaling_absorbs_moment S hl m hz
  have hScale : x.F.scaling (L n) = S.scaling (L n) := by rw [hF]; rfl
  rw [pulseLabFrame, hScale, LinearIsometryEquiv.trans_apply, hF]
  refine ⟨w, hw, hwN.trans ?_⟩
  have hPow : l⁻¹^(m:ℝ) * ‖z‖ ≤ C*A*(K*l^η*r)^m := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ l⁻¹^m * (C*A*R^m) := mul_le_mul_of_nonneg_left hzN (by positivity)
      _ = C*A*(l⁻¹*R)^m := by rw [mul_pow l⁻¹ R m]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRadius _) (by positivity)
  have hAprice : A ≤ l^(ξ/2)*r^m := by
    dsimp only [A]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith : ξ/4 ≤ ξ/2)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))
  have hPprice : C*A*(K*l^η*r)^m ≤ C*K^m*(l^(ξ/2)*r^m) := by
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hl.le]
    calc
      _ = C*K^m*((l^(ξ/4)*l^(η*(m:ℝ)))*r^m) := by dsimp only [A]; ring
      _ ≤ _ := by
        rw [← Real.rpow_add hl]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)) (by positivity)
  have hDispNorm : ‖S.displacement (a n) (v n)‖ ≤ l^(ξ/2)*r^m := by
    rw [LinearIsometryEquiv.norm_map]
    exact hvN.trans hAprice
  rw [Real.rpow_natCast]
  calc
    _ ≤ (2:ℝ)^m * (l^(ξ/2)*r^m + C*K^m*(l^(ξ/2)*r^m)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        hDispNorm (hPow.trans hPprice)) (by positivity)
    _ = D*(l^(ξ/2)*r^m) := by dsimp only [D]; ring
    _ ≤ l^(ξ/4)*(l^(ξ/2)*r^m) := mul_le_mul_of_nonneg_right hAbsorb (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.rpow_add hl]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)

end QG.Scalar.Dynamics.Radiation
