import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJetFactor
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadChargeControl
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadProfileError

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {N : ℕ} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

/-- The ordered Newton polynomial gives the joint-core jet and approximates
the displaced spectral profile on every joint column. -/
theorem broad_joint_factor {L B t : ℕ → ℝ} {y : ℕ → Amp} {A R : ℕ → EndJ}
    (hL : Tendsto L atTop atTop) (hp : BroadPrices w L y)
    (hy : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ Amplitude (toAmp c (y n)))
    (h : ∀ᶠ n in atTop, BroadCharge c (L n) (B n) (t n) (toAmp c (y n)) (A n) (R n))
    {χ : ℕ → ℝ → ℝ} (hχ : ∀ᶠ n in atTop, ContDiff ℝ ∞ (χ n) ∧ ∀ q, |χ n q| ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) {M : ℕ → ℝ} (hM : subpower atTop L M 0)
    (hd : ∀ᶠ n in atTop, ∀ i ≤ k + 1, ∀ z, ‖iteratedDeriv i (χ n) z‖ ≤ M n) :
    let x n := newtonProfileCentre c (L n) (B n) (t n) (toAmp c (y n))
    let U n := (completedSectors.displacement (L n • toAmp c (y n))).trans
      (completedSectors.scaling (L n))
    let X n := ((newtonColourCharge c (B n) (t n)).spectral completedSectors).bounded
      (fun q => (χ n q : ℂ))
    ∃ P : ℕ → EndJ,
      BroadJet Jc L P (fun n => newtonProfileConstantCoefficient Jc (χ n) (x n))
        (fun n => newtonProfileLinearCoefficient (χ n) (x n) (R n))
        (fun n => newtonProfileQuadraticCoefficient (χ n) (x n) (A n) (R n)) ∧
      ∀ v : ℕ → CoreJ, Einstein.JointColumn Jc L (fun n => (v n).1) →
        ∀ᶠ n in atTop, ‖X n (U n (v n).1) - U n (P n (v n)).1‖ ≤ L n ^ (-(k : ℝ)) := by
  intro x U X
  let K n := (L n : ℂ)⁻¹ • R n + ((L n : ℂ)⁻¹) ^ 2 • A n
  obtain ⟨hA, hR⟩ := broad_charge_control hL hp h
  have hD (j : ℕ) (hj : j ≤ k) :
      subpower atTop L (fun n => iteratedDeriv j (χ n) (x n)) 0 := by
    intro ε hε
    filter_upwards [hd, hM ε hε] with n hdn hMn
    have hBound := hdn j (hj.trans (Nat.le_succ k)) (x n)
    rw [Real.norm_eq_abs] at hBound
    exact hBound.trans ((le_abs_self _).trans hMn)
  refine ⟨fun n => newtonProfilePolynomial (χ n) (x n) k (K n),
    broad_jet_factor hL hA hR k hk hD, ?_⟩
  have hScaled : BroadControlled Jc L (fun n => (L n : ℂ) • K n) := by
    have hSum : BroadControlled Jc L (fun n => R n + (L n : ℂ)⁻¹ • A n) := by
      simpa only [pow_one] using hR.add (hA.inv_scale hL 1)
    apply hSum.congr
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ)] with n hLn
    have hLnz : (L n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hLn).ne'
    simp only [K, smul_add, smul_smul, pow_two, ← mul_assoc, mul_inv_cancel₀ hLnz,
      one_mul, one_smul]
  intro v hv
  refine broad_profile_error hL
    (fun n => (newtonColourCharge c (B n) (t n)).spectral completedSectors)
    U hχ x k hM ?_ hScaled ?_ hv
  · filter_upwards [hd] with n hdn
    exact hdn (k + 1) le_rfl
  · filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hy, h] with n hLn hyn hn
    exact broad_charge_joint_powers c (L n) (B n) (t n) hLn hyn.1 hyn.2 hn

end QG.Scalar.Dynamics.Radiation
