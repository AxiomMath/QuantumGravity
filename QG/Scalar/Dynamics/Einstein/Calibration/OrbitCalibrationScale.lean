import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJet
import QG.Scalar.Fields.Newton.Activation.HighJetAlgebra

/-! Rescale a calibration jet to the common Hamiltonian units. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core

/-- The factor r² is restored on the physical operator while the
ratio (r/L)² multiplies all coefficients in the common L² units. -/
theorem orbit_calibration_scale {L r : ℕ → ℝ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {T U X : ℕ → Op completedHilbert} {τ : ℕ → Amp → ℝ}
    {B Q : ℕ → ℝ → EndJ} {P : ℕ → ℕ → ℝ → EndJ}
    (hL : Tendsto L atTop atTop) (hI : IsCompact I)
    (hPay : subpower atTop (Real.log ∘ L) (fun n => (r n/L n)^2) 0)
    (hX : ∀ᶠ n in atTop, (r n)^2 ≤ (L n)^4 ∧ X n = (r n)^2 • U n)
    (h : HighExpansion c I L y T τ B Q)
    (hP : ∀ k ≥ 3, HighOrder c I L 3 (fun n s =>
      let e : ℂ := ((L n)⁻¹ : ℝ)
      P n k s - ((τ n (toAmp c (y n s)) : ℂ) • 1 + e • B n s + e^2 • Q n s)))
    (hApprox : ∀ s : ℕ → ℝ, (∀ n, s n ∈ I) →
      OrbitCalibrationPoint c L (fun n => toAmp c (y n (s n))) →
      ∀ v : ℕ → Core, JointColumn Jc L (fun n => (v n).val) →
      ∀ p > (0 : ℝ), ∀ k : ℕ, p + 6 ≤ (k : ℝ) → ∀ᶠ n in atTop,
        let V : Unitary completedHilbert completedHilbert :=
          pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) (s n))
        ‖U n (V (v n).val) - V (P n k (s n) (v n)).val‖ ≤ (L n)^(-p)) :
    let a (n : ℕ) := (r n/L n)^2
    OrbitCalibrationJet c I L y X (fun n => a n • τ n) (fun n s => (a n : ℂ) • B n s)
      (fun n s => (a n : ℂ) • Q n s) (fun n k s => (a n : ℂ) • P n k s) 10 := by
  intro a
  have ha : HighScalar I L (fun n _ => a n) := HighScalar.constant hPay
  refine ⟨(ha.mul h.value hL).continuous, ?_, h.forms.smul ha hL hI, ?_, ?_⟩
  · obtain ⟨C, _, hLine⟩ := h.line
    filter_upwards [hLine] with n hn
    intro s hs
    obtain ⟨g, hg, _⟩ := hn s hs
    exact ⟨a n • g, |a n| * C n 321, hg.smul (a n)⟩
  · intro k hk
    refine ((hP k hk).smul (ha.price hL) hL).congr (.of_forall fun n s _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_sub, smul_add]
    rw [← smul_smul, smul_comm (a n : ℂ) (((L n)⁻¹ : ℝ) : ℂ),
      smul_comm (a n : ℂ) ((((L n)⁻¹ : ℝ) : ℂ)^2)]
  · intro s hs hPoint v hv p hp k hk
    have hpk : (p + 4) + 6 ≤ (k : ℝ) := by
      norm_num [add_assoc] at hk ⊢
      exact hk
    filter_upwards [hX, hL.eventually_gt_atTop 0,
      hApprox s hs hPoint v hv (p+4) (by positivity) k hpk] with n hXn hl hAn
    let V : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) (s n))
    have hScale : (L n : ℂ)^2 * (a n : ℂ) = (((r n)^2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      dsimp only [a]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hl.ne')]
    rw [hXn.2]
    change ‖(r n)^2 • U n (V (v n).val) -
      (L n : ℂ)^2 • V (((a n : ℂ) • P n k (s n)) (v n)).val‖ ≤ _
    rw [LinearMap.smul_apply, Submodule.coe_smul, map_smul, smul_smul, hScale,
      Complex.coe_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (L n)^4 * (L n)^(-(p+4)) :=
        mul_le_mul hXn.1 hAn (norm_nonneg _) (pow_nonneg hl.le _)
      _ = (L n)^(-p) := by
        rw [← Real.rpow_natCast (L n) 4, ← Real.rpow_add hl]
        congr 1
        ring

end QG.Scalar.Dynamics.Einstein
