import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJet

/-! Add the calibration jets on a bank of subpower cardinality. -/

noncomputable section

open Filter
open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- Cofinal bank selections supply a summed jet with one additional order of loss. -/
theorem OrbitCalibrationJet.sum (hL : Tendsto L atTop atTop) (D : ℕ → Finset ℕ)
    (hCard : subpower atTop (Real.log ∘ L) (fun n => ((D n).card : ℝ)) 0)
    {T : ℕ → ℕ → Op completedHilbert} {τ : ℕ → ℕ → Amp → ℝ}
    {B Q : ℕ → ℕ → ℝ → EndJ} {P : ℕ → ℕ → ℕ → ℝ → EndJ} {loss : ℕ}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ d : ℕ → ℕ,
      (∀ᶠ n in atTop, d n ∈ D (φ n)) →
        OrbitCalibrationJet c I (L ∘ φ) (y ∘ φ) (fun n => T (φ n) (d n))
          (fun n => τ (φ n) (d n)) (fun n => B (φ n) (d n))
          (fun n => Q (φ n) (d n)) (fun n => P (φ n) (d n)) loss) :
    OrbitCalibrationJet c I L y (fun n => ∑ d ∈ D n, T n d)
      (fun n => ∑ d ∈ D n, τ n d) (fun n s => ∑ d ∈ D n, B n d s)
      (fun n s => ∑ d ∈ D n, Q n d s) (fun n k s => ∑ d ∈ D n, P n d k s) (loss + 1) := by
  classical
  have hCardScale := high_subpower_log hL hCard
  refine ⟨?_, ?_, orbit_calibration_quadratic_sum hL D hCard Q
    (fun φ hφ d hd => (h φ hφ d hd).form), ?_, ?_⟩
  · have hScalar := orbit_calibration_uniform D
      (fun n d => ContinuousOn (fun s => τ n d (toAmp c (y n s))) I)
      (fun φ hφ d hd => (h φ hφ d hd).scalar)
    filter_upwards [hScalar] with n hn
    simpa only [Finset.sum_apply] using (continuousOn_finsetSum (D n) fun d hd => hn d hd)
  · have hLine := orbit_calibration_uniform D (fun n d => ∀ s ∈ I, ∃ g C,
        NewtonJetLine completedSectors (toAmp c (y n s)) (τ n d) g (B n d s) C)
      (fun φ hφ d hd => (h φ hφ d hd).line)
    filter_upwards [hLine] with n hn
    intro s hs
    exact orbit_calibration_line_sum (D n) (τ n) (fun d => B n d s) (fun d hd => hn d hd s hs)
  · intro k hk
    let R (n d : ℕ) (s : ℝ) : EndJ :=
      let e : ℂ := ((L n)⁻¹ : ℝ)
      P n d k s - ((τ n d (toAmp c (y n s)) : ℂ) • 1 + e • B n d s + e^2 • Q n d s)
    have hOrder := orbit_calibration_order_sum hL D hCardScale R
      (fun φ hφ d hd => (h φ hφ d hd).order k hk)
    refine hOrder.congr (Eventually.of_forall fun n s _ => ?_)
    simp only [R, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_apply,
      Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
  · intro s hs hPoint v hColumn p hp k hk
    let V (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) (s n))
    let err (n d : ℕ) := T n d (V n (v n).val) - (L n : ℂ)^2 • V n (P n d k (s n) (v n)).val
    have hk' : (p + 1) + (loss : ℝ) ≤ (k : ℝ) := by
      push_cast at hk
      linarith only [hk]
    have hCompare := orbit_calibration_uniform D (fun n d => ‖err n d‖ ≤ (L n)^(-(p + 1)))
      (fun φ hφ d hd => (h φ hφ d hd).compare (s ∘ φ) (fun n => hs (φ n)) (hPoint.subseq hφ)
        (v ∘ φ) (hColumn.subseq hφ) (p + 1) (by positivity) k hk')
    filter_upwards [hCompare, hCardScale 1 zero_lt_one, hL.eventually_gt_atTop 0]
      with n hn hCount hPos
    change ‖(∑ d ∈ D n, T n d) (V n (v n).val) -
      (L n : ℂ)^2 • V n ((∑ d ∈ D n, P n d k (s n)) (v n)).val‖ ≤ _
    have hError : (∑ d ∈ D n, T n d) (V n (v n).val) -
        (L n : ℂ)^2 • V n ((∑ d ∈ D n, P n d k (s n)) (v n)).val = ∑ d ∈ D n, err n d := by
      simp only [err, sum_apply, LinearMap.sum_apply,
        Submodule.coe_sum, map_sum, Finset.smul_sum, Finset.sum_sub_distrib]
    rw [hError]
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), zero_add, Real.rpow_one] at hCount
    calc
      ‖∑ d ∈ D n, err n d‖ ≤ ∑ d ∈ D n, ‖err n d‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ D n, (L n)^(-(p + 1)) := Finset.sum_le_sum hn
      _ = ((D n).card : ℝ) * (L n)^(-(p + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L n * (L n)^(-(p + 1)) := mul_le_mul_of_nonneg_right hCount (Real.rpow_nonneg hPos.le _)
      _ = (L n)^(1 : ℝ) * (L n)^(-(p + 1)) := by rw [Real.rpow_one]
      _ = (L n)^(-p) := by
        rw [← Real.rpow_add hPos]
        congr 1
        ring

end QG.Scalar.Dynamics.Einstein
