import QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The cyclic difference diagonalized by the literal negative-sign arm readout. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Recognition
open private QG.Scalar.Laboratory.NativePilotAdmission.phase column_parseval from QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier

local notation "fourierPhase" => QG.Scalar.Laboratory.NativePilotAdmission.phase

set_option autoImplicit false

variable {P : ℕ} {K : Hilbert}

/-- The Fourier eigenvalue of the shift that sends ket p to ket p − 1. -/
def pilotCyclicOutcome (m : Fin P) : ℂ :=
  cis (2 * Real.pi * (m.val : ℝ) / P)

/-- Center the forward shift of the coefficient columns at z. -/
def pilotCyclicDiff (z : ℂ) (v : Fin P → K.E) : Fin P → K.E :=
  fun p => v (finRotate P p) - z • v p

private def pilotFourier (v : Fin P → K.E) (m : Fin P) : K.E :=
  ((Real.sqrt P : ℝ) : ℂ)⁻¹ • ∑ p, fourierPhase m p • v p

private theorem cis_add_real (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_nat_period (n : ℕ) : cis ((n : ℝ) * (2 * Real.pi)) = 1 := by
  unfold cis
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  convert Complex.exp_nat_mul_two_pi_mul_I n using 1
  ring

theorem pilot_finRotate_val (p : Fin P) : (finRotate P p).val = (p.val + 1) % P := by
  let _ := p.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem pilot_phase_rotate (m p : Fin P) :
    pilotCyclicOutcome m * fourierPhase m (finRotate P p) = fourierPhase m p := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt p.isLt))
  have hval : ((finRotate P p).val : ℝ) + (P : ℝ) * (((p.val + 1) / P : ℕ) : ℝ) =
      (p.val : ℝ) + 1 := by
    exact_mod_cast (show (finRotate P p).val + P * ((p.val + 1) / P) = p.val + 1 by
      rw [pilot_finRotate_val]
      exact Nat.mod_add_div _ _)
  have hangle :
      2 * Real.pi * (m.val : ℝ) / P + -2 * Real.pi * m.val * (finRotate P p).val / P =
        -2 * Real.pi * m.val * p.val / P + ((m.val * ((p.val + 1) / P) : ℕ) : ℝ) *
          (2 * Real.pi) := by
    push_cast
    have ht : ((finRotate P p).val : ℝ) = (p.val : ℝ) + 1 - P * (((p.val + 1) / P : ℕ) : ℝ) := by
      linarith
    rw [ht]
    field_simp [hP]
    ring
  simp only [pilotCyclicOutcome, QG.Scalar.Laboratory.NativePilotAdmission.phase]
  rw [← cis_add_real, hangle, cis_add_real,
    cis_nat_period, mul_one]

private theorem pilot_fourier_diff (v : Fin P → K.E) (m : Fin P) (z : ℂ) :
    pilotFourier (pilotCyclicDiff z v) m = (pilotCyclicOutcome m - z) • pilotFourier v m := by
  have hshift : (∑ p, fourierPhase m p • v (finRotate P p)) =
      pilotCyclicOutcome m • ∑ p, fourierPhase m p • v p := by
    rw [Finset.smul_sum, ← Equiv.sum_comp (finRotate P) (fun p => pilotCyclicOutcome m • (fourierPhase m p • v p))]
    simp only [smul_smul, pilot_phase_rotate]
  have hz : (∑ p, fourierPhase m p • z • v p) = z • ∑ p, fourierPhase m p • v p := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun p _ => by simp only [smul_smul, mul_comm z])
  simp only [pilotFourier, pilotCyclicDiff, smul_sub, Finset.sum_sub_distrib, hshift, hz, sub_smul]
  simp only [smul_smul]
  rw [mul_comm _ (pilotCyclicOutcome m), mul_comm _ z]

private theorem pilot_fourier_diff_iter (v : Fin P → K.E) (m : Fin P) (z : ℂ) (j : ℕ) :
    pilotFourier ((pilotCyclicDiff z)^[j] v) m =
      (pilotCyclicOutcome m - z) ^ j • pilotFourier v m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pilot_fourier_diff, ih, smul_smul, pow_succ']

private theorem pilot_fourier_parseval (hP : 0 < P) (v : Fin P → K.E) :
    ∑ m, ‖pilotFourier v m‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
  have hPn : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  simp only [pilotFourier, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg P),
    ← Finset.mul_sum, column_parseval]
  rw [← mul_assoc, inv_mul_cancel₀ hPn, one_mul]

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- Apply the installed arm's weights and negative-sign Fourier readout
to independently specified endpoint columns. -/
def pilotArmColumns (a : QG.Canonical.Stations.Arm w L)
    (V : Fin a.P → x.H.E) (m : Fin a.P) : x.H.E :=
  pilotFourier (fun p => (a.weights p : ℂ) • V p) m

theorem pilot_arm_columns_parseval (a : QG.Canonical.Stations.Arm w L)
    (V : Fin a.P → x.H.E) :
    ∑ m : Fin a.P, ‖pilotArmColumns a V m‖ ^ 2 =
      ∑ p : Fin a.P, a.weights p ^ 2 * ‖V p‖ ^ 2 := by
  unfold pilotArmColumns
  rw [pilot_fourier_parseval a.levels_positive]
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem pilot_arm_columns_normalized (a : QG.Canonical.Stations.Arm w L)
    (V : Fin a.P → x.H.E) (hV : ∀ p, ‖V p‖ = 1) :
    ∑ m : Fin a.P, ‖pilotArmColumns a V m‖ ^ 2 = 1 := by
  simpa only [pilot_arm_columns_parseval, hV, one_pow, mul_one] using a.normalized.1

theorem pilot_arm_branch_eq_columns (a : QG.Canonical.Stations.Arm w L)
    (v : x.H.E) (m : Fin a.P) :
    a.branch m.val v = pilotArmColumns a (fun p => a.U p (L * a.stop) v) m := by
  simp only [QG.Canonical.Stations.Arm.branch, ite_eq_left m.isLt, sum_apply, smul_apply,
    pilotArmColumns, pilotFourier, Finset.smul_sum, QG.Scalar.Laboratory.NativePilotAdmission.phase,
    smul_smul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro p _
  change (_ : ℂ) • a.U p (L * a.stop) v = _
  congr 1
  push_cast
  ring

/-- The Fourier chord moment equals the squared norm of the centered cyclic
difference on the weighted, phase-modulated columns. -/
theorem pilot_arm_columns_chord_parseval (a : QG.Canonical.Stations.Arm w L)
    (V : Fin a.P → x.H.E) (Φ : ℝ) (j : ℕ) :
    (∑ m : Fin a.P, ‖pilotCyclicOutcome m - cis (-Φ)‖ ^ (2 * j) *
      ‖pilotArmColumns a (fun p => cis (-(p.val : ℝ) * Φ) • V p) m‖ ^ 2) =
      ∑ p, ‖((pilotCyclicDiff (cis (-Φ)))^[j]
        (fun p => (a.weights p : ℂ) • cis (-(p.val : ℝ) * Φ) • V p)) p‖ ^ 2 := by
  rw [← pilot_fourier_parseval a.levels_positive]
  simp only [pilotArmColumns, pilot_fourier_diff_iter, norm_smul, norm_pow, mul_pow]
  congr 1 with m
  rw [← pow_mul, Nat.mul_comm j 2]

/-- The physical output chord moment equals the squared norm of the
centered cyclic difference on the phase-modulated input columns. -/
theorem pilot_arm_chord_parseval (a : QG.Canonical.Stations.Arm w L) (v : x.H.E)
    (V : Fin a.P → x.H.E) (Φ : ℝ) (j : ℕ)
    (hV : ∀ p, a.U p (L * a.stop) v = cis (-(p.val : ℝ) * Φ) • V p) :
    (∑ m : Fin a.P, ‖pilotCyclicOutcome m - cis (-Φ)‖ ^ (2 * j) *
      ‖a.branch m.val v‖ ^ 2) =
      ∑ p, ‖((pilotCyclicDiff (cis (-Φ)))^[j]
        (fun p => (a.weights p : ℂ) • cis (-(p.val : ℝ) * Φ) • V p)) p‖ ^ 2 := by
  simp_rw [pilot_arm_branch_eq_columns, hV]
  exact pilot_arm_columns_chord_parseval a V Φ j

end QG.Scalar.Measurements.Stations
