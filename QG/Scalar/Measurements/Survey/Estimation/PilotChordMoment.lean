import QG.Scalar.Measurements.Survey.Estimation.PilotCyclicSeam
import QG.Scalar.Measurements.Survey.Estimation.PilotChordMomentInterval
import QG.Scalar.Measurements.Survey.Apparatus.PilotChordInverse

/-! The even chord moment for the arm's Fourier readout, from bounds on the
bump-weighted displaced columns. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Canonical.Stations QG.Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- The moment bound uses the unnormalized smooth bump profile F.  Its
sampled normalization B costs at most B₀ / sqrt(P).  The real number d
is the nonnegative size of the residual displacement. -/
theorem pilot_arm_columns_chord_moment_le (a : Arm w L)
    (V : Fin a.P → x.H.E) (F : ℝ → x.H.E) (Φ : ℝ) (j : ℕ)
    {B B₀ M d ε : ℝ} (hB : 0 ≤ B) (hB₀ : B ≤ B₀ / Real.sqrt a.P)
    (hε : (j : ℝ) / a.P ≤ ε) (hε₁ : ε ≤ 1)
    (hleft : ∀ t ≤ ε, F t = 0) (hright : ∀ t ≥ 1, F t = 0)
    (hF : ∀ p, (a.weights p : ℂ) • V p = B • F ((p.val : ℝ) / a.P))
    (hDiff : ContDiff ℝ j F)
    (hDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      ‖iteratedDeriv j F t‖ ≤ M * (1 + Real.sqrt a.P * d) ^ j) :
    (∑ m : Fin a.P, ‖pilotCyclicOutcome m - cis (-Φ)‖ ^ (2 * j) *
      ‖pilotArmColumns a (fun p => cis (-(p.val : ℝ) * Φ) • V p) m‖ ^ 2) ≤
        (B₀ * M) ^ 2 * ((a.P : ℝ)⁻¹ + d / Real.sqrt a.P) ^ (2 * j) := by
  let P : ℝ := a.P
  let R : ℝ := P⁻¹ + d / Real.sqrt P
  have hP : 0 < P := by
    dsimp only [P]
    exact_mod_cast a.levels_positive
  have hsqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hrate : (1 + Real.sqrt P * d) * P⁻¹ = R := by
    dsimp only [R]
    rw [add_mul, one_mul, add_right_inj]
    field_simp [hP.ne', hsqrt.ne']
    linear_combination d * Real.sq_sqrt hP.le
  have hlocal (p : Fin a.P) :
      ‖((fwdDiff P⁻¹)^[j] F) ((p.val : ℝ) / P)‖ ≤ M * R ^ j := by
    have hx : (0 : ℝ) ≤ (p.val : ℝ) / P := by positivity
    have hp : (p.val : ℝ) ≤ P := by
      dsimp only [P]
      exact_mod_cast p.isLt.le
    have hs : (p.val : ℝ) / P + (j : ℝ) * P⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv]
      linarith [(div_le_one hP).mpr hp, hε.trans hε₁]
    have h := pilot_norm_fwdDiff_iter_le hDiff (inv_nonneg.mpr hP.le) hDeriv hx hs
    rwa [mul_assoc, ← mul_pow, hrate] at h
  have hQ : (fun p : Fin a.P => (a.weights p : ℂ) • cis (-(p.val : ℝ) * Φ) • V p) =
      fun p : Fin a.P => cis (-(p.val : ℝ) * Φ) • (B • F ((p.val : ℝ) / P)) := by
    funext p
    rw [smul_comm (a.weights p : ℂ) (cis _), hF]
  rw [pilot_arm_columns_chord_parseval a V Φ j, hQ]
  have hleft' (t : ℝ) (ht : t ≤ ε) : B • F t = 0 := by rw [hleft t ht, smul_zero]
  have hright' (t : ℝ) (ht : t ≥ 1) : B • F t = 0 := by rw [hright t ht, smul_zero]
  have hpoint (p : Fin a.P) :
      ‖((pilotCyclicDiff (cis (-Φ)))^[j]
        (fun q : Fin a.P => cis (-(q.val : ℝ) * Φ) • (B • F ((q.val : ℝ) / P)))) p‖ ≤
      (B₀ / Real.sqrt P) * (M * R ^ j) := by
    rw [pilot_cyclic_diff_inner_support (fun t => B • F t) Φ ε j p hε hleft' hright',
      norm_smul, show ‖cis (-(p.val : ℝ) * Φ - (j : ℝ) * Φ)‖ = 1 by
        simp [cis, Complex.norm_exp], one_mul]
    change ‖((fwdDiff P⁻¹)^[j] (B • F)) ((p.val : ℝ) / P)‖ ≤ _
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul hB₀ (hlocal p) (norm_nonneg _) (hB.trans hB₀)
  calc
    _ ≤ ∑ _ : Fin a.P, ((B₀ / Real.sqrt P) * (M * R ^ j)) ^ 2 :=
      Finset.sum_le_sum (fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hpoint p) 2)
    _ = (B₀ * M) ^ 2 * R ^ (2 * j) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow, div_pow, Real.sq_sqrt hP.le, ← pow_mul]
      rw [Nat.mul_comm j 2]
      change P * (B₀ ^ 2 / P * (M ^ 2 * R ^ (2 * j))) = _
      field_simp [hP.ne']

/-- The even chord moment for a literal arm whose endpoint columns have
the given phase and profile. -/
theorem pilot_arm_chord_moment_le (a : Arm w L) (v : x.H.E)
    (V : Fin a.P → x.H.E) (F : ℝ → x.H.E) (Φ : ℝ) (j : ℕ)
    {B B₀ M d ε : ℝ} (hB : 0 ≤ B) (hB₀ : B ≤ B₀ / Real.sqrt a.P)
    (hε : (j : ℝ) / a.P ≤ ε) (hε₁ : ε ≤ 1)
    (hleft : ∀ t ≤ ε, F t = 0) (hright : ∀ t ≥ 1, F t = 0)
    (hV : ∀ p, a.U p (L * a.stop) v = cis (-(p.val : ℝ) * Φ) • V p)
    (hF : ∀ p, (a.weights p : ℂ) • V p = B • F ((p.val : ℝ) / a.P))
    (hDiff : ContDiff ℝ j F)
    (hDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      ‖iteratedDeriv j F t‖ ≤ M * (1 + Real.sqrt a.P * d) ^ j) :
    (∑ m : Fin a.P, ‖pilotCyclicOutcome m - cis (-Φ)‖ ^ (2 * j) *
      ‖a.branch m.val v‖ ^ 2) ≤
        (B₀ * M) ^ 2 * ((a.P : ℝ)⁻¹ + d / Real.sqrt a.P) ^ (2 * j) := by
  simp_rw [pilot_arm_branch_eq_columns, hV]
  exact pilot_arm_columns_chord_moment_le a V F Φ j hB hB₀ hε hε₁ hleft hright hF hDiff hDeriv

end QG.Scalar.Measurements.Stations
