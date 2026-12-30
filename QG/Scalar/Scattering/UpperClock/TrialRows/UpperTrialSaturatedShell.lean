import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSaturation
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial
import Mathlib.Algebra.Polynomial.Inductions

/-! Saturation of a bounded upper shell preserves self-adjointness,
energy support, and both free end limits. -/

noncomputable section
open Set Filter Polynomial
open scoped Topology Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Recognition

/-- The identity error carries a factor of the input size, including
at zero, by the first derivative estimate. -/
theorem trialSaturation_error_le (p : ℝ[X]) {A ε z : ℝ} (hA : 0 ≤ A) (hp₀ : p.eval 0 = 0)
    (hpd : ∀ x ∈ Icc (-A) A, |p.derivative.eval x - 1| ≤ ε) (hz : z ∈ Icc (-A) A) :
    |p.eval z - z| ≤ ε * |z| := by
  let g (x : ℝ) := p.eval x - x
  have h (x : ℝ) : deriv g x = p.derivative.eval x - 1 :=
    ((p.hasDerivAt x).sub (hasDerivAt_id x)).deriv
  have hd : Differentiable ℝ g := p.differentiable.sub differentiable_id
  have h0 : (0 : ℝ) ∈ Icc (-A) A := ⟨neg_nonpos.mpr hA,hA⟩
  have hr := (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le (fun x _ => hd x)
    (fun x hx => by rw [h, Real.norm_eq_abs]; exact hpd x hx) h0 hz
  simpa [g, hp₀, Real.norm_eq_abs] using hr

/-- The saturation retains the strict cone margin when its first
derivative error is bounded by the margin parameter. -/
theorem trialSaturation_cone (p : ℝ[X]) {A ε z D : ℝ}
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hsmall : 3*ε ≤ 1) (hD : 0 ≤ D) (hh : -D ≤ z)
    (hp₀ : p.eval 0 = 0) (hpd : ∀ x ∈ Icc (-A) A, |p.derivative.eval x - 1| ≤ ε)
    (hz : z ∈ Icc (-A) A) :
    -(1-ε)*D ≤ (1-3*ε)*p.eval z := by
  have he := (abs_le.mp (trialSaturation_error_le p hA hp₀ hpd hz)).1
  have hfactor : 0 ≤ 1-3*ε := by linarith
  by_cases hsign : 0 ≤ z
  · rw [abs_of_nonneg hsign] at he
    have hp : 0 ≤ p.eval z := by
      have h' : 0 ≤ (1-ε)*z := mul_nonneg (by linarith) hsign
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hD).trans (mul_nonneg hfactor hp)
  · rw [abs_of_neg (lt_of_not_ge hsign)] at he
    have hp : (1+ε)*(-D) ≤ p.eval z := by
      have h' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+ε)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hfactor)
    have hab : (1-3*ε)*(1+ε) ≤ 1-ε := by nlinarith [sq_nonneg ε]
    nlinarith [mul_le_mul_of_nonneg_right hab hD]

variable {H : Hilbert}

/-- Ordered soft shell. The same active multiplication appears on
both sides of the bounded saturation polynomial. -/
def trialSaturatedSoftShell (p : ℝ[X]) (r ε : ℝ) (N L : Op H) : Op H :=
  ((r*(1-3*ε) : ℝ) : ℂ) • ((L * Polynomial.aeval N p) * L)

theorem trialSaturatedSoftShell_selfAdjoint (p : ℝ[X]) (r ε : ℝ) {N L : Op H}
    (hN : IsSelfAdjoint N) (hL : IsSelfAdjoint L) :
    IsSelfAdjoint (trialSaturatedSoftShell p r ε N L) := by
  have hp : IsSelfAdjoint (Polynomial.aeval N p) := by
    rw [← cfc_polynomial p N hN]
    exact cfc_predicate p.eval N
  change star (trialSaturatedSoftShell p r ε N L) = _
  simp only [trialSaturatedSoftShell, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_mul, hp.star_eq, hL.star_eq, mul_assoc]

theorem trialSaturatedSoftShell_support (p : ℝ[X]) (r ε : ℝ) {N L P : Op H}
    (h₁ : P*L = L) (h₂ : L*P = L) :
    P*trialSaturatedSoftShell p r ε N L = trialSaturatedSoftShell p r ε N L ∧
      trialSaturatedSoftShell p r ε N L*P = trialSaturatedSoftShell p r ε N L := by
  constructor
  · simp only [trialSaturatedSoftShell, mul_smul_comm, ← mul_assoc, h₁]
  · simp only [trialSaturatedSoftShell, smul_mul_assoc, mul_assoc, h₂]

/-- The shell norm is bounded by the polynomial's spectral bound
times the two applied cutoff norms. -/
theorem trialSaturatedSoftShell_bound (p : ℝ[X]) {r ε a b C : ℝ} (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (he : 3*ε ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) {N L : Op H}
    (hN : IsSelfAdjoint N) (hNC : ‖N‖ ≤ C) (hL : ‖L‖ ≤ 2/a)
    (hp : ∀ x ∈ Icc (-C) C, |p.eval x| ≤ 2*b*a^3) :
    ‖trialSaturatedSoftShell p r ε N L‖ ≤ 8*b*a*r := by
  rcases subsingleton_or_nontrivial H.E with h | h
  · have hv : trialSaturatedSoftShell p r ε N L = 0 := Subsingleton.elim _ _
    rw [hv, norm_zero]
    positivity
  have hq : ‖Polynomial.aeval N p‖ ≤ 2*b*a^3 := by
    rw [← cfc_polynomial p N hN]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact hp x (abs_le.mp ((spectrum.norm_le_norm_of_mem hx).trans hNC))
  have hs : 0 ≤ r*(1-3*ε) := mul_nonneg hr (by linarith)
  have hr' : r*(1-3*ε) ≤ r := by nlinarith
  have hB : 0 ≤ 2*b*a^3 := by positivity
  rw [trialSaturatedSoftShell, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
  calc
    _ ≤ (r*(1-3*ε))*((‖L‖*‖Polynomial.aeval N p‖)*‖L‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) hs
    _ ≤ r*((2/a * (2*b*a^3)) * (2/a)) :=
      mul_le_mul hr' (mul_le_mul (mul_le_mul hL hq (norm_nonneg _) (by positivity))
        hL (norm_nonneg _) (mul_nonneg (by positivity) hB)) (by positivity) hr
    _ = _ := by field_simp; ring

/-- A polynomial with zero constant term preserves the free decay of
its rightmost shell. The right active multiplier commutes with the
original free orbit. -/
theorem trialSaturatedSoftShell_decaysOnFree {c : Constants} (x : Realized c) (p : ℝ[X])
    (hp : p.eval 0 = 0) (r ε : ℝ) (N L : Op x.H)
    (hN : Canonical.CellFrame.decaysOnFree x N)
    (hL : ∀ t : ℝ, Commute L (x.F.free t : Op x.H)) :
    Canonical.CellFrame.decaysOnFree x (trialSaturatedSoftShell p r ε N L) := by
  have hz : p.coeff 0 = 0 := (p.coeff_zero_eq_eval_zero).trans hp
  have hd : p.divX * Polynomial.X = p := by simpa [hz] using p.divX_mul_X_add
  have ha : Polynomial.aeval N p = Polynomial.aeval N p.divX * N := by
    calc
      _ = Polynomial.aeval N (p.divX * Polynomial.X) := congrArg (Polynomial.aeval N) hd.symm
      _ = _ := by rw [map_mul, Polynomial.aeval_X]
  intro out v
  let B := ((r*(1-3*ε) : ℝ) : ℂ) • (L * Polynomial.aeval N p.divX)
  have hl := (B.continuous.tendsto 0).comp (hN out (L v))
  rw [map_zero] at hl
  apply hl.congr
  intro t
  have hs : x.F.free t (L v) = L (x.F.free t v) := by
    have he := congrArg (fun A : Op x.H => A v) (hL t).eq.symm
    exact he
  simp only [Function.comp_apply, B, trialSaturatedSoftShell, ha, hs, mul_apply_eq_comp,
    smul_apply]

end QG.Scalar.Scattering
