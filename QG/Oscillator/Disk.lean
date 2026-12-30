import QG.Oscillator.Bopp
import Mathlib.Analysis.Complex.Liouville

/-! Uniform polydisc estimates and divisibility for first-order Weyl multiplication. -/

noncomputable section

open MvPolynomial

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ} {P Q A : PhasePoly n} {R S ε δ : ℝ} {k : ℕ}

/-- A uniform bound for a symbol on the closed coordinate polydisc of radius R. -/
def DiskBound {n : ℕ} (P : PhasePoly n) (R ε : ℝ) : Prop :=
  ∀ z : ScalarModel.Variable n → ℂ, (∀ v, ‖z v‖ ≤ R) → ‖MvPolynomial.eval z P‖ ≤ ε

theorem DiskBound.mono (h : DiskBound P S ε) (hRS : R ≤ S) : DiskBound P R ε :=
  fun z hz => h z fun v => (hz v).trans hRS

theorem DiskBound.add (hP : DiskBound P R ε) (hQ : DiskBound Q R δ) :
    DiskBound (P + Q) R (ε + δ) := by
  intro z hz
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hP z hz) (hQ z hz))

theorem DiskBound.sub (hP : DiskBound P R ε) (hQ : DiskBound Q R δ) :
    DiskBound (P - Q) R (ε + δ) := by
  intro z hz
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hP z hz) (hQ z hz))

theorem DiskBound.mul (hP : DiskBound P R ε) (hQ : DiskBound Q R δ) :
    DiskBound (P * Q) R (ε * δ) := by
  intro z hz
  rw [map_mul, norm_mul]
  exact mul_le_mul (hP z hz) (hQ z hz) (norm_nonneg _) ((norm_nonneg _).trans (hP z hz))

theorem DiskBound.smul (hP : DiskBound P R ε) (c : ℂ) :
    DiskBound (c • P) R (‖c‖ * ε) := by
  intro z hz
  rw [smul_eq_C_mul, map_mul, eval_C, norm_mul]
  exact mul_le_mul_of_nonneg_left (hP z hz) (norm_nonneg _)

theorem DiskBound.zero (n : ℕ) (R : ℝ) : DiskBound (0 : PhasePoly n) R 0 := by
  intro z _
  simp

theorem DiskBound.one (n : ℕ) (R : ℝ) : DiskBound (1 : PhasePoly n) R 1 := by
  intro z _
  simp

theorem DiskBound.X (R : ℝ) (v : Variable n) : DiskBound (X v : PhasePoly n) R R := by
  intro z hz
  simpa only [eval_X] using hz v

private def coordinateLine (z : Variable n → ℂ) (v : Variable n) (w : ℂ) (j : Variable n) : ℂ :=
  z j + if j = v then w else 0

private theorem hasDerivAt_eval_coordinateLine (P : PhasePoly n) (z : Variable n → ℂ)
    (v : Variable n) (w : ℂ) :
    HasDerivAt (fun t : ℂ => eval (coordinateLine z v t) P)
      (eval (coordinateLine z v w) (pderiv v P)) w := by
  have hX (j : Variable n) :
      HasDerivAt (fun t : ℂ => eval (coordinateLine z v t) (X j : PhasePoly n))
        (eval (coordinateLine z v w) (pderiv v (X j : PhasePoly n))) w := by
    by_cases h : j = v
    · subst j
      simpa [coordinateLine] using (hasDerivAt_id' w).const_add (z v)
    · simpa [coordinateLine, h] using (hasDerivAt_const w (z j))
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const w a
  | add P Q hP hQ =>
    have hfun : (fun t => eval (coordinateLine z v t) (P + Q)) =
        (fun t => eval (coordinateLine z v t) P) + (fun t => eval (coordinateLine z v t) Q) := by
      funext t
      exact map_add (eval (coordinateLine z v t)) P Q
    rw [hfun, map_add, map_add]
    exact hP.add hQ
  | mul_X P j hP =>
    have hfun : (fun t => eval (coordinateLine z v t) (P * X j)) =
        (fun t => eval (coordinateLine z v t) P) * (fun t => eval (coordinateLine z v t) (X j)) := by
      funext t
      exact map_mul (eval (coordinateLine z v t)) P (X j)
    rw [hfun, pderiv_mul, map_add, map_mul, map_mul]
    exact hP.mul (hX j)

theorem DiskBound.pderiv (h : DiskBound P (R + 1) ε) (_hR : 0 ≤ R) (v : Variable n) :
    DiskBound (MvPolynomial.pderiv v P) R ε := by
  intro z hz
  have hd (w : ℂ) := hasDerivAt_eval_coordinateLine P z v w
  have hf : Differentiable ℂ (fun w : ℂ => eval (coordinateLine z v w) P) :=
    fun w => (hd w).differentiableAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (R := 1) zero_lt_one hf.diffContOnCl (C := ε) (fun w hw => by
      apply h
      intro j
      have hw' : ‖w‖ = 1 := by simpa using mem_sphere_iff_norm.mp hw
      by_cases hj : j = v
      · simpa only [coordinateLine, ite_eq_left hj] using
          (norm_add_le (z j) w).trans (add_le_add (hz j) hw'.le)
      · simpa only [coordinateLine, ite_eq_right hj, add_zero] using
          (hz j).trans (le_add_of_nonneg_right zero_le_one))
  rw [(hd 0).deriv] at hc
  have hzero : coordinateLine z v 0 = z := by
    funext j
    simp [coordinateLine]
  simpa only [hzero, div_one] using hc

private theorem diskBound_letter_mul (h : DiskBound P (R + 1) ε) (v : Variable n) :
    DiskBound (X v * P) R (R * ε) :=
  (DiskBound.X R v).mul (h.mono (le_add_of_nonneg_right zero_le_one))

private theorem diskBound_letter_pderiv (h : DiskBound P (R + 1) ε) (hR : 0 ≤ R)
    (v : Variable n) :
    DiskBound ((Complex.I * (hbar : ℂ) / 2) • pderiv v P) R ((|hbar| / 2) * ε) := by
  have hc : ‖Complex.I * (hbar : ℂ) / 2‖ = |hbar| / 2 := by
    norm_num [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [hc] using (h.pderiv hR v).smul (Complex.I * (hbar : ℂ) / 2)

theorem DiskBound.leftLetter (h : DiskBound P (R + 1) ε) (hR : 0 ≤ R) (v : Variable n) :
    DiskBound (QG.Oscillator.leftLetter hbar v P) R ((R + |hbar| / 2) * ε) := by
  cases v with
  | inl i =>
    rw [leftLetter_q_apply]
    simpa only [← add_mul] using
      (diskBound_letter_mul h (.inl i)).add (diskBound_letter_pderiv h hR (.inr i))
  | inr i =>
    rw [leftLetter_p_apply]
    simpa only [← add_mul] using
      (diskBound_letter_mul h (.inr i)).sub (diskBound_letter_pderiv h hR (.inl i))

theorem DiskBound.rightLetter (h : DiskBound P (R + 1) ε) (hR : 0 ≤ R) (v : Variable n) :
    DiskBound (QG.Oscillator.rightLetter hbar v P) R ((R + |hbar| / 2) * ε) := by
  cases v with
  | inl i =>
    rw [rightLetter_q_apply]
    simpa only [← add_mul] using
      (diskBound_letter_mul h (.inl i)).sub (diskBound_letter_pderiv h hR (.inr i))
  | inr i =>
    rw [rightLetter_p_apply]
    simpa only [← add_mul] using
      (diskBound_letter_mul h (.inr i)).add (diskBound_letter_pderiv h hR (.inl i))

theorem DiskBound.leftCreate (h : DiskBound P (R + 1) ε) (hR : 0 ≤ R) (i : Fin n) :
    DiskBound (QG.Oscillator.leftCreate hbar i P) R
      (‖(2 * (scale hbar : ℂ))⁻¹‖ * (2 * (R + |hbar| / 2)) * ε) := by
  simp only [QG.Oscillator.leftCreate, LinearMap.smul_apply, LinearMap.sub_apply]
  have hq := h.leftLetter (hbar := hbar) hR (.inl i)
  have hp : DiskBound (Complex.I • QG.Oscillator.leftLetter hbar (.inr i) P) R
      ((R + |hbar| / 2) * ε) := by
    simpa only [Complex.norm_I, one_mul] using
      (h.leftLetter (hbar := hbar) hR (.inr i)).smul Complex.I
  simpa only [← two_mul, mul_assoc] using ((hq.sub hp).smul ((2 * (scale hbar : ℂ))⁻¹))

theorem DiskBound.rightDestroy (h : DiskBound P (R + 1) ε) (hR : 0 ≤ R) (i : Fin n) :
    DiskBound (QG.Oscillator.rightDestroy hbar i P) R
      (‖(2 * (scale hbar : ℂ))⁻¹‖ * (2 * (R + |hbar| / 2)) * ε) := by
  simp only [QG.Oscillator.rightDestroy, LinearMap.smul_apply, LinearMap.add_apply]
  have hq := h.rightLetter (hbar := hbar) hR (.inl i)
  have hp : DiskBound (Complex.I • QG.Oscillator.rightLetter hbar (.inr i) P) R
      ((R + |hbar| / 2) * ε) := by
    simpa only [Complex.norm_I, one_mul] using
      (h.rightLetter (hbar := hbar) hR (.inr i)).smul Complex.I
  simpa only [← two_mul, mul_assoc] using ((hq.add hp).smul ((2 * (scale hbar : ℂ))⁻¹))

theorem DiskBound.leftDestroy (h : DiskBound P (R + 1) ε) (hR : 0 ≤ R) (i : Fin n) :
    DiskBound (QG.Oscillator.leftDestroy hbar i P) R
      (‖(2 * (scale hbar : ℂ))⁻¹‖ * (2 * (R + |hbar| / 2)) * ε) := by
  simp only [QG.Oscillator.leftDestroy, LinearMap.smul_apply, LinearMap.add_apply]
  have hq := h.leftLetter (hbar := hbar) hR (.inl i)
  have hp : DiskBound (Complex.I • QG.Oscillator.leftLetter hbar (.inr i) P) R
      ((R + |hbar| / 2) * ε) := by
    simpa only [Complex.norm_I, one_mul] using
      (h.leftLetter (hbar := hbar) hR (.inr i)).smul Complex.I
  simpa only [← two_mul, mul_assoc] using ((hq.add hp).smul ((2 * (scale hbar : ℂ))⁻¹))

theorem pow_dvd_pderiv (h : A ^ (k + 1) ∣ P) (v : Variable n) :
    A ^ k ∣ MvPolynomial.pderiv v P := by
  obtain ⟨F, rfl⟩ := h
  refine ⟨(k + 1 : PhasePoly n) * MvPolynomial.pderiv v A * F +
    A * MvPolynomial.pderiv v F, ?_⟩
  rw [pderiv_mul, pderiv_pow, Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

theorem pow_dvd_leftLetter (h : A ^ (k + 1) ∣ P) (v : Variable n) :
    A ^ k ∣ leftLetter hbar v P := by
  have hm (v : Variable n) : A ^ k ∣ X v * P :=
    ((pow_dvd_pow A (Nat.le_succ k)).trans h).mul_left _
  cases v with
  | inl i =>
    rw [leftLetter_q_apply]
    exact (hm _).add (dvd_smul_of_dvd _ (pow_dvd_pderiv h _))
  | inr i =>
    rw [leftLetter_p_apply]
    exact (hm _).sub (dvd_smul_of_dvd _ (pow_dvd_pderiv h _))

theorem pow_dvd_rightLetter (h : A ^ (k + 1) ∣ P) (v : Variable n) :
    A ^ k ∣ rightLetter hbar v P := by
  have hm (v : Variable n) : A ^ k ∣ X v * P :=
    ((pow_dvd_pow A (Nat.le_succ k)).trans h).mul_left _
  cases v with
  | inl i =>
    rw [rightLetter_q_apply]
    exact (hm _).sub (dvd_smul_of_dvd _ (pow_dvd_pderiv h _))
  | inr i =>
    rw [rightLetter_p_apply]
    exact (hm _).add (dvd_smul_of_dvd _ (pow_dvd_pderiv h _))

theorem pow_dvd_leftCreate (h : A ^ (k + 1) ∣ P) (i : Fin n) :
    A ^ k ∣ leftCreate hbar i P := by
  simp only [leftCreate, LinearMap.smul_apply, LinearMap.sub_apply]
  exact dvd_smul_of_dvd _ ((pow_dvd_leftLetter h _).sub
    (dvd_smul_of_dvd _ (pow_dvd_leftLetter h _)))

theorem pow_dvd_rightDestroy (h : A ^ (k + 1) ∣ P) (i : Fin n) :
    A ^ k ∣ rightDestroy hbar i P := by
  simp only [rightDestroy, LinearMap.smul_apply, LinearMap.add_apply]
  exact dvd_smul_of_dvd _ ((pow_dvd_rightLetter h _).add
    (dvd_smul_of_dvd _ (pow_dvd_rightLetter h _)))

theorem pow_dvd_leftDestroy (h : A ^ (k + 1) ∣ P) (i : Fin n) :
    A ^ k ∣ leftDestroy hbar i P := by
  simp only [leftDestroy, LinearMap.smul_apply, LinearMap.add_apply]
  exact dvd_smul_of_dvd _ ((pow_dvd_leftLetter h _).add
    (dvd_smul_of_dvd _ (pow_dvd_leftLetter h _)))

end QG.Oscillator
