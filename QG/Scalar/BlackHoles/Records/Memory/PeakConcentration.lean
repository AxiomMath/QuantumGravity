import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform anti-concentration for the frozen occupation product in the peak test. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Records

private def countPhase (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (↑k * Complex.I * ↑t)

private theorem countPhase_continuous (k : ℤ) : Continuous (countPhase k) := by
  unfold countPhase
  fun_prop

private theorem countPhase_norm (k : ℤ) (t : ℝ) : ‖countPhase k t‖ = 1 := by
  have he : (k : ℂ) * Complex.I * t = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [countPhase, he, Complex.norm_exp_ofReal_mul_I]

private theorem countPhase_integral (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, countPhase k t) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else (0 : ℂ) := by
  split_ifs with hk
  · subst k
    simp [countPhase, two_mul]
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have he : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℝ)) =
        Complex.exp ((k : ℂ) * Complex.I * (-Real.pi : ℝ)) := by
      rw [← mul_one (Complex.exp (_ * _ * (Real.pi : ℝ))),
        ← Complex.exp_int_mul_two_pi_mul_I (-k), ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simpa only [countPhase, he, sub_self, zero_div] using
      (integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc)

private theorem add_countPhase_one_norm {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖1 + countPhase 1 t‖ = 2 * Real.cos (t / 2) := by
  have he : 1 + countPhase 1 t =
      ((2 * Real.cos (t / 2) : ℝ) : ℂ) * Complex.exp ((t / 2 : ℝ) * Complex.I) := by
    have hcos : ((2 * Real.cos (t / 2) : ℝ) : ℂ) =
        Complex.exp ((t / 2 : ℝ) * Complex.I) +
          Complex.exp ((-(t / 2) : ℝ) * Complex.I) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
        Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
      push_cast
      ring_nf
    rw [hcos, add_mul, ← Complex.exp_add, ← Complex.exp_add, countPhase]
    push_cast
    norm_num
    rw [show (t : ℂ) / 2 * Complex.I + (t : ℂ) / 2 * Complex.I =
      Complex.I * (t : ℂ) by ring]
    simp [add_comm]
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  have h := abs_le.mp ht
  exact mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- The Fourier factor of a finite nonnegative occupation subprobability.
Only the weights of counts zero and one need a positive lower bound. -/
private theorem occupation_factor_bound {K : ℕ} (p : Fin (K + 2) → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k ≤ 1) {a t : ℝ} (ha : 0 ≤ a)
    (h₀ : a ≤ p 0) (h₁ : a ≤ p 1) (ht : |t| ≤ Real.pi) :
    ‖∑ k, (p k : ℂ) * countPhase (k.val : ℤ) t‖ ≤
      Real.exp (-(a / Real.pi ^ 2) * t ^ 2) := by
  let r : Fin (K + 2) → ℝ := fun k => p k - if k = 0 ∨ k = 1 then a else 0
  have hr (k) : 0 ≤ r k := by
    dsimp [r]
    split_ifs with hk
    · rcases hk with rfl | rfl
      · exact sub_nonneg.mpr h₀
      · exact sub_nonneg.mpr h₁
    · simpa using hp k
  have hw (k : Fin (K + 2)) :
      (if k = 0 ∨ k = 1 then a else 0) =
        (if k = 0 then a else 0) + if k = 1 then a else 0 := by
    by_cases hz : k = 0
    · subst k
      simp
    · by_cases ho : k = 1 <;> simp [hz, ho]
  have hsum : ∑ k, r k = (∑ k, p k) - 2 * a := by
    simp [r, Finset.sum_sub_distrib, hw, Finset.sum_add_distrib, two_mul]
  have hsplit :
      (∑ k, (p k : ℂ) * countPhase (k.val : ℤ) t) =
        (a : ℂ) * (1 + countPhase 1 t) + ∑ k, (r k : ℂ) * countPhase (k.val : ℤ) t := by
    have he (k : Fin (K + 2)) : p k = r k +
        ((if k = 0 then a else 0) + if k = 1 then a else 0) := by
      dsimp [r]
      rw [← hw]
      ring
    conv_lhs => arg 2; ext k; rw [he k]
    simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    have hterm (j : Fin (K + 2)) :
        (∑ k : Fin (K + 2), ↑(if k = j then a else 0) * countPhase (k.val : ℤ) t) =
          (a : ℂ) * countPhase (j.val : ℤ) t := by
      classical
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    rw [hterm 0, hterm 1, mul_add, add_comm _ (_ + _)]
    simp [countPhase]
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x := t / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.pi_pos])
  calc
    _ ≤ ‖(a : ℂ) * (1 + countPhase 1 t)‖ +
        ∑ k, ‖(r k : ℂ) * countPhase (k.val : ℤ) t‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ = a * (2 * Real.cos (t / 2)) + ((∑ k, p k) - 2 * a) := by
      simp [countPhase_norm, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg (hr _), add_countPhase_one_norm ht, hsum]
    _ ≤ 1 - (a / Real.pi ^ 2) * t ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hcos ha
      have he : a * (1 - 2 / Real.pi ^ 2 * (t / 2) ^ 2) =
          a - (a / Real.pi ^ 2) * t ^ 2 / 2 := by ring
      rw [he] at hh
      linarith only [hh, hs]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (-(a / Real.pi ^ 2) * t ^ 2)]

private theorem countPhase_add (j k : ℤ) (t : ℝ) :
    countPhase (j + k) t = countPhase j t * countPhase k t := by
  rw [countPhase, countPhase, countPhase, ← Complex.exp_add]
  push_cast
  ring

private theorem countPhase_sum {ι : Type*} (s : Finset ι) (x : ι → ℤ) (t : ℝ) :
    countPhase (∑ i ∈ s, x i) t = ∏ i ∈ s, countPhase (x i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [countPhase]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, countPhase_add, ih]

/-- The maximum atom of the total count in an independent finite product.
The comparison is uniform in the occupation cutoff and even allows a different
subprobability at every contact. -/
theorem occupationProduct_atom_le {n K : ℕ} (hn : 0 < n)
    (p : Fin n → Fin (K + 2) → ℝ) (hp : ∀ i k, 0 ≤ p i k)
    (hs : ∀ i, ∑ k, p i k ≤ 1) {a : ℝ} (ha : 0 < a)
    (h₀ : ∀ i, a ≤ p i 0) (h₁ : ∀ i, a ≤ p i 1) (m : ℤ) :
    (∑ x : Fin n → Fin (K + 2),
      if ∑ i, ((x i).val : ℤ) = m then ∏ i, p i (x i) else 0) ≤
        √(Real.pi / ((n : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi) := by
  classical
  let w : (Fin n → Fin (K + 2)) → ℝ := fun x => ∏ i, p i (x i)
  let k : (Fin n → Fin (K + 2)) → ℤ := fun x => ∑ i, ((x i).val : ℤ)
  let M : ℝ := ∑ x, if k x = m then w x else 0
  let g : ℝ → ℂ := fun t => countPhase (-m) t *
    ∏ i, ∑ j, (p i j : ℂ) * countPhase (j.val : ℤ) t
  let b : ℝ := (n : ℝ) * a / Real.pi ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hp i (x i)
    · exact le_rfl
  have hg (t : ℝ) : g t = ∑ x, (w x : ℂ) * countPhase (k x + -m) t := by
    dsimp [g]
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_mul_distrib, ← countPhase_sum, countPhase_add]
    simp [w, k, mul_comm, mul_left_comm]
  have hcont : Continuous g := by
    simp_rw [funext hg]
    exact continuous_finsetSum _ fun x _ => continuous_const.mul (countPhase_continuous _)
  have hi : (∫ t in -Real.pi..Real.pi, g t) = ((2 * Real.pi * M : ℝ) : ℂ) := by
    simp_rw [hg]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, countPhase_integral]
      dsimp only [M]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : k x = m
      · simp [hx, mul_comm]
      · have hx' : k x + -m ≠ 0 := by omega
        simp [hx, hx']
    · intro x _
      exact (continuous_const.mul (countPhase_continuous _)).intervalIntegrable _ _
  have hle (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) : ‖g t‖ ≤ Real.exp (-b * t ^ 2) := by
    dsimp only [g]
    rw [norm_mul, countPhase_norm, one_mul, norm_prod]
    calc
      _ ≤ ∏ _ : Fin n, Real.exp (-(a / Real.pi ^ 2) * t ^ 2) := by
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
          occupation_factor_bound (p i) (hp i) (hs i) ha.le (h₀ i) (h₁ i) (abs_le.mpr ht))
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        dsimp [b]
        ring
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hgauss := integrable_exp_neg_mul_sq hb
  have hbound : (2 * Real.pi) * M ≤ √(Real.pi / b) := calc
    _ = ‖∫ t in -Real.pi..Real.pi, g t‖ := by
      rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ∫ t in -Real.pi..Real.pi, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hπ
    _ ≤ ∫ t in -Real.pi..Real.pi, Real.exp (-b * t ^ 2) :=
      intervalIntegral.integral_mono_on hπ (hcont.norm.intervalIntegrable _ _) hgauss.intervalIntegrable hle
    _ ≤ ∫ t : ℝ, Real.exp (-b * t ^ 2) := by
      rw [intervalIntegral.integral_of_le hπ]
      exact setIntegral_le_integral hgauss (ae_of_all _ fun t => (Real.exp_pos _).le)
    _ = _ := integral_gaussian b
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  rw [mul_comm]
  exact hbound

/-- On a frozen suffix the monopole occupations enter with a common positive
coefficient. The window bound is uniform in its centre and in any independent
shift from the old record or from the remaining oscillators. -/
theorem occupationProduct_window_le {n K : ℕ} (hn : 0 < n)
    (p : Fin n → Fin (K + 2) → ℝ) (hp : ∀ i k, 0 ≤ p i k)
    (hs : ∀ i, ∑ k, p i k ≤ 1) {a c r v : ℝ} (ha : 0 < a)
    (h₀ : ∀ i, a ≤ p i 0) (h₁ : ∀ i, a ≤ p i 1) (hc : 0 < c) (hr : 0 ≤ r) :
    (∑ x : Fin n → Fin (K + 2),
      if |v + c * (∑ i, ((x i).val : ℝ))| ≤ r then ∏ i, p i (x i) else 0) ≤
        (2 * r / c + 1) * (√(Real.pi / ((n : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi)) := by
  classical
  let L := (-r - v) / c
  let U := (r - v) / c
  let s := Finset.Icc (⌈L⌉ : ℤ) ⌊U⌋
  let k : (Fin n → Fin (K + 2)) → ℤ := fun x => ∑ i, ((x i).val : ℤ)
  let w : (Fin n → Fin (K + 2)) → ℝ := fun x => ∏ i, p i (x i)
  let B := √(Real.pi / ((n : ℝ) * a / Real.pi ^ 2)) / (2 * Real.pi)
  have hsx (x : Fin n → Fin (K + 2)) :
      |v + c * (∑ i, ((x i).val : ℝ))| ≤ r ↔ k x ∈ s := by
    have hk : (k x : ℝ) = ∑ i, ((x i).val : ℝ) := by simp [k]
    rw [← hk, abs_le, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    dsimp [L, U]
    rw [div_le_iff₀ hc, le_div_iff₀ hc]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hsCard : (s.card : ℝ) ≤ 2 * r / c + 1 := by
    dsimp only [s]
    rw [Int.card_Icc]
    have he : U - L = 2 * r / c := by dsimp [L, U]; ring
    have hN : 0 ≤ 2 * r / c + 1 := by positivity
    have hbound : ((⌊U⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) ≤ 2 * r / c + 1 := by
      push_cast
      linarith only [Int.floor_le U, Int.le_ceil L, he]
    -- Integer truncation at zero also covers a window with no integer points.
    by_cases hI : 0 ≤ (⌊U⌋ + 1 - ⌈L⌉ : ℤ)
    · have hcI := Int.toNat_of_nonneg hI
      have hcast : (((⌊U⌋ + 1 - ⌈L⌉ : ℤ).toNat : ℕ) : ℝ) =
          ((⌊U⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by exact_mod_cast hcI
      rwa [hcast]
    · rw [Int.toNat_of_nonpos (le_of_not_ge hI), Nat.cast_zero]
      exact hN
  simp_rw [hsx]
  calc
    _ = ∑ m ∈ s, ∑ x : Fin n → Fin (K + 2), if k x = m then w x else 0 := by
      simp_rw [← Finset.sum_filter]
      exact (Finset.sum_fiberwise_eq_sum_filter Finset.univ s k w).symm
    _ ≤ ∑ _ ∈ s, B := Finset.sum_le_sum fun m _ => occupationProduct_atom_le hn p hp hs ha h₀ h₁ m
    _ = (s.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hsCard (by dsimp [B]; positivity)

private theorem likelihood_weight_le_abs {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ¬ (0 < p ∧ 0 < q ∧ |Real.log p - Real.log q| ≤ 1)) :
    (1 - Real.exp (-1)) * p ≤ |p - q| := by
  have hE : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rcases hp.eq_or_lt with rfl | hp
  · simp
  rcases hq.eq_or_lt with rfl | hq
  · rw [sub_zero, abs_of_nonneg hp.le]
    nlinarith only [mul_nonneg (Real.exp_nonneg (-1)) hp.le]
  have hb : 1 < |Real.log p - Real.log q| :=
    lt_of_not_ge fun hs => h ⟨hp, hq, hs⟩
  rcases lt_abs.mp hb with ha | ha
  · have hx : Real.log q < Real.log p + -1 := by linarith
    have he := Real.exp_lt_exp.mpr hx
    rw [Real.exp_log hq, Real.exp_add, Real.exp_log hp] at he
    have hqp : q ≤ p :=
      he.le.trans (mul_le_of_le_one_right hp.le hE.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
    nlinarith only [he]
  · have hx : Real.log p < Real.log q + -1 := by linarith
    have he := Real.exp_lt_exp.mpr hx
    rw [Real.exp_log hp, Real.exp_add, Real.exp_log hq] at he
    have hpq : p ≤ q :=
      he.le.trans (mul_le_of_le_one_right hq.le hE.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hpq)]
    have hh := mul_le_mul_of_nonneg_right hpq (sub_nonneg.mpr hE.le)
    nlinarith only [hh, he]

/-- A frozen suffix comparison in total variation also controls perturbations
to the path surprisal. Paths of zero weight, or where the two surprisals
differ by more than one, are paid for by the same absolute probability
error. The other score terms may have an additional deterministic error. -/
theorem surprisalWindow_transfer {Ω : Type*} [Fintype Ω]
    (p q A B : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    {r e : ℝ} (hscore : ∀ x, 0 < p x → 0 < q x →
      |A x - B x| ≤ e) :
    (∑ x, if |A x - Real.log (p x)| ≤ r then p x else 0) ≤
      (∑ x, if |B x - Real.log (q x)| ≤ r + e + 1 then q x else 0) +
        (∑ x, |p x - q x|) / (1 - Real.exp (-1)) := by
  classical
  have hE : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : |A x - Real.log (p x)| ≤ r
  · by_cases hl : 0 < p x ∧ 0 < q x ∧ |Real.log (p x) - Real.log (q x)| ≤ 1
    · have hf : |B x - Real.log (q x)| ≤ r + e + 1 := calc
        _ = |(A x - Real.log (p x)) +
            (B x - A x + (Real.log (p x) - Real.log (q x)))| := by congr 1; ring
        _ ≤ |A x - Real.log (p x)| + (|B x - A x| +
            |Real.log (p x) - Real.log (q x)|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
        _ ≤ _ := by
          rw [abs_sub_comm (B x) (A x)]
          linarith only [he, hscore x hl.1 hl.2.1, hl.2.2]
      simp only [he, hf, ite_true]
      have hd : |p x - q x| ≤ |p x - q x| / (1 - Real.exp (-1)) := by
        apply le_div_iff₀ hE |>.mpr
        nlinarith only [mul_nonneg (abs_nonneg (p x - q x)) (Real.exp_nonneg (-1))]
      linarith only [hd, le_abs_self (p x - q x)]
    · have h := (le_div_iff₀ hE).mpr
        (by simpa only [mul_comm] using likelihood_weight_le_abs (hp x) (hq x) hl)
      simp only [he, ite_true]
      exact h.trans (le_add_of_nonneg_left (by split_ifs; exacts [hq x, le_rfl]))
  · simp only [he, ite_false]
    exact add_nonneg (by split_ifs; exacts [hq x, le_rfl]) (div_nonneg (abs_nonneg _) hE.le)

end QG.Scalar.Records
