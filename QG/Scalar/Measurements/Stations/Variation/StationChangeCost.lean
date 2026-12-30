import QG.ScalarModel.NullProfiles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The radial and finite-mode cost of the change in the metric pairing. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel.Null (ModeIndex angular)
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationChangeCost_angular {m : ModeIndex} (hm : m.type = .odd) : 6 ≤ angular m := by
  have hn : (2 : ℝ) ≤ m.degree := by exact_mod_cast m.high (by simp [hm])
  unfold angular
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (m.degree : ℝ) + 3 by positivity)]

private theorem stationChangeCost_pointwise {b R r : ℝ} (hr : 0 < r) (hrb : r ≤ b)
    (hR : 0 ≤ R) (m : ModeIndex) (hm : m.type = .odd) (M T q dq p u v : ℝ)
    (hu : |u| ≤ R) (hv : b * |v| ≤ R) :
    let a := angular m
    let A := r^2 * (a * M^2 + 2 * a * (a - 2) * T^2)
    let B := p^2 + dq^2 + ((1 + (m.degree : ℝ)) * q / r)^2
    (Real.sqrt (a / (a - 2)) * (a - 2)) *
        |M * (u * q) + T * (u * (q + r * dq) + v * (r * q))| ≤
      (4 * R) * (Real.sqrt A * Real.sqrt B) := by
  intro a A B
  let d := a - 2
  let k := 1 + (m.degree : ℝ)
  let C := Real.sqrt (a / d) * d
  have ha : 0 ≤ a := le_trans (by norm_num) (stationChangeCost_angular hm)
  have hd : 0 < d := by
    have h : 6 ≤ a := stationChangeCost_angular hm
    dsimp [d]
    linarith
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hd.le
  have hk : 1 ≤ k := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hdK : Real.sqrt d ≤ k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(zero_le_one : (0 : ℝ) ≤ 1).trans hk, ?_⟩
    dsimp [d, k, a, angular]
    nlinarith only [show (0 : ℝ) ≤ m.degree by positivity]
  have hCeq : C = Real.sqrt a * Real.sqrt d := by
    have hs : d / Real.sqrt d = Real.sqrt d := by
      exact (div_eq_iff (Real.sqrt_pos.2 hd).ne').2 (by rw [← pow_two, Real.sq_sqrt hd.le])
    unfold C
    rw [Real.sqrt_div ha, div_mul_eq_mul_div₀, mul_div_assoc, hs]
  have hA : 0 ≤ A := by change 0 ≤ r^2 * (a * M^2 + 2 * a * d * T^2); positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hM : r * Real.sqrt a * |M| ≤ Real.sqrt A := by
    apply (Real.le_sqrt (by positivity) hA).2
    simp only [mul_pow, Real.sq_sqrt ha, sq_abs]
    change r^2 * a * M^2 ≤ r^2 * (a * M^2 + 2 * a * d * T^2)
    rw [mul_assoc, mul_add]
    exact le_add_of_nonneg_right (by positivity)
  have hT : r * C * |T| ≤ Real.sqrt A := by
    apply (Real.le_sqrt (by positivity) hA).2
    rw [hCeq]
    simp only [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hd.le, sq_abs]
    change r^2 * (a * d) * T^2 ≤ r^2 * (a * M^2 + 2 * a * d * T^2)
    rw [mul_add]
    nlinarith only [show 0 ≤ r^2 * a * d * T^2 by positivity,
      show 0 ≤ r^2 * (a * M^2) by positivity]
  have hQ : k * (|q| / r) ≤ Real.sqrt B := by
    have he : k * (|q| / r) = |k * q / r| := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hk),
        mul_div_assoc]
    rw [he]
    apply (Real.le_sqrt (abs_nonneg _) hB).2
    rw [sq_abs]
    change (k * q / r)^2 ≤ p^2 + dq^2 + (k * q / r)^2
    linarith only [sq_nonneg p, sq_nonneg dq]
  have hQd : Real.sqrt d * (|q| / r) ≤ Real.sqrt B :=
    (mul_le_mul_of_nonneg_right hdK (by positivity)).trans hQ
  have hQ₁ : |q| / r ≤ Real.sqrt B :=
    (le_mul_of_one_le_left (by positivity) hk).trans hQ
  have hQb : |q| ≤ b * Real.sqrt B := by
    rw [← mul_div_cancel₀ |q| hr.ne']
    exact (mul_le_mul_of_nonneg_left hQ₁ hr.le).trans
      (mul_le_mul_of_nonneg_right hrb (Real.sqrt_nonneg _))
  have hDQ : |dq| ≤ Real.sqrt B := by
    apply (Real.le_sqrt (abs_nonneg _) hB).2
    rw [sq_abs]
    change dq^2 ≤ p^2 + dq^2 + (k * q / r)^2
    linarith only [sq_nonneg p, sq_nonneg (k * q / r)]
  have hFirst : C * (|M| * (|u| * |q|)) ≤ R * Real.sqrt A * Real.sqrt B := by
    calc
      _ = |u| * (r * Real.sqrt a * |M|) * (Real.sqrt d * (|q| / r)) := by
        rw [hCeq]
        field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul hu hM (by positivity) hR) hQd (by positivity) (by positivity)
  have hSecond : C * (|T| * (|u| * |q|)) ≤ R * Real.sqrt A * Real.sqrt B := by
    calc
      _ = |u| * (r * C * |T|) * (|q| / r) := by
        field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul hu hT (by positivity) hR) hQ₁ (by positivity) (by positivity)
  have hThird : C * (|T| * (|u| * (r * |dq|))) ≤ R * Real.sqrt A * Real.sqrt B := by
    calc
      _ = |u| * (r * C * |T|) * |dq| := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hu hT (by positivity) hR) hDQ (by positivity) (by positivity)
  have hFourth : C * (|T| * (|v| * (r * |q|))) ≤ R * Real.sqrt A * Real.sqrt B := by
    calc
      _ = |v| * (r * C * |T|) * |q| := by ring
      _ ≤ |v| * Real.sqrt A * (b * Real.sqrt B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (abs_nonneg _)) hQb (abs_nonneg _) (by positivity)
      _ = (b * |v|) * Real.sqrt A * Real.sqrt B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  change C * _ ≤ _
  rw [show M * (u * q) + T * (u * (q + r * dq) + v * (r * q)) =
    M * (u * q) + T * (u * q) + T * (u * (r * dq)) + T * (v * (r * q)) by ring]
  calc
    _ ≤ C * (|M * (u * q)| + |T * (u * q)| + |T * (u * (r * dq))| + |T * (v * (r * q))|) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact (abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ _ := by
      simp only [abs_mul, abs_of_pos hr, mul_add]
      linarith only [hFirst, hSecond, hThird, hFourth]

private theorem stationChangeCost_sqrt_memLp {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf₀ : ∀ r, 0 ≤ f r) : MemLp (fun r => Real.sqrt (f r)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2
  simpa only [Function.comp_apply, Real.sq_sqrt (hf₀ _)] using hf

/-- The ordinary radial and finite-mode Cauchy--Schwarz bound for the
four terms in the integrated metric pairing. -/
theorem stationChange_cost {b R E L : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    (S : Finset ModeIndex) (hS : ∀ m ∈ S, m.type = .odd)
    (M T q p : ModeIndex → ℝ → ℝ) (u v : ℝ → ℝ)
    (hUV : ∀ r ∈ Ioo 0 b, |u r| ≤ R ∧ b * |v r| ≤ R)
    (hI : ∀ m ∈ S, IntegrableOn (fun r =>
      M m r * (u r * q m r) + T m r * (u r * (q m r + r * deriv (q m) r) +
        v r * (r * q m r))) (Ioc 0 b)) :
    let A := fun m r => r^2 * (angular m * (M m r)^2 +
      2 * angular m * (angular m-2) * (T m r)^2)
    let B := fun m r => (p m r)^2 + (deriv (q m) r)^2 +
      ((1+(m.degree:ℝ))*q m r / r)^2
    (∀ m ∈ S, IntegrableOn (A m) (Ioc 0 b)) →
    (∀ m ∈ S, IntegrableOn (B m) (Ioc 0 b)) →
    (∑ m ∈ S, ∫ r in Ioc 0 b, A m r) ≤ E →
    (∑ m ∈ S, ∫ r in Ioc 0 b, B m r) ≤ L →
    |∑ m ∈ S, (Real.sqrt (angular m/(angular m-2)) * (angular m-2)) *
      ∫ r in (0:ℝ)..b, M m r * (u r * q m r) +
        T m r * (u r * (q m r + r * deriv (q m) r) + v r * (r * q m r))| ≤
      4 * R * Real.sqrt E * Real.sqrt L := by
  intro A B hA hB hE hL
  let C (m : ModeIndex) := Real.sqrt (angular m / (angular m - 2)) * (angular m - 2)
  let F (m : ModeIndex) (r : ℝ) :=
    M m r * (u r * q m r) + T m r * (u r * (q m r + r * deriv (q m) r) + v r * (r * q m r))
  let X (m : ModeIndex) := ∫ r in Ioc 0 b, A m r
  let Y (m : ModeIndex) := ∫ r in Ioc 0 b, B m r
  have hC (m : ModeIndex) (hm : m ∈ S) : 0 ≤ C m := by
    have ha := stationChangeCost_angular (hS m hm)
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hA₀ (m : ModeIndex) (hm : m ∈ S) (r : ℝ) : 0 ≤ A m r := by
    have ha := stationChangeCost_angular (hS m hm)
    have : 0 ≤ angular m - 2 := by linarith
    have : 0 ≤ angular m := by linarith
    simp only [A]
    positivity
  have hB₀ (m : ModeIndex) (r : ℝ) : 0 ≤ B m r := by simp only [B]; positivity
  have hX (m : ModeIndex) (hm : m ∈ S) : 0 ≤ X m := integral_nonneg (hA₀ m hm)
  have hY (m : ModeIndex) : 0 ≤ Y m := integral_nonneg (hB₀ m)
  have hRadial (m : ModeIndex) (hm : m ∈ S) :
      C m * |∫ r in (0:ℝ)..b, F m r| ≤ 4 * R * (Real.sqrt (X m) * Real.sqrt (Y m)) := by
    let μ : Measure ℝ := volume.restrict (Ioo 0 b)
    have hfi : Integrable (F m) μ := (hI m hm).mono_set Ioo_subset_Ioc_self
    have hx : MemLp (fun r => Real.sqrt (A m r)) 2 μ :=
      stationChangeCost_sqrt_memLp ((hA m hm).mono_set Ioo_subset_Ioc_self) (hA₀ m hm)
    have hy : MemLp (fun r => Real.sqrt (B m r)) 2 μ :=
      stationChangeCost_sqrt_memLp ((hB m hm).mono_set Ioo_subset_Ioc_self) (hB₀ m)
    have hcs : (∫ r, Real.sqrt (A m r) * Real.sqrt (B m r) ∂μ) ≤
        Real.sqrt (X m) * Real.sqrt (Y m) := by
      have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hx' : MemLp (fun r => Real.sqrt (A m r)) (ENNReal.ofReal (2 : ℝ)) μ := hp.symm ▸ hx
      have hy' : MemLp (fun r => Real.sqrt (B m r)) (ENNReal.ofReal (2 : ℝ)) μ := hp.symm ▸ hy
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ => Real.sqrt_nonneg _) hx' hy'
      simp only [Real.rpow_two, Real.sq_sqrt (hA₀ m hm _), Real.sq_sqrt (hB₀ m _),
        ← Real.sqrt_eq_rpow] at h
      simpa only [X, Y, μ, integral_Ioc_eq_integral_Ioo] using h
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
    change C m * |∫ r, F m r ∂μ| ≤ _
    calc
      _ ≤ C m * (∫ r, |F m r| ∂μ) :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (hC m hm)
      _ = ∫ r, C m * |F m r| ∂μ := (integral_const_mul ..).symm
      _ ≤ ∫ r, (4 * R) * (Real.sqrt (A m r) * Real.sqrt (B m r)) ∂μ := by
        apply integral_mono_ae (hfi.abs.const_mul _) ((hx.integrable_mul hy).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact stationChangeCost_pointwise hr.1 hr.2.le hR m (hS m hm)
          (M m r) (T m r) (q m r) (deriv (q m) r) (p m r) (u r) (v r) (hUV r hr).1 (hUV r hr).2
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hcs (by positivity)
  change |∑ m ∈ S, C m * ∫ r in (0:ℝ)..b, F m r| ≤ _
  calc
    _ ≤ ∑ m ∈ S, C m * |∫ r in (0:ℝ)..b, F m r| := by
      refine (Finset.abs_sum_le_sum_abs _ S).trans_eq ?_
      exact Finset.sum_congr rfl fun m hm => by rw [abs_mul, abs_of_nonneg (hC m hm)]
    _ ≤ ∑ m ∈ S, (4 * R) * (Real.sqrt (X m) * Real.sqrt (Y m)) :=
      Finset.sum_le_sum fun m hm => hRadial m hm
    _ = (4 * R) * ∑ m ∈ S, Real.sqrt (X m) * Real.sqrt (Y m) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc (4 * R) (Real.sqrt E) (Real.sqrt L)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt S
        (fun m => Real.sqrt (X m)) (fun m => Real.sqrt (Y m))
      have heX : (∑ m ∈ S, (Real.sqrt (X m))^2) = ∑ m ∈ S, X m :=
        Finset.sum_congr rfl fun m hm => Real.sq_sqrt (hX m hm)
      have heY : (∑ m ∈ S, (Real.sqrt (Y m))^2) = ∑ m ∈ S, Y m :=
        Finset.sum_congr rfl fun m _ => Real.sq_sqrt (hY m)
      rw [heX, heY] at hcs
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hL)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Stations
