import QG.Scalar.Integration.Placement.RelativeOrders
import QG.Scalar.BlackHoles.Binding.Receipts.ReservedMoment

/-! Transfer sharp orders through a spectral sublevel test. The
two tail probabilities refer to the same arbitrary input. Integrating
the tail avoids any summability loss at the endpoint exponent. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel Spectral Recognition
open private moment_law_event moment_compl moment_projection_le moment_rpow_tail
  from QG.Scalar.BlackHoles.Binding.Receipts.ReservedMoment

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {H : Hilbert} {A : Spectrum H} {T : Op H} {α C q : ℝ}

/-- Transport of every sublevel for the shifted energy. -/
def CutGrowth (A : Spectrum H) (T : Op H) (α : ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ), ∀ v, A.P (Iic (b - 1)) v = v →
    A.P (Iic (C * b ^ α - 1)) (T v) = T v

namespace CutGrowth

private theorem sublevel (hA : A.nonnegative)
    (h : ∀ b ≥ (1 : ℝ), ∀ v, A.P (Iic (b - 1)) v = v →
      A.P (Iic (C * b ^ α - 1)) (T v) = T v) (b : ℝ) (v : H.E) :
    A.P (Iic (C * b ^ α - 1)) (T (A.P (Iic (b - 1)) v)) = T (A.P (Iic (b - 1)) v) := by
  rcases le_or_gt 1 b with hb | hb
  · apply h b hb
    have he : A.P (Iic (b - 1)) * A.P (Iic (b - 1)) = A.P (Iic (b - 1)) := by
      rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    exact DFunLike.congr_fun he v
  have hz : A.P (Iic (b - 1)) = 0 := by
    have hb₀ : b - 1 < 0 := by linarith
    have hsub : Iic (b - 1) ⊆ Iio (0 : ℝ) := fun _ ht => lt_of_le_of_lt ht hb₀
    rw [← inter_eq_left.mpr hsub, A.inter _ _ measurableSet_Iic measurableSet_Iio,
      show A.P (Iio 0) = 0 from hA, mul_zero]
  simp [hz]

/-- A bounded operator with this sublevel inclusion needs only its
ordinary Hilbert norm to estimate each high-energy tail. -/
private theorem tail (hA : A.nonnegative)
    (h : ∀ b ≥ (1 : ℝ), ∀ v, A.P (Iic (b - 1)) v = v →
      A.P (Iic (C * b ^ α - 1)) (T v) = T v) (b : ℝ) (v : H.E) :
    A.law (T v) (Ioi (C * b ^ α - 1)) ≤
      ENNReal.ofReal (‖T‖ ^ 2) * A.law v (Ioi (b - 1)) := by
  let u := C * b ^ α - 1
  have hz := moment_compl A u (T (A.P (Iic (b - 1)) v))
  rw [sublevel hA h b v, add_eq_left] at hz
  have hs : A.P (Ioi u) (T v) = A.P (Ioi u) (T (A.P (Ioi (b - 1)) v)) := by
    calc
      _ = A.P (Ioi u) (T (A.P (Iic (b - 1)) v + A.P (Ioi (b - 1)) v)) := by rw [moment_compl]
      _ = _ := by rw [map_add, map_add, hz, zero_add]
  have hP : BH.Body.project (A.P (Ioi u)) := ⟨A.symm _ measurableSet_Ioi, by
    rw [← A.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]⟩
  rw [moment_law_event _ _ measurableSet_Ioi, moment_law_event _ _ measurableSet_Ioi,
    hs, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) ((moment_projection_le _ hP _).trans (T.le_opNorm _)) 2)

private theorem moment (hA : A.nonnegative) (hα : 0 < α) (hC : 1 ≤ C)
    (h : ∀ b ≥ (1 : ℝ), ∀ v, A.P (Iic (b - 1)) v = v →
      A.P (Iic (C * b ^ α - 1)) (T v) = T v) (v : H.E) {p : ℝ} (hp : 0 < p) :
    (∫⁻ e, ENNReal.ofReal ((1 + e) ^ p) ∂A.law (T v)) ≤
      ENNReal.ofReal (‖T‖ ^ 2) * ENNReal.ofReal (C ^ p) *
        ∫⁻ e, ENNReal.ofReal ((1 + e) ^ (α * p)) ∂A.law v := by
  have hC₀ := zero_lt_one.trans_le hC
  have hw (w : H.E) : 0 ≤ᵐ[A.law w] (fun e => 1 + e) :=
    (positiveAE hA w).mono fun _ he => by change 0 ≤ 1 + _; linarith
  have hU : 0 ≤ᵐ[A.law v] (fun e => C * (1 + e) ^ α) :=
    (hw v).mono fun _ he => mul_nonneg hC₀.le (Real.rpow_nonneg he _)
  have ht (t : ℝ) (ht : 0 < t) :
      A.law (T v) {e | t < (1 + e) ^ p} ≤
        ENNReal.ofReal (‖T‖ ^ 2) * A.law v {e | t < (C * (1 + e) ^ α) ^ p} := by
    rw [moment_rpow_tail (hw (T v)) hp ht, moment_rpow_tail hU hp ht]
    let z := t ^ p⁻¹ / C
    have hz : 0 < z := div_pos (Real.rpow_pos_of_pos ht _) hC₀
    have hd : {e : ℝ | t ^ p⁻¹ < C * (1 + e) ^ α} = {e | z < (1 + e) ^ α} := by
      ext e
      exact (div_lt_iff₀' hC₀).symm
    have hs (y : ℝ) : {e : ℝ | y < 1 + e} = Ioi (y - 1) := by
      ext e
      change (y < 1 + e) ↔ y - 1 < e
      exact sub_lt_iff_lt_add'.symm
    rw [hd, moment_rpow_tail (hw v) hα hz, hs, hs]
    have hb := tail hA h (z ^ α⁻¹) v
    rwa [Real.rpow_inv_rpow hz.le hα.ne', show C * z = t ^ p⁻¹ from
      mul_div_cancel₀ _ hC₀.ne'] at hb
  have hf : Measurable (fun e : ℝ => (1 + e) ^ p) := by fun_prop
  have hg : Measurable (fun e : ℝ => (C * (1 + e) ^ α) ^ p) := by fun_prop
  rw [lintegral_eq_lintegral_meas_lt _ ((hw (T v)).mono fun _ he => Real.rpow_nonneg he p)
    hf.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖T‖ ^ 2) *
        A.law v {e | t < (C * (1 + e) ^ α) ^ p} :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ ht))
    _ = ENNReal.ofReal (‖T‖ ^ 2) * ∫⁻ e, ENNReal.ofReal ((C * (1 + e) ^ α) ^ p) ∂A.law v := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_eq_lintegral_meas_lt _ (hU.mono fun _ he => Real.rpow_nonneg he p)
          hg.aemeasurable]
    _ = _ := by
      rw [mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal (C ^ p)) _ ENNReal.ofReal_ne_top]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [hw v] with e he
      rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg he _), ← Real.rpow_mul he,
        ENNReal.ofReal_mul (Real.rpow_nonneg hC₀.le _)]

private theorem moment_norm (hA : A.nonnegative) {v w : H.E}
    (h : Graph (A.power q) v w) :
    (∫⁻ e, ENNReal.ofReal ((1 + e) ^ (2 * q)) ∂A.law v) = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [powerNorm hA h, ofReal_integral_eq_lintegral_ofReal ((powerMoment hA q v).mp h.choose)
    ((positiveAE hA v).mono fun _ he => Real.rpow_nonneg (by positivity) _)]

/-- Every real graph order, with the exact exponent αq and a constant
independent of the vector and of the decomposition into pieces. -/
theorem power (h : CutGrowth A T α) (hA : A.nonnegative)
    (hα : 0 < α) (hq : 0 ≤ q) : PowerOrderOn A T univ (α * q) q := by
  obtain ⟨C, hC, h⟩ := h
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨‖T‖ * C ^ q, by positivity, ?_⟩
  intro v _ w hw
  rcases hq.eq_or_lt with rfl | hq
  · rw [mul_zero, powerZero] at hw
    subst w
    rw [Real.rpow_zero, mul_one]
    exact ⟨_, (powerZero A _ _).mpr rfl, T.le_opNorm _⟩
  have hm := moment hA hα hC h v (mul_pos (by norm_num : (0 : ℝ) < 2) hq)
  have hCp : C ^ (2 * q) = (C ^ q) ^ 2 := by rw [two_mul, Real.rpow_add hC₀, pow_two]
  rw [show α * (2 * q) = 2 * (α * q) by ring, moment_norm hA hw,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hC₀.le _)),
    hCp, ← mul_pow, ← mul_pow] at hm
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm
  have hf : Measurable (fun e : ℝ => (1 + e) ^ (2 * q)) := by fun_prop
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    ((positiveAE hA (T v)).mono fun _ he => Real.rpow_nonneg (by positivity) _)).mp hfin
  obtain ⟨z, hz⟩ := graphExists.mp ((powerMoment hA q (T v)).mpr hi)
  rw [moment_norm hA hz] at hm
  exact ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm)⟩

end CutGrowth
end QG.Scalar.Integration
