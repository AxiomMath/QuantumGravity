import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Pointwise estimates for the power and entropy integrands. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH

namespace QG.Scalar.Barriers

/-- Transmission suppression for the low-frequency part of each high multiplet. -/
def Evanescent (F : Barrier) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ s l, validMode s l → 2 ≤ l →
    ∀ z > 0, z ≤ c * l → Γ F s l z ≤ C * z ^ 2 * Real.exp (-c * l)

private theorem thermal_denom_pos {z : ℝ} (hz : 0 < z) :
    0 < Real.exp (8 * Real.pi * z) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

theorem thermal_pos {z : ℝ} (hz : 0 < z) : 0 < thermal z :=
  inv_pos.mpr (thermal_denom_pos hz)

theorem occupation_pos (F : Barrier) (i : ModeIndex) {z : ℝ} (hz : 0 < z) :
    0 < occupation F i z :=
  mul_pos (transmission_bounds F i.high hz).1 (thermal_pos hz)

theorem thermal_le {z : ℝ} (hz : 0 < z) :
    thermal z ≤ Real.exp (-(4 * Real.pi * z)) / (8 * Real.pi * z) := by
  let t := 4 * Real.pi * z
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht.le
  have he : Real.exp (8 * Real.pi * z) - 1 = Real.exp t * (2 * Real.sinh t) := by
    rw [show 8 * Real.pi * z = t + t by dsimp [t]; ring, Real.exp_add, Real.sinh_eq, Real.exp_neg]
    field_simp
  have hd : Real.exp t * (2 * t) ≤ Real.exp (8 * Real.pi * z) - 1 := by
    rw [he]
    gcongr
  unfold thermal
  calc
    _ ≤ (Real.exp t * (2 * t))⁻¹ := inv_anti₀ (by positivity) hd
    _ = _ := by
      rw [mul_inv, ← Real.exp_neg, div_eq_mul_inv]
      congr 2
      dsimp [t]
      ring

private theorem boson_eq_logs {r : ℝ} (hr : 0 < r) :
    boson r = Real.log (1 + r) + r * Real.log (1 + r⁻¹) := by
  have he : 1 + r⁻¹ = (1 + r) / r := by field_simp; exact add_comm _ _
  rw [he, Real.log_div (by positivity) hr.ne']
  unfold boson
  ring

theorem boson_pos {r : ℝ} (hr : 0 < r) : 0 < boson r := by
  rw [boson_eq_logs hr]
  exact add_pos_of_pos_of_nonneg (Real.log_pos (by linarith))
    (mul_nonneg hr.le (Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr hr.le))))

private theorem log_one_add_le_sqrt {r : ℝ} (hr : 0 ≤ r) :
    Real.log (1 + r) ≤ 2 * Real.sqrt r := by
  have hs := Real.sqrt_nonneg r
  have hsq := Real.sq_sqrt hr
  calc
    _ ≤ Real.log ((1 + Real.sqrt r) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log (1 + Real.sqrt r) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt r by positivity)
      linarith

theorem boson_le_sqrt {r : ℝ} (hr : 0 < r) : boson r ≤ 4 * Real.sqrt r := by
  rw [boson_eq_logs hr]
  have hs : r * Real.sqrt r⁻¹ = Real.sqrt r := by
    rw [Real.sqrt_inv, ← Real.sq_sqrt hr.le]
    have hp : Real.sqrt (Real.sqrt r ^ 2) = Real.sqrt r := Real.sqrt_sq (Real.sqrt_nonneg r)
    rw [hp]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hr)]
  calc
    _ ≤ 2 * Real.sqrt r + r * (2 * Real.sqrt r⁻¹) :=
      add_le_add (log_one_add_le_sqrt hr.le)
        (mul_le_mul_of_nonneg_left (log_one_add_le_sqrt (by positivity)) hr.le)
    _ = _ := by nlinarith

theorem occupation_continuousOn (F : Barrier) (i : ModeIndex) :
    ContinuousOn (occupation F i) (Ioi 0) := by
  have ht : ContinuousOn thermal (Ioi 0) := by
    unfold thermal
    exact (by fun_prop : ContinuousOn (fun z : ℝ => Real.exp (8 * Real.pi * z) - 1) (Ioi 0)).inv₀
      (fun z hz => (thermal_denom_pos hz).ne')
  exact (gamma_smooth F i.high 0).continuousOn.mul ht

theorem boson_occupation_continuousOn (F : Barrier) (i : ModeIndex) :
    ContinuousOn (fun z => boson (occupation F i z)) (Ioi 0) := by
  have ho := occupation_continuousOn F i
  have hplus : ContinuousOn (fun z => 1 + occupation F i z) (Ioi 0) :=
    continuousOn_const.add ho
  unfold boson
  refine (hplus.mul (hplus.log fun z hz => ?_)).sub (ho.mul (ho.log fun z hz => ?_))
  · have := occupation_pos F i hz
    linarith
  · exact (occupation_pos F i hz).ne'

private theorem gamma_bound (F : Barrier) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ s l, validMode s l → 2 ≤ l → ∀ z > 0, z ≤ c * l →
      Γ F s l z ≤ C * z ^ 2 * Real.exp (-c * l))
    (i : ModeIndex) {z : ℝ} (hz : 0 < z) :
    Γ F i.type i.degree z ≤ (C + Real.exp c) * (1 + z) ^ 2 *
      (Real.exp (-c * i.degree) * Real.exp z) := by
  let l : ℕ := i.degree
  change Γ F i.type l z ≤ _
  have hγ := (transmission_bounds F i.high hz).2
  have hpoly : 1 ≤ (1 + z) ^ 2 := by nlinarith [sq_nonneg z]
  have hK : 1 ≤ C + Real.exp c := by linarith [Real.one_le_exp hc.le]
  by_cases hl : 2 ≤ l
  · by_cases hz' : z ≤ c * l
    · have hterm : C * z ^ 2 ≤ (C + Real.exp c) * (1 + z) ^ 2 :=
        mul_le_mul (le_add_of_nonneg_right (Real.exp_nonneg _)) (by nlinarith) (by positivity) (by positivity)
      calc
        _ ≤ C * z ^ 2 * Real.exp (-c * l) := h _ _ i.high hl z hz hz'
        _ ≤ (C + Real.exp c) * (1 + z) ^ 2 * Real.exp (-c * l) :=
          mul_le_mul_of_nonneg_right hterm (Real.exp_nonneg _)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp hz.le)
    · have htail : 1 ≤ Real.exp (-c * l) * Real.exp z := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      exact hγ.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hpoly) htail)
  · have hls : (l : ℝ) ≤ 1 := by exact_mod_cast (show l ≤ 1 by omega)
    have he : 1 ≤ Real.exp c * Real.exp (-c * l) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc
      _ ≤ 1 := hγ
      _ ≤ (Real.exp c * Real.exp (-c * l)) * ((1 + z) ^ 2 * Real.exp z) :=
        one_le_mul_of_one_le_of_one_le he
          (one_le_mul_of_one_le_of_one_le hpoly (Real.one_le_exp hz.le))
      _ ≤ _ := by
        have he' : Real.exp c ≤ C + Real.exp c := le_add_of_nonneg_left hC.le
        have := mul_le_mul_of_nonneg_right he'
          (show 0 ≤ (1 + z) ^ 2 * (Real.exp (-c * l) * Real.exp z) by positivity)
        linear_combination this

/-- One envelope for the occupation gives both a power estimate and an entropy
estimate after multiplying by frequency or taking its square root. -/
theorem occupation_bound (F : Barrier) (h : Evanescent F) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ i : ModeIndex, ∀ z > 0,
      occupation F i z ≤ K * (1 + z) ^ 2 * z⁻¹ * Real.exp (-c * i.degree) * Real.exp (-2 * z) := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  refine ⟨c, hc, (C + Real.exp c) / (8 * Real.pi), by positivity, fun i z hz => ?_⟩
  have he : Real.exp z * Real.exp (-(4 * Real.pi * z)) ≤ Real.exp (-2 * z) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.pi_gt_three]
  have hbound := mul_le_mul (gamma_bound F hc hC h i hz) (thermal_le hz)
    (thermal_pos hz).le (show 0 ≤ (C + Real.exp c) * (1 + z) ^ 2 *
      (Real.exp (-c * i.degree) * Real.exp z) by positivity)
  calc
    _ ≤ ((C + Real.exp c) * (1 + z) ^ 2 * (Real.exp (-c * i.degree) * Real.exp z)) *
        (Real.exp (-(4 * Real.pi * z)) / (8 * Real.pi * z)) := hbound
    _ = ((C + Real.exp c) / (8 * Real.pi)) * (1 + z) ^ 2 * z⁻¹ *
        Real.exp (-c * i.degree) * (Real.exp z * Real.exp (-(4 * Real.pi * z))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end QG.Scalar.Barriers
