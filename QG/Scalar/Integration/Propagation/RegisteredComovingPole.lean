import QG.Scalar.Integration.Propagation.RegisteredComovingKernel

/-! Volume V · Comparison. At zero momentum the configuration test costs three quarters of
a power. Bound the surviving shear by eleven sixteenths of the same leg, leaving a
square-integrable product. At infinity spend two positive powers on the contracted leg. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Fields
open QG.Scalar.Geometry (whiteLegMajorant whiteLegMajorant_nonneg whiteLegMajorant_weight_memLp)
open private le_responseMinRadius from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol

set_option autoImplicit false
set_option maxHeartbeats 1000000

def pole (k : Space3) : ℝ :=
  labelWeight 0 k * whiteLegMajorant 0 k + ((1 + ‖k‖)^2)⁻¹

theorem pole_nonneg (k : Space3) : 0 ≤ pole k :=
  add_nonneg (mul_nonneg (by unfold labelWeight; positivity)
    (whiteLegMajorant_nonneg _ _)) (by positivity)

theorem pole_mem : MemLp pole 2 volume := by
  refine (whiteLegMajorant_weight_memLp 0 0).add ?_
  let f := fun k : Space3 => ((1 + ‖k‖)^2)⁻¹
  refine (memLp_two_iff_integrable_sq (show Measurable f by unfold f; fun_prop).aestronglyMeasurable).mpr ?_
  have eq (k : Space3) : f k ^ 2 = (1 + ‖k‖) ^ (-(4:ℝ)) := by
    unfold f
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, inv_pow, ← pow_mul]
  simp_rw [eq]
  exact integrable_one_add_norm (E := Space3) (μ := volume) (r := 4) (by norm_num)

namespace AtScale

variable {k : Shell 3} {H t : ℝ} (s : AtScale k H t)

include s

private theorem inverse_min :
    (Real.sqrt (responseMinRadius k))⁻¹ ≤ H * (max 1 t)^(9/16:ℝ) := by
  let y := max 1 t
  have hy : 1 ≤ y := le_max_left _ _
  have hy₀ := zero_lt_one.trans_le hy
  have hH := s.one
  have hH₀ := zero_lt_one.trans_le hH
  have ht := s.pos
  have hmin : 1 ≤ (t * (H * y^(1/8:ℝ))) * responseMinRadius k := by
    apply (div_le_iff₀' (by positivity : 0 < t * (H * y^(1/8:ℝ)))).mp
    exact le_responseMinRadius.mpr fun i => (div_le_iff₀' (by positivity)).mpr (s.lower i)
  have hprice : t * (H * y^(1/8:ℝ)) ≤ (H * y^(9/16:ℝ))^2 := by
    calc
      _ ≤ y * (H^2 * y^(1/8:ℝ)) :=
        mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_right
          (le_self_pow₀ hH (by decide)) (by positivity)) (by positivity) hy₀.le
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hy₀.le, mul_left_comm]
        rw [show y * y ^ (1/8:ℝ) = y ^ (1 + 1/8:ℝ) by rw [Real.rpow_add hy₀, Real.rpow_one]]
        norm_num
  have hm : 0 < responseMinRadius k :=
    lt_min (s.norm_pos 0) (lt_min (s.norm_pos 1) (s.norm_pos 2))
  refine (inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr hm)).mpr ?_
  have hh := Real.sqrt_le_sqrt (hmin.trans (mul_le_mul_of_nonneg_right hprice hm.le))
  rw [mul_comm (Real.sqrt (responseMinRadius k))]
  rwa [Real.sqrt_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hh

private theorem soft_leg (i : Fin 3) :
    (Real.sqrt (responseMinRadius k))⁻¹ * labelWeight 0 (k i) ≤
      4 * H * (1 + ‖k i‖)^2 * pole (k i) := by
  have hH := zero_lt_one.trans_le s.one
  have hr := s.norm_pos i
  have hw : 0 ≤ labelWeight 0 (k i) := by unfold labelWeight; positivity
  have hbase := one_le_pow₀ (le_add_of_nonneg_right hr.le : 1 ≤ 1 + ‖k i‖) (n := 2)
  have h₂ : (2:ℝ)^(9/16:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (9/16:ℝ) ≤ 1)
  have hle := s.inverse_min
  rcases le_total ‖k i‖ 1 with h | h
  · have ht : max 1 t ≤ 2 / ‖k i‖ :=
      max_le ((le_div_iff₀ hr).mpr (by linarith)) ((le_div_iff₀ hr).mpr (s.upper i))
    have hy : (max 1 t)^(9/16:ℝ) ≤ 2 * whiteLegMajorant 0 (k i) := by
      refine (Real.rpow_le_rpow (by positivity) ht (by norm_num)).trans ?_
      rw [Real.div_rpow (by norm_num) hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le,
        whiteLegMajorant, ite_eq_left (by norm_num; linarith)]
      exact mul_le_mul h₂ (Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num))
        (by positivity) (by norm_num)
    have hw' := whiteLegMajorant_nonneg 0 (k i)
    calc
      _ ≤ H * (2 * whiteLegMajorant 0 (k i)) * labelWeight 0 (k i) :=
        mul_le_mul_of_nonneg_right (hle.trans (mul_le_mul_of_nonneg_left hy hH.le)) hw
      _ = 2 * H * (labelWeight 0 (k i) * whiteLegMajorant 0 (k i)) := by ring
      _ ≤ 4 * H * (1 + ‖k i‖)^2 * pole (k i) := by
        exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hbase hH.le])
          (le_add_of_nonneg_right (by positivity)) (mul_nonneg hw hw') (by positivity)
  · have ht : max 1 t ≤ 2 := max_le (by norm_num)
      ((le_mul_of_one_le_right s.pos.le h).trans (s.upper i))
    have hy := (Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 9/16)).trans h₂
    have hwt : labelWeight 0 (k i) ≤ 2 := by
      rw [labelWeight, pow_zero, one_mul]
      linarith [Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num : (-3/4:ℝ) ≤ 0)]
    calc
      _ ≤ H * 2 * 2 :=
        mul_le_mul (hle.trans (mul_le_mul_of_nonneg_left hy hH.le)) hwt hw (by positivity)
      _ = 4 * H * (1 + ‖k i‖)^2 * ((1 + ‖k i‖)^2)⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg hw (whiteLegMajorant_nonneg _ _))) (by positivity)

theorem single (m : ℕ) :
    (Real.sqrt (responseMinRadius k))⁻¹ * labelWeight m (k 1) ≤
      (4 * 3^(m+2)) * H^(m+3) * poly (m+2) (k 0) * pole (k 1) := by
  have hH := zero_lt_one.trans_le s.one
  have hp := pole_nonneg (k 1)
  have hw : labelWeight m (k 1) = (1 + ‖k 1‖)^m * labelWeight 0 (k 1) := by
    simp only [labelWeight, pow_zero, one_mul]
  rw [hw, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (s.soft_leg 1)
    (by positivity : 0 ≤ (1+‖k 1‖)^m)).trans ?_
  calc
    _ = 4 * H * (1 + ‖k 1‖)^(m+2) * pole (k 1) := by rw [pow_add]; ring
    _ ≤ 4 * H * (3*H*(1 + ‖k 0‖))^(m+2) * pole (k 1) := by
      gcongr
      exact s.transfer 1
    _ = _ := by rw [mul_pow, mul_pow, pow_succ H (m+2)]; unfold poly; ring

end AtScale
end QG.Scalar.Integration.RegisteredQuiet
