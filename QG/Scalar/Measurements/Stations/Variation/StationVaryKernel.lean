import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The mass of the scalar kernel for the graph estimate. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_kernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (min 1 (r^2/t^2))^2) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (min 1 (r^2/t^2))^2) = (4/3)*r := by
  let k (t : ℝ) := (min 1 (r^2/t^2))^2
  have hNear : EqOn k (fun _ => 1) (Ioc 0 r) := by
    intro t ht
    have hpow := (sq_le_sq₀ ht.1.le hr.le).2 ht.2
    have hratio : 1 ≤ r^2/t^2 :=
      (le_div_iff₀ (pow_pos ht.1 2)).2 (by simpa only [one_mul] using hpow)
    simp only [k, min_eq_left hratio, one_pow]
  have hFar : EqOn k (fun t => r^4 * t ^ (-4 : ℝ)) (Ioi r) := by
    intro t ht
    have ht₀ : 0 < t := hr.trans ht
    have hpow := (sq_le_sq₀ hr.le ht₀.le).2 ht.le
    have hratio : r^2/t^2 ≤ 1 := (div_le_one (pow_pos ht₀ 2)).2 hpow
    dsimp only [k]
    rw [min_eq_right hratio, show (-4 : ℝ) = -(↑(4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
    field_simp [ht₀.ne']
  have hExp : (-4 : ℝ) < -1 := by norm_num
  have hNearInt : IntegrableOn k (Ioc 0 r) := by
    refine IntegrableOn.congr_fun (integrableOn_const ?_) hNear.symm measurableSet_Ioc
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hFarInt : IntegrableOn k (Ioi r) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hExp hr).const_mul (r^4))
      hFar.symm measurableSet_Ioi
  refine ⟨Ioc_union_Ioi_eq_Ioi hr.le ▸ hNearInt.union hFarInt, ?_⟩
  change (∫ t in Ioi (0:ℝ), k t) = (4/3)*r
  rw [← Ioc_union_Ioi_eq_Ioi hr.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hNearInt hFarInt,
    setIntegral_congr_fun measurableSet_Ioc hNear, setIntegral_congr_fun measurableSet_Ioi hFar,
    setIntegral_const, Real.volume_real_Ioc_of_le hr.le, sub_zero, smul_eq_mul, mul_one,
    integral_const_mul, integral_Ioi_rpow_of_lt hExp hr,
    show (-4 : ℝ) + 1 = -(↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
  field_simp [hr.ne']
  ring

end QG.Scalar.Measurements.Stations
