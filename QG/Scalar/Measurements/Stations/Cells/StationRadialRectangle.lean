import Mathlib.MeasureTheory.Integral.Prod

/-! Affine changes of variable on the null rectangle and its vertical edge. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationRadialEdge {v T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
    (hf : ∀ V ≥ v+2*T, f V = 0) :
    (∫ V in Ici v, f V) = 2 * ∫ y in (0:ℝ)..T, f (v+2*y) := by
  have hv : v ≤ v+2*T := le_add_of_nonneg_right (mul_nonneg (by norm_num) hT.le)
  calc
    (∫ V in Ici v, f V) = ∫ V in Icc v (v+2*T), f V := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        (fun _ hV => hV.1)
      intro V hV
      exact hf V (le_of_lt (lt_of_not_ge fun h => hV.2 ⟨hV.1,h⟩))
    _ = ∫ V in v..v+2*T, f V := by
      rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hv]
    _ = _ := by
      simpa only [smul_eq_mul,mul_zero,add_zero] using
        (intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := T) f 2 v).symm

theorem stationRadialRectangle {u v T : ℝ} (hu : u < v) (hT : 0 < T)
    (k : ℝ × ℝ → ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => if u ≤ p.1 ∧ p.1 ≤ v ∧ v ≤ p.2 then k p else 0))
    (hstop : ∀ U ∈ Icc u v, ∀ V ≥ v+2*T, k (U,V) = 0) :
    (∫ p : ℝ × ℝ, if u ≤ p.1 ∧ p.1 ≤ v ∧ v ≤ p.2 then k p else 0) =
      (v-u)*2 * ∫ θ in (0:ℝ)..1, ∫ y in (0:ℝ)..T, k (u+(v-u)*θ,v+2*y) := by
  let s := Icc u v ×ˢ Ici v
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Ici
  have hGate : (fun p : ℝ × ℝ => if u ≤ p.1 ∧ p.1 ≤ v ∧ v ≤ p.2 then k p else 0) =
      s.indicator k := by
    funext p
    simp only [s,indicator,mem_prod,mem_Icc,mem_Ici,and_assoc]
  have hInt : IntegrableOn k s ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hs).mp (hGate ▸ hi)
  let g (U : ℝ) := ∫ y in (0:ℝ)..T, k (U,v+2*y)
  have hv : u + (v-u) = v := by ring
  have hScale : (v-u) * (∫ θ in (0:ℝ)..1, g (u+(v-u)*θ)) =
      ∫ U in u..v, g U := by
    simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,hv] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) g (v-u) u)
  calc
    _ = ∫ p in s, k p := by rw [hGate,integral_indicator hs]
    _ = ∫ U in Icc u v, ∫ V in Ici v, k (U,V) := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
      exact setIntegral_prod k hInt
    _ = ∫ U in Icc u v, 2 * g U :=
      setIntegral_congr_fun measurableSet_Icc fun U hU =>
        stationRadialEdge hT (fun V => k (U,V)) (hstop U hU)
    _ = 2 * ∫ U in u..v, g U := by
      rw [integral_const_mul,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hu.le]
    _ = _ := by rw [← hScale]; dsimp only [g]; ring

end QG.Scalar.Measurements.Stations
