import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The weighted characteristic integral on the capped radial strip. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRadialRadius (R x : ℝ) : ℝ := max 0 (min x R)

def stationRadialIntegral (P : ℝ → ℝ) (R T L : ℝ) (h : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let x := stationRadialRadius R p.2
  x * ∫ θ in (0:ℝ)..1, ∫ y in (0:ℝ)..T,
    P (θ*y/(x*(1-θ)+y)) * Real.exp (-L*(x*θ+y)) *
      h (p.1 + (x*θ+y), x*(1-θ)+y)

/-- The exponential bound gives the operator factor R/L, uniformly in the truncation T. -/
theorem stationRadialIntegral_bound {P : ℝ → ℝ} {R T L C D : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hL : 0 < L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hP : ∀ t ∈ Icc (0:ℝ) 1, |P t| ≤ C)
    {h : ℝ × ℝ → ℝ} (hh : ∀ p, |h p| ≤ D) (p : ℝ × ℝ) :
    |stationRadialIntegral P R T L h p| ≤ R * C * D / L := by
  let x := stationRadialRadius R p.2
  let f (θ y : ℝ) := P (θ*y/(x*(1-θ)+y)) * Real.exp (-L*(x*θ+y)) *
    h (p.1 + (x*θ+y), x*(1-θ)+y)
  let g (y : ℝ) := C*D * Real.exp (-L*y)
  have hx : 0 ≤ x := le_max_left _ _
  have hxR : x ≤ R := max_le hR.le (min_le_right _ _)
  have hPoint (θ : ℝ) (hθ : θ ∈ Ioc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Ioc (0:ℝ) T) :
      ‖f θ y‖ ≤ g y := by
    have hRest : 0 ≤ x*(1-θ) := mul_nonneg hx (sub_nonneg.mpr hθ.2)
    have hDen : 0 < x*(1-θ)+y := add_pos_of_nonneg_of_pos hRest hy.1
    have hRatio : θ*y/(x*(1-θ)+y) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hθ.1.le hy.1.le) hDen.le,
        (div_le_one hDen).mpr
          ((mul_le_of_le_one_left hy.1.le hθ.2).trans (le_add_of_nonneg_left hRest))⟩
    have hExp : Real.exp (-L*(x*θ+y)) ≤ Real.exp (-L*y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (le_add_of_nonneg_left (mul_nonneg hx hθ.1.le)) (neg_nonpos.mpr hL.le))
    dsimp only [f,g]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ C * Real.exp (-L*y) * D :=
        mul_le_mul (mul_le_mul (hP _ hRatio) hExp (Real.exp_pos _).le hC)
          (hh _) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = _ := by ring
  have hTail : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hL) 0).const_mul _
  have hSub : Ioc (0:ℝ) T ⊆ Ioi 0 := fun _ hy => hy.1
  have hg : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hTail.mono_set hSub)
  have hMass : (∫ y in (0:ℝ)..T, g y) ≤ C*D/L := by
    rw [intervalIntegral.integral_of_le hT.le]
    calc
      _ ≤ ∫ y in Ioi (0:ℝ), g y :=
        setIntegral_mono_set hTail
          (.of_forall fun _ => mul_nonneg (mul_nonneg hC hD) (Real.exp_pos _).le)
          hSub.eventuallySubset
      _ = _ := by
        dsimp only [g]
        rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hL)]
        simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
        ring
  have hInner (θ : ℝ) (hθ : θ ∈ Ioc (0:ℝ) 1) :
      ‖∫ y in (0:ℝ)..T, f θ y‖ ≤ C*D/L :=
    (intervalIntegral.norm_integral_le_of_norm_le hT.le
      (.of_forall (hPoint θ hθ)) hg).trans hMass
  have hOuter : |∫ θ in (0:ℝ)..1, ∫ y in (0:ℝ)..T, f θ y| ≤ C*D/L := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun θ => ∫ y in (0:ℝ)..T, f θ y) (a := 0) (b := 1)
        (fun θ hθ => hInner θ (by rwa [uIoc_of_le zero_le_one] at hθ)))
  change |x * ∫ θ in (0:ℝ)..1, ∫ y in (0:ℝ)..T, f θ y| ≤ R*C*D/L
  rw [abs_mul,abs_of_nonneg hx]
  calc
    _ ≤ x*(C*D/L) := mul_le_mul_of_nonneg_left hOuter hx
    _ ≤ R*(C*D/L) := mul_le_mul_of_nonneg_right hxR (div_nonneg (mul_nonneg hC hD) hL.le)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
