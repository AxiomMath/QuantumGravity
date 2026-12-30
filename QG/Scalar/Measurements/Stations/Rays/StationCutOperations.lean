import QG.Scalar.Measurements.Stations.Rays.StationCutMode

/-! Algebra of real radial cut coordinates and continuous evaluation at the rim. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Measurements.Stations

open private stationCutCoordinate stationCutCoordinate_ae stationCut_inner
  from QG.Scalar.Measurements.Stations.Rays.StationCutMode

set_option autoImplicit false

variable {b : ℝ} {f p g q u v : ℝ → ℝ}

theorem stationCutMode_congr (hb : 0 < b) (n : ℕ) (h : StationCutRegular b f p)
    (k : StationCutRegular b g q) (he : ∀ x ∈ Ioo 0 b, f x = g x ∧ p x = q x) :
    stationCutMode b n f p = stationCutMode b n g q := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [ae_restrict_mem measurableSet_Ioo, stationCutCoordinate_ae hb n h i,
    stationCutCoordinate_ae hb n k i] with x hx hf hg
  obtain ⟨hValue, hMomentum⟩ := he x hx
  have hEq : EqOn f g (Ioo 0 b) := fun y hy => (he y hy).1
  have hDeriv := (hEq.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq
  rw [hf, hg]
  fin_cases i
  · change f x / b = g x / b
    rw [hValue]
  · exact hMomentum
  · exact hDeriv
  · change Real.sqrt ((n:ℝ)*(n+1)) * (f x / x) =
      Real.sqrt ((n:ℝ)*(n+1)) * (g x / x)
    rw [hValue]

theorem stationCutMode_sub (hb : 0 < b) (n : ℕ) (h : StationCutRegular b f p)
    (k : StationCutRegular b g q) (w : StationCutRegular b u v)
    (he : ∀ x ∈ Ioo 0 b, u x = f x - g x ∧ v x = p x - q x) :
    stationCutMode b n u v = stationCutMode b n f p - stationCutMode b n g q := by
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply]
  apply Lp.ext
  filter_upwards [ae_restrict_mem measurableSet_Ioo, stationCutCoordinate_ae hb n w i,
    stationCutCoordinate_ae hb n h i, stationCutCoordinate_ae hb n k i,
    Lp.coeFn_sub (stationCutMode b n f p i) (stationCutMode b n g q i)] with x hx hu hf hg hsub
  obtain ⟨hValue, hMomentum⟩ := he x hx
  have hEq : EqOn u (fun y => f y - g y) (Ioo 0 b) := fun y hy => (he y hy).1
  have hDeriv : deriv u x = deriv f x - deriv g x := by
    rw [(hEq.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq,
      deriv_fun_sub (h.1 x (Ioo_subset_Icc_self hx)).differentiableAt_one
        (k.1 x (Ioo_subset_Icc_self hx)).differentiableAt_one]
  rw [hu, hsub, Pi.sub_apply, hf, hg]
  fin_cases i
  · change u x / b = f x / b - g x / b
    rw [hValue, sub_div]
  · exact hMomentum
  · exact hDeriv
  · change Real.sqrt ((n:ℝ)*(n+1)) * (u x / x) =
      Real.sqrt ((n:ℝ)*(n+1)) * (f x / x) - Real.sqrt ((n:ℝ)*(n+1)) * (g x / x)
    rw [hValue, sub_div, mul_sub]

theorem stationCutMode_scale (hb : 0 < b) (n : ℕ) (r : ℝ) (h : StationCutRegular b f p)
    (w : StationCutRegular b u v) (he : ∀ x ∈ Ioo 0 b, u x = r * f x ∧ v x = r * p x) :
    stationCutMode b n u v = r • stationCutMode b n f p := by
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply]
  apply Lp.ext
  filter_upwards [ae_restrict_mem measurableSet_Ioo, stationCutCoordinate_ae hb n w i,
    stationCutCoordinate_ae hb n h i, Lp.coeFn_smul r (stationCutMode b n f p i)] with x hx hu hf hsmul
  obtain ⟨hValue, hMomentum⟩ := he x hx
  have hEq : EqOn u (fun y => r * f y) (Ioo 0 b) := fun y hy => (he y hy).1
  have hDeriv : deriv u x = r * deriv f x := by
    rw [(hEq.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)).deriv_eq, deriv_const_mul_field]
  rw [hu, hsmul, Pi.smul_apply, hf, smul_eq_mul]
  fin_cases i
  · change u x / b = r * (f x / b)
    rw [hValue, mul_div_assoc]
  · exact hMomentum
  · exact hDeriv
  · change Real.sqrt ((n:ℝ)*(n+1)) * (u x / x) =
      r * (Real.sqrt ((n:ℝ)*(n+1)) * (f x / x))
    rw [hValue, mul_div_assoc, mul_left_comm]

theorem StationCutMode.continuous_form (b : ℝ) :
    Continuous (fun z : StationCutMode b × StationCutMode b => z.1.form z.2) := by
  have hEval (i : Fin 4) : Continuous (fun Y : StationCutMode b => Y i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => StationCutL2 b) i
  unfold StationCutMode.form
  exact continuous_const.mul
    ((((hEval 0).comp continuous_snd).inner ((hEval 1).comp continuous_fst)).sub
      (((hEval 1).comp continuous_snd).inner ((hEval 0).comp continuous_fst)))

private def stationCutOne (b : ℝ) : StationCutL2 b :=
  (memLp_const (p := 2) (μ := volume.restrict (Ioo (0:ℝ) b)) (1:ℝ)).toLp (fun _ => 1)

/-- Recover the rim value by integrating the radial derivative coordinate. -/
def stationCutRim (b : ℝ) : StationCutMode b →L[ℝ] ℝ :=
  (innerSL ℝ (stationCutOne b)).comp (PiLp.proj 2 (fun _ : Fin 4 => StationCutL2 b) 2)

theorem stationCutRim_apply (hb : 0 < b) (n : ℕ) (h : StationCutRegular b f p) :
    stationCutRim b (stationCutMode b n f p) = f b := by
  have hOne : ⇑(stationCutOne b) =ᵐ[volume.restrict (Ioo (0:ℝ) b)] fun _ => 1 :=
    (memLp_const (p := 2) (μ := volume.restrict (Ioo (0:ℝ) b)) (1:ℝ)).coeFn_toLp
  have hDeriv := (stationCutMode_ae hb n h).2.2.1
  rw [stationCutRim, ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.proj_apply,
    stationCut_inner hOne hDeriv]
  simp only [one_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  have hCont : ContinuousOn (deriv f) (Icc 0 b) :=
    fun x hx => ((h.1 x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hDiff : ∀ x ∈ uIcc 0 b, DifferentiableAt ℝ f x := by
    rw [uIcc_of_le hb.le]
    exact fun x hx => (h.1 x hx).differentiableAt_one
  rw [intervalIntegral.integral_deriv_eq_sub hDiff (hCont.intervalIntegrable_of_Icc hb.le),
    h.2.1, sub_zero]

end QG.Scalar.Measurements.Stations
