import QG.Scalar.BlackHoles.Records.Outgoing.Controls

/-! Bounds and derivatives for the smoothed mass on a late material shell. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Late MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff

variable {b : Radius} (j : Late.Shell b)

private theorem avg_compact : HasCompactSupport j.avg :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (j.weight.1.2.2.2.trans Set.Ioo_subset_Icc_self)

private theorem avg_integrable : Integrable j.avg :=
  (j.weight.1.1 0).continuous.integrable_of_hasCompactSupport (avg_compact j)

private theorem avg_mul_integrable {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t => j.avg t * g t) :=
  ((j.weight.1.1 0).continuous.mul hg).integrable_of_hasCompactSupport
    (avg_compact j).mul_right

private theorem avg_mem_Ioo {t : ℝ} (ht : j.avg t ≠ 0) :
    t ∈ Set.Ioo (-0.002 * j.floor) (0.002 * j.floor) :=
  j.weight.1.2.2.2 (subset_closure ht)

private theorem avg_first_moment : (∫ t, j.avg t * t) = 0 := by
  have hreflect : (∫ t : ℝ, j.avg (-t) * (-t)) = ∫ t, j.avg t * t :=
    integral_neg_eq_self (fun t : ℝ => j.avg t * t) volume
  have heven (t : ℝ) : j.avg (-t) = j.avg t := j.weight.2 t
  simp only [heven, mul_neg, integral_neg] at hreflect
  linarith

private theorem avg_floor_integral : (∫ t, j.avg t * (j.floor + t)) = j.floor := by
  have hi : Integrable (fun t : ℝ => j.avg t * t) :=
    avg_mul_integrable j (g := fun t => t) continuous_id
  simp_rw [mul_add]
  rw [integral_add ((avg_integrable j).mul_const _) hi,
    integral_mul_const, j.weight.1.2.2.1, one_mul, avg_first_moment, add_zero]

theorem smoothMass_floor (m : ℝ) : j.floor ≤ smoothMass j m := by
  calc
    j.floor = ∫ t, j.avg t * (j.floor + t) := (avg_floor_integral j).symm
    _ ≤ smoothMass j m := integral_mono (avg_mul_integrable j (by fun_prop))
      (avg_mul_integrable j (by fun_prop)) fun t =>
        mul_le_mul_of_nonneg_left (le_max_right _ _) (j.weight.1.2.1 t)

theorem le_smoothMass (m : ℝ) : m ≤ smoothMass j m := by
  calc
    m = ∫ t, j.avg t * m := by rw [integral_mul_const, j.weight.1.2.2.1, one_mul]
    _ ≤ smoothMass j m := integral_mono ((avg_integrable j).mul_const _)
      (avg_mul_integrable j (by fun_prop)) fun t =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (j.weight.1.2.1 t)

theorem smoothMass_active {m : ℝ} (hm : 1.002 * j.floor ≤ m) :
    smoothMass j m = m := by
  calc
    smoothMass j m = ∫ t, j.avg t * m := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      dsimp only
      by_cases ht : j.avg t = 0
      · simp [ht]
      · rw [max_eq_left (by linarith [(avg_mem_Ioo j ht).2])]
    _ = m := by rw [integral_mul_const, j.weight.1.2.2.1, one_mul]

theorem smoothMass_inactive {m : ℝ} (hm : m ≤ 0.998 * j.floor) :
    smoothMass j m = j.floor := by
  calc
    smoothMass j m = ∫ t, j.avg t * (j.floor + t) := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      dsimp only
      by_cases ht : j.avg t = 0
      · simp [ht]
      · rw [max_eq_right (by linarith [(avg_mem_Ioo j ht).1])]
    _ = j.floor := avg_floor_integral j

theorem smoothMass_upper (m : ℝ) : smoothMass j m ≤ max m (1.002 * j.floor) := by
  calc
    smoothMass j m ≤ ∫ t, j.avg t * max m (1.002 * j.floor) := by
      refine integral_mono (avg_mul_integrable j (by fun_prop))
        ((avg_integrable j).mul_const _) fun t => ?_
      by_cases ht : j.avg t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left
          (max_le_max le_rfl (by linarith [(avg_mem_Ioo j ht).2])) (j.weight.1.2.1 t)
    _ = max m (1.002 * j.floor) := by rw [integral_mul_const, j.weight.1.2.2.1, one_mul]

private theorem hasDerivAt_integral_Iic {f : ℝ → ℝ} (hf : Integrable f)
    (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun u => ∫ t in Set.Iic u, f t) (f x) x := by
  have heq : (fun u => ∫ t in Set.Iic u, f t) =
      fun u => (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..u, f t := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

private theorem hasDerivAt_integral_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun u => ∫ t in Set.Ioi u, f t) (-f x) x := by
  have heq : (fun u => ∫ t in Set.Ioi u, f t) =
      fun u => (∫ t, f t) - ∫ t in Set.Iic u, f t := by
    funext u
    rw [← Set.compl_Iic, setIntegral_compl measurableSet_Iic hf]
  rw [heq]
  exact (hasDerivAt_integral_Iic hf hc x).const_sub _

private theorem smoothMass_split (m : ℝ) :
    smoothMass j m =
      m * (∫ t in Set.Iic (m - j.floor), j.avg t) +
        ∫ t in Set.Ioi (m - j.floor), j.avg t * (j.floor + t) := by
  unfold smoothMass
  rw [← integral_add_compl (s := Set.Iic (m - j.floor)) measurableSet_Iic
    (avg_mul_integrable j (by fun_prop)), Set.compl_Iic]
  congr 1
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    have h : j.floor + t ≤ m := by linarith [Set.mem_Iic.mp ht]
    rw [max_eq_left h, mul_comm]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h : m ≤ j.floor + t := by linarith [Set.mem_Ioi.mp ht]
    rw [max_eq_right h]

/-- The mass derivative is the cumulative weight below the moving cutoff. -/
theorem smoothMass_hasDerivAt (m : ℝ) :
    HasDerivAt (smoothMass j) (∫ t in Set.Iic (m - j.floor), j.avg t) m := by
  have hc : Continuous j.avg := (j.weight.1.1 0).continuous
  have hmul : Continuous (fun t => j.avg t * (j.floor + t)) := hc.mul (by fun_prop)
  have hshift : HasDerivAt (fun x : ℝ => x - j.floor) 1 m :=
    (hasDerivAt_id m).sub_const _
  have hleft := (hasDerivAt_integral_Iic (avg_integrable j) hc _).comp m hshift
  have hright := (hasDerivAt_integral_Ioi (avg_mul_integrable j (by fun_prop)) hmul _).comp m hshift
  rw [funext (smoothMass_split j)]
  convert ((hasDerivAt_id m).mul hleft).add hright using 1
  · rfl
  · simp only [Function.comp_apply, id_eq, one_mul, mul_one]
    ring

theorem smoothMass_deriv (m : ℝ) :
    deriv (smoothMass j) m = ∫ t in Set.Iic (m - j.floor), j.avg t :=
  (smoothMass_hasDerivAt j m).deriv

theorem smoothMass_deriv_bounds (m : ℝ) : deriv (smoothMass j) m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [smoothMass_deriv]
  refine ⟨setIntegral_nonneg measurableSet_Iic (fun t _ => j.weight.1.2.1 t), ?_⟩
  rw [← j.weight.1.2.2.1]
  exact setIntegral_le_integral (avg_integrable j) (ae_of_all _ j.weight.1.2.1)

theorem smoothMass_deriv_hasDerivAt (m : ℝ) :
    HasDerivAt (deriv (smoothMass j)) (j.avg (m - j.floor)) m := by
  have hshift : HasDerivAt (fun x : ℝ => x - j.floor) 1 m :=
    (hasDerivAt_id m).sub_const _
  have hc : Continuous j.avg := (j.weight.1.1 0).continuous
  rw [funext (smoothMass_deriv j)]
  simpa only [Function.comp_def, mul_one] using
    (hasDerivAt_integral_Iic (avg_integrable j) hc _).comp m hshift

theorem smoothMass_contDiff : ContDiff ℝ ∞ (smoothMass j) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun m => (smoothMass_hasDerivAt j m).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun m => (smoothMass_deriv_hasDerivAt j m).differentiableAt, ?_⟩
  have hderiv : deriv (deriv (smoothMass j)) = fun m => j.avg (m - j.floor) :=
    funext fun m => (smoothMass_deriv_hasDerivAt j m).deriv
  rw [hderiv]
  exact (contDiff_infty.mpr j.weight.1.1).comp (by fun_prop)

end QG.Scalar.Records
