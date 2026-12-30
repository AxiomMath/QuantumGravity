import QG.Geometry.Constraints.Jets
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! The weights on real Schwartz data. This uses exactly the ordered multi-indices and the
sum norms of ClassicalChart. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

/-- Spatial differentiation as a map on the free data. -/
def testD (i : Axis) : Test →L[ℝ] Test :=
  SchwartzMap.evalCLM ℝ Space3 ℝ (axis i) ∘L SchwartzMap.fderivCLM ℝ Space3 ℝ

theorem testD_apply (i : Axis) (f : Test) : ⇑(testD i f) = partialD f i := rfl

def testDerivatives : List Axis → Test →L[ℝ] Test
  | [] => ContinuousLinearMap.id ℝ Test
  | i :: a => testD i ∘L testDerivatives a

theorem testDerivatives_apply (a : List Axis) (f : Test) :
    ⇑(testDerivatives a f) = spatialDerivative f a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (testDerivatives a f) i = partialD (spatialDerivative f a) i
    rw [ih]

/-- Multiplication by a bracket power preserves Schwartz space. -/
def weightTest (r : ℝ) : Test →L[ℝ] Test :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Space3 => (1 + ‖x‖ ^ 2) ^ ((1 / 2 : ℝ) * r))

theorem weightTest_apply (r : ℝ) (f : Test) (x : Space3) :
    weightTest r f x = Real.sqrt (1 + ‖x‖ ^ 2) ^ r * f x := by
  rw [weightTest, SchwartzMap.smulLeftCLM_apply_apply
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _), Real.sqrt_eq_rpow,
    Real.rpow_mul (by positivity), smul_eq_mul]

theorem weighted_component (r : ℝ) (a : List Axis) (f : Test) :
    eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ r * spatialDerivative f a x) 4 volume =
      ENNReal.ofReal ‖(weightTest r (testDerivatives a f)).toLp 4 volume‖ := by
  rw [SchwartzMap.norm_toLp, ENNReal.ofReal_toReal (SchwartzMap.eLpNorm_lt_top _ _ _).ne]
  congr 1
  funext x
  rw [weightTest_apply, testDerivatives_apply]

theorem weighted_finite (j : ℕ) (d : ℝ) (f : Test) : weightedNorm j d f < ∞ := by
  unfold weightedNorm
  refine ENNReal.sum_lt_top.mpr fun n _ => ENNReal.sum_lt_top.mpr fun a _ => ?_
  split
  · rw [weighted_component]
    exact ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

theorem continuous_weighted (j : ℕ) (d : ℝ) :
    Continuous (fun f : Test => weightedNorm j d f) := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  unfold weightedNorm
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun a _ => ?_
  by_cases ha : Monotone a
  · simp only [ite_eq_left ha, weighted_component]
    exact ENNReal.continuous_ofReal.comp
      (SchwartzMap.continuous_toLp.comp
        ((weightTest _).continuous.comp (testDerivatives _).continuous)).norm
  · simp only [ite_eq_right ha]
    exact continuous_const

theorem continuous_sliceNorm (j : ℕ) (d : ℝ) : Continuous (sliceNorm j d) := by
  refine ((continuous_weighted j d).comp continuous_snd).add ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  exact (continuous_weighted j d).comp
    ((continuous_apply k).comp ((continuous_apply i).comp continuous_fst.subtype_val))

@[simp] theorem spatialDerivative_zero (a : List Axis) : spatialDerivative 0 a = 0 := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative 0 a) i = 0
    rw [ih, partialD_zero]

@[simp] theorem weightedNorm_zero (j : ℕ) (d : ℝ) : weightedNorm j d 0 = 0 := by
  simp [weightedNorm]

@[simp] theorem sliceNorm_zero (j : ℕ) (d : ℝ) : sliceNorm j d 0 = 0 := by
  simp [sliceNorm]

theorem smallData_nhds {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 (0 : Label), smallData ε z := by
  have hc : Continuous (fun z : Label =>
      sliceNorm 8 (-3/4) z.1 + sliceNorm 7 (-7/4) z.2) :=
    ((continuous_sliceNorm _ _).comp continuous_fst).add
      ((continuous_sliceNorm _ _).comp continuous_snd)
  exact (hc.tendsto 0).eventually_lt_const (by simp [hε])

theorem smallData_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] Label) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 0, smallData ε (L x) :=
  (L.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero L)).eventually (smallData_nhds hε)

theorem smallData_lift {g s : ℕ} (B : Resolution g s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 0, smallData ε (liftLabel B x) :=
  smallData_plane (liftLinear B) hε

@[simp] theorem partialD_neg (f : Function3) (i : Axis) : partialD (-f) i = -partialD f i := by
  funext x
  simp [partialD, fderiv_neg]

@[simp] theorem spatialDerivative_neg (f : Function3) (a : List Axis) :
    spatialDerivative (-f) a = -spatialDerivative f a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative (-f) a) i = -partialD (spatialDerivative f a) i
    rw [ih, partialD_neg]

@[simp] theorem weightedNorm_neg (j : ℕ) (d : ℝ) (f : Function3) :
    weightedNorm j d (-f) = weightedNorm j d f := by
  unfold weightedNorm
  simp only [spatialDerivative_neg, Pi.neg_apply, mul_neg]
  simp_rw [← Pi.neg_def, eLpNorm_neg]

end QG.Geometry
