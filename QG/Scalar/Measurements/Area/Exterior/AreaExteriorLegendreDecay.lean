import QG.Scalar.Measurements.Area.Exterior.AreaExteriorAngularDecay
import QG.Scalar.Measurements.Area.Exterior.AreaLegendreDerivativeBound

/-! Uniform angular cost of the corrected ray, before free propagation. -/

noncomputable section
open MeasureTheory QG.ScalarModel.BH Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private legendre_smooth iteratedDeriv_ofReal
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedFinite

/-- The exact zonal factor in the momentum-scaled area ray. -/
def areaExteriorZonal (l : ℕ) (u : ℝ) : ℂ := legendre l u

/-- Fixed radial derivative prices at angular expansion order n+2. -/
def areaExteriorRadialCost (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n+2), ∫ r, ‖iteratedDeriv (n+2-(k+1))
    (fun r => (exteriorAngularWeight f k r : ℂ)) r‖) +
    3 * ∫ r, |exteriorAngularWeight f (n+1) r|

/-- The outgoing, last vertex and angular remainder bounds hold with
the manuscript's common degree factor. This estimates the original
momentum-scaled ray coefficient for every nonzero frequency. -/
theorem exteriorAngularRay_legendre_decay {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0)
    {p : ℝ} (hp : p ≠ 0) (n l : ℕ)
    (hMom : ∀ i : Fin n, (∫ r in Ioi 0, (r⁻¹)^(i.val+1) * deriv f r) = 0) :
    |p|^(n+2) * ‖exteriorAngularRay f (areaExteriorZonal l) p‖ ≤
      ((l : ℝ)+1)^(2*n+4) * areaExteriorRadialCost f n := by
  let P := areaExteriorZonal l
  let C := ((l : ℝ)+1)^(2*n+4)
  have hP : ContDiff ℝ ∞ P := Complex.ofRealCLM.contDiff.comp (legendre_smooth l)
  have hBound (k : ℕ) (hk : k ≤ n+2) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      ‖iteratedDeriv k P u‖ ≤ C := by
    change ‖iteratedDeriv k (fun u => (legendre l u : ℂ)) u‖ ≤ _
    rw [iteratedDeriv_ofReal (legendre_smooth l), Complex.norm_real]
    exact (areaLegendre_iteratedDeriv_bound l k hu).trans
      (pow_le_pow_right₀ (by simp) (by omega))
  have hInt :
      (∫ u in (-1 : ℝ)..1, ‖iteratedDeriv (n+2) P u‖) ≤ 2*C := by
    calc
      _ ≤ ∫ _ in (-1 : ℝ)..1, C :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((hP.continuous_iteratedDeriv _ (by simp)).norm.intervalIntegrable _ _)
          (intervalIntegrable_const) (fun u hu => hBound _ le_rfl u hu)
      _ = _ := by norm_num [intervalIntegral.integral_const, smul_eq_mul]
  refine (exteriorAngularRay_decay hf hc hs hP hp n hMom).trans ?_
  change _ ≤ C * areaExteriorRadialCost f n
  rw [areaExteriorRadialCost, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun k hk => ?_) ?_
  · exact mul_le_mul_of_nonneg_right
      (hBound k (Finset.mem_range.mp hk).le 1 (by norm_num))
      (integral_nonneg fun _ => norm_nonneg _)
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)
    have h := hBound (n+1) (by omega) (-1) (by norm_num)
    linarith

end QG.Scalar.Laboratory
