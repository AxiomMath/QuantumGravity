import QG.Scalar.Geometry.Dirichlet.WeakCritical
import QG.Scalar.Geometry.Dirichlet.WeakDerivatives

/-! The strong rate pairing with a smooth argument via the physical elliptic operator. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The physical operator `1 − Δ + Δ²` in ordered spatial derivatives. -/
def ellipticField (f : Function3) : Function3 := fun x =>
  f x - (∑ i : Axis, spatialDerivative f [i, i] x) +
    ∑ i : Axis, ∑ j : Axis, spatialDerivative f [j, j, i, i] x

private theorem dense_compactRate : DenseRange (fun g : CompactTest => includeRate g.val) := by
  exact dense_rate.comp dense_compactTest includeRate.continuous

private theorem compact_testD (g : Test) (hg : HasCompactSupport ⇑g) (i : Axis) :
    HasCompactSupport ⇑(testD i g) := by
  rw [testD_apply]
  exact hg.fderiv_apply ℝ (axis i)

private theorem compact_testLap (g : Test) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport (testLap g : Function3) := by
  have h : ((testLap g : Test) : Function3) = (∑ i : Axis, fun x => testD i (testD i g) x) := by
    funext x
    simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, Finset.sum_apply]
  rw [h]
  exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
    HasCompactSupport.zero (fun i _ => compact_testD _ (compact_testD g hg i) i)

private theorem transfer_testD (g : Test) (hg : HasCompactSupport ⇑g) {f : Function3}
    (hf : ContDiff ℝ 1 f) (i : Axis) :
    (∫ x, testD i g x * f x) = -(∫ x, g x * partialD f i x) := by
  rw [testD_apply]
  have h := classical_test_ibp hf (g.smooth (2 : ℕ)) hg i
  linarith only [h]

private theorem transfer_testD_sq (g : Test) (hg : HasCompactSupport ⇑g) {f : Function3}
    (hf : ContDiff ℝ 2 f) (i : Axis) :
    (∫ x, testD i (testD i g) x * f x) = ∫ x, g x * spatialDerivative f [i, i] x := by
  rw [transfer_testD (testD i g) (compact_testD g hg i) (hf.of_le (by norm_num)),
    transfer_testD g hg (partialD_smooth (m := 1) hf i), neg_neg]
  rfl

private theorem integral_ellipticTest (g : Test) (hg : HasCompactSupport ⇑g) {f : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) :
    (∫ x, ellipticTest g x * f x) = ∫ x, g x * ellipticField f x := by
  have hI (p : Test) (hp : HasCompactSupport ⇑p) (F : Function3) (hF : Continuous F) :
      Integrable (fun x => p x * F x) :=
    (p.continuous.mul hF).integrable_of_hasCompactSupport hp.mul_right
  have hs (l : List Axis) : Continuous (spatialDerivative f l) := (spatial_smooth hf l 0).continuous
  have hLap (g : Test) (hg : HasCompactSupport ⇑g) {f : Function3} (hf : ContDiff ℝ 2 f) :
      (∫ x, testLap g x * f x) = ∑ i : Axis, ∫ x, g x * spatialDerivative f [i, i] x := by
    simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun i _ =>
      hI (testD i (testD i g)) (compact_testD _ (compact_testD g hg i) i) _ hf.continuous)]
    exact Finset.sum_congr rfl fun i _ => transfer_testD_sq g hg hf i
  have h₂ : (∫ x, testLap (testLap g) x * f x) =
      ∑ i : Axis, ∑ j : Axis, ∫ x, g x * spatialDerivative f [j, j, i, i] x := by
    rw [hLap (testLap g) (compact_testLap g hg) (hf 2)]
    exact Finset.sum_congr rfl fun i _ => hLap g hg (spatial_smooth hf [i, i] 2)
  have hLapC := compact_testLap g hg
  have hLap₂C := compact_testLap (testLap g) hLapC
  let A : Function3 := fun x => g x * f x
  let B (i : Axis) : Function3 := fun x => g x * spatialDerivative f [i, i] x
  let C (i j : Axis) : Function3 := fun x => g x * spatialDerivative f [j, j, i, i] x
  have hA : Integrable A := hI g hg _ (hf 0).continuous
  have hB (i : Axis) : Integrable (B i) := hI g hg _ (hs [i, i])
  have hC (i j : Axis) : Integrable (C i j) := hI g hg _ (hs [j, j, i, i])
  calc
    (∫ x, ellipticTest g x * f x) = (∫ x, g x * f x) -
        (∫ x, testLap g x * f x) + ∫ x, testLap (testLap g) x * f x := by
      simp only [ellipticTest, _root_.add_apply, _root_.sub_apply, add_mul, sub_mul]
      exact (integral_add ((hI g hg _ (hf 0).continuous).sub (hI _ hLapC _ (hf 0).continuous))
        (hI _ hLap₂C _ (hf 0).continuous)).trans (by
          simp only [Pi.sub_apply, integral_sub (hI g hg _ (hf 0).continuous)
            (hI _ hLapC _ (hf 0).continuous)])
    _ = (∫ x, g x * f x) - (∑ i : Axis, ∫ x, g x * spatialDerivative f [i, i] x) +
        ∑ i : Axis, ∑ j : Axis, ∫ x, g x * spatialDerivative f [j, j, i, i] x := by
      rw [hLap g hg (hf 2), h₂]
    _ = _ := by
      have hBs : Integrable (fun x => ∑ i : Axis, B i x) :=
        integrable_finsetSum _ fun i _ => hB i
      have hCs (i : Axis) : Integrable (fun x => ∑ j : Axis, C i j x) :=
        integrable_finsetSum _ fun j _ => hC i j
      have hP : (∫ x, A x - (∑ i : Axis, B i x) + ∑ i : Axis, ∑ j : Axis, C i j x) =
          (∫ x, A x) - (∑ i : Axis, ∫ x, B i x) + ∑ i : Axis, ∑ j : Axis, ∫ x, C i j x := by
        have hAdd := integral_add (hA.sub hBs) (integrable_finsetSum Finset.univ fun i _ => hCs i)
        simp only [Pi.sub_apply] at hAdd
        rw [hAdd, integral_sub hA hBs, integral_finsetSum _ (fun i _ => hB i),
          integral_finsetSum _ (fun i _ => hCs i)]
        simp_rw [integral_finsetSum _ (fun j _ => hC _ j)]
      simpa only [A, B, C, ellipticField, mul_add, mul_sub, Finset.mul_sum] using hP.symm

private theorem inner_test_ae (g : Test) {v : RealL2} {f : Function3}
    (hv : ⇑v =ᵐ[volume] f) : ⟪scalarL2 g, v⟫_ℝ = ∫ x, g x * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 volume, hv] with x hg hx
  change ⟪g.toLp 2 volume x, v x⟫_ℝ = g x * f x
  rw [hg, hx, Real.inner_apply, mul_comm]

/-- A smooth physical rate in the second slot transfers the elliptic operator
from the dense compact tests to its smooth representative. -/
theorem ratePair_ellipticField (u v : Rate) {f : Function3} (w : RealL2)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hv : ⇑(rateValue v) =ᵐ[volume] f)
    (hw : ⇑w =ᵐ[volume] ellipticField f) : ⟪u, v⟫_ℝ = ⟪rateValue u, w⟫_ℝ := by
  refine dense_compactRate.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  rw [real_inner_comm, ratePair_test, real_inner_comm]
  rw [show rateDerivativeL2 [] (by simp) v = rateValue v from rfl]
  rw [inner_test_ae (ellipticTest g.val) hv, integral_ellipticTest g.val g.property hf]
  rw [show rateValue (includeRate g.val) = scalarL2 g.val from rateDerivativeL2_test [] (by simp) g.val,
    inner_test_ae g.val hw]

end QG.Scalar.Geometry.Dirichlet
