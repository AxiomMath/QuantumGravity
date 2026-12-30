import QG.Scalar.Geometry.Dirichlet.RatePairing
import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Scalar.Geometry.Dirichlet.EllipticTestFourier
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Transfer of the elliptic scalar pairing from gradients to values. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

private theorem scalar_gradient_inner (s t : ScalarCompletion 2) :
    ⟪s, t⟫_ℝ = ∑ i : Axis, ⟪gradientRate i s, gradientRate i t⟫_ℝ := by
  have h (a : Orders 2) :
      ⟪s.val a, t.val a⟫_ℝ = ∑ i : Axis, ⟪(gradientRate i s).val a, (gradientRate i t).val a⟫_ℝ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [scalar_coordinate]
    rw [Finset.sum_eq_single (0 : Axis)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  change ⟪s.val, t.val⟫_ℝ = ∑ i : Axis, ⟪(gradientRate i s).val, (gradientRate i t).val⟫_ℝ
  rw [PiLp.inner_apply]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (PiLp.inner_apply _ _).symm

private theorem testD_ellipticTest (i : Axis) (f : Test) :
    testD i (ellipticTest f) = ellipticTest (testD i f) := by
  have h (g : Test) : testD i (testLap g) = testLap (testD i g) := testLap_commutes [i] g
  simp only [ellipticTest, map_sub, map_add, h]

private theorem rateValue_includeRate (g : Test) : rateValue (includeRate g) = scalarL2 g := by
  rw [rateValue, rateDerivativeL2_test]
  rfl

private theorem riesz_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (l : E →L[ℝ] ℝ) : ∃ R : E, ∀ v : E, ⟪R, v⟫_ℝ = l v :=
  ⟨(InnerProductSpace.toDual ℝ E).symm l, fun v =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := v) (y := l)⟩

/-- A scalar relation on every directional rate pairing transfers the
bilinear value pairing to the ordinary spatial L² pairing. -/
theorem valuePair_transfer {s t : ScalarCompletion 2}
    (h : ∀ i (u : Rate), ⟪u, gradientRate i s⟫_ℝ =
      ⟪rateValue u, rateValue (gradientRate i t)⟫_ℝ) (u w : Rate) :
    valuePair u w s = ⟪rateValue (rateMul t u), rateValue w⟫_ℝ := by
  obtain ⟨R, hR⟩ := riesz_pair (E := ScalarCompletion 2) (valuePair u w)
  have hTransfer (v : ScalarCompletion 2) :
      (∑ i : Axis, ⟪rateValue (gradientRate i R), rateValue (gradientRate i v)⟫_ℝ) =
        ⟪rateValue (rateMul v u), rateValue w⟫_ℝ := by
    refine (dense_scalar 2).induction_on v (isClosed_eq ?_ ?_) ?_
    · exact continuous_finsetSum _ fun i _ => by fun_prop
    · fun_prop
    · intro g
      obtain ⟨f, hf⟩ := ellipticTest_surjective g
      have hi (i : Axis) :
          ⟪rateValue (gradientRate i R), rateValue (gradientRate i (includeScalar 2 g))⟫_ℝ =
            ⟪gradientRate i R, gradientRate i (includeScalar 2 f)⟫_ℝ := by
        rw [gradientRate_test i g, gradientRate_test i f, ratePair_test, rateValue_includeRate,
          ← testD_ellipticTest, hf]
        rfl
      calc
        _ = ⟪R, includeScalar 2 f⟫_ℝ := by
          simp_rw [hi]
          exact (scalar_gradient_inner _ _).symm
        _ = valuePair u w (includeScalar 2 f) := hR _
        _ = _ := by
          rw [valuePair_test, L2.inner_def]
          apply integral_congr_ae
          filter_upwards [rateMul_ae (includeScalar 2 g) u] with r hr
          simp only [Real.inner_apply, hr, scalarValue_test, hf]
          change rateValue u r * rateValue w r * g r = g r * rateValue u r * rateValue w r
          ring
  calc
    valuePair u w s = ⟪R, s⟫_ℝ := (hR s).symm
    _ = ∑ i : Axis, ⟪gradientRate i R, gradientRate i s⟫_ℝ := scalar_gradient_inner R s
    _ = ∑ i : Axis, ⟪rateValue (gradientRate i R), rateValue (gradientRate i t)⟫_ℝ :=
      Finset.sum_congr rfl fun i _ => h i _
    _ = _ := hTransfer t

end QG.Scalar.Geometry.Dirichlet
