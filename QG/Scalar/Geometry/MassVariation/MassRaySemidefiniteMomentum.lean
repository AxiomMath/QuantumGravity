import QG.Scalar.Geometry.Radial.Evolution.RadialUniqueness

/-! The polynomial momentum constraint controls the weighted longitudinal
tensor even when the translated conformal metric is semidefinite. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical

open private longitudinal_contraction dot_self_nonneg eq_zero_of_dot_self_zero
  from QG.Scalar.Geometry.Radial.Evolution.RadialUniqueness

/-- With spatial Lebesgue measure, a nonnegative conformal scale and
a Dirichlet potential have zero weighted longitudinal tensor whenever
that tensor is divergence-free. The unweighted tensor vanishes on the
open region where the scale is positive. -/
theorem weighted_longitudinal_zero_of_divergence_zero {h : Function3} {Y : Vector3}
    (hh : ∀ x, 0 ≤ h x)
    (hY : ∀ i, ContDiff ℝ 1 (Y i) ∧ MemLp (Y i) 6 volume)
    (hD : ∀ i j, MemLp (partialD (Y i) j) 2 volume)
    (hAs : MatSmooth 1 (fun x => h x • radialLongitudinal Y x))
    (hA : ∀ i j, MemLp (fun x => (h x • radialLongitudinal Y x) i j) 2 volume)
    (hdiv : ∀ i x, (∑ j, partialD (fun z => (h z • radialLongitudinal Y z) i j) j x) = 0) :
    ∀ x, h x • radialLongitudinal Y x = 0 := by
  let A : Axis → Vector3 := fun i j x => (h x • radialLongitudinal Y x) i j
  let W : Axis → Vector3 := fun i j x => Y i x * A i j x
  have hprod (i : Axis) (x : Space3) :
      divergence (W i) x = ∑ j, partialD (Y i) j x * A i j x := by
    unfold divergence
    change (∑ j, partialD (fun z => Y i z * A i j z) j x) = _
    have hmul (j : Axis) :
        partialD (fun z => Y i z * A i j z) j x =
          Y i x * partialD (A i j) j x + partialD (Y i) j x * A i j x := by
      rw [mul_comm (partialD (Y i) j x)]
      exact partialD_mul ((hY i).1.differentiable one_ne_zero x)
        ((hAs i j).differentiable one_ne_zero x) j
    simp only [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ j, partialD (A i j) j x) = 0 from hdiv i x, mul_zero, zero_add]
  have hI (i : Axis) : Integrable (divergence (W i)) := by
    refine (integrable_finsetSum Finset.univ (fun j _ => (hD i j).integrable_mul (hA i j))).congr ?_
    exact Eventually.of_forall fun x => (hprod i x).symm
  have hzero (i : Axis) : (∫ x, divergence (W i) x) = 0 :=
    Energy.divergence_zero_mul_memLp (hY i).2 (hA i)
      (fun j => (hY i).1.mul (hAs i j)) (hI i)
  let G : Function3 := fun x => ∑ i, divergence (W i) x
  have hG (x : Space3) : G x =
      h x * dot3 (radialLongitudinal Y x) (radialLongitudinal Y x) / 2 := by
    calc
      _ = h x * ∑ i, ∑ j, partialD (Y i) j x * radialLongitudinal Y x i j := by
        simp only [G, hprod, A, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [longitudinal_contraction]; ring
  have hGi : Integrable G := integrable_finsetSum _ fun i _ => hI i
  have hGnon (x : Space3) : 0 ≤ G x := by
    rw [hG]
    exact div_nonneg (mul_nonneg (hh x) (dot_self_nonneg _)) (by norm_num)
  have hGzero : (∫ x, G x) = 0 := by
    unfold G
    rw [integral_finsetSum _ (fun i _ => hI i)]
    simp [hzero]
  have hGc : Continuous G := by
    have he : G = fun x => ∑ i, ∑ j, partialD (Y i) j x * A i j x :=
      funext fun x => Finset.sum_congr rfl fun i _ => hprod i x
    rw [he]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (partialD_continuous (hY i).1 j).mul (hAs i j).continuous
  have hpoint := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hGnon hGi).mp hGzero)
    hGc continuous_const
  intro x
  have hx : h x * dot3 (radialLongitudinal Y x) (radialLongitudinal Y x) = 0 := by
    have hz := (hG x).symm.trans (congrFun hpoint x : G x = 0)
    exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
  rcases mul_eq_zero.mp hx with h0 | h0
  · simp [h0]
  · rw [eq_zero_of_dot_self_zero _ h0, smul_zero]

end QG.Scalar.Geometry
