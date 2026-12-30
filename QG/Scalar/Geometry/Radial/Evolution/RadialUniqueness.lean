import QG.Scalar.Geometry.Radial.Evolution.RadialBase
import QG.Canonical.EnergyBoundary

/-! Dirichlet uniqueness for the conformally weighted longitudinal momentum. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical

private theorem longitudinal_contraction (V : Vector3) (x : Space3) :
    (∑ i, ∑ j, partialD (V i) j x * radialLongitudinal V x i j) =
      dot3 (radialLongitudinal V x) (radialLongitudinal V x) / 2 := by
  norm_num [radialLongitudinal, Matrix.of_apply, dot3, kr, Fin.sum_univ_three]
  ring

private theorem dot_self_nonneg (P : Mat3) : 0 ≤ dot3 P P :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (P i j)

private theorem eq_zero_of_dot_self_zero (P : Mat3) (h : dot3 P P = 0) : P = 0 := by
  ext i j
  have hi : (∑ k, P i k * P i k) = 0 := by
    have hle := Finset.single_le_sum (f := fun l => ∑ k, P l k * P l k)
      (fun l _ => Finset.sum_nonneg fun k _ => mul_self_nonneg (P l k)) (Finset.mem_univ i)
    change (∑ k, P i k * P i k) ≤ dot3 P P at hle
    exact le_antisymm (hle.trans_eq h) (Finset.sum_nonneg fun k _ => mul_self_nonneg (P i k))
  have hj := Finset.single_le_sum (f := fun k => P i k * P i k)
    (fun k _ => mul_self_nonneg (P i k)) (Finset.mem_univ j)
  rw [hi] at hj
  exact (mul_self_eq_zero.mp (le_antisymm hj (mul_self_nonneg _))).trans (Matrix.zero_apply i j).symm

/-- If the weighted longitudinal momentum of a Dirichlet potential is
divergence-free, the momentum vanishes. -/
theorem longitudinal_zero_of_divergence_zero {u : Function3} {V : Vector3}
    (hu : ∀ x, 0 < u x)
    (hVs : ∀ i, ContDiff ℝ 2 (V i)) (hV : ∀ i, MemLp (V i) 6 volume)
    (hD : ∀ i j, MemLp (partialD (V i) j) 2 volume)
    (hAs : MatSmooth 1 (fun x => u x ^ 4 • radialLongitudinal V x))
    (hA : ∀ i j, MemLp (fun x => (u x ^ 4 • radialLongitudinal V x) i j) 2 volume)
    (hdiv : ∀ i x, (∑ j, partialD (fun z => (u z ^ 4 • radialLongitudinal V z) i j) j x) = 0) :
    ∀ x, radialLongitudinal V x = 0 := by
  let A : Axis → Vector3 := fun i j x => (u x ^ 4 • radialLongitudinal V x) i j
  let W : Axis → Vector3 := fun i j x => V i x * A i j x
  have hprod (i : Axis) (x : Space3) :
      divergence (W i) x = ∑ j, partialD (V i) j x * A i j x := by
    have hVd := ((hVs i).differentiable (by decide) x)
    have hAd (j : Axis) := (hAs i j).differentiable one_ne_zero x
    unfold divergence
    change (∑ j, partialD (fun z => V i z * A i j z) j x) = _
    have hmul (j : Axis) :
        partialD (fun z => V i z * A i j z) j x =
          V i x * partialD (A i j) j x + partialD (V i) j x * A i j x := by
      rw [mul_comm (partialD (V i) j x)]
      exact partialD_mul hVd (hAd j) j
    simp only [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ j, partialD (A i j) j x) = 0 from hdiv i x, mul_zero, zero_add]
  have hI (i : Axis) : Integrable (divergence (W i)) := by
    refine (integrable_finsetSum Finset.univ (fun j _ => (hD i j).integrable_mul (hA i j))).congr ?_
    exact Eventually.of_forall fun x => (hprod i x).symm
  have hzero (i : Axis) : (∫ x, divergence (W i) x) = 0 := by
    have hc : Current (W i) := fun j => ((hVs i).of_le (by decide)).mul (hAs i j)
    exact Energy.divergence_zero_mul_memLp (hV i) (hA i) hc (hI i)
  let G : Function3 := fun x => ∑ i, divergence (W i) x
  have hG (x : Space3) : G x =
      u x ^ 4 * dot3 (radialLongitudinal V x) (radialLongitudinal V x) / 2 := by
    calc
      _ = u x ^ 4 * ∑ i, ∑ j, partialD (V i) j x * radialLongitudinal V x i j := by
        simp only [G, hprod, A, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [longitudinal_contraction]; ring
  have hGi : Integrable G := integrable_finsetSum _ fun i _ => hI i
  have hGnon (x : Space3) : 0 ≤ G x := by
    rw [hG]
    exact div_nonneg (mul_nonneg (pow_nonneg (hu x).le _) (dot_self_nonneg _)) (by norm_num)
  have hGzero : (∫ x, G x) = 0 := by
    unfold G
    rw [integral_finsetSum _ (fun i _ => hI i)]
    simp [hzero]
  have hae := (integral_eq_zero_iff_of_nonneg hGnon hGi).mp hGzero
  have hGc : Continuous G := by
    have hEq : G = fun x => ∑ i, ∑ j, partialD (V i) j x * A i j x :=
      funext fun x => Finset.sum_congr rfl fun i _ => hprod i x
    rw [hEq]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (partialD_continuous ((hVs i).of_le (by decide)) j).mul (hAs i j).continuous
  have hpoint := Measure.eq_of_ae_eq hae hGc continuous_const
  intro x
  have hx := congrFun hpoint x
  change G x = 0 at hx
  rw [hG, div_eq_zero_iff] at hx
  rcases hx with hx | hx
  · exact eq_zero_of_dot_self_zero _ ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 4 (hu x).ne'))
  · norm_num at hx

end QG.Scalar.Geometry
