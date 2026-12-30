import QG.Geometry.Constraints.WeightedReduction
import QG.Geometry.Constraints.RateRegularity
import QG.Geometry.Constraints.FluxLimit

/-! Exact surface terms on finite coordinate spheres. The ADM
term cancels the linear part of the curvature at every radius. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

theorem adm_linear_ball {h : Metric3} (hm : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm)
    {r : ℝ} (hr : 0 < r) :
    surfaceFlux (admVector h) r = ∫ x in Metric.ball 0 r, ∑ i, flatRicci h i i x := by
  let T : Vector3 := fun i => partialD (fun x => ∑ j, h x j j) i
  have hd : Current (flatDiv h) :=
    fun i => ContDiff.sum fun j _ => partialD_smooth (m := 1) (hm j i) j
  have ht : Current T :=
    fun i => partialD_smooth (m := 1) (ContDiff.sum fun j _ => hm j j) i
  have hv : admVector h = flatDiv h - T := by
    funext i x
    have he (j : Axis) : (fun y => h y i j) = fun y => h y j i :=
      funext fun y => (hs y).apply j i
    simp only [admVector, he, flatDiv, entryD, Pi.sub_apply, T]
  have he : (fun x => ∑ i, flatRicci h i i x) = divergence (flatDiv h - T) := by
    funext x
    rw [flatRicci_trace hm (fun y i j => (hs y).apply j i), hd.div_sub ht]
    rfl
  rw [hv, he, divergence_ball_local (hd.sub ht) hr]

theorem adm_subtraction {h : Metric3} (hm : MatSmooth 2 h) (hs : ∀ x, (h x).IsSymm)
    (hv : Integrable (curvatureVolume h)) (he : Integrable (curvatureRemainder h))
    {r : ℝ} (hr : 0 < r) :
    (∫ x in Metric.ball 0 r, curvatureVolume h x) - surfaceFlux (admVector h) r =
      ∫ x in Metric.ball 0 r, curvatureRemainder h x := by
  have hid : (fun x => ∑ i, flatRicci h i i x) = curvatureVolume h - curvatureRemainder h := by
    funext x
    simp only [Pi.sub_apply, curvatureRemainder, sub_sub_cancel]
  rw [adm_linear_ball hm hs hr, hid]
  change (∫ x in Metric.ball 0 r, curvatureVolume h x) -
      (∫ x in Metric.ball 0 r, curvatureVolume h x - curvatureRemainder h x) = _
  rw [integral_sub hv.integrableOn he.integrableOn, sub_sub_cancel]

variable {s : ℕ} {Z : FreeData s} {p : Unknown s}

theorem weighted_adm_ball (c : Constants) (htt : (readData Z).IsTT) (p : Unknown s)
    {r : ℝ} (hr : 0 < r) :
    surfaceFlux (admVector ((readData Z).metric c (readPotential p))) r / c.gamma =
      -2 / c.gamma * ∫ x in Metric.ball 0 r, grad2 (readPotential p).u x := by
  have he : (fun x => ∑ i, flatRicci ((readData Z).metric c (readPotential p)) i i x) =
      fun x => -2 * grad2 (readPotential p).u x :=
    funext (fields_linear_curvature htt.1
      (fun i j => (sobValue_smooth _ _ (Z.1.1 i j)).of_le (by simp)) (readPotential_smooth p).1)
  rw [adm_linear_ball ((weighted_spatial_smooth Z p c).1.of_le (by omega))
    (htt.1.metric_symm c _) hr, he, integral_const_mul,
    mul_div_right_comm]

theorem weighted_momentum_ball {c : Constants} (htt : (readData Z).IsTT)
    (hc : (readData Z).Constraints c (readPotential p)) (i : Axis)
    {r : ℝ} (hr : 0 < r) :
    -2 * surfaceFlux (momentumVector ((readData Z).metric c (readPotential p))
      ((readData Z).momentum c (readPotential p)) i) r =
      -(∫ x in Metric.ball 0 r, (readData Z).charge c (readPotential p) i x) := by
  let z := readData Z
  let w := readPotential p
  let V := momentumVector (z.metric c w) (z.momentum c w) i
  obtain ⟨hh, hP⟩ := weighted_spatial_smooth Z p c
  have hV : Current V := fun k => ContDiff.sum fun j _ =>
    (hh.of_le (by omega : 1 ≤ s+2) i j).mul (hP.of_le (by omega : 1 ≤ s+1) j k)
  have he : z.charge c w i = fun x => 2 * divergence V x :=
    funext fun x => (weighted_charge htt hc i x).symm
  change -2 * surfaceFlux V r = -(∫ x in Metric.ball 0 r, z.charge c w i x)
  rw [← divergence_ball_local hV hr, he, integral_const_mul, neg_mul]

end QG.Geometry
