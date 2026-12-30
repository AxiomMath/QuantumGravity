import QG.Geometry.Constraints.GaugeBounds
import QG.Geometry.Constraints.StressLinear
import QG.Geometry.Constraints.SpeedLinear
import QG.Geometry.Constraints.SobTangent

/-! Both unit-lapse sources have zero first variation on the TT
space. The scalar cancellation uses the Euclidean linear curvature
trace. The vector cancellation uses the free momentum divergence. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {s : ℕ}

theorem FieldBounds.unit_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E → Fields} {p : E → Potentials} (H : FieldBounds s z p) (c : Constants) :
    SobGerm s 2 true (fun y x => gaugeTrace c (z y) (p y) 1 0 x -
      (∑ i, flatRicci ((z y).metric c (p y)) i i x) / (2 * c.gamma)) := by
  have h₀ := (H.metric c).unit_curvature c
  have h₁ := SobGerm.sum Finset.univ fun i _ => H.stress_kinetic c i
  have h₂ := SobGerm.sum Finset.univ fun i _ => H.stress_matter c i
  apply (((h₀.add h₁).add h₂).scale (-1)).congr
  have hz (k : Axis) : partialD 1 k = 0 := by funext x; simp [partialD, Pi.one_def]
  exact .of_forall fun y => funext fun x => by
    simp [gaugeTrace, lieMomentum, lapsePrincipal, covHess, hz, unitStress, Finset.sum_add_distrib]
    ring

theorem metricRate_unit (c : Constants) (z : Fields) (p : Potentials) :
    metricRate c z p 1 0 = normalSpeed c z p := by
  funext i j x
  simp [metricRate, lieMetric]

namespace SolutionGerm
variable (S : SolutionGerm c s) {Z : FreeData s}

theorem trace_unit_first (htt : (readData Z).IsTT) :
    Tangent Z (fun y => gaugeTrace c (readData y) (readPotential (S.solve y)) 1 0) 0 := by
  apply tangent_of_remainder (S.bounds.unit_error c)
  have hu := S.tangent_u Z
  have h (i : Axis) := ((S.bounds.u.diff i).spatial_tangent
    (S.bounds.u.spatial_tangent hu i) i)
  have hd := ((Tangent.sum Finset.univ fun i _ => h i).scale (-2)).div_const (2*c.gamma)
  have hz (i : Axis) : partialD 0 i = 0 := by simp
  simp only [hz, Pi.zero_apply, Finset.sum_const_zero, mul_zero, zero_div] at hd
  intro x
  apply (hd x).congr_of_eventuallyEq
  refine .of_forall fun t => ?_
  have hq (i j : Axis) : ContDiff ℝ 2 ((readData (t • Z)).q i j) :=
    (sobValue_smooth _ _ _).of_le (by simp)
  dsimp only
  rw [fields_linear_curvature (readData_tt_smul htt t).1 hq (readPotential_smooth (S.solve (t • Z))).1]
  rfl

theorem speed_first (htt : (readData Z).IsTT) (i j : Axis) :
    Tangent Z (fun y => normalSpeed c (readData y) (readPotential (S.solve y)) i j)
      (fun x => 2 * c.gamma * ((readData Z).p i j x / c.kappa)) := by
  apply tangent_of_remainder (S.bounds.speed_linear c i j)
  have ht := Tangent.sum Finset.univ fun k _ => S.tangent_P Z k k
  have h := ((S.tangent_P Z i j).sub ((ht.scale (kr i j)).div_const 2)).scale (2*c.gamma)
  simpa only [← Finset.sum_div, htt.2.trace, zero_div, mul_zero, sub_zero] using h

theorem shift_unit_first (htt : (readData Z).IsTT) (i : Axis) :
    Tangent Z (fun y => gaugeShift c (readData y) (readPotential (S.solve y)) 1 0 i) 0 := by
  have hN := S.bounds.speed c
  have hT := S.speed_first htt
  have hb (j : Axis) := (hN i j).sub
    (((SobGerm.sum Finset.univ fun k _ => hN k k).scale (kr i j)).div_const 3)
  have ht (j : Axis) := (hT i j).sub
    (((Tangent.sum Finset.univ fun k _ => hT k k).scale (kr i j)).div_const 3)
  have h := Tangent.sum Finset.univ fun j _ => (hb j).spatial_tangent (ht j) j
  convert! h using 1
  · funext y x
    simp only [gaugeShift, metricRate_unit, diff]
  funext x
  have hdiv := htt.2.div i x
  simp only [← Finset.mul_sum, ← Finset.sum_div, htt.2.trace, zero_div, mul_zero, sub_zero]
  have he (j : Axis) :
      (fun x => 2 * c.gamma * ((readData Z).p i j x / c.kappa)) =
      fun x => 2 * c.gamma / c.kappa * (readData Z).p j i x := by
    rw [htt.2.symm i j]
    funext y
    ring
  simp only [he, partialD_scale, ← Finset.mul_sum, hdiv, mul_zero, Pi.zero_apply]

end SolutionGerm
end QG.Geometry
