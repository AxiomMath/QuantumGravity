import QG.Geometry.Constraints.MetricGerm

/-! Quadraticity and the enhanced spatial decay of both nonlinear
sources, before solving the constraint equations. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

namespace FieldBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {z : E → Fields} {p : E → Potentials} (H : FieldBounds s z p) (c : Constants)
include H

theorem lower (i j : Axis) :
    SobGerm (s+1) 1 false (fun y x =>
      ((z y).metric c (p y) x * (z y).momentum c (p y) x * (z y).metric c (p y) x) i j) := by
  simp only [Matrix.mul_apply]
  exact SobGerm.sum _ fun k _ =>
    (SobGerm.sum _ fun l _ => ((H.metric c).entry i l).down.mul_left (H.momentum c l k)).mul_right
      ((H.metric c).entry k j).down

theorem trace :
    SobGerm (s+1) 1 false (fun y x =>
      dot3 ((z y).metric c (p y) x) ((z y).momentum c (p y) x)) :=
  SobGerm.sum _ fun i _ => SobGerm.sum _ fun j _ =>
    ((H.metric c).entry i j).down.mul_left (H.momentum c i j)

theorem momentum_square :
    SobGerm s 2 true (fun y x =>
      let h := (z y).metric c (p y) x
      let P := (z y).momentum c (p y) x
      dot3 P (h * P * h)) := by
  have hm (i j : Axis) := (H.momentum c i j).down.mul (H.lower c i j).down
  simp only [dot3]
  apply SobGerm.sum
  intro i _
  apply SobGerm.sum
  intro j _
  exact hm i j

set_option maxHeartbeats 500000 in
theorem kinetic : SobGerm s 2 true (fun y => (z y).kinetic c (p y)) := by
  have hv := (H.metric c).density.down.down
  have hi := (H.metric c).inv_density.down.down
  have ha (i : Axis) := (H.phi.diff i).down
  unfold Fields.kinetic
  simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
  apply SobGerm.add
  · apply SobGerm.add
    · apply ((WithConstant.const _ c.gamma).mul hi).mul_left
      apply SobGerm.sub
      · exact H.momentum_square c
      · exact ((H.trace c).down.mul (H.trace c).down).mul_const _
    · exact (H.pi.down.mul H.pi.down).mul_right (hi.mul (WithConstant.const _ _))
  · apply (hv.mul (WithConstant.const _ _)).mul_left
    apply SobGerm.sum
    intro i _
    apply SobGerm.sum
    intro j _
    have hg := (((H.metric c).inverse i j).down.down.mul_left (ha i)).mul (ha j)
    exact hg

theorem scalar_source : SobGerm s 2 true (fun y => (z y).scalarSource c (p y)) :=
  ((H.kinetic c).scale (c.gamma/2)).sub ((H.metric c).remainder.div_const 2)

theorem vector_source (i : Axis) :
    SobGerm s 2 true (fun y => (z y).vectorSource c (p y) i) := by
  unfold Fields.vectorSource
  apply SobGerm.add
  · exact (SobGerm.sum _ fun k _ => SobGerm.sum _ fun l _ =>
      ((H.metric c).connection i k l).down.mul (H.momentum c k l).down).mul_const _
  · exact (H.pi.down.mul (SobGerm.sum _ fun j _ =>
      ((H.metric c).inverse i j).down.down.mul_left (H.phi.diff j).down)).div_const _

end FieldBounds

end QG.Geometry
