import QG.Geometry.Constraints.GaugeExpression

/-! Analytic estimates in the two source spaces. The lapse may have a
constant part. The momentum density and the metric speed have one
more continuous derivative than the gauge bracket. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {z : E → Fields} {p : E → Potentials}
  {n : E → Function3} {V : E → Vector3}

theorem WithConstant.div_const {f : E → Function3} (hf : WithConstant s f) (r : ℝ) :
    WithConstant s (fun y x => f y x / r) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (WithConstant.const _ _)

namespace FieldBounds
variable (H : FieldBounds s z p) (c : Constants)
include H

theorem raised_gradient (i : Axis) :
    SobGerm s 1 false (fun y x => ∑ k, ((z y).metric c (p y) x)⁻¹ i k *
      partialD (z y).phi k x) :=
  SobGerm.sum _ fun k _ => ((H.metric c).inverse i k).down.down.mul_left (H.phi.diff k).down

theorem stress_momentum (i : Axis) :
    SobGerm s 2 true (fun y x =>
      let P := (z y).momentum c (p y) x
      (P * (z y).metric c (p y) x * P) i i) := by
  have h (k : Axis) := SobGerm.sum Finset.univ fun l _ =>
    (H.momentum c i l).down.mul_right ((H.metric c).entry l k).down.down
  have hh (k : Axis) := (h k).mul (H.momentum c k i).down
  refine (SobGerm.sum Finset.univ (fun k _ => hh k)).congr ?_
  exact .of_forall fun y => funext fun x => by simp only [Matrix.mul_apply]

omit H in
private theorem kinetic_product {v d a b T u : E → Function3}
    (hv : WithConstant s (fun y x => (v y x)⁻¹))
    (hd : WithConstant s d) (ha : SobGerm s 2 true a)
    (hb : SobGerm s 2 true b) (ht : SobGerm s 1 false T) (hu : SobGerm s 1 false u) :
    SobGerm s 2 true (fun y x => c.gamma / v y x * (2 * a y x - T y x * u y x -
      d y x * (b y x - T y x ^ 2 / 2) / 2)) := by
  have htu := ht.mul hu
  have htt := ht.mul ht
  rw [show (1 : ℕ) + 1 = 2 by decide] at htu htt
  have h₁ := (ha.scale 2).sub htu
  have h₂ := (hd.mul_left (hb.sub (htt.div_const 2))).div_const 2
  simp only [div_eq_mul_inv c.gamma, pow_two]
  exact ((WithConstant.const _ c.gamma).mul hv).mul_left (h₁.sub h₂)

theorem stress_kinetic (i : Axis) :
    SobGerm s 2 true (fun y x =>
      let h := (z y).metric c (p y) x
      let P := (z y).momentum c (p y) x
      let T := dot3 h P
      c.gamma / Real.sqrt h.det * (2 * (P * h * P) i i - T * P i i -
        h⁻¹ i i * (dot3 P (h * P * h) - T ^ 2 / 2) / 2)) := by
  exact kinetic_product c (v := fun y x => Real.sqrt ((z y).metric c (p y) x).det)
    (H.metric c).inv_density.down.down ((H.metric c).inverse i i).down.down
    (H.stress_momentum c i) (H.momentum_square c) (H.trace c).down (H.momentum c i i).down

theorem stress_matter (i : Axis) :
    SobGerm s 2 true (fun y x =>
      let h := (z y).metric c (p y) x
      let a := fun k => partialD (z y).phi k x
      let v := Real.sqrt h.det
      v * (((∑ k, ∑ l, h⁻¹ k l * a k * a l) - ((z y).pi x / v) ^ 2) * h⁻¹ i i / 4 -
        (∑ k, h⁻¹ i k * a k) ^ 2 / 2)) := by
  have hv := (H.metric c).density.down.down
  have hb := H.pi.down.mul_right (H.metric c).inv_density.down.down
  have ha := H.raised_gradient c i
  have hi (k l : Axis) := ((H.metric c).inverse k l).down.down
  have hd (k : Axis) := (H.phi.diff k).down
  simp only [pow_two, div_eq_mul_inv ((z _).pi _)]
  exact hv.mul_left (((((SobGerm.sum _ fun k _ => SobGerm.sum _ fun l _ =>
      ((hi k l).mul_left (hd k)).mul (hd l)).sub (hb.mul hb)).mul_right
        (hi i i)).div_const 4).sub ((ha.mul ha).div_const 2))

theorem stress (i : Axis) :
    SobGerm s 2 false (fun y => unitStress c (z y) (p y) i) := by
  have hm := H.metric c
  have hi (k l : Axis) := (hm.inverse k l).down.down
  have hv := hm.density.down.down.div_const c.gamma
  exact ((hv.mul_left ((SobGerm.sum _ fun k _ => SobGerm.sum _ fun l _ =>
    ((hi i k).mul (hi i l)).mul_left (hm.ricci k l)).sub
      (((hi i i).mul_left hm.scalar).div_const 2))).add
        (H.stress_kinetic c i).of_quadratic).add (H.stress_matter c i).of_quadratic

theorem speed (i j : Axis) :
    SobGerm (s+1) 1 false (fun y => normalSpeed c (z y) (p y) i j) := by
  have h := ((H.lower c i j).sub ((((H.metric c).entry i j).down.mul_left (H.trace c)).div_const 2))
  apply ((h.scale (2 * c.gamma)).mul_right (H.metric c).inv_density.down).congr
  exact .of_forall fun _ => funext fun _ => (div_eq_mul_inv ..).symm

variable (hn : WithConstant (s+2) n) (hV : ∀ i, SobGerm (s+2) 0 false (fun y => V y i))

include hn in
theorem hessian (k l : Axis) :
    SobGerm s 2 false (fun y => covHess ((z y).metric c (p y)) (n y) k l) :=
  ((hn.diff l).diff k).sub (SobGerm.sum _ fun a _ =>
    (((H.metric c).connection a k l).down.mul (hn.diff a).down).of_quadratic)

include hn in
theorem principal (i : Axis) :
    SobGerm s 2 false (fun y => lapsePrincipal c ((z y).metric c (p y)) (n y) i) := by
  have hm := H.metric c
  have hi (k l : Axis) := (hm.inverse k l).down.down
  exact (hm.density.down.down.div_const c.gamma).mul_left (SobGerm.sum _ fun k _ =>
    SobGerm.sum _ fun l _ => (((hi i i).mul (hi k l)).sub
      ((hi i k).mul (hi i l))).mul_left (H.hessian c hn k l))

include hV in
theorem momentum_lie (i : Axis) :
    SobGerm s 2 true (fun y => lieMomentum ((z y).momentum c (p y)) (V y) i) := by
  have hP (i j : Axis) := H.momentum c i j
  have h₁ (k : Axis) := (hV k).down.down.mul ((hP i i).diff k)
  have h₂ (k : Axis) := ((hV k).diff k).down.mul (hP i i).down
  have h₃ (k : Axis) := (hP k i).down.mul ((hV i).diff k).down
  have h₄ (k : Axis) := (hP i k).down.mul ((hV i).diff k).down
  refine (SobGerm.sum Finset.univ fun k _ => (((h₁ k).add (h₂ k)).sub (h₃ k)).sub (h₄ k)).congr ?_
  exact .of_forall fun _ => rfl

include hn hV

theorem rate (i j : Axis) :
    SobGerm (s+1) 1 false (fun y => metricRate c (z y) (p y) (n y) (V y) i j) := by
  have h (i j : Axis) := (H.metric c).entry i j
  exact (hn.down.mul_left (H.speed c i j)).add (SobGerm.sum _ fun k _ =>
    ((((hV k).down.mul ((h i j).diff k)).of_quadratic).add
      ((h k j).down.mul_left ((hV k).diff i))).add ((h i k).down.mul_left ((hV k).diff j)))

theorem gauge_trace :
    SobGerm s 2 false (fun y => gaugeTrace c (z y) (p y) (n y) (V y)) :=
  SobGerm.sum _ fun i _ => (H.momentum_lie c hV i).of_quadratic.sub
    ((hn.down.down.mul_left (H.stress c i)).add (H.principal c hn i))

theorem gauge_shift (i : Axis) :
    SobGerm s 2 false (fun y => gaugeShift c (z y) (p y) (n y) (V y) i) :=
  SobGerm.sum _ fun j _ => ((H.rate c hn hV i j).sub
    (((SobGerm.sum _ fun k _ => H.rate c hn hV k k).scale (kr i j)).div_const 3)).diff j

end FieldBounds
end QG.Geometry
