import QG.Geometry.Constraints.LocalGenerator

/-! First variations at a general background. Derivatives of the
background lapse and shift are spatial only. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

def direction (c : Constants) (z : ℝ → Fields) (p : ℝ → Potentials) (x : Space3) : Direction where
  metric := Matrix.of fun i j => deriv (fun t => (z t).metric c (p t) x i j) 0
  momentum := Matrix.of fun i j => deriv (fun t => (z t).momentum c (p t) x i j) 0
  phi := deriv (fun t => (z t).phi x) 0
  pi := deriv (fun t => (z t).pi x) 0

structure CurveAt (c : Constants) (z : ℝ → Fields) (p : ℝ → Potentials) (V : Vector3)
    (x : Space3) : Prop where
  metric : MatVariation (fun t => (z t).metric c (p t) x) (direction c z p x).metric
  momentum : MatVariation (fun t => (z t).momentum c (p t) x) (direction c z p x).momentum
  phi : HasDerivAt (fun t => (z t).phi x) (direction c z p x).phi 0
  pi : HasDerivAt (fun t => (z t).pi x) (direction c z p x).pi 0
  gradient (i : Axis) : DifferentiableAt ℝ (fun t => partialD (z t).phi i x) 0
  christoffel : CurvatureChange.ConnectionVariation (fun t => (z t).metric c (p t)) x
  lie (i j : Axis) :
    DifferentiableAt ℝ (fun t => metricLie ((z t).metric c (p t)) V x i j) 0

theorem dot_change {A B : ℝ → Mat3} {D : Mat3} (ha : ∀ i j, DifferentiableAt ℝ
    (fun t => A t i j) 0) (hb : MatVariation B D) :
    HasDerivAt (fun t => dot3 (A t) (B t - B 0)) (dot3 (A 0) D) 0 := by
  unfold dot3
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have he := (ha i j).hasDerivAt.fun_mul ((hb i j).sub_const (B 0 i j))
  simp only [sub_self, mul_zero, zero_add] at he
  exact he

theorem dot_change_const {B : ℝ → Mat3} {D : Mat3} (A : Mat3) (hb : MatVariation B D) :
    HasDerivAt (fun t => dot3 A (B t - B 0)) (dot3 A D) 0 :=
  dot_change (A := fun _ => A) (fun _ _ => differentiableAt_const _) hb

variable {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
  {V : Vector3} {x : Space3} (L : CurveAt c z p V x) (N : Function3)

include L

def gradChange (z : ℝ → Fields) (x : Space3) (i : Axis) :=
  deriv (fun t => partialD (z t).phi i x) 0

theorem scalarTerm_deriv :
    let w := z 0
    let g := w.metric c (p 0)
    let U := scalarFlow g w N V
    let d := direction c z p x
    HasDerivAt (fun t => scalarTerm V U (z t) x - scalarTerm V U w x)
      ((∑ i, V i x * partialD w.phi i x) * d.pi -
        N x * Real.sqrt (g x).det * (∑ i, (∑ j, (g x)⁻¹ i j * partialD w.phi j x) *
          gradChange z x i) - divergence U x * d.phi) 0 := by
  intro w g U d
  have hb (i) : HasDerivAt (fun t => partialD (z t).phi i x) (gradChange z x i) 0 :=
    (L.gradient i).hasDerivAt
  have h₁ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (L.pi.fun_mul (hb i)).const_mul (V i x)
  have h₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hb i).const_mul (U i x)
  have h₃ := L.phi.const_mul (divergence U x)
  have hd := (h₁.fun_sub (h₂.fun_add h₃)).sub_const (scalarTerm V U w x)
  convert hd using 1
  · rfl
  rw [← sub_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [U, scalarFlow, densInv, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    d, w, g]
  ring

end QG.Geometry.Hamiltonian
