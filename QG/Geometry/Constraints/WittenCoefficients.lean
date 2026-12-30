import QG.Geometry.Constraints.FrameGerm
import QG.Geometry.Constraints.SpinSquares

/-! Coefficients of the Witten operator at the Euclidean end. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry
open ScalarModel

def framePauli (e : Metric3) (i : Axis) (x : Space3) : EndSpin :=
  ∑ a, e x i a • pauli a

def spinMass (e : Metric3) (Ω : Axis → Metric3) (S : Metric3) (x : Space3) : EndSpin :=
  (∑ i, framePauli e i x * spinLift (Ω i x)) - ((S x).trace / 4) • 1

def witDerivative (e : Metric3) (Ω : Axis → Metric3) (S : Metric3)
    (ψ : SpinField) (x : Space3) : Axis → Spinor :=
  deformSpin (S x) (ψ x) (frameSpin e Ω ψ x)

theorem wit_formula (e : Metric3) (Ω : Axis → Metric3) (S : Metric3)
    (ψ : SpinField) (x : Space3) (hs : (S x).IsSymm) :
    pauliSum (witDerivative e Ω S ψ x) =
      (∑ i, framePauli e i x *ᵥ spinD ψ i x) + spinMass e Ω S x *ᵥ ψ x := by
  rw [witDerivative, pauliSum_deformSpin _ hs]
  have h (U : Axis → Spinor) :
      pauliSum (fun a => ∑ i, e x i a • U i) = ∑ i, framePauli e i x *ᵥ U i := by
    simp only [pauliSum, framePauli, Matrix.mulVec_sum, Matrix.sum_mulVec,
      Matrix.mulVec_smul, Matrix.smul_mulVec]
    rw [Finset.sum_comm]
  unfold frameSpin
  rw [h (fun i => covSpin Ω ψ i x)]
  simp only [covSpin, spinMass, sub_mulVec, Matrix.smul_mulVec, one_mulVec, Matrix.sum_mulVec,
    Matrix.mulVec_add, Finset.sum_add_distrib, Matrix.mulVec_mulVec, add_sub_assoc]

theorem stress_symm (c : Constants) (h P F : Metric3) (x : Space3) (hp : (P x).IsSymm) :
    (frameStress c h P F x).IsSymm := by
  change (frameStress c h P F x)ᵀ = _
  simp only [frameStress, transpose_smul, transpose_mul, transpose_transpose, hp.eq,
    Matrix.mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {h F e P : E → Metric3}

theorem omega_germ (H : MetricGerm s h) (HF : MetricGerm s F) (He : MetricGerm s e)
    (i a b : Axis) :
    SobGerm (s+1) 1 false (fun y x => omega (h y) (F y) (e y) i x a b) := by
  simp only [omega, Matrix.mul_apply, Matrix.sub_apply, christ, Matrix.of_apply, matD_apply]
  exact SobGerm.sum _ fun j _ => ((SobGerm.sum _ fun k _ =>
    (HF.entry a k).down.mul_left (H.connection k i j)).sub ((HF.entry a j).diff i)).mul_right
      (He.entry j b).down

theorem stress_germ (c : Constants) (H : MetricGerm s h) (HF : MetricGerm s F)
    (HP : ∀ i j, SobGerm (s+1) 1 false (fun y x => P y x i j)) (a b : Axis) :
    SobGerm (s+1) 1 false (fun y x => frameStress c (h y) (P y) (F y) x a b) := by
  simp only [frameStress, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
    div_eq_mul_inv]
  apply ((WithConstant.const _ c.gamma).mul H.inv_density.down).mul_left
  exact SobGerm.sum _ fun j _ => (SobGerm.sum _ fun k _ =>
    (HF.entry a k).down.mul_left (HP k j)).mul_right (HF.entry b j).down

theorem pauli_germ (He : MetricGerm s e) (i : Axis) (r t : SpinIndex) :
    WithConstant (s+2) (fun y x => framePauli (e y) i x r t) := by
  simp only [framePauli, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact WithConstant.sum _ fun a _ => (He.entry i a).mul (WithConstant.const _ _)

theorem pauli_delta (He : MetricGerm s e) (i : Axis) (r t : SpinIndex) :
    SobGerm (s+2) 0 false (fun y x => (framePauli (e y) i x - pauli i) r t) := by
  apply (pauli_germ He i r t).subtract
  intro x
  simp [framePauli, He.origin, Matrix.one_apply, ite_smul]

theorem lift_germ {Ω : E → Metric3}
    (hΩ : ∀ i j, SobGerm s 1 false (fun y x => Ω y x i j)) (r t : SpinIndex) :
    SobGerm s 1 false (fun y x => spinLift (Ω y x) r t) := by
  simp only [spinLift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (SobGerm.sum _ fun a _ => SobGerm.sum _ fun b _ =>
    (hΩ a b).mul_const _).scale _

theorem mass_germ {Ω : E → Axis → Metric3} {S : E → Metric3} (He : MetricGerm s e)
    (hΩ : ∀ i a b, SobGerm (s+1) 1 false (fun y x => Ω y i x a b))
    (hS : ∀ i j, SobGerm (s+1) 1 false (fun y x => S y x i j)) (r t : SpinIndex) :
    SobGerm (s+1) 1 false (fun y x => spinMass (e y) (Ω y) (S y) x r t) := by
  simp only [spinMass, Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  apply SobGerm.sub
  · exact SobGerm.sum _ fun i _ => SobGerm.sum _ fun k _ =>
      (pauli_germ He i r k).down.mul_left (lift_germ (hΩ i) k t)
  · exact ((SobGerm.sum _ fun i _ => hS i i).div_const _).mul_const _

end QG.Geometry
