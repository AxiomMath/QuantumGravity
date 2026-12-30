import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGapFlightPhase
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation
import QG.Scalar.Fields.Occupation.OccupiedCreationReadback

/-! Contracting the three nonzero Cartesian blocks of the registered
vertex. The two projected tensor outputs are tested against the actual
screened daughter fibres. -/

noncomputable section
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Boson.TensorTests Fields
open private fibreVertex screenedVertex screenedVertex_expand fibreVertex_first_eq
  fibreVertex_second_eq from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation
open private screen_sum_left from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private screen_conj from QG.Scalar.Fields.Occupation.OccupiedCreationReadback

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

private def pulseTensorBlock (c : Constants) (p : Space3 × Space3) (u v w : Fibre) : ℂ :=
  ∑ x : Axis × Axis, ∑ y : Axis × Axis, u (tt x.1 x.2) * v (tt y.1 y.2) *
    ∑ z : Axis × Axis, relativeEntry_wickShell_physicalVertex c (tt x.1 x.2) (tt y.1 y.2)
      (tt z.1 z.2) (wickVertexPlane p) * w (tt z.1 z.2)

private def pulseScalarIncident (c : Constants) (p : Space3 × Space3) (u v w : Fibre) : ℂ :=
  ∑ x : Axis × Axis, u (tt x.1 x.2) * v sc *
    (relativeEntry_wickShell_physicalVertex c (tt x.1 x.2) sc sc (wickVertexPlane p) * w sc)

private def pulseTensorIncident (c : Constants) (p : Space3 × Space3) (u v w : Fibre) : ℂ :=
  u sc * v sc * ∑ z : Axis × Axis, relativeEntry_wickShell_physicalVertex c sc sc
    (tt z.1 z.2) (wickVertexPlane p) * w (tt z.1 z.2)

private theorem pulseGapVertex_blocks (c : Constants) (f : Amp) (p : Space3 × Space3) :
    let u := fun i => conj (f p.1 i)
    let v := fun i => conj (f p.2 i)
    let w := f (p.1+p.2)
    pulseGapVertex c f p =
      pulseTensorBlock c p u v w + pulseScalarIncident c p u v w + pulseTensorIncident c p u v w := by
  intro u v w
  rw [pulseGapVertex,← Equiv.sum_comp (finTwoArrowEquiv Component).symm,Fintype.sum_prod_type]
  change (∑ a : Component, ∑ b : Component,
    conj (f p.1 a * f p.2 b) * ∑ j, relativeEntry_wickShell_physicalVertex c a b j
      (wickVertexPlane p) * f (p.1+p.2) j) = _
  simp only [map_mul, Fintype.sum_sum_type, Fintype.sum_unique, pulseTensorBlock,
    pulseScalarIncident, pulseTensorIncident, u,v,w, tt,sc, relativeEntry_wickShell_physicalVertex,
    relativeEntry_wickShell_vertex, wickVertexPhysicalNumerator, smul_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib,add_assoc]

private theorem pulseTensorBlock_expand (c : Constants) (p : Space3 × Space3) (u v w : Fibre) :
    pulseTensorBlock c p u v w = (c.hbar : ℂ) * ∑ a, ∑ b, u a * v b * screenedVertex c p a b w := by
  have h₁ (b : Component) : screenedVertex c p sc b w = 0 := by
    simp [screenedVertex_expand,rareReturn_tensorTensorScreened,sc,tt,screenCoordinate]
  have h₂ (a : Component) : screenedVertex c p a sc w = 0 := by
    simp [screenedVertex_expand,rareReturn_tensorTensorScreened,sc,tt,screenCoordinate]
  have hs (d : Unit) : Sum.inr (α := Axis × Axis) d = sc := rfl
  simp only [Fintype.sum_sum_type,hs,h₁,h₂,mul_zero,
    Finset.sum_const_zero,add_zero,pulseTensorBlock,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change _ =
    (c.hbar : ℂ) * (u (tt x.1 x.2) * v (tt y.1 y.2) *
      screenedVertex c p (tt x.1 x.2) (tt y.1 y.2) w)
  rw [screenedVertex_expand,Fintype.sum_prod_type]
  simp only [relativeEntry_wickShell_physicalTensor_plane,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem pulseTensorBlock_contract (c : Constants) (p : Space3 × Space3)
    (h₀ : p.1 ≠ 0) (h₁ : p.2 ≠ 0) {u v : Fibre} (hu : Screen p.1 u) (hv : Screen p.2 v)
    (w : Fibre) :
    pulseTensorBlock c p u v w = (c.hbar : ℂ) * fibreVertex c p ![u,v,w] := by
  have hU : (∑ a, u a • screenCoordinate a p.1) = u := funext fun a => screen_sum_left h₀ hu a
  have hV : (∑ b, v b • screenCoordinate b p.2) = v := funext fun b => screen_sum_left h₁ hv b
  rw [pulseTensorBlock_expand]
  apply congrArg ((c.hbar : ℂ) * ·)
  conv_rhs => rw [← fibreVertex_first_eq,← hU,map_sum]
  simp only [map_smul,fibreVertex_first_eq,smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← fibreVertex_second_eq,← hV,map_sum]
  simp only [map_smul,fibreVertex_second_eq,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rfl

theorem pulseGapVertex_screened (c : Constants) (f : Amp) (p : Space3 × Space3)
    (h₀ : p.1 ≠ 0) (h₁ : p.2 ≠ 0) (hf : ∀ k, Screen k (f k)) :
    let u := fun i => conj (f p.1 i)
    let v := fun i => conj (f p.2 i)
    let w := f (p.1+p.2)
    pulseGapVertex c f p =
      (c.hbar : ℂ) * fibreVertex c p ![u,v,w] +
      pulseScalarIncident c p u v w + pulseTensorIncident c p u v w := by
  intro u v w
  rw [pulseGapVertex_blocks, pulseTensorBlock_contract c p h₀ h₁
    (screen_conj (hf _)) (screen_conj (hf _))]

end QG.Scalar.Dynamics.Radiation
