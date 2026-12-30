import QG.Approximation.GramKernels.RotatedShift

/-! A pair of canonically conjugate directions reads a single creation operator, with its exact normalization. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

variable (hh : 0 < h) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

def axisKick (B : Resolution g s) (i : Fin (g+s)) : Label := (0,B.frame i)

theorem kick_projection (i : Fin (g+s)) : B.project (B.frame i) = EuclideanSpace.single i 1 := by
  ext k
  simp [Resolution.project,B.ortho,PiLp.single_apply]

theorem axis_skew (i : Fin (g+s)) (z : Label) :
    B.skew (axisKick B i) z = -B.project z.1 i ∧
    B.skew (phaseTurn (axisKick B i)) z = -B.project z.2 i := by
  simp [axisKick,phaseTurn,Resolution.skew,project_zero,project_neg,
    kick_projection,EuclideanSpace.inner_single_left]

theorem field_position (i : Fin (g+s)) (r : CorePoly (g+s)) :
    fieldPoly h (B.project (axisKick B i).1) (B.project (axisKick B i).2) r =
      (h:ℂ)⁻¹ • polyOp h (.inl i) r := by
  simp [fieldPoly,axisKick,kick_projection,project_zero,PiLp.single_apply,
    apply_ite Complex.ofReal,ite_div,ite_smul]

theorem field_momentum (i : Fin (g+s)) (r : CorePoly (g+s)) :
    fieldPoly h (B.project (phaseTurn (axisKick B i)).1)
        (B.project (phaseTurn (axisKick B i)).2) r = (h:ℂ)⁻¹ • polyOp h (.inr i) r := by
  simp [fieldPoly,axisKick,phaseTurn,kick_projection,project_zero,project_neg,neg_div,LinearMap.sum_apply,
    PiLp.single_apply,apply_ite Complex.ofReal,ite_div,ite_smul]

theorem raise_identity (i : Fin n) (r : CorePoly n) (hh : 0 < h) :
    polyOp h (.inl i) r - Complex.I • polyOp h (.inr i) r =
      (2 * (scale h : ℂ)) • create h i r := by
  rw [q_ladders hh,p_ladders hh,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
  module

theorem raise_graph (m : Occupation (g+s)) (i : Fin (g+s)) :
    ∃ x y : H.E, Graph ((finiteCut hh B U).X (axisKick B i)) (occupationBasis hh U m) x ∧
      Graph ((finiteCut hh B U).X (phaseTurn (axisKick B i))) (occupationBasis hh U m) y ∧
      (h:ℂ) • (x - Complex.I • y) =
        (2 * (scale h:ℂ) * ↑(Real.sqrt (m i+1))) • occupationBasis hh U (m+step i) := by
  rw [occupationBasis_apply,occupationBasis_apply]
  let r := unitPoly hh U m
  have hp := field_core hh B U (axisKick B i) r
  have hq := field_core hh B U (phaseTurn (axisKick B i)) r
  rw [field_position] at hp
  rw [field_momentum] at hq
  refine ⟨_,_,hp,hq,?_⟩
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [map_smul,map_smul,smul_comm Complex.I (h:ℂ)⁻¹,← smul_sub,smul_inv_smul₀ hn,
    ← map_smul,← map_sub,raise_identity i r hh,unitPoly_create,map_smul,map_smul,smul_smul]

end QG.Approximation
