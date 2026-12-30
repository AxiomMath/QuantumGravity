import QG.Approximation.FiniteNets.StagePlane

/-! Real symplectic coordinates on the active plane, with Euclidean volume on the two slots together. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

abbrev PhaseSpace (n : ℕ) := WithLp 2 (Coord n × Coord n)

variable {n : ℕ}

def quarter : PhaseSpace n →ₗ[ℝ] PhaseSpace n where
  toFun x := WithLp.toLp 2 (-x.snd,x.fst)
  map_add' := fun x y => congrArg (WithLp.toLp 2) (Prod.ext (neg_add x.snd y.snd) rfl)
  map_smul' := fun a x => congrArg (WithLp.toLp 2) (Prod.ext (smul_neg a x.snd).symm rfl)

theorem quarter_sq (x : PhaseSpace n) : quarter (quarter x) = -x := by
  change WithLp.toLp 2 (-x.ofLp.1,-x.ofLp.2) = _
  rfl

theorem quarter_skew (x y : PhaseSpace n) : ⟪quarter x,y⟫_ℝ = -⟪quarter y,x⟫_ℝ := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪-x.snd,y.fst⟫_ℝ + ⟪x.fst,y.snd⟫_ℝ = -(⟪-y.snd,x.fst⟫_ℝ + ⟪y.fst,x.snd⟫_ℝ)
  rw [inner_neg_left,inner_neg_left,real_inner_comm x.snd,real_inner_comm x.fst]
  ring

@[simp] theorem quarter_diag (x : PhaseSpace n) : ⟪quarter x,x⟫_ℝ = 0 := by
  linarith [quarter_skew x x]

@[simp] theorem quarter_norm (x : PhaseSpace n) : ‖quarter x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,quarter_skew,quarter_sq,
    inner_neg_left,neg_neg]

namespace ActivePlane

variable (V : ActivePlane)

def label : PhaseSpace V.dim →L[ℝ] Label :=
  V.write.prodMap V.write |>.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def point (z : Label) : PhaseSpace V.dim := WithLp.toLp 2 (V.read z.1,V.read z.2)

theorem label_point (z : Label) : V.label (V.point z) = V.pr z := rfl

theorem label_skew (x y : PhaseSpace V.dim) :
    sigma (V.label x) (V.label y) = ⟪quarter x,y⟫_ℝ := by
  change flat (V.write x.fst) (V.write y.snd) - flat (V.write x.snd) (V.write y.fst) = _
  rw [flat_eq_inner,flat_eq_inner,V.isometry,V.isometry,WithLp.prod_inner_apply]
  change _ = ⟪-x.snd,y.fst⟫_ℝ + ⟪x.fst,y.snd⟫_ℝ
  rw [inner_neg_left,sub_eq_add_neg,add_comm]

theorem label_norm (x : PhaseSpace V.dim) :
    flat (V.label x).1 (V.label x).1 + flat (V.label x).2 (V.label x).2 = ‖x‖^2 := by
  change flat (V.write x.fst) (V.write x.fst) + flat (V.write x.snd) (V.write x.snd) = _
  rw [flat_eq_inner,flat_eq_inner,V.isometry,V.isometry,← real_inner_self_eq_norm_sq]
  rfl

end ActivePlane
end QG.Approximation
