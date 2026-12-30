import QG.Approximation.GramKernels.TwistedGaussian
import QG.Approximation.GramKernels.PlaneMoves

/-! At a fixed resultant, all dependence on the first variable is scalar. Collect the phase before exchanging the integrations. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {h : ℝ} {H : Hilbert} {D : Dynamics H h} {x y : H.E}
    {p : ℕ} {V : ActivePlane}

namespace ActivePlane

variable (V D)

def bracket (x y : H.E) (w a b : PhaseSpace V.dim) :=
  ⟪V.packet D x a,V.jump D w (V.packet D y b)⟫_ℂ

theorem bracket_int (hc : ∀ x, Continuous fun z => pushLabel D z x)
    (x y : H.E) (w : PhaseSpace V.dim) :
    Integrable (Function.uncurry (V.bracket D x y w)) (volume.prod volume) := by
  apply ((V.packet_int D hc x).norm.mul_prod (V.packet_int D hc y).norm).mono'
  · have h₁ := (V.packet_cont D hc x).comp
      (continuous_fst (Y := PhaseSpace V.dim))
    have h₂ := (V.jump D w).continuous.comp ((V.packet_cont D hc y).comp
      (continuous_snd (X := PhaseSpace V.dim)))
    exact (h₁.inner (𝕜 := ℂ) h₂).aestronglyMeasurable
  filter_upwards with z
  exact (norm_inner_le_norm _ _).trans_eq (congrArg _ ((V.jump D w).norm_map _))

theorem resultant (hs : D.S.sigma = sigma) (x y : H.E) (w r a : PhaseSpace V.dim) :
    V.bracket D x y w a (a-w+r) =
      twisted h w r a * ⟪x,V.jump D r y⟫_ℂ := by
  rw [bracket,packet,packet,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    V.undo_jump,V.weyl D hs w,map_smul,V.weyl D hs,
    show -a+(w+(a-w+r)) = r by abel,inner_smul_right,inner_smul_right,twisted]
  have hp : phase h ⟪quarter w,a-w+r⟫_ℝ * phase h ⟪quarter (-a),w+(a-w+r)⟫_ℝ =
      phase h (⟪quarter (w+r),a⟫_ℝ + ⟪quarter w,r⟫_ℝ) := by
    rw [show w+(a-w+r) = a+r by abel,map_neg,inner_neg_left,
      inner_add_right,inner_sub_right,inner_add_right,quarter_diag,quarter_diag,
      map_add,inner_add_left,quarter_skew a r,phase_temp,phase_temp,phase_temp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← hp]
  ring

end ActivePlane
end QG.Approximation
