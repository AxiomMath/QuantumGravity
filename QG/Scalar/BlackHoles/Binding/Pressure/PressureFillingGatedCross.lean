import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSeparatedMultiplier
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedExterior

/-! Filling modes. The separated cross estimate uses the square of the literal projected
Fourier gate from the retained Gram. -/

noncomputable section

open Filter FourierTransform MeasureTheory QG.ScalarModel Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingGatedCross

open PressureFillingSemiclassical (Spatial positiveSymbol positiveSymbol_support
  positiveSymbol_smooth positiveSymbol_compact positiveSymbol_operator)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator
  componentOperator_apply fillingOperators_uniform_norms)
open PressureFillingWeylComposition (HasPositionWeylKernel)
open PressureFillingWeylConjugateMotion (positivePhaseBox conjugateSymbol positionMotion)
open PressureFillingWeylSeparatedMultiplier (weylPosition_motion_multiplier_cross_norm_uniform)
open PressureFillingWeylTraceRemainder (HasMomentumMultiplier fillingTT_gate fillingTT_gate_smooth_compact)
open PressureFillingRetainedSupport (fillingTT_gate_adjoint)
open PressureFillingWeylSharpNorm (fillingScalar_component_apply fillingTT_component_gate_norm_le)
open private componentOperator_norm_of_entry_bounds from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert
open private scalar_component_adjoint from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedExterior

private theorem positiveSymbol_tsupport_box {b α β δ ε : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hδ : 0 < δ) (hε : 0 < ε) :
    tsupport (positiveSymbol b α β δ ε) ⊆ positivePhaseBox (b + 1) (α - 1) (β + 1) (δ / 2) := by
  let S : Set (Space3 × Space3) := {q | ‖q.1‖ ≤ b ∧ α ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ β ∧ δ ≤ ⟪q.1,q.2⟫_ℝ}
  have hS : IsClosed S := (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_le continuous_const continuous_snd.norm).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.inner (𝕜 := ℝ) continuous_snd))))
  have hSupp : Function.support (positiveSymbol b α β δ ε) ⊆ S := by
    intro q hq
    obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := positiveSymbol_support hb hβ hε hq
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩
  intro q hq
  obtain ⟨h₁, h₂, h₃, h₄⟩ := closure_minimal hSupp hS hq
  exact ⟨h₁.trans_lt (by linarith), (by linarith : α - 1 < α).trans_le h₂,
    h₃.trans_lt (by linarith), (half_lt_self hδ).trans_le h₄⟩

/-- Apply one scalar position operator to every component. -/
def diagonal (T : Spatial →L[ℂ] Spatial) : ComponentSpace Component →L[ℂ] ComponentSpace Component :=
  componentOperator (fun i j => if i = j then T else 0)

@[simp] theorem diagonal_apply (T : Spatial →L[ℂ] Spatial) (u : ComponentSpace Component)
    (i : Component) : diagonal T u i = T (u i) := by
  rw [diagonal, componentOperator_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem multiplier_comp {m n : Space3 → ℂ} {K : ℝ} {G H : Spatial →L[ℂ] Spatial}
    (hG : HasMomentumMultiplier m K G) (hH : HasMomentumMultiplier n K H) :
    HasMomentumMultiplier (fun p => m p * n p) K (G.comp H) := by
  intro u
  filter_upwards [hG (H u), hH u] with p h₁ h₂
  change (𝓕 (G (H u)) : Spatial) p = _
  rw [h₁, h₂, mul_assoc]

/-- A uniform all-order cross bound for the original gate square, including
all scalar/TT entries. The two applications of the gate appear on the
same physical Hilbert sum before the transported reflected Weyl operator. -/
theorem filling_gate_square_cross {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (hδ : 0 < δ) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (N : ℕ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ W : FillingOperators b α β δ ε αGate βGate d K,
      ∀ T S : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel (positiveSymbol b α β δ ε) K T →
      HasPositionWeylKernel (conjugateSymbol (positiveSymbol b α β δ ε)) K S →
      ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3), ‖y‖ * (β + 1) ≤ δ / 2 →
        ‖(diagonal T).comp ((componentOperator W.gate).comp ((componentOperator W.gate).comp
          (diagonal ((positionMotion R y).toContinuousLinearMap.comp S))))‖ ≤ C / K ^ N := by
  let a := positiveSymbol b α β δ ε
  have ha : ContDiff ℝ ∞ a := positiveSymbol_smooth ..
  have hca : HasCompactSupport a := positiveSymbol_compact hb hβ hε
  have hs : tsupport a ⊆ positivePhaseBox (b + 1) (α - 1) (β + 1) (δ / 2) :=
    positiveSymbol_tsupport_box hb hβ hδ hε
  have hm (i j : Component) := fillingTT_gate_smooth_compact hαGate hβGate hd i j
  choose B hB hCross using fun i l j : Component =>
    weylPosition_motion_multiplier_cross_norm_uniform N ha hca ha hca
      ((hm i l).1.mul (hm l j).1) ((hm i l).2.mul_right) (half_pos hδ).le hs hs
  let Cij (i j : Component) := ∑ l, B i l j
  let C := Real.sqrt (∑ i, (∑ j, Cij i j) ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, ?_⟩
  intro K hK W T S hT hS R y hy
  let P := (positionMotion R y).toContinuousLinearMap.comp S
  let M (i j : Component) : Spatial →L[ℂ] Spatial :=
    ∑ l, T.comp ((W.gate i l).comp ((W.gate l j).comp P))
  have heq : (diagonal T).comp ((componentOperator W.gate).comp ((componentOperator W.gate).comp
      (diagonal P))) = componentOperator M := by
    ext u : 1
    apply PiLp.ext
    intro i
    simp only [ContinuousLinearMap.comp_apply, diagonal_apply, componentOperator_apply,
      map_sum, M, sum_apply]
    exact Finset.sum_comm
  rw [heq]
  have hEntry (i j : Component) : ‖M i j‖ ≤ Cij i j / K ^ N := by
    apply (norm_sum_le _ _).trans
    simp only [Cij, Finset.sum_div]
    apply Finset.sum_le_sum
    intro l _
    have hh := hCross i l j R y hy K hK T ((W.gate i l).comp (W.gate l j)) S hT
      (multiplier_comp (W.gate_read i l) (W.gate_read l j)) hS
    simpa only [ContinuousLinearMap.comp_assoc, P] using hh
  apply (componentOperator_norm_of_entry_bounds hEntry).trans_eq
  have he : (∑ i, (∑ j, Cij i j / K ^ N) ^ 2) =
      (∑ i, (∑ j, Cij i j) ^ 2) / (K ^ N) ^ 2 := by
    simp only [← Finset.sum_div, div_pow]
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]


/-- Every retained vector factors through the same outer gate and scalar
Weyl operator, with a uniformly bounded input. The estimate uses the
restriction of the actual Gram and its bounded inverse. -/
theorem filling_retained_factor {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ K > 0, ∀ W : FillingOperators b α β δ ε αGate βGate d K,
      ∀ (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E),
      (∀ x, (D x : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) x) →
      ‖D.symm.toContinuousLinearMap‖ ≤ 2 → ∀ (x : E),
      ∃ T : Spatial →L[ℂ] Spatial, HasPositionWeylKernel (positiveSymbol b α β δ ε) K T ∧
        ∃ w : ComponentSpace Component, ‖w‖ ≤ C * ‖x‖ ∧
          (x : ComponentSpace Component) = componentOperator W.gate (diagonal T w) := by
  obtain ⟨_, _, hOp⟩ := positiveSymbol_operator (α := α) (δ := δ) hb hβ hε
  obtain ⟨M, hM, _, _, hMOp⟩ :=
    fillingOperators_uniform_norms (δ := δ) hb hα hβ hε hαGate hβGate hd
  refine ⟨M * 2, by positivity, ?_⟩
  intro K hK W E D hD hDn x
  obtain ⟨T, _, hT⟩ := hOp K hK
  let G := componentOperator W.gate
  let y := D.symm x
  let w := G (W.sandwich y)
  have hGs : G.adjoint = G := fillingTT_gate_adjoint W
  have hTs := scalar_component_adjoint W hT
  refine ⟨T, hT, w, ?_, ?_⟩
  · have hGnorm : ‖G‖ ≤ 1 := fillingTT_component_gate_norm_le hαGate hβGate hd W.gate_read
    have hy := D.symm.toContinuousLinearMap.le_of_opNorm_le hDn x
    exact (G.le_of_opNorm_le hGnorm (W.sandwich y)).trans (by
      rw [one_mul]
      exact (W.sandwich.le_of_opNorm_le (hMOp K hK W).1 y).trans
        ((mul_le_mul_of_nonneg_left hy hM).trans_eq (by ring)))
  have hDiag : componentOperator W.ungated w = diagonal T w := by
    apply PiLp.ext
    intro i
    rw [diagonal_apply, fillingScalar_component_apply W hT]
  calc
    _ = (D y : ComponentSpace Component) := by rw [ContinuousLinearEquiv.apply_symm_apply]
    _ = (W.sandwich.adjoint.comp W.sandwich) y := hD y
    _ = G (componentOperator W.ungated w) := by
      change (G.comp ((componentOperator W.ungated).comp G)).adjoint (W.sandwich y) = _
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hGs, hTs, w]
    _ = _ := congrArg G hDiag

end QG.Scalar.Binding.PressureFillingGatedCross
