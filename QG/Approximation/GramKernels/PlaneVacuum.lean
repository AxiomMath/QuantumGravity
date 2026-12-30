import QG.Approximation.GramKernels.ResultantExchange
import QG.Approximation.GramKernels.Resultant
import QG.Approximation.GramKernels.TwistedIntegral

/-! The vacuum matrix coefficient on the full multiplicity of the active Gaussian range. The unknown normalization cancels at zero. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {h : ℝ} {H : Hilbert} {D : Dynamics H h} {x y : H.E}
    {p : ℕ} {V : ActivePlane}

namespace ActivePlane

variable (V D)

theorem average_split (hc : ∀ x, Continuous fun z => pushLabel D z x)
    (x y : H.E) (w : PhaseSpace V.dim) :
    ⟪V.average D x,V.jump D w (V.average D y)⟫_ℂ =
      ∫ r, ∫ a, V.bracket D x y w a (a-w+r) := by
  rw [← integral_resultant (V.bracket_int D hc x y w),average,average,
    inner_integral_first (H := H) (V.packet_int D hc x)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  let U := (V.jump D w).toLinearIsometry.toContinuousLinearMap
  change ⟪_, U _⟫_ℂ = _
  rw [← U.integral_comp_comm (V.packet_int D hc y),
    ← integral_inner (U.integrable_comp (V.packet_int D hc y))]
  rfl

theorem average_factor (hs : D.S.sigma = sigma)
    (hc : ∀ x, Continuous fun z => pushLabel D z x)
    (x y : H.E) (w : PhaseSpace V.dim) :
    ⟪V.average D x,V.jump D w (V.average D y)⟫_ℂ =
      (weightG h w : ℂ) * ∫ r, (weightG h r : ℂ) * gVolume h V.dim * ⟪x,V.jump D r y⟫_ℂ := by
  rw [V.average_split D hc,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp_rw [V.resultant D hs,integral_mul_const,twisted_integral D.S.hbar_pos,mul_assoc]

theorem vacuum (hs : D.S.sigma = sigma)
    (hc : ∀ x, Continuous fun z => pushLabel D z x)
    (h₀ : ∀ x, pushLabel D 0 x = x)
    (x y : H.E) (w : PhaseSpace V.dim) :
    ⟪V.average D x,V.jump D w (V.average D y)⟫_ℂ =
      (weightG h w : ℂ) * ⟪V.average D x,V.average D y⟫_ℂ := by
  have ht := V.average_factor D hs hc x y 0
  have hj : V.jump D 0 (V.average D y) = V.average D y := by rw [jump,map_zero,h₀]
  rw [hj] at ht
  simp only [weightG,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul] at ht
  rw [V.average_factor D hs hc,ht]
  rfl

end ActivePlane
end QG.Approximation
