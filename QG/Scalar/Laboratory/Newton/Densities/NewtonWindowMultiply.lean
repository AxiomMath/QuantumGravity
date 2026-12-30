import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Multiplication by a bounded continuous window on a fixed Fourier column. -/

noncomputable section

open Filter MeasureTheory
open scoped BoundedContinuousFunction

namespace QG.Scalar.Laboratory

open ScalarModel Fields

set_option autoImplicit false

private theorem window_symbol_bound (f : Space3 →ᵇ ℝ) (p : Space3) :
    ‖(f p : ℂ)‖ ≤ ‖f‖ :=
  (Complex.norm_real _).trans_le (BoundedContinuousFunction.norm_coe_le_norm f p)

private def windowMultiplier (f : Space3 →ᵇ ℝ) : WaveFourierL2 →L[ℂ] WaveFourierL2 :=
  waveL2Multiplier (Complex.continuous_ofReal.measurable.comp f.continuous.measurable)
    (window_symbol_bound f)

private theorem windowMultiplier_ae (f : Space3 →ᵇ ℝ) (v : WaveFourierL2) :
    ⇑(windowMultiplier f v) =ᵐ[volume] fun p => (f p : ℂ) * v p :=
  waveL2Multiplier_ae _ _ v

/-- At fixed L² input the multiplier depends continuously and linearly on
the real window in its supremum norm. -/
def newtonWindowMultiply (v : WaveFourierL2) : (Space3 →ᵇ ℝ) →L[ℝ] WaveFourierL2 := by
  let L : (Space3 →ᵇ ℝ) →ₗ[ℝ] WaveFourierL2 :=
    { toFun := fun f => windowMultiplier f v
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [windowMultiplier_ae (f + g) v, windowMultiplier_ae f v,
          windowMultiplier_ae g v, Lp.coeFn_add (windowMultiplier f v) (windowMultiplier g v)]
          with p hfg hf hg hadd
        simp only [hfg, hadd, Pi.add_apply, hf, hg, BoundedContinuousFunction.add_apply,
          Complex.ofReal_add, add_mul]
      map_smul' := fun t f => by
        apply Lp.ext
        filter_upwards [windowMultiplier_ae (t • f) v, windowMultiplier_ae f v,
          Lp.coeFn_smul t (windowMultiplier f v)] with p htf hf hsmul
        simp only [RingHom.id_apply, htf, hsmul, Pi.smul_apply, hf,
          BoundedContinuousFunction.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.real_smul, mul_assoc] }
  refine L.mkContinuous ‖v‖ fun f => ?_
  change ‖windowMultiplier f v‖ ≤ ‖v‖ * ‖f‖
  have hf : ‖windowMultiplier f‖ ≤ ‖f‖ := waveL2Multiplier_norm _ _
  exact ((windowMultiplier f).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right hf (norm_nonneg v)).trans_eq (mul_comm _ _))

theorem newtonWindowMultiply_ae (v : WaveFourierL2) (f : Space3 →ᵇ ℝ) :
    ⇑(newtonWindowMultiply v f) =ᵐ[volume] fun p => (f p : ℂ) * v p :=
  windowMultiplier_ae f v

end QG.Scalar.Laboratory
