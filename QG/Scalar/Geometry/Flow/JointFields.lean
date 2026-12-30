import QG.Scalar.Geometry.Flow.JointOrbit
import QG.Scalar.Geometry.Flow.CutFlowMultiplier
import QG.Scalar.Geometry.Dirichlet.PositionOrbit

/-! Joint time-space smoothness of translation orbits in weighted Fourier
coordinates, using an extra finite number of weights for each order. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private def symbolMul (w : FourierSymbol) : Phase →L[ℝ] Phase :=
  mulPhase w.continuous.measurable w.norm_coe_le_norm

private theorem symbolMul_ae (w : FourierSymbol) (p : Phase) (i : Component) :
    ⇑(symbolMul w p i) =ᵐ[volume] fun k => w k * p i k :=
  mulPhase_ae _ _ _ _

private def symbolOperator : FourierSymbol →L[ℝ] (Phase →L[ℝ] Phase) :=
  ({ toFun := symbolMul
     map_add' := fun a b => by
       apply ContinuousLinearMap.ext
       intro p
       funext i
       apply Lp.ext
       change ⇑(symbolMul (a + b) p i) =ᵐ[volume] ⇑(symbolMul a p i + symbolMul b p i)
       filter_upwards [symbolMul_ae (a + b) p i, symbolMul_ae a p i, symbolMul_ae b p i,
         Lp.coeFn_add (symbolMul a p i) (symbolMul b p i)] with k hab ha hb hs
       simp only [hab, hs, Pi.add_apply, ha, hb, BoundedContinuousFunction.coe_add, add_mul]
     map_smul' := fun t a => by
       apply ContinuousLinearMap.ext
       intro p
       funext i
       apply Lp.ext
       change ⇑(symbolMul (t • a) p i) =ᵐ[volume] ⇑(t • symbolMul a p i)
       filter_upwards [symbolMul_ae (t • a) p i, symbolMul_ae a p i,
         Lp.coeFn_smul t (symbolMul a p i)] with k hta ha hs
       simp only [hta, hs, Pi.smul_apply, ha, BoundedContinuousFunction.coe_smul, Complex.real_smul,
         mul_assoc] } : FourierSymbol →ₗ[ℝ] (Phase →L[ℝ] Phase)).mkContinuous 1
    (fun w => by
      change ‖symbolMul w‖ ≤ 1 * ‖w‖
      rw [one_mul]
      exact mulPhase_opNorm w.continuous.measurable w.norm_coe_le_norm)

private theorem bracket_one_le (k : Space3) : 1 ≤ bracket k :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem bracket_pos (k : Space3) : 0 < bracket k := zero_lt_one.trans_le (bracket_one_le k)

private def decaySymbol (l : ℕ) : FourierSymbol :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun k : Space3 => ((bracket k ^ l)⁻¹ : ℝ))
    (Complex.continuous_ofReal.comp
      ((show Continuous (fun k : Space3 => bracket k ^ l) by unfold bracket; fun_prop).inv₀
        (fun k => pow_ne_zero _ (bracket_pos k).ne'))) 1 (fun k => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (bracket_pos k).le _))]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_one_le k)))

private theorem decaySymbol_apply (l : ℕ) (k : Space3) :
    decaySymbol l k = ((bracket k ^ l)⁻¹ : ℝ) := rfl

private theorem decaySymbol_moment (l j : ℕ) (hj : j ≤ l) (k : Space3) :
    ‖k‖ ^ j * ‖decaySymbol l k‖ ≤ 1 := by
  have hk : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
  rw [decaySymbol_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (bracket_pos k).le _)), ← div_eq_mul_inv,
    div_le_one (pow_pos (bracket_pos k) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hk j).trans (pow_le_pow_right₀ (bracket_one_le k) hj)

private theorem coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

private theorem coordinates_joint_translate (m l : ℕ) {y : Amp} (hy : X (m + l) y) (x : Space3) :
    coordinates m (DS.translate x y) =
      symbolOperator (modulateSymbol (decaySymbol l) (-x)) (coordinates (m + l) y) := by
  have hm := (lower_X (Nat.le_add_right m l) hy).1
  have hx := X_translate hm x
  funext i
  apply Lp.ext
  change ⇑(coordinates m (DS.translate x y) i) =ᵐ[volume]
    ⇑(symbolMul (modulateSymbol (decaySymbol l) (-x)) (coordinates (m + l) y) i)
  filter_upwards [coordinates_ae hx i, coordinates_ae hy i,
    symbolMul_ae (modulateSymbol (decaySymbol l) (-x)) (coordinates (m + l) y) i] with k hk hyk hs
  rw [hk, hs, hyk, modulateSymbol_apply, decaySymbol_apply]
  simp only [xWeight, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    inner_neg_right, pow_add, Complex.ofReal_mul, Complex.ofReal_inv]
  have hne : ((bracket k ^ l : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero l (bracket_pos k).ne')
  field_simp

/-- A smooth time family in all weighted coordinates has jointly smooth
translated coordinates at any fixed weight. -/
theorem contDiffOn_joint_translate {I : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ t ∈ I, SmoothEnergy (f t)) (hz : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I)
    (m : ℕ) : ContDiffOn ℝ ∞ (fun p : Four => coordinates m (DS.translate p.2 (f p.1))) (I ×ˢ univ) := by
  apply contDiffOn_infty.mpr
  intro n
  let l := n + 2
  have hmod : ContDiff ℝ n (modulateSymbol (decaySymbol l)) :=
    modulateSymbol_contDiff n _ (fun j hj => ⟨1, zero_le_one, decaySymbol_moment l j hj⟩)
  have hleft : ContDiff ℝ n (fun p : Four => symbolOperator (modulateSymbol (decaySymbol l) (-p.2))) :=
    symbolOperator.contDiff.comp (hmod.comp contDiff_snd.neg)
  have hright : ContDiffOn ℝ n (fun p : Four => coordinates (m + l) (f p.1)) (I ×ˢ univ) :=
    ((hz (m + l)).of_le (by simp)).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact (hleft.contDiffOn.clm_apply hright).congr (fun p hp =>
    coordinates_joint_translate m l (hf p.1 hp.1 (m + l)) p.2)

end QG.Scalar.Geometry.Dirichlet
