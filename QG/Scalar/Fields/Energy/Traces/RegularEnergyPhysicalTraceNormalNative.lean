import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearFit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Identification with the installed stage's tapered free Hessian. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule units e₀)
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {s : Schedule} {j : ℕ}

private def nativeWeight (S : Stage s j) (k : Space3) : ℝ :=
  Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖

private theorem nativeWeight_measurable (S : Stage s j) : Measurable (nativeWeight S) := by
  have ht : Continuous S.taper := by
    have ht' : Continuous (fun t => 1 - (1 - S.taper t)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using ht'
  exact (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul measurable_norm)).mul (ht.measurable.comp measurable_norm)

private theorem nativeWeight_bound (S : Stage s j) (k : Space3) :
    |nativeWeight S k| ≤ Real.sqrt (units.hbar * s.band j) := by
  by_cases hk : s.band j ≤ ‖k‖
  · have hzero : S.taper ‖k‖ = 0 := by linarith [S.taperStep.2.2.2.2 _ hk]
    simp only [nativeWeight, hzero, mul_zero, abs_zero]
    exact Real.sqrt_nonneg _
  · obtain ⟨h₀, h₁⟩ := taper_interval S ‖k‖
    rw [nativeWeight, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h₀)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) h₁).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_ge hk) units.quantum.le))

/-- The actual stage weight with the physical `hbar` convention. -/
def normalTraceNativeWeight (S : Stage s j) : screenSpace →L[ℝ] screenSpace :=
  normalTraceWeight (nativeWeight_measurable S) (Real.sqrt_nonneg _) (nativeWeight_bound S)

theorem normalTrace_native_weight_bound (S : Stage s j) (x : screenSpace) :
    ‖normalTraceNativeWeight S x‖ ≤ Real.sqrt (units.hbar * s.band j) * ‖x‖ :=
  normalTrace_weight_bound (nativeWeight_measurable S) _ (nativeWeight_bound S) x

theorem normalTrace_native_energy (S : Stage s j) (x : screenSpace) :
    regularEnergyNativeFree S (frameRep x) = ‖normalTraceNativeWeight S x‖ ^ 2 := by
  have hEq : weightAmp (nativeWeight S) (frameRep x) =
      toEnergy units (weightedAmp (frameRep x) (fun k => S.taper ‖k‖)) := by
    funext k a
    simp [weightAmp, nativeWeight, toEnergy, weightedAmp, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  have he : frameRep (normalTraceNativeWeight S x) =ᵐ[volume]
      toEnergy units (weightedAmp (frameRep x) (fun k => S.taper ‖k‖)) :=
    (normalTrace_weight_rep (nativeWeight_measurable S) (Real.sqrt_nonneg _)
      (nativeWeight_bound S) x).trans (Filter.EventuallyEq.of_eq hEq)
  have hnorm : normAmp (frameRep (normalTraceNativeWeight S x)) =
      ‖normalTraceNativeWeight S x‖ :=
    (ampLp_norm (screen_valid _)).symm.trans (congrArg norm (screen_rep _))
  exact (congrArg (fun p : ℂ => Real.sqrt p.re ^ 2)
    (realFrame_pair_congr he he).symm).trans (congrArg (· ^ 2) hnorm)

private theorem quadratic_hessian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : H →L[ℝ] H) (x u v : H) :
    fderiv ℝ (fderiv ℝ (fun z => ‖W z‖ ^ 2)) x u v = 2 * ⟪W u, W v⟫_ℝ := by
  let Hf : H →L[ℝ] H →L[ℝ] ℝ := 2 • (innerSL ℝ).bilinearComp W W
  have h (z : H) : fderiv ℝ (fun z => ‖W z‖ ^ 2) z = Hf z :=
    (W.hasFDerivAt.norm_sq (x := z)).fderiv
  rw [show fderiv ℝ (fun z => ‖W z‖ ^ 2) = Hf from funext h, Hf.fderiv]
  simp only [Hf, two_nsmul, add_apply, bilinearComp_apply, innerSL_apply_apply, two_mul]

/-- The ordinary free Hessian in the actual stage chart is (2 W^* W)
in the two screened real slots. -/
theorem normalTrace_native_hessian (S : Stage s j) (x u v : screenSpace) :
    fderiv ℝ (fderiv ℝ (fun z : screenSpace => regularEnergyNativeFree S (frameRep z))) x u v =
      2 * ⟪normalTraceNativeWeight S u, normalTraceNativeWeight S v⟫_ℝ := by
  let E (z : screenSpace) := regularEnergyNativeFree S (frameRep z)
  let Q (z : screenSpace) := ‖normalTraceNativeWeight S z‖ ^ 2
  calc
    fderiv ℝ (fderiv ℝ E) x u v = fderiv ℝ (fderiv ℝ Q) x u v :=
      congrArg (fun f : screenSpace → ℝ => fderiv ℝ (fderiv ℝ f) x u v)
        (funext (normalTrace_native_energy S))
    _ = _ := quadratic_hessian (normalTraceNativeWeight S) x u v

end QG.Scalar.Fields
