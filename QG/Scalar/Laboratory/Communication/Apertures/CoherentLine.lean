import QG.Scalar.Geometry.CalibrationNative.NativeCoherentAnalytic
import QG.Boson.Free
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Continue a coherent diagonal along a single complex line. At i
the two inputs are independent because the first argument of the
Gram form is conjugate-linear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Geometry.NativeCoherentAnalytic

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

theorem coherent_line (S : Sectors H) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
    Differentiable ℂ (fun z : ℂ => S.expVec (a + z • b)) := by
  let L : ℂ →ₗ[ℂ] Amp := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight b
  have hL (z : ℂ) : Amplitude (L z) := amplitude_smul z hb
  have hC : 0 ≤ normAmp b := Real.sqrt_nonneg _
  have hB (z : ℂ) : normAmp (L z) ≤ normAmp b * ‖z‖ := by
    rw [← ampLp_norm (hL z), show L z = z • b from rfl, ampLp_smul z hb,
      norm_smul, ampLp_norm hb, mul_comm]
  exact differentiableOn_univ.mp
    (analytic_expVec_affine L hL hC hB (S.fock 1) ha).differentiableOn

theorem inner_line {X Y : ℂ → H.E} (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    Differentiable ℂ (fun z : ℂ => ⟪X (conj z), Y z⟫_ℂ) := by
  intro z
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) :=
    Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h he => h (Complex.conjCLE.injective he))
  have hu := ((hX (conj z)).hasDerivAt.tendsto_slope.comp hc).inner (𝕜 := ℂ)
    ((hY z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hv := (tendsto_const_nhds (x := X (conj z))).inner (𝕜 := ℂ)
    (hY z).hasDerivAt.tendsto_slope
  apply HasDerivAt.differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hu.add hv).congr'
  filter_upwards with w
  simp only [Function.comp_apply, slope_def_module, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, map_inv₀, map_sub, starRingEnd_apply, star_star,
    smul_eq_mul]
  ring

theorem line_ext {X Y : ℂ → ℂ} (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y)
    (diag : ∀ t : ℝ, X t = Y t) (z : ℂ) : X z = Y z := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ContinuousWithinAt, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hr).ne')
  exact (hX.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hY.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ 0)
    (ht.frequently (Eventually.of_forall diag).frequently) (mem_univ z)

theorem line_labels {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let a := (1/2 : ℂ) • (f+g)
    let b := (Complex.I / 2) • (f-g)
    Amplitude a ∧ Amplitude b ∧ a + conj Complex.I • b = f ∧ a + Complex.I • b = g := by
  dsimp only
  refine ⟨amplitude_smul _ (amplitude_add hf hg), amplitude_smul _ (amplitude_sub hf hg), ?_, ?_⟩
  · rw [Complex.conj_I, smul_smul, show -Complex.I * (Complex.I / 2) = 1/2 by
      rw [neg_mul, ← mul_div_assoc, ← pow_two, Complex.I_sq]
      ring]
    module
  · rw [smul_smul, show Complex.I * (Complex.I / 2) = -(1/2) by
      rw [← mul_div_assoc, ← pow_two, Complex.I_sq]
      ring]
    module

end QG.Scalar.Measurements.Laboratory
