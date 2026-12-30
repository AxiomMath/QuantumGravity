import QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets
import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetSmoothing
import QG.Scalar.Geometry.MassVariation.MassRayDirichletEvaluation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! Recover the ordered Dirichlet completion from a translation orbit of
the original order-zero weak solution. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

open private scalarOrderZeroShift scalarOrderZeroShift_test from
  QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
open private firstOrderIndex scalarOrderZeroShift_zero from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets

def scalarGradientOrbit (u : ScalarCompletion 0) (x : Space3) : TensorL2 :=
  scalarZeroGradient (scalarOrderZeroShift x u)

private theorem scalarGradientOrbit_dist (x : Space3) (u v : ScalarCompletion 0) :
    dist (scalarGradientOrbit u x) (scalarGradientOrbit v x) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖scalarZeroGradient (scalarOrderZeroShift x u) -
    scalarZeroGradient (scalarOrderZeroShift x v)‖ ≤ ‖u - v‖
  rw [← map_sub, ← map_sub]
  exact (scalarZeroGradient_bound _).trans_eq ((scalarOrderZeroShift x).norm_map _)

private theorem scalarGradientOrbit_continuous (u : ScalarCompletion 0) : Continuous (scalarGradientOrbit u) := by
  apply continuous_of_uniform_approx_of_continuous
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hs
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (dense_scalar 0) u ε hε
  exact ⟨scalarGradientOrbit (includeScalar 0 f),
    (scalarZeroGradient_test_shift_contDiff f 0).continuous, fun x =>
      hsub ((scalarGradientOrbit_dist x _ _).trans_lt hf)⟩

private theorem integrable_scalarGradientOrbit_smul {k : Function3}
    (hk : Continuous k) (hc : HasCompactSupport k) (u : ScalarCompletion 0) :
    Integrable (fun x => k x • scalarGradientOrbit u x) :=
  (hk.smul (scalarGradientOrbit_continuous u)).integrable_of_hasCompactSupport hc.smul_right

private def smoothGradient (k : Function3) (u : ScalarCompletion 0) : TensorL2 :=
  ∫ x, k x • scalarGradientOrbit u x

private theorem smoothGradient_continuous {k : Function3} (hk : Continuous k)
    (hc : HasCompactSupport k) : Continuous (smoothGradient k) := by
  let A : ScalarCompletion 0 →ₗ[ℝ] TensorL2 :=
    { toFun := smoothGradient k
      map_add' u v := by
        simp only [smoothGradient, scalarGradientOrbit, map_add, smul_add]
        exact integral_add (integrable_scalarGradientOrbit_smul hk hc u)
          (integrable_scalarGradientOrbit_smul hk hc v)
      map_smul' c u := by
        simp only [smoothGradient, scalarGradientOrbit, map_smul, RingHom.id_apply]
        simp_rw [smul_comm (k _) c, integral_smul] }
  let B := A.mkContinuous (∫ x, ‖k x‖) fun u => by
    change ‖smoothGradient k u‖ ≤ (∫ x, ‖k x‖) * ‖u‖
    unfold smoothGradient
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le
      ((hk.norm.integrable_of_hasCompactSupport hc.norm).mul_const ‖u‖)
    filter_upwards with x
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (scalarZeroGradient_bound _).trans_eq ((scalarOrderZeroShift x).norm_map _)
  exact B.continuous

private def smoothedJets (s : ℕ) (k : Function3) (u : ScalarCompletion 0) : Jets s :=
  WithLp.toLp 2 fun a =>
    let l := List.ofFn a.2
    (-1 : ℝ) ^ l.length • smoothGradient (spatialDerivative k l.reverse) u

private theorem smoothedJets_continuous (s : ℕ) {k : Function3}
    (hk : ∀ n : ℕ, ContDiff ℝ n k) (hc : HasCompactSupport k) :
    Continuous (smoothedJets s k) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro a
  change Continuous (fun u => (-1 : ℝ) ^ (List.ofFn a.2).length •
    smoothGradient (spatialDerivative k (List.ofFn a.2).reverse) u)
  exact (smoothGradient_continuous (spatialDifferentialWord_smooth hk _ 0).continuous
    (spatialDerivative_hasCompactSupport hc _)).const_smul ((-1 : ℝ) ^ (List.ofFn a.2).length)

private theorem includeScalar_shift_continuous (s : ℕ) (f : Test) :
    Continuous (fun x : Space3 => includeScalar s (shiftTest x f)) := by
  apply continuous_induced_rng.mpr
  change Continuous ((WithLp.toLp 2) ∘ fun x : Space3 =>
    fun a : Orders s => scalarGradient (testDerivatives (List.ofFn a.2) (shiftTest x f)))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro a
  rw [← scalarZeroGradient_test_shift_word]
  exact (spatialDifferentialWord_smooth (scalarZeroGradient_test_shift_contDiff f) _ 0).continuous

private theorem smoothedJets_mem (s : ℕ) {k : Function3} (hk : ∀ n : ℕ, ContDiff ℝ n k)
    (hc : HasCompactSupport k) (u : ScalarCompletion 0) : smoothedJets s k u ∈ scalarSpace s := by
  refine (dense_scalar 0).induction_on u
    ((Submodule.isClosed_topologicalClosure _).preimage (smoothedJets_continuous s hk hc)) ?_
  intro f
  let F (x : Space3) := k x • includeScalar s (shiftTest x f)
  have hF : Integrable F :=
    ((hk 0).continuous.smul (includeScalar_shift_continuous s f)).integrable_of_hasCompactSupport
      hc.smul_right
  have he : smoothedJets s k (includeScalar 0 f) = (scalarSpace s).subtypeL (∫ x, F x) := by
    apply PiLp.ext
    intro a
    let P := PiLp.proj 2 (fun _ : Orders s => TensorL2) (𝕜 := ℝ) a ∘L (scalarSpace s).subtypeL
    change (-1 : ℝ) ^ (List.ofFn a.2).length •
      (∫ x, spatialDerivative k (List.ofFn a.2).reverse x • scalarGradientOrbit (includeScalar 0 f) x) =
        P (∫ x, F x)
    unfold scalarGradientOrbit
    rw [← P.integral_comp_comm hF, ← integral_smul_spatialDifferentialWord hk hc
      (List.ofFn a.2) (scalarZeroGradient_test_shift_contDiff f _)]
    simp only [scalarZeroGradient_test_shift_word]
    apply integral_congr_ae
    filter_upwards with x
    exact (P.map_smul (k x) (includeScalar s (shiftTest x f))).symm
  rw [he]
  exact (∫ x, F x).property

private def shrinkingBump (n : ℕ) : ContDiffBump (0 : Space3) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith

private theorem smoothedJets_tendsto {s : ℕ} {u : ScalarCompletion 0}
    (h : ContDiff ℝ s (scalarGradientOrbit u)) :
    Tendsto (fun n => smoothedJets s ((shrinkingBump n).normed volume) u) atTop
      (𝓝 (WithLp.toLp 2 fun a : Orders s => spatialDifferentialWord (scalarGradientOrbit u) (List.ofFn a.2) 0)) := by
  apply ((PiLp.continuous_toLp 2 _).tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro a
  let l := List.ofFn a.2
  have hle : l.length ≤ s := by
    simpa only [l, List.length_ofFn, Nat.lt_succ_iff] using a.1.isLt
  have hl : ContDiff ℝ (↑l.length : ℕ∞ω) (scalarGradientOrbit u) := h.of_le (by exact_mod_cast hle)
  have hcont := (spatialDifferentialWord_contDiff l 0 (by simpa using hl)).continuous
  have hb : Tendsto (fun n => (shrinkingBump n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hlim := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) hb hcont (0 : Space3)
  convert hlim using 1
  funext n
  change (-1 : ℝ) ^ l.length •
    (∫ x, spatialDerivative ((shrinkingBump n).normed volume) l.reverse x • scalarGradientOrbit u x) = _
  rw [← integral_smul_spatialDifferentialWord (fun _ => (shrinkingBump n).contDiff_normed)
    (shrinkingBump n).hasCompactSupport_normed l hl]
  rw [convolution_eq_swap]
  simp only [zero_sub, ContDiffBump.normed_neg, lsmul_apply]

/-- A Cˢ translated weak scalar belongs to the original ordered scalar
Dirichlet completion. All coordinates are its translation derivatives
at zero, including the unchanged weak order-zero gradient. -/
theorem scalar_recover_translation_jets {s : ℕ} {u : ScalarCompletion 0}
    (h : ContDiff ℝ s (fun x => scalarZeroGradient (scalarOrderZeroShift x u))) :
    ∃ v : ScalarCompletion s, dirichletForget (Nat.zero_le s) v = u ∧
      ∀ a : Orders s, v.val a = spatialDifferentialWord (scalarGradientOrbit u) (List.ofFn a.2) 0 := by
  let J : Jets s := WithLp.toLp 2 fun a =>
    spatialDifferentialWord (scalarGradientOrbit u) (List.ofFn a.2) 0
  have hJ : J ∈ scalarSpace s :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (smoothedJets_tendsto h)
      (.of_forall fun n => smoothedJets_mem s (fun _ => (shrinkingBump n).contDiff_normed)
        (shrinkingBump n).hasCompactSupport_normed u)
  refine ⟨⟨J, hJ⟩, scalarZeroGradient_injective ?_, fun _ => rfl⟩
  change J (firstOrderIndex s) = scalarZeroGradient u
  change spatialDifferentialWord (scalarGradientOrbit u) [] 0 = _
  rw [spatialDifferentialWord_nil, scalarGradientOrbit, scalarOrderZeroShift_zero]

end QG.Scalar.Geometry.Dirichlet
