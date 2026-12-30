import QG.Scalar.Fields.Energy.Traces.RegularEnergyLocalization
import QG.Scalar.Geometry.MassVariation.MassRayBoundedComposition
import QG.Scalar.Geometry.Radial.Mesh.RadialStageTube
import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Smoothness of the exact Lebesgue normalizer in the finite coherent
coordinates, using the common spatial tail of the finitely many Fourier rows. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  QG.Scalar.Geometry.DifferenceProof
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private modeVector_pair from QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection
open private pair_translate_tendsto from QG.Scalar.Geometry.Radial.Mesh.RadialStageTube

private def regularEnergyModeRow {f b : Amp} (hf : Amplitude f) (hb : Amplitude b) :
    Space3 →ᵇ ℂ :=
  (⟨⟨_, pair_translate_continuous hf hb⟩, pair_translate_tendsto f b⟩ :
    ZeroAtInftyContinuousMap Space3 ℂ).toBCF

private theorem regularEnergyModeRow_apply {f b : Amp} (hf : Amplitude f) (hb : Amplitude b)
    (y : Space3) : regularEnergyModeRow hf hb y = pairAmp f (DS.translate y b) := rfl

private def regularEnergyModePair (P : DS.Modes) {f : Amp} (hf : Amplitude f) :
    EuclideanSpace ℂ (Fin P.d) →L[ℂ] (Space3 →ᵇ ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ∑ i, z i • regularEnergyModeRow hf (P.valid i)
      map_add' := fun z w => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a z => by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum] }

private theorem regularEnergyModePair_apply (P : DS.Modes) {f : Amp} (hf : Amplitude f)
    (z : EuclideanSpace ℂ (Fin P.d)) (y : Space3) :
    regularEnergyModePair P hf z y = pairAmp f (DS.translate y (P.vector z)) := by
  have hy : DS.translate y (P.vector z) = ∑ i, z i • DS.translate y (P.b i) := by
    funext k p
    simp only [DS.translate, DS.Modes.vector, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hy, pairSumRight _ (fun i _ => amplitude_smul _ (amplitude_translated (P.valid i) y)) hf]
  change (∑ i, z i • regularEnergyModeRow hf (P.valid i)) y = _
  simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
    regularEnergyModeRow_apply, pair_smul_right, smul_eq_mul]

private theorem regularEnergyNormSq_smooth (n : ℕ) : ContDiff ℝ n Complex.normSq := by
  change ContDiff ℝ n (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

variable {ι : Type*} [Fintype ι] (P : DS.Modes) {probe : ι → Amp}
  (hp : ∀ i, Amplitude (probe i))

private def regularEnergyModePower (z : EuclideanSpace ℂ (Fin P.d)) : Space3 →ᵇ ℝ :=
  ∑ i, boundedComposition Complex.normSq (regularEnergyNormSq_smooth 0).continuous
    (regularEnergyModePair P (hp i) z)

private theorem regularEnergyModePower_apply (z : EuclideanSpace ℂ (Fin P.d)) (y : Space3) :
    regularEnergyModePower P hp z y = regularEnergyProbePower probe (DS.translate y (P.vector z)) := by
  simp only [regularEnergyModePower, BoundedContinuousFunction.sum_apply,
    boundedComposition_apply, Complex.normSq_eq_norm_sq, regularEnergyModePair_apply,
    regularEnergyProbePower]

private theorem regularEnergyModePower_smooth (n : ℕ) :
    ContDiff ℝ n (regularEnergyModePower P hp) :=
  ContDiff.sum fun i _ => (boundedComposition_contDiff regularEnergyNormSq_smooth n).comp
    ((regularEnergyModePair P (hp i)).restrictScalars ℝ).contDiff

include hp in
theorem regularEnergyProbePower_contDiff_modes (n : ℕ) :
    ContDiff ℝ n (fun z : EuclideanSpace ℂ (Fin P.d) => regularEnergyProbePower probe (P.vector z)) := by
  have hv := (BoundedContinuousFunction.evalCLM ℝ (0 : Space3) : (Space3 →ᵇ ℝ) →L[ℝ] ℝ).contDiff.comp
    (regularEnergyModePower_smooth P hp n)
  change ContDiff ℝ n (fun z => regularEnergyModePower P hp z (0 : Space3)) at hv
  have hzero (z : Amp) : DS.translate 0 z = z := by
    funext k p
    simp [DS.translate, cis]
  simpa only [regularEnergyModePower_apply, hzero] using hv

private def regularEnergySpatialIntegral (μ : Measure Space3) [IsFiniteMeasure μ] :
    (Space3 →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := fun f g => integral_add (f.integrable μ) (g.integrable μ)
      map_smul' := fun a f => integral_smul a f }
    (μ.real univ) fun f => f.norm_integral_le_mul_norm μ

private theorem regularEnergyModePower_tail (R : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ H : ℝ, ∀ z : EuclideanSpace ℂ (Fin P.d), ‖z‖ ≤ R →
      ∀ y ∉ closedBall (0 : Space3) H, regularEnergyModePower P hp z y ≤ e := by
  let C (i : ι) (y : Space3) := ∑ k, ‖pairAmp (probe i) (DS.translate y (P.b k))‖
  have hC (i : ι) : Tendsto (C i) (cocompact Space3) (𝓝 0) := by
    simpa only [C, norm_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun k _ => (pair_translate_tendsto (probe i) (P.b k)).norm)
  let G (y : Space3) := ∑ i, (R * C i y) ^ 2
  have hG : Tendsto G (cocompact Space3) (𝓝 0) := by
    simpa only [G, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => ((hC i).const_mul R).pow 2)
  obtain ⟨H, hH⟩ := closedBall_compl_subset_of_mem_cocompact
    (hG.eventually (Iio_mem_nhds he)) (0 : Space3)
  refine ⟨H, fun z hz y hy => le_trans ?_ (hH hy).le⟩
  simp only [regularEnergyModePower, BoundedContinuousFunction.sum_apply,
    boundedComposition_apply, Complex.normSq_eq_norm_sq, G]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖(∑ k, z k • regularEnergyModeRow (hp i) (P.valid k)) y‖ ≤ R * C i y
  simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
    regularEnergyModeRow_apply, C, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le z k).trans hz) (norm_nonneg _)

include hp in
/-- The normalizer retains its exact integral over Lebesgue measure. On each
bounded coordinate neighborhood the same spatial ball contains all nonzero
weights, allowing differentiation at every finite order. -/
theorem regularEnergyNormalization_contDiff_modes {χ : ℝ → ℝ}
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) {e : ℝ} (he : 0 < e) (hzero : ∀ a ≤ e, χ a = 0)
    (n : ℕ) :
    ContDiff ℝ n (fun z : EuclideanSpace ℂ (Fin P.d) =>
      regularEnergyNormalization probe χ (P.vector z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨H, hH⟩ := regularEnergyModePower_tail P hp (‖z‖ + 1) he
  let μ := (volume : Measure Space3).restrict (closedBall 0 H)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let W (w : EuclideanSpace ℂ (Fin P.d)) :=
    boundedComposition χ (hχ 0).continuous (regularEnergyModePower P hp w)
  have hw : ContDiff ℝ n W :=
    (boundedComposition_contDiff hχ n).comp (regularEnergyModePower_smooth P hp n)
  have hI : ContDiff ℝ n (fun w => regularEnergySpatialIntegral μ (W w)) :=
    (regularEnergySpatialIntegral μ).contDiff.comp hw
  apply hI.contDiffAt.congr_of_eventuallyEq
  have hz : {w : EuclideanSpace ℂ (Fin P.d) | ‖w‖ < ‖z‖ + 1} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z‖ < ‖z‖ + 1 by linarith)
  filter_upwards [hz] with w hw
  have hWe (y : Space3) : W w y =
      χ (regularEnergyProbePower probe (DS.translate y (P.vector w))) := by
    simp only [W, boundedComposition_apply, regularEnergyModePower_apply]
  change regularEnergyNormalization probe χ (P.vector w) = ∫ y, W w y ∂μ
  simp only [regularEnergyNormalization, ← hWe]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (s := closedBall (0 : Space3) H) fun y hy => hzero _ (hH w hw.le y hy)).symm

include hp in
theorem regularEnergyNormalization_pos_modes {χ : ℝ → ℝ} (hχ : Continuous χ)
    {e : ℝ} (he : 0 < e) (hzero : ∀ a ≤ e, χ a = 0) (hnonneg : ∀ a, 0 ≤ χ a)
    (z : EuclideanSpace ℂ (Fin P.d)) {y : Space3}
    (hy : χ (regularEnergyProbePower probe (DS.translate y (P.vector z))) ≠ 0) :
    0 < regularEnergyNormalization probe χ (P.vector z) := by
  obtain ⟨H, hH⟩ := regularEnergyModePower_tail P hp ‖z‖ he
  let W (x : Space3) := χ (regularEnergyModePower P hp z x)
  have hW : Continuous W := hχ.comp (regularEnergyModePower P hp z).continuous
  have hs : Function.support W ⊆ closedBall 0 H := fun x hx => by
    by_contra h
    exact hx (hzero _ (hH z le_rfl x h))
  have hC : HasCompactSupport W := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport W) (closure_minimal hs isClosed_closedBall)
  simpa only [W, regularEnergyModePower_apply, regularEnergyNormalization] using
    integral_pos_of_integrable_nonneg_nonzero hW (hW.integrable_of_hasCompactSupport hC)
      (fun x => hnonneg _) (show W y ≠ 0 from by simpa [W, regularEnergyModePower_apply] using hy)

/-- The original mesh matrix acts on the same coherent coordinates used to
form the pairings and to evaluate the compact symbol. -/
def regularEnergyMeshCoordinates (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ) :
    EuclideanSpace ℂ (Fin P.d) →L[ℂ] EuclideanSpace ℂ (Fin P.d) :=
  let C := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin P.d => ℂ)
  C.symm.toContinuousLinearMap.comp
    (M.mulVecLin.toContinuousLinearMap.comp C.toContinuousLinearMap)

theorem regularEnergyMeshLocal_eq_comp (P : DS.Modes) (M : Matrix (Fin P.d) (Fin P.d) ℂ)
    (F : Amp → ℝ) :
    regularEnergyMeshLocal P M F = (fun z => F (P.vector z)) ∘ regularEnergyMeshCoordinates P M := by
  funext z
  have hpair (i : Fin P.d) : pairAmp (P.b i) (P.vector z) = z i :=
    modeVector_pair P i z
  simp only [regularEnergyMeshLocal, meshProject, hpair, Function.comp_apply]
  rfl

end QG.Scalar.Fields
