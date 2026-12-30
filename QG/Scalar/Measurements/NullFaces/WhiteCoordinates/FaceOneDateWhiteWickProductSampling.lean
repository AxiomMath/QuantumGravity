import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickProductFormula
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Finite sampling of the continuous superposition of the two mask factors. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Topology
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

private theorem integral_sample_sum (M : Plane → ℂ)
    (hM : Integrable M whiteWickPlaneVolume) (s : SimpleFunc Plane Plane) (F : Plane → ℂ) :
    (∫ p, M p * F (s p) ∂whiteWickPlaneVolume) =
      ∑ r ∈ s.range, (∫ p in s ⁻¹' {r}, M p ∂whiteWickPlaneVolume) * F r := by
  classical
  have h (r : Plane) : MeasurableSet (s ⁻¹' {r}) := s.measurable (measurableSet_singleton r)
  have hEq (p : Plane) :
      M p * F (s p) = ∑ r ∈ s.range, (s ⁻¹' {r}).indicator (fun p => M p * F r) p := by
    rw [Finset.sum_eq_single (s p)]
    · simp
    · intro r _ hr
      simp [hr.symm]
    · intro hp
      exact False.elim (hp (s.mem_range_self p))
  calc
    _ = ∫ p, (∑ r ∈ s.range, (s ⁻¹' {r}).indicator (fun p => M p * F r) p)
        ∂whiteWickPlaneVolume := integral_congr_ae (ae_of_all _ hEq)
    _ = _ := ?_
  rw [integral_finsetSum _ (fun r _ => (hM.mul_const (F r)).indicator (h r))]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_indicator (h r), integral_mul_const]

/-- A common squared-integrable weighted envelope for the shifted mask transforms
gives weighted convergence of finite samples. Each sample keeps its original
mask on its own leg. -/
theorem whiteWickPlaneMomentum_mask_product_sampling (χ₁ χ₂ : Test)
    {M : Plane → ℂ} (hM : Integrable M whiteWickPlaneVolume)
    {S : Set Plane} (hS₀ : 0 ∈ S) [SeparableSpace S]
    (hMS : ∀ᵐ p ∂whiteWickPlaneVolume, p ∉ S → M p = 0)
    (w B : Plane → ℝ) (hw : Measurable w) (hw₀ : ∀ q, 0 ≤ w q)
    (hB : Integrable (fun q => w q * B q ^ 2) whiteWickPlaneVolume)
    (hBound : ∀ p ∈ S, ∀ q,
      ‖transformSchwartz χ₁ (q.1 - p.1) * transformSchwartz χ₂ (q.2 - p.2)‖ ≤ B q) :
    ∃ (s : ℕ → Finset Plane) (z : ℕ → Plane → ℂ), (∀ n, (s n : Set Plane) ⊆ S) ∧
      let A (n : ℕ) (q : Plane) := ∑ p ∈ s n, z n p *
        (transformSchwartz χ₁ (q.1 - p.1) * transformSchwartz χ₂ (q.2 - p.2))
      let T := whiteWickPlaneMomentum (fun x =>
        (χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x)
      (∀ q, Tendsto (fun n => A n q) atTop (𝓝 (T q))) ∧
      (∀ n, Integrable (fun q => w q * ‖A n q - T q‖ ^ 2) whiteWickPlaneVolume) ∧
        Tendsto (fun n => ∫ q, w q * ‖A n q - T q‖ ^ 2 ∂whiteWickPlaneVolume) atTop (𝓝 0) ∧
        Measurable T ∧ Integrable (fun q => w q * ‖T q‖ ^ 2) whiteWickPlaneVolume := by
  classical
  let s := SimpleFunc.approxOn id measurable_id S 0 hS₀
  let z (n : ℕ) (p : Plane) := (2 * Real.pi) ^ (-3 : ℝ) •
    (∫ x in s n ⁻¹' {p}, M x ∂whiteWickPlaneVolume)
  have hSample (n : ℕ) (p : Plane) : s n p ∈ S := SimpleFunc.approxOn_mem measurable_id hS₀ n p
  refine ⟨fun n => (s n).range, z, ?_, ?_⟩
  · intro n p hp
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.1 hp
    exact hSample n x
  dsimp only
  let F (p q : Plane) := transformSchwartz χ₁ (q.1 - p.1) * transformSchwartz χ₂ (q.2 - p.2)
  let A (n : ℕ) (q : Plane) := ∑ p ∈ (s n).range, z n p * F p q
  let T := whiteWickPlaneMomentum (fun x =>
    (χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x)
  let d : ℝ := (2 * Real.pi) ^ (-3 : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  change (∀ q, Tendsto (fun n => A n q) atTop (𝓝 (T q))) ∧
    (∀ n, Integrable (fun q => w q * ‖A n q - T q‖ ^ 2) whiteWickPlaneVolume) ∧ _
  have hFp (q : Plane) : Continuous (fun p => F p q) :=
    ((transformSchwartz χ₁).continuous.comp (continuous_const.sub continuous_fst)).mul
      ((transformSchwartz χ₂).continuous.comp (continuous_const.sub continuous_snd))
  have hFq (p : Plane) : Continuous (F p) :=
    ((transformSchwartz χ₁).continuous.comp (continuous_fst.sub continuous_const)).mul
      ((transformSchwartz χ₂).continuous.comp (continuous_snd.sub continuous_const))
  have hA (n : ℕ) (q : Plane) : A n q =
      d • ∫ p, M p * F (s n p) q ∂whiteWickPlaneVolume := by
    rw [integral_sample_sum M hM (s n) (fun p => F p q)]
    simp [A, z, d, Finset.smul_sum, Complex.real_smul, mul_assoc]
  have hT (q : Plane) : T q = d • ∫ p, M p * F p q ∂whiteWickPlaneVolume :=
    whiteWickPlaneMomentum_mask_products χ₁ χ₂ hM q
  have hPoint (q : Plane) : Tendsto (fun n => A n q) atTop (𝓝 (T q)) := by
    simp_rw [hA, hT]
    refine tendsto_const_nhds.smul (tendsto_integral_of_dominated_convergence
      (fun p => ‖M p‖ * B q) (fun n => ?_) (hM.norm.mul_const _) (fun n => ?_) ?_)
    · exact hM.aestronglyMeasurable.mul ((hFp q).measurable.comp (s n).measurable).aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hBound _ (hSample n p) q) (norm_nonneg _)
    · filter_upwards [hMS] with p hp
      by_cases h : p ∈ S
      · exact tendsto_const_nhds.mul ((hFp q).continuousAt.tendsto.comp
          (SimpleFunc.tendsto_approxOn measurable_id hS₀ (subset_closure h)))
      · simp [hp h]
  let C := d * ∫ p, ‖M p‖ ∂whiteWickPlaneVolume
  have hC : 0 ≤ C := mul_nonneg hd (integral_nonneg (fun p => norm_nonneg (M p)))
  have hAb (n : ℕ) (q : Plane) : ‖A n q‖ ≤ C * B q := by
    dsimp only [C]
    rw [hA, norm_smul, Real.norm_of_nonneg hd, mul_assoc, ← integral_mul_const]
    apply mul_le_mul_of_nonneg_left _ hd
    exact norm_integral_le_of_norm_le (hM.norm.mul_const _)
      (ae_of_all _ fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hBound _ (hSample n p) q) (norm_nonneg _))
  have hTb (q : Plane) : ‖T q‖ ≤ C * B q :=
    le_of_tendsto (hPoint q).norm (Eventually.of_forall fun n => hAb n q)
  have hAm (n : ℕ) : Measurable (A n) :=
    (continuous_finsetSum _ fun p _ => (hFq p).const_mul _).measurable
  have hTm : Measurable T := measurable_of_tendsto_metrizable hAm (tendsto_pi_nhds.mpr hPoint)
  have hTi : Integrable (fun q => w q * ‖T q‖ ^ 2) whiteWickPlaneVolume := by
    refine (hB.const_mul (C^2)).mono' ((hw.mul (hTm.norm.pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ q) (sq_nonneg _))]
    calc
      _ ≤ w q * (C * B q)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hTb q) _) (hw₀ q)
      _ = _ := by ring
  let E (n : ℕ) (q : Plane) := w q * ‖A n q - T q‖ ^ 2
  have hEm (n : ℕ) : AEStronglyMeasurable (E n) whiteWickPlaneVolume :=
    hw.aestronglyMeasurable.mul (((hAm n).aestronglyMeasurable.sub hTm.aestronglyMeasurable).norm.pow 2)
  have hEb (n : ℕ) (q : Plane) : ‖E n q‖ ≤ (2 * C) ^ 2 * (w q * B q ^ 2) := by
    have hD : ‖A n q - T q‖ ≤ (2 * C) * B q := by
      calc
        _ ≤ ‖A n q‖ + ‖T q‖ := norm_sub_le _ _
        _ ≤ C * B q + C * B q := add_le_add (hAb n q) (hTb q)
        _ = _ := by ring
    dsimp only [E]
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ q) (sq_nonneg _))]
    calc
      _ ≤ w q * ((2 * C) * B q) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD _) (hw₀ q)
      _ = _ := by ring
  have hEi := hB.const_mul ((2 * C) ^ 2)
  refine ⟨hPoint, fun n => hEi.mono' (hEm n) (ae_of_all _ (hEb n)), ?_, hTm, hTi⟩
  change Tendsto (fun n => ∫ q, E n q ∂whiteWickPlaneVolume) atTop (𝓝 0)
  have hlim : ∀ q, Tendsto (fun n => E n q) atTop (𝓝 0) := by
    intro q
    simpa [E] using (tendsto_const_nhds (x := w q)).mul
      (((hPoint q).sub (tendsto_const_nhds (x := T q))).norm.pow 2)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) _ hEm hEi (fun n => ae_of_all _ (hEb n)) (ae_of_all _ hlim)

end QG.Scalar.Laboratory
