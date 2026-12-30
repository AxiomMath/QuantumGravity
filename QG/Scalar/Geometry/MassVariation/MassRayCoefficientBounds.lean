import QG.Scalar.Geometry.MassVariation.MassRayProducts
import QG.Scalar.Geometry.Dirichlet.PerturbContinuity

/-! Uniform bounds for the genuine density coefficients on compact
positive-determinant value ranges with bounded value jets. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1200000

private theorem norm_timeJets_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {D : ℝ} (hD : 0 ≤ D) :
    ∃ L ≥ (0 : ℝ), ∀ {g : ℝ → E} {t : ℝ},
      ContDiffAt ℝ 2 g t → g t ∈ K → ‖deriv g t‖ ≤ D → ‖deriv (deriv g) t‖ ≤ D →
      ∀ k ≤ 2, ‖iteratedDeriv k (f ∘ g) t‖ ≤ L := by
  have h1 := hf.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have h2 := h1.fderiv_of_isOpen hU (m := 0) (by norm_num)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (h1.continuousOn.mono hKU)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h2.continuousOn.mono hKU)
  let a := max A 0
  let b := max B 0
  let c := max C 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hc : 0 ≤ c := le_max_right _ _
  refine ⟨a + b*D + (c*D*D + b*D), by positivity, ?_⟩
  intro g t hg ht hg1 hg2 k hk
  have htU := hKU ht
  have he₁ : deriv (f ∘ g) t = fderiv ℝ f (g t) (deriv g t) :=
    fderiv_comp_deriv t ((hf.contDiffAt (hU.mem_nhds htU)).differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num))
  have he₂ : deriv (deriv (f ∘ g)) t =
      fderiv ℝ (fderiv ℝ f) (g t) (deriv g t) (deriv g t) +
        fderiv ℝ f (g t) (deriv (deriv g) t) := by
    have hnear : ∀ᶠ s in 𝓝 t, g s ∈ U := hg.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)
    have hEq : deriv (f ∘ g) =ᶠ[𝓝 t] fun s => fderiv ℝ f (g s) (deriv g s) := by
      filter_upwards [hnear, hg.eventually (by norm_num)] with s hs hgs
      exact fderiv_comp_deriv s ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by norm_num))
        (hgs.differentiableAt (by norm_num))
    have hD := ((h1.contDiffAt (hU.mem_nhds htU)).differentiableAt (by norm_num)).hasFDerivAt
    have hG := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
    have hC := (hD.comp_hasDerivAt t (hg.differentiableAt (by norm_num)).hasDerivAt).clm_apply hG
    simpa only [Function.comp_def] using hEq.deriv_eq.trans hC.deriv
  interval_cases k
  · simp only [iteratedDeriv_zero, Function.comp_apply]
    exact ((hA _ ht).trans (le_max_left _ _)).trans
      (by linarith [mul_nonneg hb hD, mul_nonneg (mul_nonneg hc hD) hD])
  · rw [iteratedDeriv_one, he₁]
    have hle := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (g t)) (deriv g t)).trans
      (mul_le_mul ((hB _ ht).trans (le_max_left _ _)) hg1 (norm_nonneg _) hb)
    exact hle.trans (by nlinarith [mul_nonneg hb hD, mul_nonneg (mul_nonneg hc hD) hD])
  · rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, he₂]
    have hle₁ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) (g t) (deriv g t)) (deriv g t)).trans
      (mul_le_mul ((ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) (g t)) (deriv g t)).trans
        (mul_le_mul ((hC _ ht).trans (le_max_left _ _)) hg1 (norm_nonneg _) hc))
        hg1 (norm_nonneg _) (mul_nonneg hc hD))
    have hle₂ := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (g t)) (deriv (deriv g) t)).trans
      (mul_le_mul ((hB _ ht).trans (le_max_left _ _)) hg2 (norm_nonneg _) hb)
    exact (norm_add_le _ _).trans ((add_le_add hle₁ hle₂).trans (by linarith [mul_nonneg hb hD]))

private theorem rateEntry_contDiffOn_valueCoords (i j : RateIndex) :
    ContDiffOn ℝ 2 (fun z : ValueCoordinates => rateEntry units (DensityValues.ofCoords z) i j)
      {z | 0 < (DensityValues.ofCoords z).metric.det} := by
  intro z hz
  have hs : DensityValuesSmoothAt (fun z : ValueCoordinates => DensityValues.ofCoords z) 2 z := by
    constructor
    · intro a b
      have hc : ContDiff ℝ 2 (fun z : ValueCoordinates => z.1 a b) := by fun_prop
      exact hc.contDiffAt
    · exact contDiff_snd.fst.contDiffAt
    · intro a
      have hc : ContDiff ℝ 2 (fun z : ValueCoordinates => z.2.2 a) := by fun_prop
      exact hc.contDiffAt
  have hconst (D : DensityRates) : DensityRatesSmoothAt (fun _ : ValueCoordinates => D) 2 z :=
    ⟨fun _ _ _ => contDiffAt_const, fun _ _ => contDiffAt_const, contDiffAt_const,
      fun _ => contDiffAt_const, fun _ => contDiffAt_const, fun _ _ => contDiffAt_const⟩
  exact (densityRatePair_smooth units hs (hconst (rateBasis i)) (hconst (rateBasis j)) hz).contDiffWithinAt

/-- Bounds for the actual canonical rate coefficients follow uniformly
from a compact positive-determinant range and bounds for the first two
time jets of the actual value coordinates. -/
theorem massRayCoefficient_bound_of_valueJets {y v : Amp} {solve : Amp → Aux} {I : Set ℝ}
    {K : Set ValueCoordinates} (hK : IsCompact K)
    (hdet : ∀ z ∈ K, 0 < (DensityValues.ofCoords z).metric.det)
    {D : ℝ} (hD : 0 ≤ D)
    (hjets : let H (t : ℝ) (x : Space3) :=
      (baseDensityValues units (packet y v t) (solve (packet y v t)) x).coords
      ∀ t ∈ I, ∀ x, ContDiffAt ℝ 2 (H · x) t ∧ H t x ∈ K ∧
        ‖deriv (H · x) t‖ ≤ D ∧ ‖deriv (deriv (H · x)) t‖ ≤ D) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ I, ∀ x, ∀ i j k, k ≤ 2 →
      ‖iteratedDeriv k (massRayCoefficient y solve v i j · x) t‖ ≤ L := by
  classical
  let U : Set ValueCoordinates := {z | 0 < (DensityValues.ofCoords z).metric.det}
  have hU : IsOpen U := isOpen_lt continuous_const valueCoord_det_continuous
  have h (i j : RateIndex) := norm_timeJets_comp_le _ hU
    (rateEntry_contDiffOn_valueCoords i j) hK hdet hD
  choose L hL hbound using h
  refine ⟨∑ i : RateIndex, ∑ j : RateIndex, L i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hL i j, ?_⟩
  intro t ht x i j k hk
  obtain ⟨hf, hrange, h₁, h₂⟩ := hjets t ht x
  have hb := hbound i j hf hrange h₁ h₂ k hk
  have he : (fun s => rateEntry units (DensityValues.ofCoords
      (baseDensityValues units (packet y v s) (solve (packet y v s)) x).coords) i j) =
      (massRayCoefficient y solve v i j · x) := by
    have hcoords (V : DensityValues) : DensityValues.ofCoords V.coords = V := by
      cases V
      rfl
    funext s
    exact congrArg (fun V => rateEntry units V i j) (hcoords _)
  simp only [Function.comp_def, he] at hb
  exact hb.trans ((Finset.single_le_sum (fun j _ => hL i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hL a b) (Finset.mem_univ i)))


end QG.Scalar.Geometry.Dirichlet
