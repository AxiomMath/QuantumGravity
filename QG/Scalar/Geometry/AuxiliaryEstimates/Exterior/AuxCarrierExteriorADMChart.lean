import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierSharpADM
import QG.Scalar.Geometry.Spacetime.ADMWaveCoercivity
import QG.Scalar.Geometry.Spacetime.ADMDerivatives

/-! One near-flat chart controls exterior wave coefficients and coercivity. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM Fields Gauge
open private reducedMetric_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

/-- The inverse spatial metric, lapse and shift of the same metric offset. -/
def carrierExteriorADM (z : ReducedConfiguration) : (Axis → Axis → ℝ) × ℝ × (Axis → ℝ) :=
  let g := reducedMetric z
  (fun i j => (spatialBlock g)⁻¹ i j, blockLapse g, shiftOf g)

private theorem carrierExteriorADM_contDiffAt : ContDiffAt ℝ 1 carrierExteriorADM 0 := by
  let g := reducedMetric
  let h := fun z => spatialBlock (g z)
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hg (i j : Index) : ContDiffAt ℝ 1 (fun z => g z i j) 0 :=
    contDiffAt_const.add ((contDiff_apply ℝ ℝ (Sum.inl (i,j) : ReducedComponent)).contDiffAt)
  have hH : ContDiffAt ℝ 1 h 0 := by
    exact e.comp_contDiffAt_iff.mp (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hg i.succ j.succ)
  have hFlat : h 0 = 1 := by
    simp only [h,g,reducedMetric_zero,QG.Canonical.Energy.spatialBlock_assemble]
  have hInv : ContDiffAt ℝ 1 (fun z => (h z)⁻¹) 0 := by
    have hDet : IsUnit (h 0).det := by simp [hFlat]
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hDet
    have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) u
    rw [hu] at hi
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using hi.fun_comp 0 hH
  have hI (i j : Axis) : ContDiffAt ℝ 1 (fun z => (h z)⁻¹ i j) 0 :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (e.comp_contDiffAt_iff.mpr hInv) i) j
  have hV (i : Axis) : ContDiffAt ℝ 1 (fun z => shiftOf (g z) i) 0 :=
    ContDiffAt.sum fun j _ => (hI i j).mul (hg 0 j.succ)
  have hL : ContDiffAt ℝ 1 (fun z => blockLapseSq (g z)) 0 := by
    unfold blockLapseSq dotProduct
    exact (ContDiffAt.sum fun j _ => (hg 0 j.succ).mul (hV j)).sub (hg 0 0)
  have hL₀ : 0 < blockLapseSq (g 0) := by
    simp [g,reducedMetric_zero,blockLapseSq_assemble _ _ _ Matrix.PosDef.one]
  exact (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hI i)).prodMk
    ((hL.sqrt hL₀.ne').prodMk (contDiffAt_pi.mpr hV))

/-- One radius and one constant bound the ADM coefficient tuple and its
coordinate rates using the actual metric and scalar offsets. -/
theorem exists_carrierExteriorADM_rate_le :
    ∃ ε > 0, ∃ A ≥ 0, ∀ {z : Four → ReducedConfiguration} {p : Four},
      DifferentiableAt ℝ z p → ‖z p‖ < ε →
      let w := carrierExteriorADM ∘ z
      ContDiffAt ℝ 1 carrierExteriorADM (z p) ∧ DifferentiableAt ℝ w p ∧ ‖w p‖ ≤ A ∧
      ∀ k, ‖fderiv ℝ w p (unit4 k)‖ ≤ A * ‖fderiv ℝ z p (unit4 k)‖ := by
  let F := carrierExteriorADM
  have hF : ContDiffAt ℝ 1 F 0 := carrierExteriorADM_contDiffAt
  let A := ‖F 0‖ + ‖fderiv ℝ F 0‖ + 1
  have hOne : ∀ᶠ z in 𝓝 0, ‖F z‖ < A :=
    hF.continuousAt.norm.eventually (gt_mem_nhds (by dsimp [A]; linarith [norm_nonneg (fderiv ℝ F 0)]))
  have hTwo : ∀ᶠ z in 𝓝 0, ‖fderiv ℝ F z‖ < A :=
    (hF.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds (by dsimp [A]; linarith [norm_nonneg (F 0)]))
  obtain ⟨ε,hε,hεw⟩ := Metric.mem_nhds_iff.mp ((hF.eventually (by decide)).and (hOne.and hTwo))
  refine ⟨ε,hε,A,by dsimp [A]; positivity,?_⟩
  intro z p hz hSmall w
  obtain ⟨hf,hVal,hFDeriv⟩ := hεw (by simpa only [mem_ball,dist_zero_right] using hSmall)
  have hDiff := hf.differentiableAt one_ne_zero
  refine ⟨hf,hDiff.comp p hz,hVal.le,?_⟩
  intro k
  change ‖fderiv ℝ (F ∘ z) p (unit4 k)‖ ≤ _
  rw [fderiv_comp p hDiff hz,ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ F (z p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hFDeriv.le (norm_nonneg _))

/-- Coercivity of the physical ADM energy holds uniformly over a fixed
near-flat chart of symmetric metrics. -/
theorem exists_carrierExteriorADM_coercive :
    ∃ ε > 0, ∃ a > 0, ∀ z : ReducedConfiguration, ‖z‖ < ε →
      (∀ i j : Index, z (.inl (i,j)) = z (.inl (j,i))) →
      ∀ U : ADMFirstOrderState,
        a * ‖U‖ ^ 2 ≤ admWaveEnergyPair (spatialBlock (reducedMetric z)) U U := by
  obtain ⟨r,hr,h⟩ := exists_carrierNearFlat_adm
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  let S : Set ReducedConfiguration := {z | ∀ i j : Index, z (.inl (i,j)) = z (.inl (j,i))}
  let K := closedBall (0 : ReducedConfiguration) ε ∩ S
  have hS : IsClosed S := by
    rw [show S = ⋂ (i : Index) (j : Index), {z : ReducedConfiguration | z (.inl (i,j)) = z (.inl (j,i))} by
      ext z
      simp [S]]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (continuous_apply _) (continuous_apply _)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hS
  let H := fun z => spatialBlock (reducedMetric z)
  have hH : Continuous H := continuous_matrix fun i j => continuous_const.add (continuous_apply _)
  have hh (z : ReducedConfiguration) (hz : z ∈ K) : (H z).PosDef :=
    (h z ((mem_closedBall_zero_iff.mp hz.1).trans_lt (half_lt_self hr)) hz.2).1
  have hInv (i j : Axis) : ContinuousOn (fun z => (H z)⁻¹ i j) K := by
    intro z hz
    have hd := (hh z hz).det_pos.ne'
    have hi : ContinuousAt (fun z => (H z)⁻¹) z :=
      (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hd)).comp hH.continuousAt
    exact (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hi).continuousWithinAt
  obtain ⟨a,ha,hBound⟩ := admWaveEnergy_coercive_on_compact hK H hh hInv
  exact ⟨ε,hε,a,ha,fun z hz hs => hBound z ⟨mem_closedBall_zero_iff.mpr hz.le,hs⟩⟩

end QG.Scalar.Geometry.AuxiliaryPrice
