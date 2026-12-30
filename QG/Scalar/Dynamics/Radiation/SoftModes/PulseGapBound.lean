import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight
import QG.Scalar.Scattering.Clustering.FastCubicScale
import QG.Scalar.Fields.Returns.Laws.RareScalarFilters

/-! Normalize the full Cartesian data by the perimeter before bounding
the numerator. The estimate is uniform up to all three soft faces. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open private wickVertexInput wickVertexScreen wickVertexMomenta_smul
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexChart
open private wickVertexPlane_amp wickVertexPerimeter_smooth
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical
open private fastCubic_numerator_scale from QG.Scalar.Scattering.Clustering.FastCubicScale
open private screenCoordinate_norm_le_one from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

private theorem pulse_numerator_normalized (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ b₀ b₁ b₂ : Component, ∀ a : WickVertexData, ‖a‖ ≤ 1 →
      wickVertexPerimeter a = 1 → ‖wickVertexPhysicalNumerator c b₀ b₁ b₂ a‖ ≤ C := by
  let K := Metric.closedBall (0:WickVertexData) 1 ∩ {a | wickVertexPerimeter a = 1}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq wickVertexPerimeter_smooth.continuous continuous_const)
  let F (a : WickVertexData) (b : Spins 3) := wickVertexPhysicalNumerator c (b 0) (b 1) (b 2) a
  have hF : ContinuousOn F K := by
    intro a ha
    refine ContinuousAt.continuousWithinAt (continuousAt_pi.mpr fun b => ?_)
    exact (wickVertexPhysicalNumerator_smooth c (b 0) (b 1) (b 2) a
      (show 0 < wickVertexPerimeter a from zero_lt_one.trans_eq ha.2.symm)).continuousAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro b₀ b₁ b₂ a ha hS
  exact (norm_le_pi_norm (F a) ![b₀,b₁,b₂]).trans
    ((hM a ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using ha,hS⟩).trans (le_max_left _ _))

private theorem pulse_wick_input_scale (q : WickVertexMomenta) {r : ℝ} (hr : 0 < r)
    (h : momentumRadius (wickVertexMomenta q) = r) :
    ‖wickVertexInput (r⁻¹ • q)‖ ≤ 1 ∧
      wickVertexPerimeter (wickVertexInput (r⁻¹ • q)) = 1 := by
  let k := wickVertexMomenta (r⁻¹ • q)
  have hs : momentumRadius k = 1 := by
    simp only [k,wickVertexMomenta_smul,momentumRadius,Pi.smul_apply,norm_smul,← Finset.mul_sum]
    rw [Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact (congrArg (r⁻¹ * ·) h).trans (inv_mul_cancel₀ hr.ne')
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_,hs⟩
  have hj : ‖k j‖ ≤ 1 := (norm_le_momentumRadius k j).trans_eq hs
  have hScreen : ‖wickVertexScreen (k j)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => screenCoordinate_norm_le_one a b _
  change ‖(k j,‖k j‖,wickVertexScreen (k j))‖ ≤ 1
  simp only [Prod.norm_def,Real.norm_of_nonneg (norm_nonneg _),max_le_iff]
  exact ⟨hj,hj,hScreen⟩

private theorem pulse_wick_input_bound (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ b₀ b₁ b₂ : Component, ∀ q : WickVertexMomenta,
      let r := momentumRadius (wickVertexMomenta q)
      0 < r → ‖wickVertexPhysicalNumerator c b₀ b₁ b₂ (wickVertexInput q)‖ ≤ C * (1+r)^2 := by
  obtain ⟨C,hC,h⟩ := pulse_numerator_normalized c
  refine ⟨C,hC,?_⟩
  intro b₀ b₁ b₂ q r hr
  obtain ⟨hNorm,hP⟩ := pulse_wick_input_scale q hr rfl
  have hs := fastCubic_numerator_scale c hr b₀ b₁ b₂ (r⁻¹ • q)
  rw [smul_inv_smul₀ hr.ne'] at hs
  rw [hs,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul (h b₀ b₁ b₂ _ hNorm hP)
    (pow_le_pow_left₀ hr.le (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _) hC

/-- Only inverse square roots of the individual radii occur. No negative
power of the splitting gap enters the signed flight comparison. -/
theorem pulseGapVertex_bound (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ b₀ b₁ b₂ : Component, ∀ p : Space3 × Space3, (∀ i, planeTriple p i ≠ 0) →
      ‖relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂ (wickVertexPlane p)‖ ≤
        C * (1+momentumRadius (planeTriple p))^2 / ∏ i, Real.sqrt ‖planeTriple p i‖ := by
  obtain ⟨C,hC,h⟩ := pulse_wick_input_bound c
  refine ⟨C,hC,?_⟩
  intro b₀ b₁ b₂ p hp
  have hNeg : -p.1 - p.2 = -(p.1+p.2) := by abel
  have hR : momentumRadius (wickVertexMomenta (wickVertexPlane p)) = momentumRadius (planeTriple p) := by
    simp only [momentumRadius,Fin.sum_univ_three]
    change ‖p.1‖ + ‖p.2‖ + ‖p.1+p.2‖ = ‖p.1‖ + ‖p.2‖ + ‖-p.1-p.2‖
    rw [hNeg,norm_neg]
  have hP : (∏ i, Real.sqrt ‖planeTriple p i‖) =
      Real.sqrt (‖p.1‖ * ‖p.2‖ * ‖p.1+p.2‖) := by
    rw [Fin.prod_univ_three]
    change Real.sqrt ‖p.1‖ * Real.sqrt ‖p.2‖ * Real.sqrt ‖-p.1-p.2‖ = _
    rw [hNeg,norm_neg,Real.sqrt_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (norm_nonneg _)]
  have hNum := h b₀ b₁ b₂ (wickVertexPlane p)
  dsimp only at hNum
  rw [hR] at hNum
  rw [relativeEntry_wickShell_physicalVertex,relativeEntry_wickShell_vertex,wickVertexPlane_amp,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),hP,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hNum (momentumRadius_pos hp)) (by positivity)

end QG.Scalar.Dynamics.Radiation
