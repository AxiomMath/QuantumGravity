import QG.Scalar.Geometry.Dirichlet.PerturbContinuity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform pointwise estimates for all Hessian coefficients near a flat value field. -/

noncomputable section
open Filter Matrix Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

def fieldHessianCoefficient (c : Constants) (Z : ValueCoordinates × RateCoordinates)
    (ij : AuxiliaryJet × AuxiliaryJet) : ℝ :=
  densityJetCoefficient c (DensityValues.ofCoords Z.1) (DensityRates.ofCoords Z.2) ij.1 ij.2

private theorem fieldHessianCoefficient_continuousAt (c : Constants)
    (Z : ValueCoordinates × RateCoordinates) (hp : 0 < (DensityValues.ofCoords Z.1).metric.det) :
    ContinuousAt (fieldHessianCoefficient c) Z := by
  rw [continuousAt_pi]
  intro ij
  exact densityJetCoefficient_continuousAt_coords c Z hp ij.1 ij.2

private theorem scaleRates_ofCoords (q : ℝ) (D : RateCoordinates) :
    scaleRates q (DensityRates.ofCoords D) = DensityRates.ofCoords (q • D) := by
  rcases D with ⟨d,P,m,φ,n,Y⟩
  simp [scaleRates, zeroRates, DensityRates.ofCoords, DensityRates.shiftBy, smul_eq_mul]
  rfl

private theorem fieldHessianCoefficient_vv_scale (c : Constants)
    (V : ValueCoordinates) (D : RateCoordinates) (hV : 0 < (DensityValues.ofCoords V).metric.det)
    (q : ℝ) (i j : AuxiliarySlot) :
    fieldHessianCoefficient c (V,q • D) (.inl i,.inl j) =
      q^2 * fieldHessianCoefficient c (V,D) (.inl i,.inl j) := by
  change densityJetCoefficient c _ (DensityRates.ofCoords (q • D)) _ _ =
    q^2 * densityJetCoefficient c _ (DensityRates.ofCoords D) _ _
  rw [← scaleRates_ofCoords, densityJetCoefficient_val_val_scale c _ _ hV]

private theorem fieldHessianCoefficient_vg_scale (c : Constants)
    (V : ValueCoordinates) (D : RateCoordinates) (hV : 0 < (DensityValues.ofCoords V).metric.det)
    (q : ℝ) (i : AuxiliarySlot) (j : AuxiliarySlot × Axis) :
    fieldHessianCoefficient c (V,q • D) (.inl i,.inr j) =
      q * fieldHessianCoefficient c (V,D) (.inl i,.inr j) := by
  change densityJetCoefficient c _ (DensityRates.ofCoords (q • D)) _ _ =
    q * densityJetCoefficient c _ (DensityRates.ofCoords D) _ _
  rw [← scaleRates_ofCoords, densityJetCoefficient_val_grad_scale c _ _ hV]

private theorem fieldHessianCoefficient_gg_zero (c : Constants)
    (V : ValueCoordinates) (D : RateCoordinates) (hV : 0 < (DensityValues.ofCoords V).metric.det)
    (i j : AuxiliarySlot × Axis) :
    fieldHessianCoefficient c (V,D) (.inr i,.inr j) =
      fieldHessianCoefficient c (V,0) (.inr i,.inr j) := by
  unfold fieldHessianCoefficient
  rw [densityJetCoefficient_grad_grad_formula c _ _ hV, densityJetCoefficient_grad_grad_formula c _ _ hV]

private theorem fieldHessianCoefficient_symm (c : Constants)
    (V : ValueCoordinates) (D : RateCoordinates) (hV : 0 < (DensityValues.ofCoords V).metric.det)
    (i j : AuxiliaryJet) :
    fieldHessianCoefficient c (V,D) (i,j) = fieldHessianCoefficient c (V,D) (j,i) :=
  densityJetCoefficient_symm c _ _ hV _ _

/-- Degree two for value/value, degree one for mixed slots, and continuity
of the leading coefficient for gradient/gradient. The radius and constant
are uniform in the rates and over every jet coordinate. -/
theorem fieldHessianCoefficient_near (c : Constants) (V₀ : ValueCoordinates)
    (h₀ : 0 < (DensityValues.ofCoords V₀).metric.det) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ C > 0,
      (∀ V ∈ Metric.closedBall V₀ r, 0 < (DensityValues.ofCoords V).metric.det) ∧
      ∀ (V : ValueCoordinates) (D : RateCoordinates), V ∈ Metric.closedBall V₀ r →
      ∀ (i j : AuxiliaryJet),
        |fieldHessianCoefficient c (V,D) (i,j) - fieldHessianCoefficient c (V₀,0) (i,j)| ≤
          match i,j with
          | .inl _, .inl _ => C * ‖D‖^2
          | .inr _, .inr _ => ε
          | _,_ => C * ‖D‖ := by
  let Cf := fieldHessianCoefficient c
  have hVpos : ∀ᶠ V in 𝓝 V₀, 0 < (DensityValues.ofCoords V).metric.det :=
    (isOpen_lt continuous_const valueCoord_det_continuous).mem_nhds h₀
  have hVcont : ContinuousAt (fun V => Cf (V,0)) V₀ :=
    (fieldHessianCoefficient_continuousAt c (V₀,0) h₀).comp_of_eq
      ((continuous_id.prodMk continuous_const).continuousAt (x := V₀)) rfl
  obtain ⟨r₀, hr₀, hrsmall⟩ := Metric.continuousAt_iff.mp hVcont ε hε
  obtain ⟨r₁, hr₁, hrpos⟩ := Metric.mem_nhds_iff.mp hVpos
  let r := min r₀ r₁ / 2
  have hr : 0 < r := half_pos (lt_min hr₀ hr₁)
  have hrlt (x : ℝ) (hx : min r₀ r₁ ≤ x) : r < x :=
    (half_lt_self (lt_min hr₀ hr₁)).trans_le hx
  have hpos (V : ValueCoordinates) (hV : V ∈ Metric.closedBall V₀ r) :
      0 < (DensityValues.ofCoords V).metric.det :=
    hrpos ((Metric.mem_closedBall.mp hV).trans_lt (hrlt r₁ (min_le_right _ _)))
  let K := Metric.closedBall V₀ r ×ˢ Metric.closedBall (0 : RateCoordinates) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (fun Z hZ => (fieldHessianCoefficient_continuousAt c Z (hpos Z.1 hZ.1)).continuousWithinAt)
  let C := max 1 M
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (V : ValueCoordinates) (D : RateCoordinates) (hV : V ∈ Metric.closedBall V₀ r)
      (hD : ‖D‖ ≤ 1) (ij : AuxiliaryJet × AuxiliaryJet) : |Cf (V,D) ij| ≤ C := by
    have hm := hM (V,D) ⟨hV, by simpa only [Metric.mem_closedBall, dist_zero_right] using hD⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (Cf (V,D)) ij).trans (hm.trans (le_max_right _ _))
  have hunit (D : RateCoordinates) (hD : D ≠ 0) :
      ‖‖D‖⁻¹ • D‖ ≤ 1 := by
    have hq := norm_pos_iff.mpr hD
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), inv_mul_cancel₀ hq.ne']
  have hnormalize (D : RateCoordinates) (hD : D ≠ 0) :
      ‖D‖ • (‖D‖⁻¹ • D) = D := by
    rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hD).ne', one_smul]
  have hvv0 (V : ValueCoordinates) (hp : 0 < (DensityValues.ofCoords V).metric.det)
      (i j : AuxiliarySlot) : Cf (V,0) (.inl i,.inl j) = 0 := by
    simpa only [zero_smul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] using
      fieldHessianCoefficient_vv_scale c V (0 : RateCoordinates) hp 0 i j
  have hvg0 (V : ValueCoordinates) (hp : 0 < (DensityValues.ofCoords V).metric.det)
      (i : AuxiliarySlot) (j : AuxiliarySlot × Axis) : Cf (V,0) (.inl i,.inr j) = 0 := by
    simpa only [zero_smul, zero_mul] using
      fieldHessianCoefficient_vg_scale c V (0 : RateCoordinates) hp 0 i j
  have hvg (V : ValueCoordinates) (D : RateCoordinates) (hV : V ∈ Metric.closedBall V₀ r)
      (i : AuxiliarySlot) (j : AuxiliarySlot × Axis) : |Cf (V,D) (.inl i,.inr j)| ≤ C * ‖D‖ := by
    by_cases hD : D = 0
    · simp only [hD, hvg0 V (hpos V hV), abs_zero, norm_zero, mul_zero, le_refl]
    have h := fieldHessianCoefficient_vg_scale c V (‖D‖⁻¹ • D) (hpos V hV) ‖D‖ i j
    rw [hnormalize D hD] at h
    rw [show Cf (V,D) (.inl i,.inr j) = _ from h, abs_mul, abs_of_nonneg (norm_nonneg D), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound V _ hV (hunit D hD) _) (norm_nonneg D)
  refine ⟨r,hr,C,hC,hpos,?_⟩
  intro V D hV i j
  rcases i with i | i <;> rcases j with j | j
  · change |Cf (V,D) (.inl i,.inl j) - Cf (V₀,0) (.inl i,.inl j)| ≤ C * ‖D‖^2
    rw [hvv0 V₀ h₀, sub_zero]
    by_cases hD : D = 0
    · simp [hD, hvv0 V (hpos V hV)]
    have h := fieldHessianCoefficient_vv_scale c V (‖D‖⁻¹ • D) (hpos V hV) ‖D‖ i j
    rw [hnormalize D hD] at h
    rw [show Cf (V,D) (.inl i,.inl j) = _ from h, abs_mul, abs_of_nonneg (sq_nonneg ‖D‖), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound V _ hV (hunit D hD) _) (sq_nonneg ‖D‖)
  · change |Cf (V,D) (.inl i,.inr j) - Cf (V₀,0) (.inl i,.inr j)| ≤ C * ‖D‖
    rw [hvg0 V₀ h₀, sub_zero]
    exact hvg V D hV i j
  · change |Cf (V,D) (.inr i,.inl j) - Cf (V₀,0) (.inr i,.inl j)| ≤ C * ‖D‖
    have h₁ : Cf (V,D) (.inr i,.inl j) = Cf (V,D) (.inl j,.inr i) :=
      fieldHessianCoefficient_symm c V D (hpos V hV) (.inr i) (.inl j)
    have h₂ : Cf (V₀,0) (.inr i,.inl j) = Cf (V₀,0) (.inl j,.inr i) :=
      fieldHessianCoefficient_symm c V₀ 0 h₀ (.inr i) (.inl j)
    rw [h₁, h₂, hvg0 V₀ h₀, sub_zero]
    exact hvg V D hV j i
  · change |Cf (V,D) (.inr i,.inr j) - Cf (V₀,0) (.inr i,.inr j)| ≤ ε
    have he : Cf (V,D) (.inr i,.inr j) = Cf (V,0) (.inr i,.inr j) :=
      fieldHessianCoefficient_gg_zero c V D (hpos V hV) i j
    rw [he]
    have hs := hrsmall (x := V) ((Metric.mem_closedBall.mp hV).trans_lt (hrlt r₀ (min_le_left _ _)))
    rw [dist_eq_norm] at hs
    exact (norm_le_pi_norm (Cf (V,0) - Cf (V₀,0)) (Sum.inr i,Sum.inr j)).trans hs.le

end QG.Scalar.Geometry
