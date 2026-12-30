import QG.Scalar.Geometry.Dirichlet.PerturbNearby
import QG.Scalar.Geometry.MassVariation.MassRayCentreValues

/-! The absolute Hessian coefficients on the wide chart, in the
Lebesgue spaces paired with the physical Dirichlet tests. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.ScalarModel.BH

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

open private fieldHessianCoefficient_continuousAt fieldHessianCoefficient_vv_scale
  fieldHessianCoefficient_vg_scale fieldHessianCoefficient_gg_zero
  fieldHessianCoefficient_symm from QG.Scalar.Geometry.Dirichlet.PerturbPointwise
open private field_holder_three_three from QG.Scalar.Geometry.Dirichlet.PerturbSpatial
open private baseCoords_continuous from QG.Scalar.Geometry.Dirichlet.PerturbNearby

private theorem fieldHessianCoefficient_bound_on_compact (c : Constants) {S : Set ValueCoordinates}
    (hS : IsCompact S) (hpos : ∀ V ∈ S, 0 < (DensityValues.ofCoords V).metric.det) :
    ∃ C ≥ (0 : ℝ), ∀ V ∈ S, ∀ D : RateCoordinates, ∀ i j : AuxiliaryJet,
      ‖fieldHessianCoefficient c (V,D) (i,j)‖ ≤
        match i,j with
        | .inl _, .inl _ => C * ‖D‖ ^ 2
        | .inr _, .inr _ => C
        | _,_ => C * ‖D‖ := by
  let K := S ×ˢ Metric.closedBall (0 : RateCoordinates) 1
  have hK : IsCompact K := hS.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (fun Z hZ => (fieldHessianCoefficient_continuousAt c Z (hpos Z.1 hZ.1)).continuousWithinAt)
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  have hbound (V : ValueCoordinates) (hV : V ∈ S) (D : RateCoordinates)
      (hD : ‖D‖ ≤ 1) (i j : AuxiliaryJet) : ‖fieldHessianCoefficient c (V,D) (i,j)‖ ≤ C := by
    have hD' : D ∈ Metric.closedBall (0 : RateCoordinates) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hD
    exact (norm_le_pi_norm (fieldHessianCoefficient c (V,D)) (i,j)).trans
      ((hB (V,D) ⟨hV,hD'⟩).trans (le_max_right _ _))
  refine ⟨C, hC, fun V hV D i j => ?_⟩
  have hvv (i j : AuxiliarySlot) :
      ‖fieldHessianCoefficient c (V,D) (.inl i,.inl j)‖ ≤ C * ‖D‖ ^ 2 := by
    by_cases h : D = 0
    · have he := fieldHessianCoefficient_vv_scale c V D (hpos V hV) 0 i j
      simp only [h, zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at he
      simp only [h, he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
    · let q := ‖D‖
      have hq : 0 < q := norm_pos_iff.mpr h
      have hnorm : ‖q⁻¹ • D‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
        exact (inv_mul_cancel₀ hq.ne').le
      have hrep : q • (q⁻¹ • D) = D := by rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
      have he := fieldHessianCoefficient_vv_scale c V (q⁻¹ • D) (hpos V hV) q i j
      rw [hrep] at he
      rw [he, norm_mul, Real.norm_of_nonneg (sq_nonneg q), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbound V hV _ hnorm _ _) (sq_nonneg _)
  have hvg (i : AuxiliarySlot) (j : AuxiliarySlot × Axis) :
      ‖fieldHessianCoefficient c (V,D) (.inl i,.inr j)‖ ≤ C * ‖D‖ := by
    by_cases h : D = 0
    · have he := fieldHessianCoefficient_vg_scale c V D (hpos V hV) 0 i j
      simp only [h, zero_smul, zero_mul] at he
      simp only [h, he, norm_zero, mul_zero, le_refl]
    · let q := ‖D‖
      have hq : 0 < q := norm_pos_iff.mpr h
      have hnorm : ‖q⁻¹ • D‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
        exact (inv_mul_cancel₀ hq.ne').le
      have hrep : q • (q⁻¹ • D) = D := by rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
      have he := fieldHessianCoefficient_vg_scale c V (q⁻¹ • D) (hpos V hV) q i j
      rw [hrep] at he
      rw [he, norm_mul, Real.norm_of_nonneg hq.le, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbound V hV _ hnorm _ _) hq.le
  rcases i with i | i <;> rcases j with j | j
  · exact hvv i j
  · exact hvg i j
  · rw [fieldHessianCoefficient_symm c V D (hpos V hV)]
    exact hvg j i
  · rw [fieldHessianCoefficient_gg_zero c V D (hpos V hV)]
    exact hbound V hV 0 (by simp) _ _

/-- A compact positive value range and a spatial L³ rate field supply
the three absolute coefficients in L∞, L³ and L^(3/2). -/
theorem fieldHessianCoefficient_memLp (c : Constants)
    {V : Space3 → ValueCoordinates} {D : Space3 → RateCoordinates}
    (hV : Continuous V) (hD : Continuous D) (hDL : MemLp D 3 volume)
    {S : Set ValueCoordinates} (hS : IsCompact S)
    (hpos : ∀ V ∈ S, 0 < (DensityValues.ofCoords V).metric.det) (hVS : ∀ x, V x ∈ S)
    (i j : AuxiliaryJet) :
    MemLp (fun x => fieldHessianCoefficient c (V x,D x) (i,j)) (coefficientExponent i j) volume := by
  obtain ⟨C, hC, hbound⟩ := fieldHessianCoefficient_bound_on_compact c hS hpos
  have hcont (i j : AuxiliaryJet) : Continuous (fun x => fieldHessianCoefficient c (V x,D x) (i,j)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (densityJetCoefficient_continuousAt_coords c (V x,D x) (hpos _ (hVS x)) i j).comp
        (f := fun x => (V x,D x)) (hV.prodMk hD).continuousAt
  let g : Function3 := fun x => ‖D x‖
  have hg : MemLp g 3 volume := hDL.norm
  rcases i with i | i <;> rcases j with j | j
  · let _ := field_holder_three_three
    exact ((hg.mul hg : MemLp (g * g) (3/2) volume).const_mul C).mono'
      (hcont (.inl i) (.inl j)).aestronglyMeasurable
      (.of_forall fun x => by
        simpa only [Pi.mul_apply, g, pow_two] using hbound (V x) (hVS x) (D x) (.inl i) (.inl j))
  · exact (hg.const_mul C).mono' (hcont (.inl i) (.inr j)).aestronglyMeasurable
      (.of_forall fun x => hbound (V x) (hVS x) (D x) (.inl i) (.inr j))
  · exact (hg.const_mul C).mono' (hcont (.inr i) (.inl j)).aestronglyMeasurable
      (.of_forall fun x => hbound (V x) (hVS x) (D x) (.inr i) (.inl j))
  · exact memLp_top_of_bound (hcont (.inr i) (.inr j)).aestronglyMeasurable C
      (.of_forall fun x => hbound (V x) (hVS x) (D x) (.inr i) (.inr j))

/-- The actual canonical kernel at a radial continuation entrance admits
all three multiplier representatives in spatial Lebesgue measure. -/
theorem continuation_centre_canonicalHessianKernel_memLp
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (i j : AuxiliaryJet) :
    MemLp (canonicalHessianKernel units (A.y t) (A.a t) i j) (coefficientExponent i j) volume := by
  obtain ⟨I, _, _, htI, _, _, _, d, hd, _, _, _, ⟨B,hchart⟩, _⟩ :=
    A.moves {t} isCompact_singleton
  have ht : t ∈ I := htI (by simp)
  obtain ⟨_, hy, _, _, _, hstat, _⟩ := A.lift t
  have hb := hchart t ht
  have hder := onBranch_memLp_derivative hb hy (by simpa only [sub_self, xNorm_zero] using hd)
  rw [hb.1] at hder
  obtain ⟨_, _, hD⟩ := baseDensityRates_lpNorm_three units
  have hsmall : SmallBranch.smallAux (SmallBranch.auxNorm (A.a t) + 1) (A.a t) :=
    ⟨hder, lt_add_one _⟩
  obtain ⟨hDL, _⟩ := hD (A.y t) (A.a t) _ hy hstat hsmall
  obtain ⟨hV, hD⟩ := baseCoords_continuous hstat hy
  obtain ⟨R, m, hm, hmargin⟩ := continuation_centre_value_margin A t
  let S := Metric.closedBall (0 : ValueCoordinates) R ∩
    {v : ValueCoordinates | m ≤ (DensityValues.ofCoords v).metric.det}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const valueCoord_det_continuous)
  have hpos (V : ValueCoordinates) (hV : V ∈ S) :
      0 < (DensityValues.ofCoords V).metric.det := hm.trans_le hV.2
  have hVS (x : Space3) : (baseDensityValues units (A.y t) (A.a t) x).coords ∈ S :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using (hmargin x).1, (hmargin x).2⟩
  have he (x : Space3) :
      fieldHessianCoefficient units
        ((baseDensityValues units (A.y t) (A.a t) x).coords,
          (baseDensityRates units (A.y t) (A.a t) x).coords) (i,j) =
        canonicalHessianKernel units (A.y t) (A.a t) i j x := by
    have hV' (V : DensityValues) : DensityValues.ofCoords V.coords = V := by cases V; rfl
    have hD' (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
    simp only [fieldHessianCoefficient, hV', hD', canonicalHessianKernel]
  rw [← funext he]
  exact fieldHessianCoefficient_memLp units hV hD hDL hS hpos hVS i j

end QG.Scalar.Geometry.Dirichlet
