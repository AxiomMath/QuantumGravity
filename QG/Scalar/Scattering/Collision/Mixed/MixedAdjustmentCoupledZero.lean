import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornLimit
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-! The coupled zero-profile defect in the weighted Cartesian rest reading. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre physicalRestCentre_massParameter from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private mixedAdjustmentIsolated_zero_eq from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornLimit
open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

private theorem abs_norm_sq_add_sub_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    |‖x + y‖ ^ 2 - ‖x‖ ^ 2| ≤ (2 * ‖x‖ + ‖y‖) * ‖y‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x + y‖ + ‖x‖)]
  have h := abs_norm_sub_norm_le (x + y) x
  rw [add_sub_cancel_left] at h
  refine mul_le_mul ?_ h (abs_nonneg _) (by positivity)
  linarith only [norm_add_le x y]

/-- The centre's vertex scale tends to zero from the positive side, and the
quarter-power reserve absorbs every fixed logarithmic power. -/
private theorem tendsto_mixedCorrectionRatio (k : ℝ) (hk : 0 < k) (b : ℕ) :
    Tendsto (fun t : ℝ => (k * Real.sqrt t) ^ (1/4 : ℝ) *
      (1 + Real.log (1/(k * Real.sqrt t))) ^ b) (𝓝[>] 0) (𝓝 0) := by
  apply (tendsto_rpow_log_pow b).comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp ht).const_mul k
  · exact eventually_mem_nhdsWithin.mono fun t ht =>
      mul_pos hk (Real.sqrt_pos.mpr (show 0 < t from ht))

/-- On the selected antitone caps the zero-profile coupled defect supplies
`hzero` in `existsUnique_fixedTotalMixedAdjustment`. The estimate uses the
physical weighted rest-space L² norm, uniformly in the trial ceiling and
in the full unitary groups. -/
theorem exists_mixedAdjustmentCoupledDefect_zero_le_uniform (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (base : CollisionData), ∃ e > (0 : ℝ),
        ∀ widths : CollisionData, (∀ d, widths.R d ≤ R d) → widths.Rs ≤ 1/2 →
          let A := withExitRadii base widths
          ∀ {T : ℝ} (G : MixedAdjustmentGroups c T) (t : PositiveMassParameter),
          t.val < e → |mixedAdjustmentCoupledDefect A c G 0 t| ≤
            (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 2 := by
  obtain ⟨R, hR, hRp, hRc, hCorrection⟩ := exists_norm_fixedTotalMixedDeflectionCorrection_le cap hcap
  refine ⟨R, hR, hRp, hRc, fun c base => ?_⟩
  obtain ⟨C, hC, b, hCorr⟩ := hCorrection c
  let B := ‖mixedRestBornBase c‖ + 1
  let κ := physicalMixedAdjustmentSlope base
  let δ := min 1 (κ / (2 * (2 * B + 1)))
  let k := c.vertex * c.mass
  have hB : 0 < B := by dsimp [B]; positivity
  have hk : 0 < k := mul_pos (vertex_pos c) (planck_pos c)
  have hκ : 0 < κ := physicalMixedAdjustmentSlope_pos base
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hκ (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδκ : δ ≤ κ / (2 * (2 * B + 1)) := min_le_right _ _
  have hIB : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖unadjustedMixedRestReading base c t‖ < B :=
    (tendsto_unadjustedMixedRestReading_born base c).norm.eventually
      (gt_mem_nhds (by dsimp [B]; linarith))
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hz1 : ∀ᶠ t : ℝ in 𝓝[>] 0, k * Real.sqrt t < 1 := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h : Tendsto (fun t : ℝ => k * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp ht).const_mul k
    exact h.eventually (gt_mem_nhds zero_lt_one)
  have hratio := (tendsto_mixedCorrectionRatio k hk b).const_mul (C / k)
  rw [mul_zero] at hratio
  have hrδ := hratio.eventually (gt_mem_nhds hδ)
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖unadjustedMixedRestReading base c t‖ < B ∧ t < 1 ∧
      k * Real.sqrt t < 1 ∧ (C / k) * ((k * Real.sqrt t) ^ (1/4 : ℝ) *
        (1 + Real.log (1/(k * Real.sqrt t))) ^ b) < δ := by
    filter_upwards [hIB, ht1, hz1, hrδ] with t hI ht hz hr
    exact ⟨hI, ht, hz, hr⟩
  obtain ⟨e, he, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  refine ⟨e, he, ?_⟩
  intro widths hA hRs A T G t ht
  obtain ⟨hI, ht1, hz1, hr⟩ := hsmall (show t.val ∈ Ioo 0 e from ⟨t.property, ht⟩)
  let z := k * Real.sqrt t.val
  have hz : 0 < z := mul_pos hk (Real.sqrt_pos.mpr t.property)
  let x := mixedAdjustmentIsolated A c (0 : MixedAdjustmentTrial T) t
  let y := mixedAdjustmentCorrection A c G (0 : MixedAdjustmentTrial T) t
  have hx : ‖x‖ ≤ B := by
    dsimp only [x]
    rw [mixedAdjustmentIsolated_zero_eq]
    exact hI.le
  have hz_eq : c.vertex * invariantMass (physicalRestCentre c t) = z := by
    have h := mul_nonneg (planck_pos c).le (Real.sqrt_nonneg t.val)
    change c.vertex * invariantMass (c.mass * Real.sqrt t.val, 0) = z
    rw [invariantMass_rest _ h]
    exact (mul_assoc _ _ _).symm
  have hy_raw := hCorr A hA hRs (physicalRestCentre c t) (hz_eq.symm ▸ hz1)
    (mixedAdjustmentProfile (0 : MixedAdjustmentTrial T)) (continuousOn_mixedAdjustmentProfile _) (G 0 t)
  rw [hz_eq, physicalRestCentre_massParameter] at hy_raw
  have hlog : 0 ≤ (1 + Real.log (1/z)) ^ b := by
    have h := Real.log_nonneg ((one_le_div hz).2 hz1.le)
    positivity
  have hzp : z ≤ z ^ (1/4 : ℝ) := by
    calc
      z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hz hz1.le (by norm_num)
  have hrat : (C / k) * (z * (1 + Real.log (1/z)) ^ b) ≤ δ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzp hlog)
      (div_nonneg hC hk.le)).trans hr.le
  have heq : C * t.val ^ 2 * (1 + Real.log (1/z)) ^ b =
      ((C / k) * (z * (1 + Real.log (1/z)) ^ b)) * mixedProfileWeight t := by
    dsimp only [z, mixedProfileWeight]
    rw [Real.sqrt_eq_rpow]
    calc
      _ = C * (t.val ^ (1 / 2 : ℝ) * t.val ^ (3 / 2 : ℝ)) * (1 + Real.log (1 / (k * t.val ^ (1/2 : ℝ)))) ^ b := by
        rw [← Real.rpow_add t.property, show (1/2 : ℝ) + 3/2 = 2 by norm_num, Real.rpow_ofNat]
      _ = _ := by field_simp [hk.ne']
  have hw : 0 ≤ mixedProfileWeight t := Real.rpow_nonneg t.property.le _
  have hw1 : mixedProfileWeight t ≤ 1 := by
    unfold mixedProfileWeight
    exact Real.rpow_le_one t.property.le ht1.le (by norm_num)
  have hy : ‖y‖ ≤ δ * mixedProfileWeight t := hy_raw.trans (heq.trans_le
    (mul_le_mul_of_nonneg_right hrat hw))
  have hy1 : ‖y‖ ≤ 1 := hy.trans
    (((mul_le_mul_of_nonneg_left hw1 hδ.le).trans_eq (mul_one δ)).trans hδ1)
  change |‖x + y‖ ^ 2 - ‖x‖ ^ 2| ≤ (κ * mixedProfileWeight t) / 2
  calc
    _ ≤ (2 * ‖x‖ + ‖y‖) * ‖y‖ := abs_norm_sq_add_sub_le x y
    _ ≤ (2 * B + 1) * (δ * mixedProfileWeight t) := by gcongr
    _ ≤ (2 * B + 1) * ((κ / (2 * (2 * B + 1))) * mixedProfileWeight t) := by gcongr
    _ = _ := by
      have hn : 2 * B + 1 ≠ 0 := by positivity
      field_simp

theorem exists_mixedAdjustmentCoupledDefect_zero_le (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (c : Constants) (A : CollisionData), (∀ d, A.R d ≤ R d) → A.Rs ≤ 1/2 →
        ∃ e > (0 : ℝ), ∀ {T : ℝ} (G : MixedAdjustmentGroups c T) (t : PositiveMassParameter),
          t.val < e → |mixedAdjustmentCoupledDefect A c G 0 t| ≤
            (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 2 := by
  obtain ⟨R,ha,hp,hc,h⟩ := exists_mixedAdjustmentCoupledDefect_zero_le_uniform cap hcap
  refine ⟨R,ha,hp,hc,fun c A hA hs => ?_⟩
  obtain ⟨e,he,hzero⟩ := h c A
  exact ⟨e,he,hzero A hA hs⟩

end QG.Scalar.Scattering
