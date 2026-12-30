import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhase
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Angular cap measure reduced to sections of a Euclidean cone. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise

private def cosineCap (u : Angle) (b : ℝ) : Set Angle :=
  {v | b < ⟪u.val, v.val⟫_ℝ}

private def cosineCone (u : Angle) (b : ℝ) : Set Space3 :=
  {x | ‖x‖ < 1 ∧ b * ‖x‖ < ⟪u.val, x⟫_ℝ}

private theorem smul_cosineCap_eq_cosineCone (u : Angle) (b : ℝ) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' cosineCap u b) = cosineCone u b := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, _, ⟨a, ha, rfl⟩, rfl⟩ := Set.mem_smul.mp hx
    have hn : ‖a.val‖ = 1 := by simp
    change b < ⟪u.val, a.val⟫_ℝ at ha
    change ‖r • a.val‖ < 1 ∧ b * ‖r • a.val‖ < ⟪u.val, r • a.val⟫_ℝ
    rw [norm_smul, Real.norm_of_nonneg hr.1.le, hn, mul_one, real_inner_smul_right, mul_comm b r]
    exact ⟨hr.2, mul_lt_mul_of_pos_left ha hr.1⟩
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by
      intro h
      simp [h] at h2
    have hn := norm_pos_iff.mpr hx
    let a : Angle := ⟨‖x‖⁻¹ • x, by
      simp only [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hn.ne']⟩
    refine Set.mem_smul.mpr ⟨‖x‖, ⟨hn, h1⟩, a.val, ⟨a, ?_, rfl⟩, ?_⟩
    · change b < ⟪u.val, ‖x‖⁻¹ • x⟫_ℝ
      rw [real_inner_smul_right, ← div_eq_inv_mul]
      exact (lt_div_iff₀ hn).mpr h2
    · change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The exact physical phase measure of a cosine cap equals the volume of
the corresponding open unit cone times the prescribed normalization. -/
theorem phaseTwo_cosineCap_eq_cone (u : Angle) (b : ℝ) :
    phaseTwo {v | b < ⟪u.val, v.val⟫_ℝ} =
      ENNReal.ofReal (3 / (32 * Real.pi ^ 2)) * (volume : Measure Space3) (cosineCone u b) := by
  change phaseTwo (cosineCap u b) = _
  have hs : MeasurableSet (cosineCap u b) :=
    measurableSet_lt measurable_const (by fun_prop)
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  rw [phaseTwo, solid, Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' _ hs,
    smul_cosineCap_eq_cosineCone, hdim, ← mul_assoc]
  rw [show (↑(3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by simp,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (32 * Real.pi ^ 2)⁻¹)]
  congr 1
  ring_nf


private abbrev axialLine (u : Angle) : Submodule ℝ Space3 := ℝ ∙ u.val
private abbrev transversePlane (u : Angle) := ↥(axialLine u)ᗮ

private def axialCoordinates (u : Angle) : WithLp 2 (ℝ × transversePlane u) ≃ₗᵢ[ℝ] Space3 :=
  (LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.toSpanUnitSingleton u.val (by simp))
    (LinearIsometryEquiv.refl ℝ (transversePlane u))).trans
      (axialLine u).orthogonalDecomposition.symm

private theorem axialCoordinates_apply (u : Angle) (z : ℝ) (y : transversePlane u) :
    axialCoordinates u (WithLp.toLp 2 (z,y)) = z • u.val + y.val := by
  simp [axialCoordinates, Submodule.orthogonalDecomposition_symm_apply]

private theorem norm_axialCoordinates_sq (u : Angle) (z : ℝ) (y : transversePlane u) :
    ‖axialCoordinates u (WithLp.toLp 2 (z,y))‖ ^ 2 = z ^ 2 + ‖y‖ ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private theorem inner_axialCoordinates (u : Angle) (z : ℝ) (y : transversePlane u) :
    ⟪u.val, axialCoordinates u (WithLp.toLp 2 (z,y))⟫_ℝ = z := by
  have hy : ⟪u.val, y.val⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  rw [axialCoordinates_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [hy]

private theorem transverse_finrank (u : Angle) : Module.finrank ℝ (transversePlane u) = 2 := by
  have h := (axialLine u).finrank_add_finrank_orthogonal
  change Module.finrank ℝ (axialLine u) + Module.finrank ℝ (transversePlane u) = _ at h
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hl : Module.finrank ℝ (axialLine u) = 1 := finrank_span_singleton hn
  rw [hl, show Module.finrank ℝ Space3 = 3 by simp [Space3]] at h
  omega

private def cosineConeSlice (u : Angle) (b z : ℝ) : Set (transversePlane u) :=
  {y | axialCoordinates u (WithLp.toLp 2 (z,y)) ∈ cosineCone u b}

private theorem cosineConeSlice_eq (u : Angle) {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (z : ℝ) :
    cosineConeSlice u b z =
      if 0 < z ∧ z < 1 then
        ball 0 (Real.sqrt (if z ≤ b then (1 / b ^ 2 - 1) * z ^ 2 else 1 - z ^ 2))
      else ∅ := by
  ext y
  let x := axialCoordinates u (WithLp.toLp 2 (z,y))
  have hx : ‖x‖^2 = z^2 + ‖y‖^2 := norm_axialCoordinates_sq u z y
  change (‖x‖ < 1 ∧ b * ‖x‖ < ⟪u.val, x⟫_ℝ) ↔ _
  rw [show ⟪u.val,x⟫_ℝ = z from inner_axialCoordinates u z y]
  have hxn : 0 ≤ ‖x‖ := norm_nonneg _
  have hyn : 0 ≤ ‖y‖ := norm_nonneg _
  have hzz : z ≤ ‖x‖ := by
    apply (le_abs_self z).trans
    apply (sq_le_sq₀ (abs_nonneg _) hxn).mp
    rw [sq_abs, hx]
    exact le_add_of_nonneg_right (sq_nonneg ‖y‖)
  by_cases hz : 0 < z ∧ z < 1
  · rw [ite_eq_left hz, mem_ball, dist_zero_right]
    rw [← sq_lt_sq₀ hxn (by norm_num : (0 : ℝ) ≤ 1), hx,
      ← sq_lt_sq₀ (mul_nonneg hb.le hxn) hz.1.le, mul_pow, hx]
    have hb2 : 0 < b ^ 2 := by positivity
    have hratio : 0 ≤ 1 / b ^ 2 - 1 := by
      apply sub_nonneg.mpr
      rw [le_div_iff₀ hb2]
      nlinarith
    have hz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hineq : b^2 * (z^2 + ‖y‖^2) < z^2 ↔ ‖y‖^2 < (1/b^2-1)*z^2 := by
      have he : (1 / b^2 - 1) * z^2 = (z^2 - b^2*z^2) / b^2 := by
        field_simp
      rw [he, lt_div_iff₀ hb2]
      constructor <;> intro h <;> nlinarith only [h]
    rw [hineq]
    have hab : (1/b^2-1)*z^2 ≤ 1-z^2 ↔ z ≤ b := by
      rw [show (1/b^2-1)*z^2 = z^2/b^2-z^2 by ring,
        sub_le_sub_iff_right, div_le_iff₀ hb2, one_mul, sq_le_sq₀ hz.1.le hb.le]
    split_ifs with h
    · have hs := mul_nonneg hratio (sq_nonneg z)
      rw [← sq_lt_sq₀ hyn (Real.sqrt_nonneg _), Real.sq_sqrt hs]
      constructor
      · exact And.right
      · intro hh
        exact ⟨by linarith [hh.trans_le (hab.mpr h)], hh⟩
    · rw [← sq_lt_sq₀ hyn (Real.sqrt_nonneg _), Real.sq_sqrt hz2]
      have hlt : 1-z^2 < (1/b^2-1)*z^2 := lt_of_not_ge (mt hab.mp h)
      exact ⟨fun hh => by linarith [hh.1], fun hh => ⟨by linarith, hh.trans hlt⟩⟩
  · rw [ite_eq_right hz]
    simp only [mem_empty_iff_false, iff_false]
    intro h
    exact hz ⟨(mul_nonneg hb.le hxn).trans_lt h.2, hzz.trans_lt h.1⟩


private theorem cosineCone_volume (u : Angle) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (volume : Measure Space3) (cosineCone u b) =
      ENNReal.ofReal (2 * Real.pi / 3 * (1 - b)) := by
  let S := cosineCone u b
  let F := axialCoordinates u
  let f : (ℝ × transversePlane u) ≃ᵐ Space3 :=
    (MeasurableEquiv.toLp 2 _).trans F.toMeasurableEquiv
  have hf : MeasurePreserving f := (WithLp.volume_preserving_toLp _ _).trans F.measurePreserving
  have hS : MeasurableSet S := by
    exact (measurableSet_lt
      (show Measurable (fun x : Space3 => ‖x‖) by fun_prop) measurable_const).inter
      (measurableSet_lt (show Measurable (fun x : Space3 => b * ‖x‖) by fun_prop)
        (show Measurable (fun x : Space3 => ⟪u.val, x⟫_ℝ) by fun_prop))
  have hvol : (volume : Measure Space3) S =
      (volume : Measure ℝ).prod (volume : Measure (transversePlane u)) (f ⁻¹' S) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.measure_preimage hS.nullMeasurableSet).symm
  rw [hvol, Measure.prod_apply (hf.measurable hS)]
  change (∫⁻ z : ℝ, volume (cosineConeSlice u b z)) = _
  let g (z : ℝ) := Real.pi * ((1/b^2 - 1) * z^2)
  let h (z : ℝ) := Real.pi * (1 - z^2)
  have hgm : Continuous g := by unfold g; fun_prop
  have hhm : Continuous h := by unfold h; fun_prop
  have hgpos : ∀ z, 0 ≤ g z := fun z =>
    mul_nonneg Real.pi_pos.le (mul_nonneg
      (sub_nonneg.mpr ((le_div_iff₀ (by positivity : 0 < b^2)).mpr (by nlinarith)))
      (sq_nonneg z))
  have hhpos : ∀ z ∈ Ioc b 1, 0 ≤ h z := by
    intro z hz
    unfold h
    have hz0 := hb.trans hz.1
    exact mul_nonneg Real.pi_pos.le (by nlinarith [hz.2])
  have calcSlice (r : ℝ) (hr : 0 ≤ r) :
      (volume : Measure (transversePlane u)) (ball 0 (Real.sqrt r)) =
        ENNReal.ofReal (Real.pi * r) := by
    let : Nontrivial (transversePlane u) :=
      Module.nontrivial_of_finrank_eq_succ (transverse_finrank u)
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by
      simpa only [Nat.mul_one] using transverse_finrank u), transverse_finrank]
    norm_num
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hr,
      ← ENNReal.ofReal_mul hr, mul_comm]
  have hpoint (z : ℝ) :
      (volume : Measure (transversePlane u)) (cosineConeSlice u b z) =
        (Ioc 0 b).indicator (fun x => ENNReal.ofReal (g x)) z +
        (Ioc b 1).indicator (fun x => ENNReal.ofReal (h x)) z := by
    rw [cosineConeSlice_eq u hb hb1]
    by_cases hzb : z ∈ Ioc (0 : ℝ) b
    · have hz : 0 < z ∧ z < 1 := ⟨hzb.1, hzb.2.trans_lt hb1⟩
      have hz' : z ∉ Ioc b 1 := fun hn => hn.1.not_ge hzb.2
      have hr : 0 ≤ (1/b^2-1)*z^2 := nonneg_of_mul_nonneg_right (hgpos z) Real.pi_pos
      simp only [ite_eq_left hz, ite_eq_left hzb.2, indicator_of_mem hzb, indicator_of_notMem hz',
        add_zero, calcSlice _ hr, g]
    · by_cases hz' : z ∈ Ioc b 1
      · have hz0 := hb.trans hz'.1
        have hr : 0 ≤ 1 - z^2 := by nlinarith [hz'.2]
        rw [indicator_of_notMem hzb, indicator_of_mem hz', zero_add]
        obtain hz1 | hz1 := hz'.2.lt_or_eq
        · rw [ite_eq_left ⟨hz0,hz1⟩, ite_eq_right hz'.1.not_ge, calcSlice _ hr]
        · subst z
          simp [h]
      · have hz : ¬ (0 < z ∧ z < 1) := by
          intro hz
          exact hz' ⟨lt_of_not_ge fun hh => hzb ⟨hz.1, hh⟩, hz.2.le⟩
        simp [hz, hzb, hz']
  simp_rw [hpoint]
  rw [lintegral_add_left (hgm.measurable.ennreal_ofReal.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      (hgm.intervalIntegrable 0 b).1 (ae_of_all _ hgpos),
    ← ofReal_integral_eq_lintegral_ofReal
      (hhm.intervalIntegrable b 1).1 (ae_restrict_of_forall_mem measurableSet_Ioc hhpos)]
  rw [← ENNReal.ofReal_add
      (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc (fun z _ => hgpos z)))
      (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hhpos))]
  congr 1
  rw [← intervalIntegral.integral_of_le hb.le, ← intervalIntegral.integral_of_le hb1.le]
  unfold g h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun z : ℝ => z ^ 2) intervalIntegrable_const
      ((continuous_id.pow 2).intervalIntegrable b 1),
    intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  field_simp [hb.ne']
  ring

/-- Exact physical phase measure of an open positive-cosine cap, at every
pole in the rest sphere. -/
theorem phaseTwo_cosineCap (u : Angle) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    phaseTwo {v | b < ⟪u.val, v.val⟫_ℝ} =
      ENNReal.ofReal ((1 - b) / (16 * Real.pi)) := by
  rw [phaseTwo_cosineCap_eq_cone, cosineCone_volume u hb hb1,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 / (32 * Real.pi^2))]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

end QG.Scalar.Scattering
