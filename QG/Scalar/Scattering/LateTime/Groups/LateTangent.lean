import QG.Scalar.Scattering.Transport.LateDirectionStrip

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

def lateTangent (a g : Space3) : Space3 := ‖a‖^2 • g - ⟪a,g⟫_ℝ • a

theorem lateTangent_perp (a g : Space3) : ⟪a,lateTangent a g⟫_ℝ = 0 := by
  rw [lateTangent, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem lateTangent_slope (a g : Space3) :
    ⟪g,lateTangent a g⟫_ℝ = ‖a‖^2 * ‖g‖^2 - ⟪a,g⟫_ℝ^2 := by
  rw [lateTangent, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, pow_two ⟪a,g⟫_ℝ, real_inner_comm g a]

private theorem late_unit_perp {a : Space3} (ha : a ≠ 0) :
    ∃ v : Space3, ‖v‖ = 1 ∧ ⟪a,v⟫_ℝ = 0 := by
  let K := (ℝ ∙ a)ᗮ
  have hK : K ≠ ⊥ := by
    intro h
    have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
    rw [finrank_span_singleton ha] at hdim
    change 1 + Module.finrank ℝ K = Module.finrank ℝ Space3 at hdim
    have hSpace : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    rw [h, finrank_bot, hSpace] at hdim
    omega
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hpos := norm_pos_iff.mpr hw₀
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]

private theorem late_tangent_coordinate {a g v : Space3} (ha : a ≠ 0)
    (hv : ‖v‖ = 1) (hperp : ⟪a,v⟫_ℝ = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ⟪g,lateTangent a g⟫_ℝ ≤ ‖a‖^2 * δ^2) :
    |⟪g,v⟫_ℝ| ≤ δ := by
  have ha₂ : 0 < ‖a‖^2 := pow_pos (norm_pos_iff.mpr ha) _
  have hNorm : ‖lateTangent a g‖^2 = ‖a‖^2 * ⟪g,lateTangent a g⟫_ℝ := by
    calc
      ‖lateTangent a g‖^2 = ⟪‖a‖^2 • g - ⟪a,g⟫_ℝ • a, lateTangent a g⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = _ := by
        simp only [inner_sub_left, real_inner_smul_left, lateTangent_perp, mul_zero, sub_zero]
  have hBound : ‖lateTangent a g‖ ≤ ‖a‖^2 * δ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha₂.le hδ)).mp
    rw [hNorm]
    calc
      _ ≤ ‖a‖^2 * (‖a‖^2 * δ^2) := mul_le_mul_of_nonneg_left hs ha₂.le
      _ = _ := by ring
  have hInner : |⟪lateTangent a g,v⟫_ℝ| ≤ ‖lateTangent a g‖ := by
    simpa only [hv, mul_one] using abs_real_inner_le_norm (lateTangent a g) v
  have hc := hInner.trans hBound
  rw [lateTangent, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hperp, mul_zero, sub_zero, abs_mul, abs_of_pos ha₂] at hc
  exact le_of_mul_le_mul_left hc ha₂

private theorem late_direction_strip_shifted :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space3), ‖v‖ = 1 → ∀ (q : Space3) (k : ℝ),
      ∀ R > (0 : ℝ), ∀ δ ≥ (0 : ℝ),
      (volume : Measure Space3)
        {p | ‖p+q‖ ≤ R ∧ |⟪unitDirection (p+q),v⟫_ℝ - k| ≤ δ} ≤
        ENNReal.ofReal (C * R^3 * δ) := by
  obtain ⟨C, hC, hstrip⟩ := late_direction_strip
  refine ⟨C, hC, ?_⟩
  intro v hv q k R hR δ hδ
  let S : Set Space3 := {p | ‖p‖ ≤ R ∧ |⟪unitDirection p,v⟫_ℝ - k| ≤ δ}
  have hm : Measurable (unitDirection : Space3 → Space3) :=
    measurable_norm.inv.smul measurable_id
  have hS : MeasurableSet S := (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le (((hm.inner measurable_const).sub_const k).abs) measurable_const)
  change volume ((fun p : Space3 => p + q) ⁻¹' S) ≤ _
  rw [(measurePreserving_add_right (volume : Measure Space3) q).measure_preimage
    hS.nullMeasurableSet]
  exact hstrip v hv k R hR δ hδ

theorem late_tangent_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ a b q : Space3, a ≠ 0 → ∀ R > (0 : ℝ), ∀ δ ≥ (0 : ℝ),
      (volume : Measure Space3) {p | ‖p+q‖ ≤ R ∧
        let g := unitDirection (p+q) - b
        ⟪g,lateTangent a g⟫_ℝ ≤ ‖a‖^2 * δ^2} ≤ ENNReal.ofReal (C * R^3 * δ) := by
  obtain ⟨C, hC, hstrip⟩ := late_direction_strip_shifted
  refine ⟨C, hC, ?_⟩
  intro a b q ha R hR δ hδ
  obtain ⟨v, hv, hperp⟩ := late_unit_perp ha
  refine (measure_mono ?_).trans (hstrip v hv q ⟪b,v⟫_ℝ R hR δ hδ)
  rintro p ⟨hRp, hp⟩
  refine ⟨hRp, ?_⟩
  simpa only [inner_sub_left] using late_tangent_coordinate ha hv hperp hδ hp

theorem late_velocity_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ b q : Space3, ∀ R > (0 : ℝ), ∀ δ ≥ (0 : ℝ),
      (volume : Measure Space3) {p | ‖p+q‖ ≤ R ∧
        ‖unitDirection (p+q) - b‖ ≤ δ} ≤ ENNReal.ofReal (C * R^3 * δ) := by
  obtain ⟨C, hC, hstrip⟩ := late_direction_strip_shifted
  refine ⟨C, hC, ?_⟩
  intro b q R hR δ hδ
  let v := axis 0
  have hv : ‖v‖ = 1 := by simp [v, axis]
  refine (measure_mono ?_).trans (hstrip v hv q ⟪b,v⟫_ℝ R hR δ hδ)
  rintro p ⟨hRp, hp⟩
  refine ⟨hRp, ?_⟩
  have hInner : |⟪unitDirection (p+q),v⟫_ℝ - ⟪b,v⟫_ℝ| ≤ ‖unitDirection (p+q) - b‖ := by
    simpa only [inner_sub_left, hv, mul_one] using
      abs_real_inner_le_norm (unitDirection (p+q) - b) v
  exact hInner.trans hp

end QG.Scalar.Scattering
