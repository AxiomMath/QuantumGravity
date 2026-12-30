import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosine
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornMeasured
import QG.Scalar.Scattering.Collision.Angular.PairAngles

/-! Relative-cosine pushforward of the two normalized rest-sphere measures. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

private theorem finite_measure_eq_of_positive_caps (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hM : μ univ = ν univ)
    (hμ : Measure.map (fun b : ℝ => -b) μ = μ)
    (hν : Measure.map (fun b : ℝ => -b) ν = ν)
    (hpos : ∀ b > 0, μ (Ioi b) = ν (Ioi b)) : μ = ν := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : μ (Ioi 0) = ν (Ioi 0) := by
    let r (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hr : ∀ n : ℕ, 0 < r n := fun n => by unfold r; positivity
    have hm : Monotone (fun n => Ioi (r n)) := by
      intro n m hnm x hx
      have hn : (n : ℝ) ≤ m := by exact_mod_cast hnm
      have hstep : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact hstep.trans_lt hx
    have hu : (⋃ n, Ioi (r n)) = Ioi 0 := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        exact (hr n).trans hn
      · intro hx
        obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (show 0 < x from hx)).exists
        exact mem_iUnion.mpr ⟨n, hn⟩
    rw [← hu, hm.measure_iUnion, hm.measure_iUnion]
    simp_rw [hpos _ (hr _)]
  have hclosed (b : ℝ) (hb : 0 < b) : μ (Ici b) = ν (Ici b) := by
    let r (n : ℕ) := b - b * (1 / (((n+1 : ℕ) : ℝ) + 1))
    have hr (n : ℕ) : 0 < r n ∧ r n < b := by
      have hs : (0 : ℝ) < (((n+1 : ℕ) : ℝ) + 1) := by positivity
      have hp : 0 < 1 / (((n+1 : ℕ) : ℝ) + 1) := by positivity
      have hl : 1 / (((n+1 : ℕ) : ℝ) + 1) < 1 := by
        rw [div_lt_iff₀ hs, one_mul]
        norm_cast
        omega
      exact ⟨sub_pos.mpr (mul_lt_of_lt_one_right hb hl), sub_lt_self _ (mul_pos hb hp)⟩
    have ht : Tendsto r atTop (𝓝 b) := by
      have ht' := (tendsto_const_nhds (x := b)).sub
        ((hlim.comp (tendsto_add_atTop_nat 1)).const_mul b)
      simpa [r, Function.comp_def] using ht'
    have hm : Antitone (fun n => Ioi (r n)) := by
      intro n m hnm
      apply Ioi_subset_Ioi
      unfold r
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_left _ hb.le
      apply one_div_le_one_div_of_le (by positivity)
      norm_cast
      omega
    have hi : (⋂ n, Ioi (r n)) = Ici b := by
      ext x
      constructor
      · intro hx
        exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds
          (fun n => (mem_iInter.mp hx n : r n < x).le)
      · intro hx
        exact mem_iInter.mpr fun n => (hr n).2.trans_le hx
    rw [← hi, hm.measure_iInter (fun _ => nullMeasurableSet_Ioi) ⟨0, measure_ne_top _ _⟩,
      hm.measure_iInter (fun _ => nullMeasurableSet_Ioi) ⟨0, measure_ne_top _ _⟩]
    simp_rw [hpos _ (hr _).1]
  apply Measure.ext_of_Iic
  intro b
  by_cases hb : 0 ≤ b
  · obtain hb | rfl := hb.lt_or_eq
    all_goals
      rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
        measure_compl measurableSet_Ioi (measure_ne_top _ _), hM]
    · rw [hpos _ hb]
    · rw [hzero]
  · have hm (η : Measure ℝ) (h : Measure.map (fun x : ℝ => -x) η = η) :
        η (Iic b) = η (Ici (-b)) := by
      conv_lhs => rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic]
      congr 1
      ext x
      change -x ≤ b ↔ -b ≤ x
      constructor <;> intro h <;> linarith
    rw [hm μ hμ, hm ν hν, hclosed _ (neg_pos.mpr (lt_of_not_ge hb))]

private def poleCosine (u : Angle) (v : Angle) : ℝ := ⟪u.val,v.val⟫_ℝ

private theorem poleCosine_measurable (u : Angle) : Measurable (poleCosine u) := by
  unfold poleCosine
  fun_prop

private def cosineDensity (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal c • volume.restrict (Ioo (-1 : ℝ) 1)

private theorem cosineDensity_neg (c : ℝ) :
    Measure.map (fun x : ℝ => -x) (cosineDensity c) = cosineDensity c := by
  have hn : Measurable (fun x : ℝ => -x) := by fun_prop
  have he : (fun x : ℝ => -x) ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1) 1 := by
    ext x
    change (-1 < -x ∧ -x < 1) ↔ -1 < x ∧ x < 1
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  unfold cosineDensity
  rw [Measure.map_smul _ hn.aemeasurable]
  congr 1
  conv_lhs => rw [← he, ← measurableEmbedding_neg.restrict_map, Measure.map_neg_eq_self]

private theorem poleCosine_push (u : Angle) :
    Measure.map (poleCosine u) phaseTwo = cosineDensity (1 / (16 * Real.pi)) := by
  let μ := Measure.map (poleCosine u) phaseTwo
  let ν := cosineDensity (1 / (16 * Real.pi))
  have hμ : Measure.map (fun x : ℝ => -x) μ = μ := by
    let R := LinearIsometryEquiv.neg ℝ (E := Space3)
    have hR := (angleIsometry_measurePreserving R)
    have he : (fun x : ℝ => -x) ∘ poleCosine u = poleCosine u ∘ angleIsometry R := by
      funext v
      change -⟪u.val,v.val⟫_ℝ = ⟪u.val, -v.val⟫_ℝ
      rw [inner_neg_right]
    rw [show μ = Measure.map (poleCosine u) phaseTwo from rfl,
      Measure.map_map (by fun_prop) (poleCosine_measurable u), he,
      ← Measure.map_map (poleCosine_measurable u) hR.measurable, hR.map_eq]
  have hνfinite : IsFiniteMeasure ν := by
    have hs : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      rw [isFiniteMeasure_restrict, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    exact @Measure.smul_finite _ _ _ hs _ ENNReal.ofReal_ne_top
  have hν := cosineDensity_neg (1 / (16 * Real.pi))
  refine @finite_measure_eq_of_positive_caps μ ν inferInstance hνfinite ?_ hμ hν ?_
  · rw [show μ = Measure.map (poleCosine u) phaseTwo from rfl,
      Measure.map_apply (poleCosine_measurable u) MeasurableSet.univ, Set.preimage_univ,
      phaseTwo_univ_eq]
    unfold ν cosineDensity
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (16 * Real.pi))]
    congr 1
    ring
  · intro b hb
    rw [show μ = Measure.map (poleCosine u) phaseTwo from rfl,
      Measure.map_apply (poleCosine_measurable u) measurableSet_Ioi]
    change phaseTwo {v | b < ⟪u.val,v.val⟫_ℝ} = _
    unfold ν cosineDensity
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi]
    have hI : Ioi b ∩ Ioo (-1 : ℝ) 1 = Ioo b 1 := by
      ext x
      rw [mem_inter_iff, mem_Ioi, mem_Ioo, mem_Ioo]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, by linarith [h.1], h.2⟩
    rw [hI, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (16 * Real.pi))]
    by_cases hb1 : b < 1
    · rw [phaseTwo_cosineCap u hb hb1]
      congr 1
      ring
    · have hz : {v : Angle | b < ⟪u.val,v.val⟫_ℝ} = ∅ := by
        ext v
        rw [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact not_lt.mpr ((abs_le.mp (angle_fraction u v).1).2.trans (le_of_not_gt hb1))
      rw [hz, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hb1))

/-- The actual pushforward of the product phase measure along the relative
cosine. Both angular phases here are the physical measures. -/
theorem mixedRestRelativeCosine_push :
    Measure.map mixedRestRelativeCosine (phaseTwo.prod phaseTwo) =
      ENNReal.ofReal (1 / (128 * Real.pi ^ 2)) • volume.restrict (Ioo (-1 : ℝ) 1) := by
  have hm : Measurable mixedRestRelativeCosine := by unfold mixedRestRelativeCosine; fun_prop
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have hx (v : Angle) : phaseTwo (Prod.mk v ⁻¹' (mixedRestRelativeCosine ⁻¹' s)) =
      cosineDensity (1 / (16 * Real.pi)) s := by
    rw [← poleCosine_push v, Measure.map_apply (poleCosine_measurable v) hs]
    congr 1
    ext w
    simp [mixedRestRelativeCosine, poleCosine, real_inner_comm]
  simp_rw [hx]
  rw [lintegral_const, phaseTwo_univ_eq, cosineDensity, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  congr 1
  ring

end QG.Scalar.Scattering
