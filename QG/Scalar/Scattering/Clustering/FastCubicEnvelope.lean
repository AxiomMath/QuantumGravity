import QG.Scalar.Scattering.Trees.Expansion.FastTreeMajorant

/-! Single-coordinate cubic envelopes and their relative momentum marginals. -/

noncomputable section
open Filter MeasureTheory Metric Set

namespace QG.Scalar.Scattering
open ScalarModel

open private localPole_integrable from QG.Scalar.Fields.Returns.Laws.RareIntegral

/-- The inverse square-root envelope of any coordinate is L² on a
compact momentum set in product Lebesgue measure. -/
theorem fastCubic_envelope {n : ℕ} (i : Fin n) {K : Set (Shell n)} (hK : IsCompact K) (C : ℝ) :
    MemLp (K.indicator (fun k => C / Real.sqrt ‖k i‖)) 2 volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let D := ball (0 : Space3) (R + 1)
  have hBox : K ⊆ univ.pi (fun _ : Fin n => D) := by
    intro k hk
    refine mem_pi.mpr fun j _ => ?_
    exact mem_ball_zero_iff.mpr ((norm_le_pi_norm k j).trans_lt (by linarith [hR k hk]))
  have hD₂ : IntegrableOn (fun q : Space3 => (‖q‖ ^ 2)⁻¹) D volume :=
    (integrable_indicator_iff measurableSet_ball).mp (localPole_integrable (R + 1))
  have hD₁ : IntegrableOn (fun q : Space3 => ‖q‖⁻¹) D volume := by
    have hOne : IntegrableOn (fun _ : Space3 => (1 : ℝ)) D volume :=
      integrableOn_const measure_ball_lt_top.ne
    refine (hOne.add hD₂).mono' (by fun_prop) (.of_forall fun q => ?_)
    change ‖‖q‖⁻¹‖ ≤ 1 + (‖q‖ ^ 2)⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg q)), ← inv_pow]
    nlinarith [sq_nonneg (‖q‖⁻¹ - 1), inv_nonneg.mpr (norm_nonneg q)]
  let ν : Fin n → Measure Space3 := fun _ => volume.restrict D
  have hFinite : ∀ j, IsFiniteMeasure (ν j) :=
    fun _ => isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hPole : IntegrableOn (fun k : Shell n => ‖k i‖⁻¹) K volume := by
    refine IntegrableOn.mono_set (t := univ.pi (fun _ : Fin n => D)) ?_ hBox
    change Integrable _ ((Measure.pi (fun _ : Fin n => (volume : Measure Space3))).restrict
      (univ.pi (fun _ : Fin n => D)))
    rw [Measure.restrict_pi_pi]
    exact @integrable_comp_eval _ _ _ _ ν _ _ hFinite i _ hD₁
  rw [memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
  have hm : Measurable (fun k : Shell n => C / Real.sqrt ‖k i‖) := by fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simp_rw [div_pow, Real.sq_sqrt (norm_nonneg _), div_eq_mul_inv]
  exact hPole.const_mul (C ^ 2)

/-- On the compact product, the relative-variable envelope is integrable
and its integral in the relative momentum is L² on the outer shell. -/
theorem fastCubic_relative {n : ℕ} (i : Fin n) {K : Set (Shell n)} (hK : IsCompact K)
    {P : Set Space3} (hP : IsCompact P) (C : ℝ) :
    let M := (K ×ˢ P).indicator (fun z => C / Real.sqrt ‖z.1 i‖)
    Integrable M ((volume : Measure (Shell n)).prod volume) ∧
      MemLp (fun l => ∫ k : Space3, M (l,k)) 2 volume := by
  intro M
  let L := K.indicator (fun k => C / Real.sqrt ‖k i‖)
  let R := P.indicator (fun _ => (1 : ℝ))
  have hL : MemLp L 2 volume := fastCubic_envelope i hK C
  let : IsFiniteMeasure ((volume : Measure (Shell n)).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hLI : Integrable L volume := (integrable_indicator_iff hK.measurableSet).mpr
    (((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mp hL).integrable
      (by norm_num))
  have hRI : Integrable R volume := (integrable_indicator_iff hP.measurableSet).mpr
    (integrableOn_const hP.measure_lt_top.ne)
  have hEq (z : Shell n × Space3) : M z = L z.1 * R z.2 := by
    by_cases hl : z.1 ∈ K <;> by_cases hk : z.2 ∈ P <;> simp [M, L, R, hl, hk]
  refine ⟨(hLI.mul_prod hRI).congr (.of_forall fun z => (hEq z).symm), ?_⟩
  have hMarg (l : Shell n) : (∫ k : Space3, M (l,k)) = L l * ∫ k : Space3, R k := by
    simp only [hEq, integral_const_mul]
  exact (memLp_congr_ae (.of_forall hMarg)).mpr (hL.mul_const _)

end QG.Scalar.Scattering
