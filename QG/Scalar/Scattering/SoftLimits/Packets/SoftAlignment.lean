import QG.Scalar.Scattering.Transport.FieldRadialAnalytic

/-! The hard legs avoid the soft alignment set in Cartesian shell volume. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem softShift_denominator_pos {p q : Space3} (hq : q ≠ 0)
    (hp : p ∉ Submodule.span ℝ ({q} : Set Space3)) :
    0 < ‖p‖ - ⟪p, unitDirection q⟫_ℝ := by
  have hnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hinner : ⟪p, q⟫_ℝ < ‖p‖ * ‖q‖ := by
    apply inner_lt_norm_mul_iff_real.mpr
    intro heq
    apply hp
    rw [Submodule.mem_span_singleton]
    refine ⟨‖q‖⁻¹ * ‖p‖, ?_⟩
    rw [mul_smul, ← heq, inv_smul_smul₀ hnorm.ne']
  rw [sub_pos, unitDirection, real_inner_smul_right, ← div_eq_inv_mul]
  exact (div_lt_iff₀ hnorm).mpr hinner

/-- Both denominators in the outgoing hard-leg `Tsoft` terms are nonzero
almost everywhere for Lebesgue volume on the three Cartesian momenta. -/
theorem softShift_ae_alignment :
    ∀ᵐ k : Shell 3 ∂volume, ∀ i : Fin 2,
      (nullVec (firstTwo k i)).1 -
        ⟪(nullVec (firstTwo k i)).2, unitDirection (k 2)⟫_ℝ ≠ 0 := by
  have hunit : Measurable (fun q : Space3 => unitDirection q) := by
    unfold unitDirection
    fun_prop
  have hpair (i : Fin 2) :
      ∀ᵐ z : Space3 × Shell 2 ∂(volume : Measure Space3).prod volume,
        0 < ‖z.2 i‖ - ⟪z.2 i, unitDirection z.1⟫_ℝ := by
    have hleg : Measurable (fun z : Space3 × Shell 2 => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hmeas : MeasurableSet {z : Space3 × Shell 2 |
        0 < ‖z.2 i‖ - ⟪z.2 i, unitDirection z.1⟫_ℝ} :=
      measurableSet_lt measurable_const (hleg.norm.sub (hleg.inner (hunit.comp measurable_fst)))
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    have hnonzero : ∀ᵐ q : Space3 ∂volume, q ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton (μ := (volume : Measure Space3)) (0 : Space3)
    filter_upwards [hnonzero] with q hq
    have heval : Measure.QuasiMeasurePreserving (fun p : Shell 2 => p i) volume volume :=
      Measure.quasiMeasurePreserving_fst.comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => Space3) i).quasiMeasurePreserving
    filter_upwards [heval.ae (fieldRadial_ae_off_span q hq)] with p hp
    exact softShift_denominator_pos hq hp
  have hsplit := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) (Fin.last 2)
  have h := hsplit.quasiMeasurePreserving.ae (ae_all_iff.mpr hpair)
  filter_upwards [h] with k hk i
  have hleg : k i.castSucc = firstTwo k i := by fin_cases i <;> rfl
  have hpos := hk i
  change 0 < ‖k ((Fin.last 2).succAbove i)‖ -
    ⟪k ((Fin.last 2).succAbove i), unitDirection (k 2)⟫_ℝ at hpos
  rw [Fin.succAbove_last, hleg] at hpos
  exact hpos.ne'

end QG.Scalar.Scattering
