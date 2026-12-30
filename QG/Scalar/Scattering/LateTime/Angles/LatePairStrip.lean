import QG.Scalar.Scattering.LateTime.Groups.LateTangent

/-! A two-momentum angular strip under product Lebesgue measure. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

theorem late_pair_strip (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ i j : Fin n, i ≠ j → ∀ δ ≥ (0 : ℝ),
    (volume : Measure (Shell n))
      {p | ‖p‖ ≤ 1 ∧ ‖unitDirection (p i) - unitDirection (p j)‖ ≤ δ}
        ≤ ENNReal.ofReal (C * δ) := by
  cases n with
  | zero =>
    exact ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨A, hA, hStrip⟩ := late_velocity_strip
    let μ : Measure Space3 := volume
    let ν : Measure (Shell n) := volume
    let B := Metric.closedBall (0 : Shell n) 1
    have hB : MeasurableSet B := measurableSet_closedBall
    have hBfinite : ν B ≠ ⊤ := measure_closedBall_lt_top.ne
    refine ⟨A * (ν B).toReal, mul_nonneg hA.le ENNReal.toReal_nonneg, ?_⟩
    intro i j hij δ hδ
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) i
    have hSplit : MeasurePreserving split volume (μ.prod ν) :=
      volume_preserving_piFinSuccAbove _ i
    let S : Set (Space3 × Shell n) := {z | z.2 ∈ B ∧ ‖z.1‖ ≤ 1 ∧
      ‖unitDirection z.1 - unitDirection (z.2 k)‖ ≤ δ}
    have hDir : Measurable (unitDirection : Space3 → Space3) :=
      measurable_norm.inv.smul measurable_id
    have hS : MeasurableSet S := (hB.preimage measurable_snd).inter
      ((measurableSet_le measurable_fst.norm measurable_const).inter
        (measurableSet_le ((hDir.comp measurable_fst).sub
          (hDir.comp ((measurable_pi_apply k).comp measurable_snd))).norm measurable_const))
    have hSubset : {p : Shell (n+1) | ‖p‖ ≤ 1 ∧
        ‖unitDirection (p i) - unitDirection (p j)‖ ≤ δ} ⊆ split ⁻¹' S := by
      rintro p ⟨hp, hpDir⟩
      change (fun l => p (i.succAbove l)) ∈ B ∧ ‖p i‖ ≤ 1 ∧
        ‖unitDirection (p i) - unitDirection (p (i.succAbove k))‖ ≤ δ
      refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
        fun l => (norm_le_pi_norm p (i.succAbove l)).trans hp),
        (norm_le_pi_norm p i).trans hp, ?_⟩
      simpa only [hk] using hpDir
    calc
      _ ≤ (volume : Measure (Shell (n+1))) (split ⁻¹' S) := measure_mono hSubset
      _ = (μ.prod ν) S := hSplit.measure_preimage hS.nullMeasurableSet
      _ = ∫⁻ u, μ ((fun v => (v,u)) ⁻¹' S) ∂ν := Measure.prod_apply_symm hS
      _ ≤ ∫⁻ u, B.indicator (fun _ => ENNReal.ofReal (A * δ)) u ∂ν := by
        apply lintegral_mono
        intro u
        by_cases hu : u ∈ B
        · rw [indicator_of_mem hu]
          simpa only [μ, S, hu, true_and, preimage_ofPred_eq, Prod.fst, Prod.snd,
            add_zero, one_pow, mul_one] using
            hStrip (unitDirection (u k)) 0 1 zero_lt_one δ hδ
        · simp [S, hu]
      _ = ENNReal.ofReal (A * (ν B).toReal * δ) := by
        rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
        rw [show A * (ν B).toReal * δ = (A * δ) * (ν B).toReal by ring,
          ENNReal.ofReal_mul (mul_nonneg hA.le hδ), ENNReal.ofReal_toReal hBfinite]

end QG.Scalar.Scattering
