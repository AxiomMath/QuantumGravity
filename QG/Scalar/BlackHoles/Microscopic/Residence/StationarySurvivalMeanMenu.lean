import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalSelection

/-! A survival test at the visit certified by the actual installed
numerical walk. The same lower and initial Haar factors give the
continuous menu at that date. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal ComplexOrder Topology

namespace QG.Scalar.Microscopic.StationaryFirstZeroSelection

open StationaryFirstZeroTrace
open private lowerSurvivalTrace_continuous lowerSurvivalEffect from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalSelection

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

/-- An upper bound for the mean of the original complete mixer trace
pays the conditional survival test for the original entrance rows.
The date and the two failure budgets are explicit. -/
theorem survivalMenuError_bad_of_trace_mean (N : ℕ)
    (levels : Finset ℕ) (hlevels : ∀ m : UpperLevel (d := d) initial, m.val ∈ levels)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (rows : ι → EuclideanSpace ℂ (Fin (dimension d root.val))) (hunit : ∀ i, ‖rows i‖ = 1)
    {t b₀ : ℝ} (ht : t ∈ Ioc 0 1) {b₁ : ℝ≥0∞}
    (hMean : (∫ U, (survivalEffect A root (F := F) G E (N+1) U).trace.re / (dimension d root.val : ℝ)
        ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ (t/8) * b₀)
    (hrows : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) ≤ b₁) :
    mixerTupleHaar (fun j : levels => dimension d j.val)
      {U | t < survivalMenuError A root (F := F) G E N levels hlevels rows U} ≤ ENNReal.ofReal b₀ + b₁ := by
  let μ := mixerTupleHaar (LowerDimension root)
  let tr := lowerSurvivalTrace A root (F := F) G E N
  have hp : 0 ≤ᵐ[μ] tr := Eventually.of_forall fun u => div_nonneg
    ((Complex.nonneg_iff.mp (survivalEffect_pos A root (F := F) G E (N+1)
      (extendLower root u)).trace_nonneg).1) (Nat.cast_nonneg (dimension d root.val))
  have hi : Integrable tr μ := Continuous.integrable_of_hasCompactSupport
    (lowerSurvivalTrace_continuous A root (F := F) G E N) (.of_compactSpace _)
  have hm : (∫ U, tr U ∂μ) ≤ (t/8) * b₀ :=
    (lowerSurvivalTrace_mean_eq A root (F := F) G E N).trans_le hMean
  have ht₀ : 0 < t/8 := div_pos ht.1 (by norm_num)
  have hbad : μ {U | t/8 < tr U} ≤ ENNReal.ofReal b₀ := by
    refine (measure_mono (show {U | t/8 < tr U} ⊆ {U | t/8 ≤ tr U} from
      fun _ h => show t/8 ≤ tr _ from le_of_lt h)).trans ?_
    exact (mixerTestFailure_le_of_integral hp hi ht₀ hm).trans
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀ ht₀).mpr (by rw [mul_comm])))
  exact survivalMenuError_bad_le A root G E N levels hlevels rows hunit ⟨ht.1.le, ht.2⟩ hbad hrows

end QG.Scalar.Microscopic.StationaryFirstZeroSelection
