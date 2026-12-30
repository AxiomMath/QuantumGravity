import QG.Scalar.Measurements.Area.Modular.AreaFrameGroundRelative

/-! Integrated relative-entropy tests on increasing frame ranges. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Area

open ScalarModel Witness QG.Scalar.Laboratory QG.Scalar.Laboratory.RelativeVariational
open private frameLeft_mul from QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeMonotone

variable {H : Hilbert} {M : Algebra H}

/-- Pointwise supremum of the centered relative tests. -/
def relativeEnvelope (M : Algebra H) (ρ σ : State H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ Z : M, ENNReal.ofReal (operatorTest ρ σ Z.val x)

/-- The entire cost on the given algebra in the compact parameter. -/
def intervalCost (M : Algebra H) (ρ σ : State H) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (0 : ℝ) 1, relativeEnvelope M ρ σ x

theorem relativeEnvelope_measurable (M : Algebra H) (ρ σ : State H) :
    Measurable (relativeEnvelope M ρ σ) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro Z
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  unfold operatorTest
  fun_prop

theorem relativeEnvelope_mono (ρ σ : State H) {N : Algebra H} (hm : M ⊆ N) (x : ℝ) :
    relativeEnvelope M ρ σ x ≤ relativeEnvelope N ρ σ x :=
  iSup_le fun Z => le_iSup (fun A : N => ENNReal.ofReal (operatorTest ρ σ A.val x))
    ⟨Z.val, hm Z.property⟩

theorem intervalCost_test_le (ρ σ : State H) (Z : ℝ → Op H) (hZ : ∀ x, Z x ∈ M) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (operatorTest ρ σ (Z x) x)) ≤
      intervalCost M ρ σ :=
  lintegral_mono fun x => le_iSup (fun A : M => ENNReal.ofReal (operatorTest ρ σ A.val x))
    ⟨Z x, hZ x⟩

/-- A bound valid for arbitrary test functions controls the integral
of the supremum. Each strictly reduced finite simple minorant admits
a pointwise choice of dominating tests. -/
theorem intervalCost_le_of_tests (hM : M.Nonempty) (ρ σ : State H) (C : ℝ≥0∞)
    (hTest : ∀ Z : ℝ → Op H, (∀ x, Z x ∈ M) →
      (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (operatorTest ρ σ (Z x) x)) ≤ C) :
    intervalCost M ρ σ ≤ C := by
  rw [intervalCost, lintegral_eq_nnreal]
  refine iSup₂_le fun s hs => ENNReal.le_of_forall_lt_one_mul_le fun r hr => ?_
  obtain ⟨a, rfl, _⟩ := ENNReal.lt_iff_exists_coe.mp hr
  have ha : a < 1 := ENNReal.coe_lt_coe.mp hr
  have hSel (x : ℝ) : ∃ Z : M,
      (a : ℝ≥0∞) * (s x : ℝ≥0∞) ≤ ENNReal.ofReal (operatorTest ρ σ Z.val x) := by
    by_cases hz : s x = 0
    · exact ⟨⟨hM.some, hM.some_mem⟩, by simp [hz]⟩
    have hlt : (a : ℝ≥0∞) * (s x : ℝ≥0∞) < relativeEnvelope M ρ σ x := by
      apply lt_of_lt_of_le _ (hs x)
      rw [← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      simpa only [one_mul] using mul_lt_mul_of_pos_right ha (pos_of_ne_zero hz)
    obtain ⟨Z, hZ⟩ := lt_iSup_iff.mp hlt
    exact ⟨Z, hZ.le⟩
  choose Z hZ using hSel
  rw [← SimpleFunc.const_mul_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
  refine le_trans ?_ (hTest (fun x => (Z x).val) (fun x => (Z x).property))
  exact lintegral_mono fun x => hZ x

private theorem range_cost_le (F : Corners H M) (ρ σ : State H)
    (r s : ∀ n, State (F.space n)) (hr : Restriction F ρ r) (hs : Restriction F σ s)
    (j : ℕ) :
    intervalCost (range (F.view j).left.pull) ρ σ ≤ relative (r j) (s j) := by
  let Φ := (F.view j).left.pull
  refine intervalCost_le_of_tests (range_nonempty Φ) ρ σ _ ?_
  intro Z hZ
  choose A hA using hZ
  have hEq (x : ℝ) : operatorTest ρ σ (Z x) x = operatorTest (r j) (s j) (A x) x := by
    rw [← hA x]
    unfold operatorTest
    rw [hr j, hs j, hr j, hs j, frameLeft_mul, frameLeft_mul, pullAdjoint]
  simpa only [hEq] using operator_integral_le_relative (r j) (s j) A

theorem intervalCost_union_le (F : Corners H M) (ρ σ : State H)
    (r s : ∀ n, State (F.space n)) (hr : Restriction F ρ r) (hs : Restriction F σ s) :
    intervalCost (⋃ n, range (F.view n).left.pull) ρ σ ≤ ⨆ n, relative (r n) (s n) := by
  let N (n : ℕ) := range (F.view n).left.pull
  have hEq (x : ℝ) :
      relativeEnvelope (⋃ n, N n) ρ σ x = ⨆ n, relativeEnvelope (N n) ρ σ x := by
    refine le_antisymm (iSup_le fun Z => ?_) (iSup_le fun n =>
      relativeEnvelope_mono ρ σ (subset_iUnion N n) x)
    obtain ⟨n, hn⟩ := mem_iUnion.mp Z.property
    exact le_iSup_of_le n (le_iSup
      (fun W : N n => ENNReal.ofReal (operatorTest ρ σ W.val x)) ⟨Z.val, hn⟩)
  have hMono : Monotone fun n => relativeEnvelope (N n) ρ σ :=
    fun _ _ h => relativeEnvelope_mono ρ σ (F.fill.1 h)
  change intervalCost (⋃ n, N n) ρ σ ≤ _
  unfold intervalCost
  simp_rw [hEq]
  rw [lintegral_iSup (fun n => relativeEnvelope_measurable (N n) ρ σ) hMono]
  exact iSup_mono (range_cost_le F ρ σ r s hr hs)

end QG.Scalar.Measurements.Area
