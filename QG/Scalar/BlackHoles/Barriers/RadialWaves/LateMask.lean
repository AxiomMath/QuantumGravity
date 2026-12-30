import QG.Scalar.BlackHoles.Records.Histories.Mesh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth positive-frequency masks for the complete late mode lists. -/

noncomputable section

open Filter Set QG.ScalarModel.Null
open QG.ScalarModel.BH (positiveBand)
open QG.Scalar.Records (degreeLines mem_degreeLines)
open scoped Topology

namespace QG.Scalar.Barriers

private def lateScale (n : ℕ) : ℝ := (n : ℝ) + 2

private theorem lateScale_pos (n : ℕ) : 0 < lateScale n := by
  unfold lateScale
  positivity

private def lateBandMask (n : ℕ) (z : ℝ) : ℝ :=
  Real.smoothTransition (lateScale n * z - 1) *
    (1 - Real.smoothTransition (z - lateScale n))

private theorem lateBandMask_smooth (n d : ℕ) : ContDiff ℝ d (lateBandMask n) := by
  unfold lateBandMask
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))

private theorem lateBandMask_bounds (n : ℕ) (z : ℝ) : lateBandMask n z ∈ Icc 0 1 := by
  have h₁ := Real.smoothTransition.nonneg (lateScale n * z - 1)
  have h₂ := Real.smoothTransition.le_one (lateScale n * z - 1)
  have h₃ := Real.smoothTransition.nonneg (z - lateScale n)
  have h₄ := Real.smoothTransition.le_one (z - lateScale n)
  exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h₄),
    (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₄)).trans (by linarith only [h₃])⟩

private theorem lateBandMask_positiveBand (n : ℕ) :
    positiveBand (fun z => (lateBandMask n z : ℂ)) := by
  let K := Icc (1 / lateScale n) (lateScale n + 1)
  have hK : Function.support (fun z => (lateBandMask n z : ℂ)) ⊆ K := by
    intro z hz
    change (lateBandMask n z : ℂ) ≠ 0 at hz
    constructor
    · apply le_of_not_gt
      intro h
      have hleft := (lt_div_iff₀ (lateScale_pos n)).mp h
      apply hz
      rw [lateBandMask, Real.smoothTransition.zero_of_nonpos
        (by linarith only [hleft, show lateScale n * z = z * lateScale n by ring]),
        zero_mul, Complex.ofReal_zero]
    · apply le_of_not_gt
      intro h
      apply hz
      have hright : 1 ≤ z - lateScale n := by linarith only [h]
      rw [lateBandMask, Real.smoothTransition.one_of_one_le hright,
        sub_self, mul_zero, Complex.ofReal_zero]
  have hsupport : tsupport (fun z => (lateBandMask n z : ℂ)) ⊆ K :=
    closure_minimal hK isClosed_Icc
  refine ⟨fun d => ?_, isCompact_Icc.of_isClosed_subset isClosed_closure hsupport, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (lateBandMask_smooth n d)
  · intro z hz
    exact (div_pos one_pos (lateScale_pos n)).trans_le (hsupport hz).1

private theorem lateBandMask_one (n : ℕ) {z : ℝ}
    (hz : z ∈ Icc (2 / lateScale n) (lateScale n)) : lateBandMask n z = 1 := by
  have hleft := (div_le_iff₀ (lateScale_pos n)).mp hz.1
  rw [lateBandMask, Real.smoothTransition.one_of_one_le
    (by linarith only [hleft, show lateScale n * z = z * lateScale n by ring]),
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.2), sub_zero, one_mul]

/-- The degree cutoff uses complete multiplets, and the frequency cutoff is
a smooth amplitude with a shrinking positive lower edge and increasing upper edge. -/
def lateMask (n : ℕ) (i : ModeIndex) (z : ℝ) : ℝ :=
  if i.degree ≤ n then lateBandMask n z else 0

theorem lateMask_bounds (n : ℕ) (i : ModeIndex) (z : ℝ) : lateMask n i z ∈ Icc 0 1 := by
  unfold lateMask
  split
  · exact lateBandMask_bounds n z
  · exact ⟨le_rfl, zero_le_one⟩

theorem lateMask_positiveBand (n : ℕ) (i : ModeIndex) :
    positiveBand (fun z => (lateMask n i z : ℂ)) := by
  by_cases hi : i.degree ≤ n
  · simpa only [lateMask, ite_eq_left hi] using lateBandMask_positiveBand n
  · have hz : (fun z : ℝ => (lateMask n i z : ℂ)) = 0 := by
      funext z
      simp [lateMask, hi]
    rw [hz]
    exact ⟨fun _ => contDiff_const, by simp [HasCompactSupport], by simp⟩

theorem lateMask_off_list (n : ℕ) (i : ModeIndex) (hi : i ∉ degreeLines n) :
    lateMask n i = 0 := by
  have hd : ¬ i.degree ≤ n := fun h => hi ((mem_degreeLines n i).2 h)
  funext z
  simp [lateMask, hd]

/-- Every fixed positive compact interval is passed exactly from some degree
onward, including both endpoints. -/
theorem lateMask_eventually_one (i : ModeIndex) {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, i ∈ degreeLines n ∧ ∀ z ∈ Icc a b, lateMask n i z = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 / a) b)
  filter_upwards [eventually_ge_atTop (max N i.degree)] with n hn
  have hdegree := (le_max_right N i.degree).trans hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_left N i.degree).trans hn
  have hscale : (N : ℝ) ≤ lateScale n := hcast.trans (by unfold lateScale; linarith)
  have hmin : 2 / lateScale n ≤ a := by
    rw [div_le_iff₀ (lateScale_pos n)]
    have hm := (div_le_iff₀ ha).mp ((le_max_left (2 / a) b).trans (hN.trans hscale))
    simpa only [mul_comm] using hm
  have hmax : b ≤ lateScale n := (le_max_right (2 / a) b).trans (hN.trans hscale)
  refine ⟨(mem_degreeLines n i).2 hdegree, fun z hz => ?_⟩
  rw [lateMask, ite_eq_left hdegree]
  exact lateBandMask_one n ⟨hmin.trans hz.1, hz.2.trans hmax⟩

end QG.Scalar.Barriers
