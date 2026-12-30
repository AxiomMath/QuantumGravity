import QG.Boson.Completion
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Spectral.Continuous
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Field action of compactly supported continuous spectral profiles. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Recognition Scattering
open private spectralBounded_sum from QG.Scalar.Fields.Occupation.LocalizerSum
open private bbSub boundedSmul boundedSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem profile_interval_step {f : ℝ → ℂ} (hf : Continuous f)
    (hSupport : HasCompactSupport f) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (q : ℕ → ℝ), Monotone q ∧ ∀ x,
      ‖f x - (∑ i ∈ Finset.range N, f (q (Order.succ i)) • ind (Ioc (q i) (q (Order.succ i)))) x‖ ≤ η := by
  obtain ⟨d, hd, hUniform⟩ :=
    Metric.uniformContinuous_iff.mp (hSupport.uniformContinuous_of_continuous hf) η hη
  obtain ⟨R, hBall⟩ := hSupport.isBounded.subset_ball (0 : ℝ)
  have hBox : tsupport f ⊆ Ioo (-R) R := by
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hBall
  let s := d / 2
  have hs : 0 < s := half_pos hd
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / s)
  let q (i : ℕ) : ℝ := -R + (i : ℝ) * s
  have hMono : Monotone q := by
    intro i j hij
    exact add_le_add (le_refl (-R)) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hs.le)
  have hRight : R < q N := by
    have hN' := (div_lt_iff₀ hs).mp hN
    dsimp only [q]
    linarith
  have hWidth (i : ℕ) : q (Order.succ i) - q i = s := by
    simp [q, add_mul]
  let J (i : ℕ) := Ioc (q i) (q (Order.succ i))
  have hCover : (⋃ i ∈ (Finset.range N : Set ℕ), J i) = Ioc (q 0) (q N) := by
    simpa [J] using hMono.biUnion_Ico_Ioc_map_succ 0 N
  have hDisj : Pairwise fun i j => Disjoint (J i) (J j) :=
    hMono.pairwise_disjoint_on_Ioc_succ
  have hTerm (i : ℕ) (x : ℝ) :
      (f (q (Order.succ i)) • ind (J i)) x = if x ∈ J i then f (q (Order.succ i)) else 0 := by
    by_cases hx : x ∈ J i <;> simp [ind, hx]
  refine ⟨N, q, hMono, fun x => ?_⟩
  change ‖f x - (∑ i ∈ Finset.range N, f (q (Order.succ i)) • ind (J i)) x‖ ≤ η
  simp only [Finset.sum_apply]
  by_cases hx : x ∈ Ioc (q 0) (q N)
  · rw [← hCover] at hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [hTerm, ite_eq_left hxi, ← dist_eq_norm]
      apply (hUniform ?_).le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxi.2), neg_sub]
      have hle := sub_le_sub_left hxi.1.le (q (Order.succ i))
      exact (hle.trans_eq (hWidth i)).trans_lt (half_lt_self hd)
    · intro j _ hji
      rw [hTerm, ite_eq_right]
      intro hxj
      exact Set.disjoint_left.mp (hDisj hji) hxj hxi
  · have hZero : f x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx'
      have hMem := hBox hx'
      exact hx ⟨by simpa [q] using hMem.1, hMem.2.le.trans hRight.le⟩
    have hSum : (∑ i ∈ Finset.range N, (f (q (Order.succ i)) • ind (J i)) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hTerm, ite_eq_right]
      intro hxi
      exact hx (hCover ▸ mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
    simpa only [hZero, hSum, sub_zero, norm_zero] using hη.le

private theorem spectral_Ioc_eq_sub (E : Spectrum completedHilbert) {a b : ℝ} (hab : a ≤ b) :
    E.P (Ioc a b) = E.P (Iic b) - E.P (Iic a) := by
  have hSymbol : ind (Iic b) - ind (Iic a) = ind (Ioc a b) := by
    funext x
    by_cases hx : x ≤ a
    · simp [ind, hx, hx.trans hab, not_lt_of_ge hx]
    · have hx' := lt_of_not_ge hx
      by_cases hb : x ≤ b
      · simp [ind, hx, hb, show x ∈ Ioc a b from ⟨hx', hb⟩]
      · simp [ind, hx, hb, show x ∉ Ioc a b from fun h => hb h.2]
  apply ContinuousLinearMap.ext
  intro v
  have hDiff := boundedSub E (indBB (measurableSet_Iic (a := b)))
    (indBB (measurableSet_Iic (a := a))) v
  rw [hSymbol, boundedInd E measurableSet_Ioc, boundedInd E measurableSet_Iic,
    boundedInd E measurableSet_Iic] at hDiff
  exact hDiff

/-- On uniformly bounded paths, field action for the lower spectral cuts
passes to compactly supported continuous profiles of the same spectrum. -/
theorem fieldAction_bounded_of_Iic (E : Spectrum completedHilbert) (out : Bool)
    (P : Submodule ℂ (ℝ → completedHilbert.E))
    (hBound : ∀ u ∈ P, ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C)
    (hCut : ∀ z : ℝ, FieldAction out P P (E.P (Iic z)))
    {f : ℝ → ℂ} (hf : Continuous f) (hSupport : HasCompactSupport f)
    (hBorel : IsBoundedBorel f) : FieldAction out P P (E.bounded f) := by
  intro u hu
  obtain ⟨C, hC⟩ := hBound u hu
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hDen : 0 < C + 1 := by positivity
  apply fieldClose_approx
  intro ε hε
  let η := ε / (C + 1)
  have hη : 0 < η := div_pos hε hDen
  obtain ⟨N, q, hMono, hApprox⟩ := profile_interval_step hf hSupport hη
  let g (i : ℕ) := f (q (Order.succ i)) • ind (Ioc (q i) (q (Order.succ i)))
  let step := ∑ i ∈ Finset.range N, g i
  have hGBorel (i : ℕ) : IsBoundedBorel (g i) := bbSmul _ (indBB measurableSet_Ioc)
  obtain ⟨hStepBorel, hStep⟩ := spectralBounded_sum E (Finset.range N) g hGBorel
  have hAct : FieldAction out P P (E.bounded step) := by
    change FieldAction out P P (E.bounded (∑ i ∈ Finset.range N, g i))
    rw [hStep]
    apply FieldAction.sum
    intro i _
    have hTerm : E.bounded (g i) = f (q (Order.succ i)) • E.P (Ioc (q i) (q (Order.succ i))) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [g, boundedSmul E _ (indBB measurableSet_Ioc), boundedInd E measurableSet_Ioc,
        smul_apply]
    rw [hTerm, spectral_Ioc_eq_sub E (hMono (Order.le_succ i))]
    exact ((hCut _).sub (hCut _)).smul _
  have hDiff : E.bounded f - E.bounded step = E.bounded (f - step) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (boundedSub E hBorel hStepBorel v).symm
  have hNorm : ‖E.bounded f - E.bounded step‖ ≤ η := by
    rw [hDiff]
    exact boundedNorm E (bbSub hBorel hStepBorel) hη.le hApprox
  refine ⟨_, hAct u hu, Eventually.of_forall fun t => ?_⟩
  rw [← sub_apply]
  calc
    _ ≤ ‖E.bounded f - E.bounded step‖ * ‖u t‖ := ((E.bounded f - E.bounded step).le_opNorm _)
    _ ≤ η * ‖u t‖ := mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)
    _ ≤ η * (C + 1) := mul_le_mul_of_nonneg_left ((hC t).trans (by linarith)) hη.le
    _ = ε := div_mul_cancel₀ _ hDen.ne'

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
