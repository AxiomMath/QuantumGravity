import QG.Scalar.Laboratory.Controls.ScoreSummation

/-! Summation of physical score prices with the measured zero tone retained. -/

noncomputable section

open MeasureTheory LineDeriv
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson

/-- Collect the two reflected rows separately at nonzero tone. At zero
tone the sine quadrature cancels before taking the Fourier norm. -/
theorem aNorm_scoreProfile_le_zero_split {ι : Type*} [Fintype ι] (Q : ℝ) (m : ι → ℤ)
    (u v : ι → Test) (s : ℕ) (divide onlyMean one : Bool) :
    aNorm s (scoreProfile Q m u v) Q divide onlyMean one ≤
      ∑ i, if m i = 0 then scoreModePrice s Q divide one 0 (transform (u i))
        else if onlyMean then 0
        else 2 * scoreModePrice s Q divide one (m i) (scorePlus Q (m i) (u i) (v i)) := by
  classical
  let M : ι ⊕ ι → ℤ := Sum.elim m (fun i => -m i)
  let F : ι ⊕ ι → Space3 → ℂ :=
    Sum.elim (fun i => if m i = 0 then transform (u i) else scorePlus Q (m i) (u i) (v i))
      (fun i => if m i = 0 then 0 else scoreMinus Q (m i) (u i) (v i))
  have hH (l : ℤ) (k : Space3) :
      harmonic (scoreProfile Q m u v) l k = ∑ i, if M i = l then F i k else 0 := by
    rw [harmonic_scoreProfile, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : m i = 0
    · by_cases hl : l = 0
      · subst l
        simp [M, F, hm, scorePlus, scoreMinus]
        ring
      · simp [M, hm, Ne.symm hl]
    · simp [M, F, hm]
  refine (aNorm_le_sum_scoreModePrice _ M F hH s Q divide onlyMean one).trans_eq ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : m i = 0
  · simp [M, F, hm, scoreModePrice]
  · have hF : AEStronglyMeasurable (scorePlus Q (m i) (u i) (v i)) volume := by
      have hc (f : Test) : Continuous (transform f) := by
        rw [show transform f = (Boson.Labels.transformSchwartz f : Space3 → ℂ) from
          funext fun k => (Boson.Labels.transformSchwartz_apply f k).symm]
        exact (Boson.Labels.transformSchwartz f).continuous
      unfold scorePlus
      exact ((((hc _).comp (continuous_id.add continuous_const)).sub
        (continuous_const.mul ((hc _).comp (continuous_id.add continuous_const)))).div_const _).aestronglyMeasurable
    have hr := scoreModePrice_reflect s Q divide one (m i) _ hF
    rw [← show scoreMinus Q (m i) (u i) (v i) =
      (fun k => conj (scorePlus Q (m i) (u i) (v i) (-k))) from funext (scoreMinus_reflect Q (m i) (u i) (v i))] at hr
    cases onlyMean <;> simp [M, F, hm, hr, two_mul]

end QG.Scalar.Laboratory
