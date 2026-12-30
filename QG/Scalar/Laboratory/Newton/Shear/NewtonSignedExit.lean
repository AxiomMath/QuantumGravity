import QG.Scalar.Geometry.Flow.CutContinue

/-! A first-exit criterion for two bounds on a signed interval. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open private stay_below_level from QG.Scalar.Geometry.Flow.CutContinue

set_option autoImplicit false

/-- If the two closed bounds on every shorter signed interval improve to
strict bounds, neither level can be reached on the full interval. -/
theorem newton_signed_exit {τ r R : ℝ} {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc (-τ) τ)) (hq : ContinuousOn q (Icc (-τ) τ))
    (h0 : p 0 < r ∧ q 0 < R)
    (step : ∀ T, 0 < T → T ≤ τ → (∀ s, |s| ≤ T → p s ≤ r ∧ q s ≤ R) →
      ∀ s, |s| ≤ T → p s < r ∧ q s < R) :
    ∀ s, |s| ≤ τ → p s < r ∧ q s < R := by
  let d (s : ℝ) := max (p s - r) (q s - R)
  let g (s : ℝ) := max (d s) (d (-s))
  have hd : ContinuousOn d (Icc (-τ) τ) :=
    (hp.sub continuousOn_const).sup' (hq.sub continuousOn_const)
  have hpos : Icc (0 : ℝ) τ ⊆ Icc (-τ) τ := by
    intro s hs
    exact abs_le.mp (by rw [abs_of_nonneg hs.1]; exact hs.2)
  have hneg : MapsTo (fun s : ℝ => -s) (Icc 0 τ) (Icc (-τ) τ) := by
    intro s hs
    exact abs_le.mp (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2)
  have hg : ContinuousOn g (Icc 0 τ) :=
    (hd.mono hpos).sup' (hd.comp continuous_neg.continuousOn hneg)
  have hstrict {s : ℝ} (hs : p s < r ∧ q s < R) : d s < 0 :=
    max_lt (sub_neg.mpr hs.1) (sub_neg.mpr hs.2)
  have hzero : g 0 < 0 := by
    simpa only [g, neg_zero, max_self] using hstrict h0
  have hdom (s : ℝ) : d s ≤ g |s| := by
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
      exact le_max_left _ _
    · rw [abs_of_neg (lt_of_not_ge hs)]
      exact le_max_of_le_right (by rw [neg_neg])
  have hbelow := stay_below_level hg hzero (fun t ht hsmall => by
    have hclosed (s : ℝ) (hs : |s| ≤ t) : p s ≤ r ∧ q s ≤ R := by
      have h := (hdom s).trans (hsmall |s| ⟨abs_nonneg _, hs⟩)
      exact ⟨sub_nonpos.mp ((le_max_left _ _).trans h), sub_nonpos.mp ((le_max_right _ _).trans h)⟩
    have hstep := step t ht.1 ht.2 hclosed
    have ht' : |t| ≤ t := (abs_of_pos ht.1).le
    have htneg : |-t| ≤ t := by rwa [abs_neg]
    exact max_lt (hstrict (hstep t ht')) (hstrict (hstep (-t) htneg)))
  intro s hs
  have ho := (hdom s).trans_lt (hbelow |s| ⟨abs_nonneg _, hs⟩)
  exact ⟨sub_neg.mp ((le_max_left _ _).trans_lt ho), sub_neg.mp ((le_max_right _ _).trans_lt ho)⟩

end QG.Scalar.Laboratory
