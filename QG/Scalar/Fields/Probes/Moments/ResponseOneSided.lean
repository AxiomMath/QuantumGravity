import QG.Scalar.Fields.Probes.Moments.ResponseOperators
import QG.Scalar.Fields.Probes.Moments.ResponseSplit

/-! The full response contract follows from the physical one-sided estimates. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem response_normBound_of_strong {B : ℕ → Op x.H}
    (hB : ∀ v, Tendsto (fun n => B n v) atTop (𝓝 0)) : ∃ C : ℝ, ∀ n, ‖B n‖ ≤ C :=
  banach_steinhaus (g := B) fun v => by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hB v)).exists_norm_le
    exact ⟨C, fun n => hC _ (Set.mem_range_self n)⟩

/-- Only right-weighted residual estimates are needed on the physical
words, at the prescribed powers and for every nonzero shrinking ray.
The same fixed-scale slope is used at all powers and on all rays. -/
theorem response_of_right_forms (w : Field x) (e : Canonical.Background x)
    (h : ∀ s, FixedList s → ContDiffAt ℝ 2 (Canonical.classicalResponse e s) 0 ∧
      ∃ D, (∀ L : ℝ, 1 ≤ L → SlopeAt w s L (D L)) ∧
        ∀ L b, SmallSignal L b → ∀ p : ℝ, 46 / 15 ≤ p →
          ∃ B : ℕ → Op x.H, (∀ᶠ n in atTop, FormExtension (x := x)
            (Canonical.residual w e s D (L n) (b n)) p 0 (B n)) ∧
          (p = 46 / 15 → ∀ v, Tendsto (fun n => B n v) atTop (𝓝 0)) ∧
          (46 / 15 < p → Tendsto B atTop (𝓝 0))) : Canonical.Response w e := by
  apply response_of_forms w e
  intro s hs
  obtain ⟨hc, D, hD, hR⟩ := h s hs
  let s' := reverseResponseTests s
  obtain ⟨_, Dr, hDr, hRev⟩ := h s' (fixedList_reverseResponseTests hs)
  refine ⟨hc, D, hD, fun L b hSmall p hp u hu => ?_⟩
  have hp' : 23 / 15 ≤ p := (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15).trans hp
  obtain ⟨B, hB, hStrong, hNorm⟩ := hR L b hSmall p hp
  obtain ⟨Br, hBr, hStrongR, hNormR⟩ := hRev L b hSmall p hp
  let T (n : ℕ) := Canonical.residual w e s D (L n) (b n)
  let Tr (n : ℕ) := Canonical.residual w e s' Dr (L n) (b n)
  have hLarge : ∀ᶠ n in atTop, 1 ≤ L n := hSmall.1.eventually (eventually_ge_atTop 1)
  have hLeft : ∀ᶠ n in atTop, FormExtension (x := x) (T n) p p (Br n).adjoint := by
    filter_upwards [hLarge, hBr] with n hn hr
    exact response_formExtension_left_of_reverse w e s (zero_lt_one.trans_le hn) hp'
      (hD _ hn) (hDr _ hn) hr
  have hChoose (n : ℕ) : ∃ U : Op x.H,
      FormExtension (x := x) (T n) p 0 (B n) →
      FormExtension (x := x) (T n) p p (Br n).adjoint →
      FormExtension (x := x) (T n) p u U ∧ ‖U‖ ≤ max ‖B n‖ ‖Br n‖ := by
    classical
    by_cases hn : FormExtension (x := x) (T n) p 0 (B n) ∧
        FormExtension (x := x) (T n) p p (Br n).adjoint
    · obtain ⟨U, hU, hb⟩ := response_formExtension_interpolate
        (C := max ‖B n‖ ‖Br n‖) hp' hu
        ((norm_nonneg _).trans (le_max_left _ _)) (Br n).adjoint (B n) hn.2 hn.1
        (by simp) (le_max_left _ _)
      exact ⟨U, fun _ _ => ⟨hU, hb⟩⟩
    · exact ⟨0, fun hr hl => (hn ⟨hr, hl⟩).elim⟩
  choose U hU using hChoose
  have hBound : ∀ᶠ n in atTop, ‖U n‖ ≤ max ‖B n‖ ‖Br n‖ := by
    filter_upwards [hB, hLeft] with n hr hl
    exact (hU n hr hl).2
  have hForm : ∀ᶠ n in atTop, FormExtension (x := x) (T n) p u (U n) := by
    filter_upwards [hB, hLeft] with n hr hl
    exact (hU n hr hl).1
  refine ⟨U, hForm, ?_, ?_⟩
  · intro hEq
    obtain ⟨C, hC⟩ := response_normBound_of_strong (hStrong hEq)
    obtain ⟨Cr, hCr⟩ := response_normBound_of_strong (hStrongR hEq)
    have hAdj : ∀ᶠ n in atTop, ∀ a v : x.H.E,
        a ∈ (x.F.energy.power (23 / 15)).domain →
        v ∈ (x.F.energy.power (23 / 15)).domain → ⟪a, T n v⟫_ℂ = ⟪Tr n a, v⟫_ℂ := by
      filter_upwards [hLarge] with n hn a v ha hv
      exact responseResidual_adjoint w e s (zero_lt_one.trans_le hn) (hD _ hn) (hDr _ hn) ha hv
    exact response_split_strongStar hp' hu ((norm_nonneg _).trans ((hC 0).trans (le_max_left _ _)))
      (hBound.mono fun n hn => hn.trans (max_le_max (hC n) (hCr n)))
      hForm hB hBr hAdj (hStrong hEq) (hStrongR hEq)
  · intro hLt
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBound ?_
    simpa only [norm_zero, max_self] using (hNorm hLt).norm.max (hNormR hLt).norm

end QG.Scalar.Fields
