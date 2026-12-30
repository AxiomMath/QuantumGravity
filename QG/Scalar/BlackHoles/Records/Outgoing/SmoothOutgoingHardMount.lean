import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardBand

/-! Mount a canonical copy-false section whose hard marginal has already
been identified with the centered packet. The phase does not require a
second marginal calculation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Canonical.BH.Driven
open QG.Canonical.BindingRanges (scale rowSpan)
open QG.Scalar.Binding.GlobalRowSpans (SectionEnergyEnclosure)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {m n first : ℕ} {R : ℝ} {U : Set ℝ}

/-- The mounted phase retains the entire hard marginal of the unphased
copy-false section. An exact identification of that marginal with the
standalone centered packet gives the same mean after mounting. -/
theorem mount_phase_law (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    {v : x.H.E} {g : Space3 → Sector n} (β : ℝ)
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first) (hm : max 1024 first ≤ m)
    (ha : 0 < scale m)
    (hmark : R ^ (-7 / 8 : ℝ) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hg : ∀ q k σ, g q k σ ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i))
    (hz : ∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hw : x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U g) :
    ∃ w : T.Z.E, ‖w‖ = ‖v‖ ∧ T.divide.pair old w = outgoingHardPhase x m β v ∧
      T.divide.pair old w ∈ rowSpan x p m false U ∧
      (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ)))
        (T.divide.pair old w) = 0 ∧ law x m (T.divide.pair old w) = law x m v := by
  obtain ⟨w, hn, hp, hr, hc⟩ := outgoingHardPhase_mount T hold hblank β E hm ha hmark hg hz hw
  exact ⟨w, hn, hp, hr, hc, hp ▸ law_phase m β v⟩

end QG.Scalar.Records.SmoothOutgoingHard
