import QG.Scalar.BlackHoles.Microscopic.Residence.MixingBounds
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDemand

/-! Joint selection on the finite set of original live settings at a
dyad, including tests that depend on several settings. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic

variable {K : Type*} [Fintype K] {Level : K → Type*} [∀ s, Fintype (Level s)]
  (dim : ∀ s, Level s → ℕ)

/-- One product-Haar draw accommodates all per-setting bad events and
an additional joint event. The latter can involve any of the same draws. -/
theorem exists_commonDyadMixer
    (bad : ∀ s, Set (MixerTuple (dim s))) (hbad : ∀ s, MeasurableSet (bad s))
    (jointBad : Set (∀ s, MixerTuple (dim s)))
    (hbudget : (∑ s, mixerTupleHaar (dim s) (bad s)) +
      Measure.pi (fun s => mixerTupleHaar (dim s)) jointBad < 1) :
    ∃ z : ∀ s, MixerTuple (dim s), (∀ s, z s ∉ bad s) ∧ z ∉ jointBad := by
  let μ := Measure.pi (fun s => mixerTupleHaar (dim s))
  let pull (s : K) : Set (∀ s, MixerTuple (dim s)) := (fun z => z s) ⁻¹' bad s
  have hmeasure (s : K) : μ (pull s) = mixerTupleHaar (dim s) (bad s) :=
    (measurePreserving_eval (fun s => mixerTupleHaar (dim s)) s).measure_preimage (hbad s).nullMeasurableSet
  have hu : μ (⋃ s, pull s) ≤ ∑ s, mixerTupleHaar (dim s) (bad s) :=
    (measure_iUnion_le pull).trans_eq (by simp only [tsum_fintype, hmeasure])
  by_contra h
  have hcover : (univ : Set (∀ s, MixerTuple (dim s))) ⊆ (⋃ s, pull s) ∪ jointBad := by
    intro z _
    by_cases hz : z ∈ jointBad
    · exact Or.inr hz
    · apply Or.inl
      by_contra hn
      exact h ⟨z, fun s hs => hn (mem_iUnion.mpr ⟨s, hs⟩), hz⟩
  have hall := (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hu le_rfl))
  rw [measure_univ] at hall
  exact hbudget.not_ge hall

open PhysicalShapeDemand (LiveKey liveKey_card_le)

/-- The polynomial number of literal live settings costs two powers
of the dyad radius in the per-setting failure budget. The separate
joint allowance still applies on this same setting-indexed product. -/
theorem exists_liveDyadMixer {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {j : ℕ}
    [Fintype (LiveKey B j)] {Level : LiveKey B j → Type*} [∀ s, Fintype (Level s)]
    (dim : ∀ s, Level s → ℕ)
    (hζ : 0 < B.clock.s.ζ j) (hstep : (1 / 2 : ℝ) ≤ B.clock.s.ζ j * r j)
    (bad : ∀ s, Set (MixerTuple (dim s))) (hbad : ∀ s, MeasurableSet (bad s))
    (jointBad : Set (∀ s, MixerTuple (dim s))) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hlocal : ∀ s, mixerTupleHaar (dim s) (bad s) ≤ ENNReal.ofReal (ε / (16 * r j ^ 2)))
    (hjoint : ENNReal.ofReal ε + Measure.pi (fun s => mixerTupleHaar (dim s)) jointBad < 1) :
    ∃ z : ∀ s, MixerTuple (dim s), (∀ s, z s ∉ bad s) ∧ z ∉ jointBad := by
  apply exists_commonDyadMixer dim bad hbad jointBad
  apply lt_of_le_of_lt _ hjoint
  gcongr
  have hR : 0 < 16 * r j ^ 2 := by unfold r; positivity
  calc
    _ ≤ ∑ _ : LiveKey B j, ENNReal.ofReal (ε / (16 * r j ^ 2)) :=
      Finset.sum_le_sum fun s _ => hlocal s
    _ = ENNReal.ofReal ((Fintype.card (LiveKey B j) : ℝ) * (ε / (16 * r j ^ 2))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ (16 * r j ^ 2) * (ε / (16 * r j ^ 2)) :=
          mul_le_mul_of_nonneg_right (liveKey_card_le hζ hstep) (div_nonneg hε hR.le)
        _ = ε := by rw [mul_comm (16 * r j ^ 2), div_mul_cancel₀ ε hR.ne'])

end QG.Scalar.Microscopic
