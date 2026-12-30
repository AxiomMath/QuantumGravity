import QG.Scalar.Laboratory.Paths.PathOpeningValueCore
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! The momentum value on compact pulses specializes to the four noiseless path loads. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : Sectors x.H}

/-- The controlled energy value for a small positive ray through a nonzero
compactly supported momentum pulse. -/
def MomentumValue (w : Field x) (S : Sectors x.H) : Prop :=
  ∀ p : Test, HasCompactSupport p → p ≠ 0 → ∀ᶠ a : ℝ in 𝓝[>] 0,
    let z := a • momentumPulse p
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 (x.Q.cutoff.chart.energy z)) ∧
      ∀ v : ℝ → x.H.E, (∀ L, v L ∈ S.annularSpan c.hbar) →
        (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, (S.jointEnergy c.hbar 1).graphBound j (v L) 1) →
        ∀ᶠ L : ℝ in atTop,
          let u := w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L (v L)))
          ∃ g, Graph x.D.energy.operator u g ∧ ‖g - (L * E L) • u‖ ≤ Real.sqrt (Real.sqrt L)

private theorem path_slot_compact_nonzero (l : Layout) (i : Paths.Slot) :
    HasCompactSupport (l.f i) ∧ ∃ y : Space3, l.f i y ≠ 0 := by
  let shift := (if i.2 = 0 then l.u else -l.u) • axis 0 +
    (if i.1 then -l.v else l.v) • axis 1
  let T : Space3 ≃ₜ Space3 := Homeomorph.addRight (-shift)
  have hTranslate : (l.f i : Space3 → ℝ) = (l.bump : Space3 → ℝ) ∘ T := by
    funext y
    simpa [T, shift, sub_eq_add_neg] using l.translate i y
  refine ⟨?_, ?_⟩
  · rw [hTranslate]
    exact l.compact.1.comp_homeomorph T
  · have hBump : ∃ y : Space3, l.bump y ≠ 0 := by
      by_contra! h
      exact l.compact.2.1 (SchwartzMap.ext fun y => by simpa using h y)
    obtain ⟨y, hy⟩ := hBump
    refine ⟨T.symm y, ?_⟩
    rwa [hTranslate, Function.comp_apply, T.apply_symm_apply]

private theorem path_pulse_compact_nonzero (l : Layout) (i : Path) :
    HasCompactSupport (l.f (false, i.1) + l.f (true, i.2) : Test) ∧
      l.f (false, i.1) + l.f (true, i.2) ≠ 0 := by
  obtain ⟨hLeft, y, hy⟩ := path_slot_compact_nonzero l (false, i.1)
  have hRight := (path_slot_compact_nonzero l (true, i.2)).1
  refine ⟨hLeft.add hRight, ?_⟩
  have hOther : l.f (true, i.2) y = 0 := by
    by_contra h
    exact Set.disjoint_left.mp (l.separate (by simp : (true, i.2) ≠ (false, i.1)))
      (subset_tsupport _ h) (subset_tsupport _ hy)
  intro h
  apply hy
  simpa only [add_apply, zero_apply, hOther, add_zero] using
    congrArg (fun p : Test => p y) h

/-- One small-strength neighborhood suffices for all four path charts. -/
theorem MomentumValue.paths (h : MomentumValue w S) (l : Layout) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, PathControlledValue w S l r := by
  have hPath (i : Path) :=
    h _ (path_pulse_compact_nonzero l i).1 (path_pulse_compact_nonzero l i).2
  filter_upwards [Filter.eventually_all.mpr hPath] with r hr
  intro i
  obtain ⟨E, hE, hGraph⟩ := hr i
  refine ⟨E, hE, ?_⟩
  intro v hv hBound
  have hLoad (L : ℝ) :
      load w l r L 0 i = w.W (L • dilate L (amplitude c.hbar (jointLoad l r i))) := by
    unfold load
    simp only [Pi.zero_apply, show momentumPulse (0 : Test) = 0 from rfl, add_zero,
      amplitude_smul_label]
    exact congrArg w.W (dilate_smul_amp L (L : ℂ) _)
  simpa only [pathResetLoadChart, LinearIsometryEquiv.trans_apply, hLoad, jointLoad] using
    hGraph v hv hBound

end QG.Scalar.Laboratory
