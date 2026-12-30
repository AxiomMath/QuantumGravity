import QG.Canonical.CellFrame
import QG.Scalar.Integration.Splitting.RegisteredCommonAction
import QG.Scalar.Integration.LocalTests.RegisteredVisibleFamilies

/-! Decay of the near position test on the visible tensor families. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private fieldClose_bot_iff from QG.Scalar.Integration.Splitting.RegisteredCommonAction

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- A tensor norm bound on joins extends free decay to the eventual norm
closure of visible families. -/
theorem visible_near_decay (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (T : Op completedHilbert) (hDecay : Canonical.CellFrame.decaysOnFree (base c) T)
    (hJoin : ∀ (v w : (base c).H.E) (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w),
      ‖T (join hV hv hw)‖ ≤ ‖T v‖ * ‖w‖)
    {out : Bool} {u : ℝ → completedHilbert.E} (hu : u ∈ fieldClose out (visibleFamilies c hV)) :
    Tendsto (fun t => T (u t)) (times out) (𝓝 0) := by
  have hAction : FieldAction out (visibleFamilies c hV)
      (⊥ : Submodule ℂ (ℝ → completedHilbert.E)) T := by
    apply FieldAction.span
    rintro _ ⟨v, w, hv, hw, ⟨C, hC⟩, rfl⟩
    apply fieldClose_zero
    have hFree : Tendsto (fun t => T ((base c).F.free t v)) (times out) (𝓝 0) :=
      hDecay out v
    refine squeeze_zero_norm (a := fun t => ‖T ((base c).F.free t v)‖ * C) (fun t => ?_) ?_
    · exact (hJoin _ _ (inRegion_free hv t) (hw t)).trans
        (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))
    · simpa only [norm_zero, zero_mul] using hFree.norm.mul_const C
  exact fieldClose_bot_iff.mp (hAction.close hu)

/-- The near frequency band lies above the visible threshold at a large
meeting dyad. -/
theorem near_band_subset_visible (c : Constants) (i j : ℕ)
    (hLarge : (128 : ℝ)^4 ≤ r j) (hMeet : r j / 128 ≤ r i) :
    {p : Space3 | (r j ^ 3)⁻¹ ≤ frequency c p ∧ frequency c p ≤ (Real.sqrt (r j))⁻¹} ⊆
      {p : Space3 | frequency c p < (r i ^ 4)⁻¹}ᶜ := by
  have hj : 0 < r j := by unfold r; positivity
  have hPower : r j ^ 3 ≤ r i ^ 4 := by
    calc
      r j ^ 3 ≤ (r j / 128) ^ 4 := by
        rw [div_pow, le_div_iff₀ (by norm_num : 0 < (128 : ℝ) ^ 4), pow_succ (r j) 3]
        exact mul_le_mul_of_nonneg_left hLarge (pow_nonneg hj.le 3)
      _ ≤ r i ^ 4 := pow_le_pow_left₀ (by positivity) hMeet 4
  intro p hp
  change ¬ frequency c p < (r i ^ 4)⁻¹
  exact not_lt_of_ge ((inv_anti₀ (pow_pos hj 3) hPower).trans hp.1)

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
