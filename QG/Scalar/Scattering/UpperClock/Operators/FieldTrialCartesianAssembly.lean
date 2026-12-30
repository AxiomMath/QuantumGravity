import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock
import QG.Scalar.Scattering.LowerClock.FieldFamilyCut

/-! A phase seed has one total occupation, so the full Cartesian sum
only uses finitely many of its exact count slices. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private trialAnnularFockLabelledInput_congr
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledCount
open private ae_trialAnnularAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput

theorem fieldAnnularSeries (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (o i : ℕ) {r B C : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (T : TrialAnnularRowFamily V o i) (hT : ∀ s d, ‖T s d‖ ≤ C) (out : Bool)
    (hrow : ∀ s d, FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialAnnularFockSlice x.F hV o i s d r (T s d))) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialAnnularSeries x.F hV o i hr hB hC T hT) := by
  classical
  apply FieldAction.families
  intro k e v
  let E := Finset.range (k+1) ×ˢ Finset.range (k+1)
  let A := trialAnnularCutSlice x.F hV o i B r T
  have hzero (z : ℕ × ℕ) (hz : z ∉ E) (t : ℝ) : A z (e.family x v t) = 0 := by
    have hn : (z.1+i)+z.2 ≠ k := by
      intro heq
      exact hz (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩)
    have hinput : trialAnnularFockLabelledInput x.F hV (z.1+i) z.2 (e.family x v t) = 0 := by
      rw [← map_zero (trialAnnularFockLabelledInput x.F hV (z.1+i) z.2)]
      apply trialAnnularFockLabelledInput_congr
      exact ae_trialAnnularAppend hV _ _
        ((e.other x v t hn).trans (Fields.wave_zero
          (⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ : Boson.Sectors x.H) _).symm)
    unfold A trialAnnularCutSlice
    split_ifs
    · simp only [trialAnnularFockSlice, smul_apply,
        ContinuousLinearMap.comp_apply, hinput, map_zero, smul_zero]
    · exact rfl
  have hs (t : ℝ) : trialAnnularSeries x.F hV o i hr hB hC T hT (e.family x v t) =
      ∑ z ∈ E, A z (e.family x v t) := by
    rw [← (trialAnnularSeries_hasSum x.F hV o i hr hB hC T hT (e.family x v t)).tsum_eq]
    exact tsum_eq_sum (s := E) (fun z hz => hzero z hz t)
  change (fun t => trialAnnularSeries x.F hV o i hr hB hC T hT (e.family x v t)) ∈ _
  have ha (z : ℕ × ℕ) : FieldAction out (fieldFamilies x) (fieldFamilies x) (A z) := by
    unfold A trialAnnularCutSlice
    split_ifs
    · exact hrow z.1 z.2
    · intro u _
      simp only [zero_apply]
      exact (fieldClose out (fieldFamilies x)).zero_mem
  rw [show (fun t => trialAnnularSeries x.F hV o i hr hB hC T hT (e.family x v t)) =
    ∑ z ∈ E, fun t => A z (e.family x v t) from funext fun t => by
      rw [Finset.sum_apply]; exact hs t]
  exact (fieldClose out (fieldFamilies x)).sum_mem fun z _ => ha z _ (e.mem x v)

theorem fieldAnnularCountWindow (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (f : ℝ → ℝ) (r : ℝ) (hf : ∀ y, |f y| ≤ 1) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (trialAnnularCountWindow x.F hV f r) := by
  apply fieldFamilies_diagonal
  intro n
  exact ⟨_, trialAnnularCountWindow_wave x.F hV f r hf n⟩

end QG.Scalar.Scattering
