import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMask
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialOrderedScale
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseTranslation

/-! Smoothness and simultaneous spatial translation of the trial readings. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Canonical
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory
open Canonical.CellRegion (Profiles)
open private leg_bound rate_nonneg from QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMask
open private realMultiplier_physical from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private pair_translate from QG.Scalar.Geometry.Dirichlet.TranslationLaw

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem trial_strong_read_symmetry {c : Constants} {l r κ : ℝ} {w : Space3 → ℝ}
    (hl : 0 < l) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    ContDiff ℝ ∞ (newtonStrongReading hl hr hκ hw hW) ∧
      ∀ v : Space3, ∀ z : E,
        newtonStrongReading hl hr hκ hw hW (newtonTranslate v z) =
          newtonStrongReading hl hr hκ hw hW z := by
  constructor
  · let M := newtonEnergyMultiplier hl hr hκ hw hW
    change ContDiff ℝ ∞ (fun z : E => (2 : ℝ)⁻¹ * trialWeakPhasePair (M z) z)
    exact contDiff_const.mul ((trialWeakPhasePair.contDiff.comp M.contDiff).clm_apply contDiff_id)
  · intro v z
    obtain ⟨y, hy, hCoords⟩ := freeSpace_realize z.property
    rw [← (Subtype.ext hCoords : trialStrongPoint hy = z), newtonTranslate_apply]
    unfold newtonStrongReading newtonEnergyMultiplier
    rw [realMultiplier_physical, realMultiplier_physical, trialWeakPhasePair_physical,
      trialWeakPhasePair_physical]
    have hComm :
        weightAmp (newtonEnergyReadingSymbol c l r w) (DS.translate v y) =
          DS.translate v (weightAmp (newtonEnergyReadingSymbol c l r w) y) := by
      funext k
      simp only [weightAmp, DS.translate]
      exact smul_comm _ _ _
    rw [hComm, pair_translate]

/-- The soft and ordered reading vectors are smooth on the whole strong phase
and invariant under physical spatial translations. -/
theorem broad_trial_read_symmetry (c : Constants) (F : Profiles) (j : ℕ) (q h : ℝ) :
    ContDiff ℝ ∞ (broadTrialSoftReads c F j) ∧
    ContDiff ℝ ∞ (broadTrialOrderedReads c F j q h) ∧
    ∀ v : Space3, ∀ z : E,
      broadTrialSoftReads c F j (newtonTranslate v z) = broadTrialSoftReads c F j z ∧
      broadTrialOrderedReads c F j q h (newtonTranslate v z) = broadTrialOrderedReads c F j q h z := by
  have hSoft (i : Fin 7) : ContDiff ℝ ∞ (fun z => broadTrialSoftReads c F j z i) ∧
      ∀ v : Space3, ∀ z : E,
        broadTrialSoftReads c F j (newtonTranslate v z) i = broadTrialSoftReads c F j z i :=
    trial_strong_read_symmetry zero_lt_one zero_lt_one (rate_nonneg c)
      (newtonActivationLeg_measurable c F j 1 measurable_const i) (leg_bound c F j i)
  have hOrdered (i : Fin 5) : ContDiff ℝ ∞ (fun z => broadTrialOrderedReads c F j q h z i) ∧
      ∀ v : Space3, ∀ z : E,
        broadTrialOrderedReads c F j q h (newtonTranslate v z) i =
          broadTrialOrderedReads c F j q h z i :=
    trial_strong_read_symmetry zero_lt_one zero_lt_one (rate_nonneg c)
      (newtonOrderedLeg_measurable c F j q 1 h i) (abs_newtonOrderedLeg_le c F j q 1 h i)
  refine ⟨contDiff_pi.mpr (fun i => (hSoft i).1), contDiff_pi.mpr (fun i => (hOrdered i).1), ?_⟩
  intro v z
  exact ⟨funext fun i => (hSoft i).2 v z, funext fun i => (hOrdered i).2 v z⟩

end QG.Scalar.Dynamics.Radiation
