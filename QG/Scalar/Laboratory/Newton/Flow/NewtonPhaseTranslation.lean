import QG.Scalar.Geometry.Flow.LinearizedAxis
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient

/-! Bounded translations and their spatial derivatives on the strong free phase. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open _root_.QG.Scalar.Geometry (X_translate)
open Geometry.Dirichlet
open private translateMap translateMap_coordinates from QG.Scalar.Geometry.Flow.LinearizedAxis
open private translate_cancel pair_translate from QG.Scalar.Geometry.Dirichlet.TranslationLaw

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

private theorem translateMap_mem (b : Space3) (z : E) : translateMap b (z : Phase) ∈ freeSpace := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  rw [← he, translateMap_coordinates b hy]
  exact coordinates_mem_freeSpace (X_translate hy b)

/-- Spatial translation acts by a bounded real linear map on the free phase. -/
def newtonTranslate (b : Space3) : E →L[ℝ] E :=
  ((translateMap b).comp freeSpace.subtypeL).codRestrict freeSpace (translateMap_mem b)

/-- The phase translation agrees with physical translation of representatives. -/
theorem newtonTranslate_apply (b : Space3) {y : Amp} (hy : X 2 y) :
    newtonTranslate b (trialStrongPoint hy) = trialStrongPoint (X_translate hy b) :=
  Subtype.ext (translateMap_coordinates b hy)

/-- Translation by the opposite displacement inverts the phase map. -/
theorem newtonTranslate_neg_apply (b : Space3) (z : E) :
    newtonTranslate (-b) (newtonTranslate b z) = z := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext he : trialStrongPoint hy = z),
    newtonTranslate_apply, newtonTranslate_apply]
  exact Subtype.ext (congrArg (coordinates 2) (translate_cancel b y))

/-- Simultaneous translation preserves the physical weak pairing. -/
theorem newton_weak_pair_translate (b : Space3) (z v : E) :
    trialWeakPhasePair (newtonTranslate b z) (newtonTranslate b v) = trialWeakPhasePair z v := by
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  obtain ⟨w, hw, hwv⟩ := freeSpace_realize v.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z), ← (Subtype.ext hwv : trialStrongPoint hw = v),
    newtonTranslate_apply, newtonTranslate_apply, trialWeakPhasePair_physical,
    trialWeakPhasePair_physical, pair_translate]

private def projectFree : Phase →L[ℝ] E :=
  freeProjection.codRestrict freeSpace freeProjection_mem

private theorem translate_orbit_eq {y : Amp} (hy : X 2 y) :
    (fun b => newtonTranslate b (trialStrongPoint hy)) =
      projectFree ∘ (fun b => coordinates 2 (DS.translate b y)) := by
  funext b
  rw [newtonTranslate_apply]
  exact Subtype.ext (freeProjection_eq (X_translate hy b)).symm

/-- Smooth energy data have a smooth translation orbit in the free phase. -/
theorem newton_translate_contDiff {y : Amp} (hy : SmoothEnergy y) :
    ContDiff ℝ ∞ (fun b => newtonTranslate b (trialStrongPoint (hy 2))) := by
  rw [translate_orbit_eq (hy 2)]
  exact projectFree.contDiff.comp (contDiff_infty.mpr (contDiff_coordinates_translate hy 2))

/-- Differentiation of the translation orbit along an ordered list of axes
gives the corresponding spatial multipliers in the free phase. -/
theorem newton_translate_iteratedFDeriv {n : ℕ} {y : Amp} (hy : SmoothEnergy y)
    (a : Fin n → Axis) :
    iteratedFDeriv ℝ n (fun b => newtonTranslate b (trialStrongPoint (hy 2))) 0 (axis ∘ a) =
      trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1 := by
  rw [translate_orbit_eq (hy 2),
    projectFree.iteratedFDeriv_comp_left (contDiff_coordinates_translate hy 2 n).contDiffAt le_rfl]
  change projectFree (iteratedFDeriv ℝ n (fun b => coordinates 2 (DS.translate b y)) 0 (axis ∘ a)) = _
  have hWord := spatialWord_iteratedFDeriv (m := 2) hy a
  exact (congrArg projectFree hWord.2).trans (Subtype.ext (freeProjection_eq hWord.1))

end QG.Scalar.Laboratory
