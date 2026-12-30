import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationCoefficientBound
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationCoefficientSymmetry
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyad

/-! Wick table of the cut commuting Einstein primitive. The annulus
assignment is chosen before polarization. Both sides of each adjoint
pair stay together in the laboratory row. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical.RadialDelay

variable (c : Constants) {j : ℕ} (B : Assignment j)

def terms : List ((Fin 3 → Bool) × TrialTaylorForm 3) :=
  ((assignedMask B.2.2).term c).polarization

theorem terms_spec :
    (∀ e ∈ terms c B, ∀ t, TrialSlotEigen e.2 t (e.1 t)) ∧
      ((terms c B).map (fun e => e.2 + trialConjugateForm e.2)).sum =
        ((assignedMask B.2.2).term c).form :=
  ((assignedMask B.2.2).term c).polarization_spec

def einsteinKernel {L : ℝ} (hL : 0 < L) (e : {e // e ∈ terms c B}) : BandKernel c j :=
  let ε := e.val.1
  let A := e.val.2
  let h := (assignedMask B.2.2).term_tailLaws c L j e.val e.property
  let hb := exists_coefficient_bound B ε L A c hL
  { o := Fintype.card (TrialNegativeSlots ε)
    i := Fintype.card (TrialPositiveSlots ε)
    degree := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using
        Fintype.card_congr (trialSignedSlots ε)
    K := coefficient B ε L A c
    measurable := coefficient_measurable B ε L A c hL
    C := hb.choose
    bound := hb.choose_spec.2
    support := coefficient_support B ε L A c
    rotation := coefficient_rotation B ε L A c h
    sign := coefficient_sign B ε L A c h
    mate := coefficient_mate B ε L A c h }

variable (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)

/-- Use every annular assignment once and retain every summand of the
paired polarization with its multiplicity. -/
def einsteinTable : Table c := fun j =>
  (Finset.univ : Finset (Assignment j)).toList.flatMap fun B =>
    (terms c B).attach.map (einsteinKernel c B (hL j))

theorem einsteinTable_sum {M : Type*} [AddCommMonoid M] (j : ℕ) (f : BandKernel c j → M) :
    ((einsteinTable c L hL j).map f).sum =
      ∑ B : Assignment j, ((terms c B).attach.map fun e =>
        f (einsteinKernel c B (hL j) e)).sum := by
  rw [einsteinTable, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
  rw [← Finset.sum_map_toList]
  induction (Finset.univ : Finset (Assignment j)).toList with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

end QG.Scalar.Scattering.ParticleCalibration
