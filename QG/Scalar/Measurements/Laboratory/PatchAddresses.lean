import QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyBanks
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
import QG.Scalar.BlackHoles.Microscopic.Emission.EmissionBanks
import QG.Canonical.RadialDelay

/-! Framed vacancy banks for laboratory target cells. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.Patches

open ScalarModel ScalarModel.BH Canonical.BindingRanges
open Canonical.RadialDelay (UpperMesh)
open QG.Scalar.Binding.BindingVacancyBanks
open private depthLabel from QG.Scalar.BlackHoles.Microscopic.Emission.EmissionBanks

set_option autoImplicit false

/-- The laboratory records the band, upper cell, and copy using coordinate
three of the emission label space. Coordinate two belongs to the other
spare placements. -/
def label : ((ℕ × ℕ) × ℕ) ↪ ℕ where
  toFun a := emissionLabel (Nat.pair (Nat.pair 3 a.1.1) (Nat.pair a.1.2 a.2))
  inj' a b h := by
    obtain ⟨hBand, hCellCopy⟩ := Nat.pair_eq_pair.mp (emissionLabel.injective h)
    obtain ⟨_, hBand⟩ := Nat.pair_eq_pair.mp hBand
    obtain ⟨hCell, hCopy⟩ := Nat.pair_eq_pair.mp hCellCopy
    exact Prod.ext (Prod.ext hBand hCell) hCopy

theorem label_ne_firstLabel (a b : (ℕ × ℕ) × ℕ) : label a ≠ firstLabel b :=
  (firstLabel_ne_emissionLabel b _).symm

theorem label_ne_assignedLabel (a : (ℕ × ℕ) × ℕ) (b : (ℕ × ℕ × ℕ) × ℕ) :
    label a ≠ assignedLabel b :=
  (assignedLabel_ne_emissionLabel b _).symm

theorem label_ne_movingLabel (a : (ℕ × ℕ) × ℕ) (k : ℕ) : label a ≠ movingLabel k :=
  (movingLabel_ne_emissionLabel k _).symm

theorem label_ne_emissionLabel (a : (ℕ × ℕ) × ℕ) (b : QG.Scalar.Microscopic.EmissionBanks.Key × (ℕ × ℕ)) :
    label a ≠ QG.Scalar.Microscopic.EmissionBanks.label b := by
  rcases b with ⟨⟨side, j⟩, d, k⟩
  intro h
  obtain ⟨hSide, _⟩ := Nat.pair_eq_pair.mp (emissionLabel.injective h)
  obtain ⟨hSide, _⟩ := Nat.pair_eq_pair.mp hSide
  cases side <;> simp at hSide

/-- The target bank lies on the integer strip of the lower cell endpoint. -/
def strip (M : UpperMesh) (a : ℕ × ℕ) : ℕ := ⌊M.edge a.2⌋₊

def patch {c : Constants} (x : Realized c) (M : UpperMesh) (a : ℕ × ℕ) :
    Vacancy x (stripWindow (strip M a)) :=
  QG.Scalar.Binding.VacancyPatchBanks.bank x (strip M) label a

variable {c : Constants} (x : Realized c) (M : UpperMesh)

theorem patch_apart : Pairwise (fun a b => (patch x M a).apart (patch x M b)) :=
  QG.Scalar.Binding.VacancyPatchBanks.apart x (strip M) label

theorem patch_apart_assigned (a : ℕ × ℕ) (i m d : ℕ) :
    (patch x M a).apart (assignedVacancy x i m d) :=
  QG.Scalar.Binding.VacancyPatchBanks.apart_of_labels x (strip M) label Prod.fst assignedLabel a (i, m, d)
    (fun k l => label_ne_assignedLabel (a, k) ((i, m, d), l))

theorem patch_apart_emission (a : ℕ × ℕ) (key : QG.Scalar.Microscopic.EmissionBanks.Key) (d : ℕ) :
    (patch x M a).apart (QG.Scalar.Microscopic.EmissionBanks.depthPatch x key d) :=
  QG.Scalar.Binding.VacancyPatchBanks.apart_of_labels x (strip M) label
    (QG.Scalar.Microscopic.EmissionBanks.price ∘ Prod.fst) depthLabel a (key, d)
    (fun k l => label_ne_emissionLabel (a, k) (key, (d, l)))

end QG.Scalar.Measurements.Laboratory.Patches
