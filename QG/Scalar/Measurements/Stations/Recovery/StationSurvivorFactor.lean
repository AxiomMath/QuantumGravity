import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Scalar.BlackHoles.Evaporation.Observations.InstalledArrayFactor

/-! Separate selected occupations from the remaining number labels and the
entire multiplicity. The two residual legs keep their original splits. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {α σ τ : Type} [Countable α] [Countable σ] [Countable τ]

structure StationColumnFactor (F : Columns H α) (e : α ≃ σ × τ) where
  rest : Hilbert
  restSplit : Split (StationCountRegister τ) F.rem rest
  split : Split (StationCountRegister σ) rest H
  column : ∀ j v, split.pair (stationCountBasis _ (e j).1)
    (restSplit.pair (stationCountBasis _ (e j).2) v) = F.V j v

theorem stationColumnFactor_exists (F : Columns H α) (e : α ≃ σ × τ) :
    Nonempty (StationColumnFactor F e) := by
  let J := stationBasisSplit (stationCountBasis σ) (stationCountBasis τ) (stationCountBasis α) e.symm
  let K := swapLegs (QG.Scalar.Evaporation.InstalledArrayFactor.split F)
  obtain ⟨R, ⟨B⟩⟩ := hasSplit (StationCountRegister τ) F.rem
  obtain ⟨P, hP, _, _, _⟩ := reassociateSplit_exists J K B
  refine ⟨⟨R, B, P, fun j v => ?_⟩⟩
  rw [hP, stationBasisSplit_pair]
  simp only [Equiv.symm_apply_apply, Prod.eta]
  exact QG.Scalar.Evaporation.InstalledArrayFactor.split_column F j v

/-- Number functions restrict to the image of the selected ports and its
complement. The selected restriction is indexed by the original ports. -/
def stationNumberRestrict {β γ : Type} (e : β ↪ γ) :
    (γ → ℕ) ≃ (β → ℕ) × ({j : γ // j ∉ Set.range e} → ℕ) :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range e) (fun _ => ℕ)).trans
    (Equiv.prodCongr (Equiv.piCongrLeft' (fun _ : {j : γ // j ∈ Set.range e} => ℕ)
      (Equiv.ofInjective e e.injective).symm) (Equiv.refl _))

theorem stationNumberRestrict_selected {β γ : Type} (e : β ↪ γ) (n : γ → ℕ) :
    (stationNumberRestrict e n).1 = fun j => n (e j) := by
  rfl

theorem stationNumberRestrict_other {β γ : Type} (e : β ↪ γ) (n : γ → ℕ) :
    (stationNumberRestrict e n).2 = fun j => n j.val := by
  rfl

end QG.Scalar.Measurements.Stations
