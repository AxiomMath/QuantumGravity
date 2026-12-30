import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphAll

/-! Sum the nonnegative errors at all angular indices from the forcing costs. -/

noncomputable section

open QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Only the sum within each physical block needs a bound. -/
theorem seedMaster_graphErrorSum {positive : Bool} {B : ℝ} {F : Profile}
    (hF : energyDomain positive B F) {H : ModeIndex → ℝ} (hH : Summable H) (C : ℝ) :
    let X := seedMasterModeEnergy positive B F
    (∀ j, j.type = .odd ∨ j.degree < 2 → X j ≤ C*H j) →
    (∀ {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
      let j := seedMasterHighPair hl m
      (∑ i, X (j i)) ≤ C*∑ i, H (j i)) →
    (energyForm positive B F).toReal ≤ C*∑' j, H j := by
  intro X hSingle hHigh
  have hX : ∀ j, 0 ≤ X j := seedMasterModeEnergy_nonneg positive B F
  have hPair := seedMaster_graphMateBounds (X := H) (Z := X) (L := 0) (U := C)
    (ok := fun _ => True)
    (fun j hj => ⟨trivial,hX j,by rw [zero_mul]; exact hX j,hSingle j hj⟩)
    (fun hl m => ⟨fun _ => trivial,fun _ => hX _,
      by rw [zero_mul]; exact Finset.sum_nonneg fun _ _ => hX _,hHigh hl m⟩)
  let x := (energyForm positive B F).toReal
  let h := ∑' j, H j
  have hSum : HasSum X x := seedMasterModeEnergy_hasSum hF
  have hLeft : HasSum (fun j => X j + X (seedMasterMate j)) (x+x) :=
    hSum.add (seedMasterMate.hasSum_iff.mpr hSum)
  have hRight : HasSum (fun j => C*(H j + H (seedMasterMate j))) (C*(h+h)) :=
    (hH.hasSum.add (seedMasterMate.hasSum_iff.mpr hH.hasSum)).mul_left C
  have hBound := hLeft.summable.tsum_le_tsum (fun j => (hPair j).2.2.2) hRight.summable
  rw [hLeft.tsum_eq,hRight.tsum_eq] at hBound
  change x ≤ C*h
  linarith only [hBound]

end QG.Scalar.Measurements.Stations
