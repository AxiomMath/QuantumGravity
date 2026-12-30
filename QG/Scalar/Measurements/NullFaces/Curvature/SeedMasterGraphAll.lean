import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphSum
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAffineModes
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveHigh

/-! Assemble the singleton and coupled graph comparisons across all modes. -/

noncomputable section

open MeasureTheory QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The fixed modes and the high even pairs give the mate comparison at every
index, in either order of the pair. -/
theorem seedMaster_graphMateBounds {X Z : ModeIndex → ℝ} {ok : ModeIndex → Prop} {L U : ℝ}
    (hSingle : ∀ j, j.type = .odd ∨ j.degree < 2 →
      ok j ∧ 0 ≤ Z j ∧ L*X j ≤ Z j ∧ Z j ≤ U*X j)
    (hHigh : ∀ {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
      let j := seedMasterHighPair hl m
      (∀ i, ok (j i)) ∧ (∀ i, 0 ≤ Z (j i)) ∧
        L*(∑ i, X (j i)) ≤ ∑ i, Z (j i) ∧ (∑ i, Z (j i)) ≤ U*(∑ i, X (j i))) :
    ∀ j, ok j ∧ 0 ≤ Z j ∧
      L*(X j + X (seedMasterMate j)) ≤ Z j + Z (seedMasterMate j) ∧
      Z j + Z (seedMasterMate j) ≤ U*(X j + X (seedMasterMate j)) := by
  let Good (j : ModeIndex) := ok j ∧ 0 ≤ Z j ∧
    L*(X j + X (seedMasterMate j)) ≤ Z j + Z (seedMasterMate j) ∧
    Z j + Z (seedMasterMate j) ≤ U*(X j + X (seedMasterMate j))
  change ∀ j, Good j
  have hFixed (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2)
      (hm : seedMasterMate j = j) : Good j := by
    obtain ⟨hi,hz,hlo,hup⟩ := hSingle j hj
    dsimp only [Good]
    rw [hm,mul_add,mul_add]
    exact ⟨hi,hz,add_le_add hlo hlo,add_le_add hup hup⟩
  have hPair {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)) (i : Fin 2) :
      Good (seedMasterHighPair hl m i) := by
    let j := seedMasterHighPair hl m
    obtain ⟨hi,hz,hlo,hup⟩ := hHigh hl m
    change L*(∑ k, X (j k)) ≤ ∑ k, Z (j k) at hlo
    change (∑ k, Z (j k)) ≤ U*(∑ k, X (j k)) at hup
    simp only [Fin.sum_univ_two] at hlo hup
    have hm₀ : seedMasterMate (j 0) = j 1 := seedMasterMate_polar rfl
    have hm₁ : seedMasterMate (j 1) = j 0 := seedMasterMate_scalar_high rfl hl
    fin_cases i
    · change Good (j 0)
      dsimp only [Good]
      rw [hm₀]
      exact ⟨hi 0,hz 0,hlo,hup⟩
    · change Good (j 1)
      dsimp only [Good]
      rw [hm₁,add_comm (X (j 1)),add_comm (Z (j 1))]
      exact ⟨hi 1,hz 1,hlo,hup⟩
  rintro ⟨t,l,m,ht⟩
  cases t with
  | odd => exact hFixed _ (Or.inl rfl) (seedMasterMate_odd rfl)
  | polar => exact hPair (ht (by decide)) m 0
  | scalar =>
    by_cases hl : 2 ≤ l
    · exact hPair hl m 1
    · exact hFixed _ (Or.inr (Nat.lt_of_not_ge hl))
        (seedMasterMate_scalar_low rfl (Nat.lt_of_not_ge hl))

/-- Summing the physical mode comparisons bounds the full graph energy by the
canonical affine energy with the same two comparison constants. -/
theorem seedMaster_graphAll {positive : Bool} {B L U : ℝ} {F : Profile}
    (hF : energyDomain positive B F) (s R : ℝ) (Y : ModeIndex → QuotientPoint → ℝ)
    (hl : 0 < L) (hu : 0 < U) :
    let a := seedMasterAngular positive
    let X := seedMasterModeEnergy positive B F
    let Z (j : ModeIndex) := seedMasterGraphMode s R (a j) (Y j)
    let ok (j : ModeIndex) := IntervalIntegrable (seedMasterGraphDensity s R (a j) (Y j)) volume 0 R
    (∀ j, j.type = .odd ∨ j.degree < 2 → ok j ∧ 0 ≤ Z j ∧ L*X j ≤ Z j ∧ Z j ≤ U*X j) →
    (∀ {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
      let j := seedMasterHighPair hl m
      (∀ i, ok (j i)) ∧ (∀ i, 0 ≤ Z (j i)) ∧
        L*(∑ i, X (j i)) ≤ ∑ i, Z (j i) ∧ (∑ i, Z (j i)) ≤ U*(∑ i, X (j i))) →
    (∀ j, ok j) ∧ (∀ j, 0 ≤ Z j) ∧ Summable Z ∧
      L*(energyForm positive B F).toReal ≤ ∑' j, Z j ∧
      (∑' j, Z j) ≤ U*(energyForm positive B F).toReal := by
  intro a X Z ok hSingle hHigh
  have hMate := seedMaster_graphMateBounds hSingle hHigh
  have hZ : ∀ j, 0 ≤ Z j := fun j => (hMate j).2.1
  refine ⟨fun j => (hMate j).1,hZ,?_⟩
  exact seedMaster_graphSum X Z (seedMasterModeEnergy_hasSum hF)
    (seedMasterModeEnergy_nonneg positive B F) hZ hl hu (fun j => (hMate j).2.2)

end QG.Scalar.Measurements.Stations
