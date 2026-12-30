import QG.Scalar.Integration.Splitting.RegisteredSubtractionMiddle
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! The visible and subtraction guards preserve the elementary radial motions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical
open Scattering.RadialRegistration (base)
open private outerVisibleCut outerVisibleBand outerVisibleBand_measurable outerVisibleSquare
  outerVisibleCarrierObservable outerVisibleCarrier_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem frequency_isometry (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) :
    frequency c (R p) = frequency c p :=
  congrArg (fun q : ℝ => c.length * q) (R.norm_map p)

private theorem selected_isometry (c : Constants) (visible j : ℕ) {n : ℕ}
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    outerVisibleSelected c visible j (R ∘ k) ↔ outerVisibleSelected c visible j k := by
  have hVisible (cut : ℝ) :
      rareReturn_outerVisibleEnergy c cut (R ∘ k) = rareReturn_outerVisibleEnergy c cut k := by
    unfold rareReturn_outerVisibleEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := frequency_isometry c R (k i)
    exact if_congr (congrArg (fun q : ℝ => cut ≤ q) h).to_iff h rfl
  simp only [outerVisibleSelected, outerVisibleEligible, hVisible, iff_self]

private theorem visible_carrier_isometry (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ)
    {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    outerVisibleCarrier c visible j stage (R ∘ k) ↔ outerVisibleCarrier c visible j stage k := by
  have hEnergy : Body.energy c (R ∘ k) = Body.energy c k :=
    Finset.sum_congr rfl fun i _ => frequency_isometry c R (k i)
  have hBand (i : Fin n) : (R ∘ k) i ∈ outerVisibleBand c j ↔ k i ∈ outerVisibleBand c j := by
    change (outerVisibleCut j ≤ frequency c (R (k i))) ↔ (outerVisibleCut j ≤ frequency c (k i))
    rw [frequency_isometry]
  have hSquare : (outerVisibleSquare c j).value n (R ∘ k) = (outerVisibleSquare c j).value n k := by
    dsimp only [outerVisibleSquare]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr (hBand i) (congrArg (fun q : ℝ => q^2) (frequency_isometry c R (k i))) rfl
  let C := relativeEntry_countBandNumber (outerVisibleBand c j) (outerVisibleBand_measurable c j)
  have hCount : C.value n (R ∘ k) = C.value n k := by
    dsimp only [C, relativeEntry_countBandNumber]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr (hBand i) rfl rfl
  change (outerVisibleSelected c visible j (R ∘ k) ∧ Body.energy c (R ∘ k) ≤ 10^5 * _ ∧
      (1 + (stage j : ℝ))⁻¹ ≤ (outerVisibleSquare c j).value n (R ∘ k) ∧ 5 ≤ C.value n (R ∘ k)) ↔
    (outerVisibleSelected c visible j k ∧ Body.energy c k ≤ 10^5 * _ ∧
      (1 + (stage j : ℝ))⁻¹ ≤ (outerVisibleSquare c j).value n k ∧ 5 ≤ C.value n k)
  rw [selected_isometry, hEnergy, hSquare, hCount]

private theorem subtraction_eligible_isometry (c : Constants) (visible : ℕ) (B price : ℝ)
    {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    outerSubtractionEligible c visible B price (R ∘ k) ↔ outerSubtractionEligible c visible B price k := by
  have hSquare : outerSmallSquare c B (R ∘ k) = outerSmallSquare c B k := by
    unfold outerSmallSquare
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := frequency_isometry c R (k i)
    exact if_congr (congrArg (fun q : ℝ => q ≤ (Real.sqrt B)⁻¹) h).to_iff
      (congrArg (fun q : ℝ => q^2) h) rfl
  simp only [outerSubtractionEligible, hSquare, selected_isometry, iff_self]

private theorem shell_event_motion (c : Constants) (D : ShellObservable ℝ)
    (hInvariant : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (k : Shell n),
      D.value n (R ∘ k) ∈ ({1} : Set ℝ) ↔ D.value n k ∈ ({1} : Set ℝ))
    (M : RadialMotion) :
    Function.Commute ((D.spectral completedSectors).P {1}) (M.act (base c)) := by
  let A (n : ℕ) := D.value n ⁻¹' ({1} : Set ℝ)
  have hMeas (n : ℕ) : MeasurableSet (A n) := D.measurable n (measurableSet_singleton 1)
  have hPerm (n : ℕ) (π : Equiv.Perm (Fin n)) (k : Shell n) : k ∘ π ∈ A n ↔ k ∈ A n := by
    simp only [A, mem_preimage, D.perm]
  have hProjection :
      (D.spectral completedSectors).P {1} = CellRegion.shellSetProjection (base c) A hMeas hPerm := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [D.spectral_event completedSectors {1} (measurableSet_singleton 1) n v,
      CellRegion.shellSetProjection_wave (base c) A hMeas hPerm n v] with k hD hShell
    exact hD.trans hShell.symm
  rw [hProjection]
  exact M.op_commute (shellMask_spatiallyEquivariant (base c) A hMeas hPerm hInvariant)

/-- The selected visible carrier commutes with all radial motions. -/
theorem visible_motion (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ) (M : RadialMotion) :
    Function.Commute (outerVisibleCarrierProjection completedSectors c visible j stage)
      (M.act (base c)) := by
  apply shell_event_motion c (outerVisibleCarrierObservable c visible j stage) _ M
  intro R n k
  simpa only [outerVisibleCarrier_mem] using visible_carrier_isometry c visible j stage R k

/-- The original subtraction projection commutes with all radial motions. -/
theorem subtraction_motion (c : Constants) (visible : ℕ) (B price : ℝ) (M : RadialMotion) :
    Function.Commute (outerSubtractionProjection completedSectors c visible B price)
      (M.act (base c)) := by
  apply shell_event_motion c (outerSubtractionObservable c visible B price) _ M
  intro R n k
  simpa only [outerSubtraction_mem] using subtraction_eligible_isometry c visible B price R k

/-- The middle guard is the subtraction projection followed on the input
side by the original energy band. -/
theorem middle_motion (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) (M : RadialMotion) :
    Function.Commute (RegisteredSubtraction.middle c visible stage j) (M.act (base c)) := by
  let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
  let A := RegisteredSubtraction.band c j
  have hP : Function.Commute P (M.act (base c)) := subtraction_motion c visible _ _ M
  have hA : MeasurableSet A := measurableSet_Icc
  intro v
  change P ((base c).F.energy.P A (M.act (base c) v)) = M.act (base c) (P ((base c).F.energy.P A v))
  exact (congrArg P (M.energy_commute (x := base c) hA v)).trans
    (hP ((base c).F.energy.P A v))

end QG.Scalar.Integration.RegisteredSplitting
