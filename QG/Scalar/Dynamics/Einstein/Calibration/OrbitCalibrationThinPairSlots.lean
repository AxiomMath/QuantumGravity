import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDiagonal
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairForm

/-! Symmetry puts the open member of either calibration pair in its first slot. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local notation "E" => (screenSpace : Type)

/-- On a single open slot, either the exterior sum or the interior sum is
evaluated with the actual amplitude representative in its first argument. -/
theorem orbit_pair_slot_apply (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3)
    (x : E) (i : Fin 4) {v : Amp} (hv : Amplitude v) :
    let z := frameRep x
    orbitPairs j hℓ p (orbitSlot x i (orbitPoint hv)) =
      if i.val < 2 then
        orbitOuterSum j v z p * (∑ t : Index j, orbitInnerPair t ℓ z z p)
      else
        orbitOuterSum j z z p * (∑ t : Index j, orbitInnerPair t ℓ v z p) := by
  intro z
  let u := frameRep (orbitPoint hv)
  let I (a b : Amp) := ∑ t : Index j, orbitInnerPair t ℓ a b p
  have hO₁ : orbitOuterSum j u z p = orbitOuterSum j v z p :=
    Finset.sum_congr rfl fun t _ => orbit_outer_pair_congr t (orbit_point_rep hv) EventuallyEq.rfl p
  have hO₂ : orbitOuterSum j z u p = orbitOuterSum j v z p :=
    (orbit_outer_sum_symm j z u p).trans hO₁
  have hI₁ : I u z = I v z :=
    Finset.sum_congr rfl fun t _ => orbit_inner_pair_congr t ℓ (orbit_point_rep hv) EventuallyEq.rfl p
  have hI₂ : I z u = I v z := by
    refine (Finset.sum_congr rfl fun t _ => orbit_inner_pair_symm t ℓ z u p).trans hI₁
  rw [orbit_pairs_apply]
  let w := orbitSlot x i (orbitPoint hv)
  change orbitOuterSum j (frameRep (w 0)) (frameRep (w 1)) p * I (frameRep (w 2)) (frameRep (w 3)) =
    if i.val < 2 then orbitOuterSum j v z p * I z z else orbitOuterSum j z z p * I v z
  dsimp only [w]
  fin_cases i
  · change orbitOuterSum j u z p * I z z = orbitOuterSum j v z p * I z z
    rw [hO₁]
  · change orbitOuterSum j z u p * I z z = orbitOuterSum j v z p * I z z
    rw [hO₂]
  · change orbitOuterSum j z z p * I u z = orbitOuterSum j z z p * I v z
    rw [hI₁]
  · change orbitOuterSum j z z p * I z u = orbitOuterSum j z z p * I v z
    rw [hI₂]

end QG.Scalar.Dynamics.Einstein
