import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionSelected
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardConversion
import QG.Scalar.Integration.LocalTests.RegisteredTensorTransfer

/-! The actual Newton species conversion on the second-type shell. -/

noncomputable section

open Filter Set
open scoped ComplexOrder
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Canonical.RadialDelay (Bump)
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration
open QG.Scalar.Integration.RegisteredNearby
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

theorem sharp_shift_shell_species_newton (c : Constants) (g : Bump) :
    ∃ floor : ℕ → ℝ, ∀ distance : ℕ → ℝ, floor ≤ distance →
    ∀ {first : ℕ} {stage : ℕ → ℕ} {s : Schedule} {a : ℝ} (ha : 0 < a)
      {B : ℝ} {V : Unitary completedHilbert completedHilbert}, 0 < B →
    Installed (RegisteredTensor.transfer ha) c s stage ha (speciesTest c g distance) B first V →
    ∀ {C C₀ θ θ' N : ℝ}, 1 ≤ C → 1 ≤ C₀ → 0 < θ → θ < θ' → θ' < 1/10000 → 0 ≤ N →
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ sign : Bool,
      ShiftOuterStep c (max (c.length*(6*a)) ((r first)^(-(1/2) : ℝ)))
        (if sign then V else V.symm) (K*d^(-N))
        (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ) := by
  obtain ⟨floor, hFloor⟩ := speciesTest_count_energy_distances c g
  refine ⟨floor, ?_⟩
  intro distance hDistance first stage s a ha B V hB hInstalled C C₀ θ θ' N hC hC₀ hθ hGap hθ' hN
  let A (j : ℕ) := nearbyBand c (speciesBand c j) g (distance j)
  have hA (j : ℕ) : IsSelfAdjoint (A j) :=
    IsSelfAdjoint.of_nonneg (nearbyBand_nonneg g (distance j) c (speciesBand c j))
  have hContract (j : ℕ) : ‖A j‖ ≤ 1 := nearbyBand_norm g (distance j) c (speciesBand c j)
  let L := 2 * ‖((c.hbar * Real.pi / 2 : ℝ) : ℂ)‖ * ((1 : ℝ) + 1)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hHigh : SharpSpeciesHighCountNorm (RegisteredTensor.transfer ha) c ha first L :=
    sharp_position_high_count_norm_of_pair_dyads _ _ ha _ zero_le_one
      (fun _ _ _ i _ => RegisteredTensor.transfer_norm_le ha i)
  have hGate := sharp_position_gate_norm_of_high_count (stage := stage) hL A hA
    (fun j _ => hContract j) hHigh
  let M := c.mass*(C+1)
  have hM : 0 < M := mul_pos (mass_pos c) (by linarith)
  obtain ⟨A', G, hG, hA', hInstalled', hEnergy, hNorm⟩ :=
    sharp_position_capped_block_supplier A hA hInstalled hB hL hM hGate
      (fun j _ v hRegion hCount => (hFloor distance hDistance j v hRegion hCount).1)
      (bPos := 1)
      (fun j _ t v hRegion hCount => (hFloor distance hDistance j v hRegion hCount).2 t)
  obtain ⟨K, hK, h⟩ := sharp_shift_shell_hard_conversion A' hA' hInstalled' hB zero_le_one hG
    hC hC₀ (show c.mass*(C+1) ≤ M from le_rfl) hEnergy hNorm hθ hGap hθ' hN
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with d hd sign v hv
  cases sign
  · exact hd v hv false
  · exact hd v hv true

end QG.Scalar.Dynamics.Radiation
