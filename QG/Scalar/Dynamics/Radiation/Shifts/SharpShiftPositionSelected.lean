import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionSelectedEnergy
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighHamiltonian
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNormCapped

/-! The distance selection supplies both analytic premises of the signed
shell for the unitary installed with the selected species test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexOrder
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Canonical.RadialDelay (Bump)
open QG.Canonical.BodyPlacement
open QG.Scalar.Integration.RegisteredNearby
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

open ScalarConversion (stageLabels)

/-- The signed shell conclusion for an installation using the actual
species position test. The dyad norm and external shell parameters are
inputs at the original scale, schedule, and registration start. -/
def SharpSelectedSpeciesShell (c : Constants) (g : Bump) (distance : ℕ → ℝ)
    (first : ℕ) (stage : ℕ → ℕ) : Prop :=
  ∀ (D : PairDyads) (s : Schedule) {a : ℝ} (ha : 0 < a) {B : ℝ}
    {V : Unitary completedHilbert completedHilbert},
    Installed D c s stage ha (speciesTest c g distance) B first V → 0 < B →
    ∀ {L : ℝ}, 0 ≤ L →
      (∀ j ≥ first, 0 < j → ∀ i ∈ stageLabels (r j), ‖D i‖ ≤ L) →
    ∀ {T : ℝ}, c.length * (6*a) ≤ T → (r first) ^ (-(1/2) : ℝ) ≤ T →
    ∀ {I : Set ℝ} (hI : MeasurableSet I), I ⊆ Ioi T →
    ∀ {M : ℝ}, 0 < M → ∀ {α β : ℝ}, 1 / 3 < α → α < β → ∀ m : ℕ,
    ∀ᶠ d : ℝ in atTop, ∀ v, (base c).F.energy.P (Iic (M*d)) v = v →
      let X := impulseHardOutsideEnergy completedSectors c T
      X.P (Iic (d^α)) v = v →
      ∀ sign : Bool,
        let U := if sign then V else V.symm
        let Q := X.P (Iic (d^β))
        let y := Q (U v)
        Q y = y ∧ ‖U v - y‖ ≤ (1 / d^m) * ‖v‖ ∧
          (∀ F, MeasurableSet F →
            ((impulseHardGroupObservable c T).spectral completedSectors).P F y =
              Q (U (((impulseHardGroupObservable c T).spectral completedSectors).P F v)) ∧
            ((impulseMaxTTObservable c I hI).spectral completedSectors).P F y =
              Q (U (((impulseMaxTTObservable c I hI).spectral completedSectors).P F v))) ∧
          (Supported (base c) v (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ) →
            Supported (base c) y (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ))

/-- The species distance floor can be fixed before the installed
conversion, its stage schedule and the incident shell are given. -/
theorem exists_sharp_selected_species_shell (c : Constants) (g : Bump) :
    ∃ floor : ℕ → ℝ, ∀ (distance : ℕ → ℝ), floor ≤ distance →
      ∀ (first : ℕ) (stage : ℕ → ℕ), SharpSelectedSpeciesShell c g distance first stage := by
  obtain ⟨floor, hFloor⟩ := speciesTest_count_energy_distances c g
  refine ⟨floor, ?_⟩
  intro distance hDistance first stage D s a ha B V hInstalled hB L hL hD T hT hTPos I hI hAbove
    M hM α β hα hαβ m
  let A (j : ℕ) := nearbyBand c (speciesBand c j) g (distance j)
  have hA (j : ℕ) : IsSelfAdjoint (A j) :=
    IsSelfAdjoint.of_nonneg (nearbyBand_nonneg g (distance j) c (speciesBand c j))
  have hContract (j : ℕ) : ‖A j‖ ≤ 1 := nearbyBand_norm g (distance j) c (speciesBand c j)
  let C := 2 * ‖((c.hbar * Real.pi / 2 : ℝ) : ℂ)‖ * (L + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hHigh : SharpSpeciesHighCountNorm D c ha first C :=
    sharp_position_high_count_norm_of_pair_dyads D c ha first hL hD
  have hGate := sharp_position_gate_norm_of_high_count (stage := stage) hC A hA
    (fun j _ => hContract j) hHigh
  obtain ⟨A', C₀, hC₀, hA', hInstalled', hEnergy', hNorm'⟩ :=
    sharp_position_capped_block_supplier A hA hInstalled hB hC hM hGate
      (fun j _ v hRegion hCount => (hFloor distance hDistance j v hRegion hCount).1)
      (bPos := 1)
      (fun j _ t v hRegion hCount => (hFloor distance hDistance j v hRegion hCount).2 t)
  exact sharp_position_signed_conversion_hard_shell A' hA' hInstalled' hB hT hTPos hI hAbove
    zero_le_one hC₀ hM hEnergy' hNorm' hα hαβ m

end QG.Scalar.Dynamics.Radiation
