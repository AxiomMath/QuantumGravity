import QG.Scalar.Integration.Splitting.RegisteredFieldGuards
import QG.Scalar.Integration.Splitting.RegisteredSpeciesCompression
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits

/-! Field action of the exact bounded species compression and signed exponentials. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSpeciesCompression

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open RegisteredConversionWindow (narrow_borel wide_borel)
open RegisteredSplitting (energy_bounded_action gate_action)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The finite species compression acts on the field closure whenever its
position factors and conversion generators do at the included dyads. -/
theorem compression_action (D : PairDyads) (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) {A : Set ℝ} (hA : MeasurableSet A)
    (first last : ℕ) (out : Bool)
    (hPos : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (L j))
    (hGen : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (RegisteredSpeciesConversion.stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (compression D c s stage ha L A first last) := by
  have hP := fieldFamilies_energy (base c) hA out
  have hRows := FieldAction.sum (Finset.Ico first last) (speciesRow D c s stage ha L)
    (out := out) (P := fieldFamilies (base c)) (Q := fieldFamilies (base c)) (fun j hj => by
      have hFirst := (Finset.mem_Ico.mp hj).1
      have hL := hPos j hFirst
      have hK := hGen j hFirst
      have hGate := gate_action c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ)) out
      have hSandwich := (((hGate.mul hL).mul hK).mul hL).mul hGate
      have hNarrow := energy_bounded_action c (bbMul (narrow_borel c s j) (narrow_borel c s j)) out
      have hWide := energy_bounded_action c (wide_borel c j) out
      exact (((hNarrow.mul hSandwich).mul hWide).add ((hWide.mul hSandwich).mul hNarrow)).smul (1 / 2))
  exact (hP.mul hRows).mul hP

/-- A bounded field action gives the field action of its exponential at every
signed real time. -/
theorem field_action_exp {c : Constants} {x : Realized c} {K : Op x.H} {out : Bool}
    (hK : FieldAction out (fieldFamilies x) (fieldFamilies x) K) (t : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (NormedSpace.exp (t • (Complex.I • K))) :=
  fieldFamilies_exp ((hK.smul Complex.I).smul (t : ℂ))


end QG.Scalar.Integration.RegisteredSpeciesCompression
