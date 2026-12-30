import QG.Scalar.Fields.Flight.Columns.FlightFrameLagrangian
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetRead

import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxADMWeak
import QG.Scalar.Geometry.Dirichlet.CandidateRay

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

def flightFrameJetSlot (c : Constants) : (Index) → Jet
  | .inl i => flightFrameFreeJet c (0,Pi.single i 1,0)
  | .inr (.inl i,none) => flightFrameFreeJet c (Pi.single i 1,0,0)
  | .inr (.inl i,some j) => flightFrameFreeJet c (0,0,Pi.single j (Pi.single i 1))
  | .inr (.inr i,none) => flightFrameAuxJet (Pi.single (.inl i) 1)
  | .inr (.inr i,some j) => flightFrameAuxJet (Pi.single (.inr (i,j)) 1)

def flightFrameJetData (v : Amp) (a : Aux) (x : Space3) : (Index) → ℝ
  | .inl i => velocity v i x
  | .inr (.inl i,none) => position v i x
  | .inr (.inl i,some j) => partialD (position v i) j x
  | .inr (.inr i,none) => auxiliarySlot a i x
  | .inr (.inr i,some j) => partialD (auxiliarySlot a i) j x

open private value_coords_shift from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead

theorem flight_frame_jet_total (T : Jet →L[ℝ] ℝ) (c : Constants) {v : Amp} (hv : SmoothEnergy v)
    (a : Auxiliary 2) (x : Space3) :
    T (flightFrameVariation c v (realizeAux a) x) =
      ∑ i, T (flightFrameJetSlot c i) * flightFrameJetData v (realizeAux a) x i := by
  let w := realizeAux a
  have hValues : baseDensityValues c v w x =
      (baseDensityValues c v 0 x).shiftBy (valuesOfJet (auxiliaryJetAt w x)) 1 := by
    simpa only [baseDensityValues, valuesOfJet_at, one_smul, zero_add] using
      densityValues_affine c (Energy.data v) 0 w 1 x
  have hRates : baseDensityRates c v w x =
      (baseDensityRates c v 0 x).shiftBy (ratesOfJet (auxiliaryJetAt w x)) 1 :=
    AuxiliaryPrice.baseDensityRates_add_aux hv (realizeAux_contDiff_one a) x
  have hsplit : flightFrameVariation c v w x =
      ((baseDensityValues c v 0 x).coords - flatValues.coords, (baseDensityRates c v 0 x).entry) +
        flightFrameAuxJet (auxiliaryJetAt w x) := by
    rw [flightFrameVariation, flight_frame_aux_jet, hValues, hRates]
    apply Prod.ext
    · simp only [Prod.fst_add, value_coords_shift, one_smul]
      abel
    · funext i
      simp only [Prod.snd_add, Pi.add_apply, DensityRates.entry_shiftBy, one_mul]
  change T (flightFrameVariation c v w x) = _
  rw [hsplit, map_add, ← flight_frame_aux_direction c w x,
    flight_frame_free_read T c hv x, flight_frame_aux_read T c w x]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option,
    ContinuousLinearMap.comp_apply, flightFrameJetData, flightFrameJetSlot, Finset.sum_add_distrib]
  ac_rfl

end QG.Scalar.Fields
