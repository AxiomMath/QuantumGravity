import QG.Scalar.Fields.Flight.Columns.FlightFramePointRates
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet

/-! The spatial Hessian, with the same value and rate variables on
the graph and in both independent variations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private rimRateDensity rimPair rimRateForm rimRateDensity_hessian
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

def flightFrameLagrangian (c : Constants) (p : Jet) : ℝ :=
  ∑ i, ∑ j, p.2 i * p.2 j * rateEntry c (DensityValues.ofCoords p.1) i j

def flightFrameBase (c : Constants) (y : Amp) (a : Aux) (x : Space3) : Jet :=
  ((baseDensityValues c y a x).coords,(baseDensityRates c y a x).entry)

def flightFrameVariation (c : Constants) (v : Amp) (a : Aux) (x : Space3) : Jet :=
  ((baseDensityValues c v a x).coords - flatValues.coords,(baseDensityRates c v a x).entry)

private def jetField (c : Constants) (z : FieldInput) (x : Space3) : Jet :=
  ((fieldValues c z x).coords,fun i => rateValue (fieldRate c i z) x)

private def jetDirection (c : Constants) (u : FieldInput) (x : Space3) : Jet :=
  ((fieldValues c u x).coords - flatValues.coords,fun i => rateValue (fieldRate c i u) x)

private theorem jetPhysical (c : Constants) {y : Amp} (hy : SmoothEnergy y) (a : Auxiliary 2) :
    ∀ᵐ x ∂volume, jetField c (coordinates 2 y,a) x = flightFrameBase c y (realizeAux a) x ∧
      jetDirection c (coordinates 2 y,a) x = flightFrameVariation c y (realizeAux a) x := by
  filter_upwards [ae_all_iff.mpr (fun i => fieldRate_ae c hy a i)] with x hx
  simp only [jetField,jetDirection,flightFrameBase,flightFrameVariation,
    fieldValues_eq_baseDensityValues c hy a,hx,and_self]

private def jetTerm (c : Constants) (i j : RateIndex) (z u v : FieldInput) (x : Space3) : ℝ :=
  let B := fun p => rateEntry c (fieldValues c p x) i j
  let a := fun p => rateValue (fieldRate c i p) x
  let d := fun p => rateValue (fieldRate c j p) x
  fderiv ℝ (fderiv ℝ B) z u v * a z * d z +
    fderiv ℝ B z v * a u * d z + fderiv ℝ B z v * a z * d u +
    fderiv ℝ B z u * a v * d z + fderiv ℝ B z u * a z * d v +
    B z * a v * d u + B z * a u * d v

private theorem jetTerm_sum (c : Constants) (z u v : FieldInput) (x : Space3)
    (h : 0 < (fieldValues c z x).metric.det) :
    ∑ i, ∑ j, jetTerm c i j z u v x =
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (jetField c z x)
      (jetDirection c u x) (jetDirection c v x) := by
  have hCoords (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hDet : 0 < (DensityValues.ofCoords (jetField c z x).1).metric.det := by
    simpa only [jetField,hCoords] using h
  change _ = fderiv ℝ (fderiv ℝ (rimRateDensity c)) _ _ _
  rw [rimRateDensity_hessian c hDet]
  simp only [rimPair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hv := flight_frame_point_rates c z u v x h i j
  have hu := flight_frame_point_rates c z v u x h i j
  simp only [fieldValues_zero] at hv hu
  dsimp only [jetTerm,jetField,jetDirection,rimRateForm]
  rw [hv.1,hu.1,hv.2,hCoords]
  ring

end QG.Scalar.Fields
