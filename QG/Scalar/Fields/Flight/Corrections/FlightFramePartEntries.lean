import QG.Scalar.Fields.Flight.Corrections.FlightFrameEntryAction
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedMatrix

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)


attribute [local instance] flightFrameTopology

theorem flight_frame_part_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) {t : E} (ht : t ∈ I)
    {U : Out} (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    {J : Mate} (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)))
    {ι : Type} [Fintype ι] {i j : ι → Component} {p : ι → E → Function3} {a : ι → Space3 → ℂ}
    {m : ℕ} (hm : 1 ≤ m) (hp : ∀ r, FlightFrameCoefficient I (p r))
    (ha : ∀ r, ContDiffOn ℝ ∞ (a r) {0}ᶜ) {q : ι → Factor}
    (hq : ∀ r, FlightFrameQuantized (i r) (j r) (flightFrameAngularHigh (a r) m) (p r t) (q r))
    (u : amplitudeSpace) (b : Component) :
    let P := fun r => flightFramePositionOp (fun x => (p r t x : ℂ))
    let H := fun r => flightFrameAngularHigh (a r) m
    let S := fun j => flightFrameMomentumOp (fun k => screenCoordinate j k b)
    U (flightFramePart (∑ r, q r) u) b =
      (1/2:ℝ) • ∑ r, (S (i r) (P r (J (flightFrameMomentumOp (H r) (U u (j r))))) +
        S (j r) (flightFrameMomentumOp (fun k => conj (H r k)) (P r (J (U u (i r)))))) := by
  classical
  intro P H S
  have hSubset : ({t} : Set E) ⊆ I := Set.singleton_subset_iff.mpr ht
  have hSpectrum (r : ι) :
      ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
        ∀ x, radialAngularInverse d x = (p r t x : ℂ) := by
    obtain ⟨_, _, hSpectrum⟩ := (hp r).moments hI isCompact_singleton hSubset 0
    obtain ⟨d, hd, hi, he, _⟩ := hSpectrum t (mem_singleton t)
    exact ⟨d, hd, hi, he⟩
  choose d hd hi he using hSpectrum
  have hSeparated (r : ι) : FlightFrameSeparatedEntry (i r) (j r) (H r) (d r) (q r) :=
    hq r (d r) (hd r) (hi r) (he r)
  have hEntry (r : ι) :
      U ((q r).1 u) b = S (i r) (P r (J (flightFrameMomentumOp (H r) (U u (j r))))) ∧
      U ((q r).2 u) b =
        S (j r) (flightFrameMomentumOp (fun k => conj (H r k)) (P r (J (U u (i r))))) := by
    have hBand : FlightFrameBandMultiplier (H r) (flightFrameAngularBand (a r) m) m :=
      flight_frame_band_high (ha r) hm
    obtain ⟨B, hB⟩ := hBand.2.1
    obtain ⟨_, _, hCoefficient⟩ :=
      (FlightFrameAtInfinity.vanishing (hp r)).multiplier hI isCompact_singleton hSubset
    obtain ⟨_, hf, hC, _⟩ := hCoefficient t (mem_singleton t)
    exact flight_frame_entry_action hU hJ (hSeparated r) hBand.1 hB hf hC
      (hd r) (hi r) (he r) u b
  rw [flight_frame_separated_part Finset.univ (fun r _ => hSeparated r)]
  change (U.restrictScalars ℝ) (((1/2:ℝ) • (∑ r, ((q r).1 + (q r).2) : FrameOp)) u) b = _
  simp only [smul_apply, map_smul, Pi.smul_apply, sum_apply, map_sum, Finset.sum_apply,
    add_apply, map_add, Pi.add_apply]
  apply congrArg ((1/2:ℝ) • ·)
  exact Finset.sum_congr rfl fun r _ => congrArg₂ (· + ·) (hEntry r).1 (hEntry r).2

end QG.Scalar.Fields
