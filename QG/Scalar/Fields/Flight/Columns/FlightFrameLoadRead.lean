import QG.Scalar.Fields.Flight.Columns.FlightFrameJetEntry
import QG.Scalar.Fields.Flight.Columns.FlightFrameStrongAux

/-! The finite Fourier loads evaluate to the untruncated stationary
Hessian. No Fourier projection is made on the second direction. -/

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

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

def flightFrameJetSpectrum (l : ℝ) (q p : Slots) (a : Trial) : (Index) → FourierLp
  | .inl i => p i
  | .inr (i,none) => Sum.elim q a i
  | .inr (i,some j) => (l:ℂ)^2 • flightFrameBandD l j (Sum.elim q a i)

theorem flight_frame_jet_spectrum {l : ℝ} (hl : 2 ≤ l)
    {v : Amp} {q p : Slots} (hq : ∀ i, ⇑(flightFrameSpatialRead (q i)) =ᵐ[volume] position v i)
    (hp : ∀ i, ⇑(flightFrameSpatialRead (p i)) =ᵐ[volume] velocity v i)
    (hg : ∀ i j, ⇑(flightFrameSpatialRead ((l:ℂ)^2 • flightFrameBandD l j (q i))) =ᵐ[volume]
      partialD (position v i) j)
    {a : Trial} (ha : ∀ i, flightFrameBandCut l (a i) = a i) :
    ∃ d : Auxiliary 2, ∀ j,
      ⇑(flightFrameSpatialRead (flightFrameJetSpectrum l q p a j)) =ᵐ[volume]
        fun x => flightFrameJetData v (realizeAux d) x j := by
  obtain ⟨d,h⟩ := flight_frame_strong_aux hl a ha
  refine ⟨d,?_⟩
  rintro (i | ⟨i | i, _ | j⟩)
  · exact hp i
  · exact hq i
  · exact hg i j
  · exact (h i).1
  · exact (h i).2 j

theorem flight_frame_load_read {c : Constants} {z : Space3 → Jet} {v : Amp} (hv : SmoothEnergy v)
    {a : Auxiliary 2} {u : (Index) → FourierLp}
    (hu : ∀ j, ⇑(flightFrameSpatialRead (u j)) =ᵐ[volume] fun x => flightFrameJetData v (realizeAux a) x j)
    (hz : ∀ i j, Measurable (flightFrameJetEntry c z i j) ∧
      ∃ M : ℝ, ∀ x, ‖flightFrameJetEntry c z i j x‖ ≤ M) :
    ∀ᵐ x ∂volume, ∀ i,
      flightFrameSpatialRead (flightFrameLoad c z u i) x =
        fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)
          (flightFrameVariation c v (realizeAux a) x) (flightFrameJetSlot c i) := by
  refine ae_all_iff.mpr fun i => ?_
  let H := flightFrameJetEntry c z i
  let T (j : Index) := flightFramePositionOp (fun x => (H j x:ℂ)) (u j)
  let w (j : Index) := flightFrameSpatialRead (T j)
  have he (j : Index) : ⇑(w j) =ᵐ[volume] fun x => H j x * flightFrameJetData v (realizeAux a) x j := by
    obtain ⟨hm,M,hM⟩ := hz i j
    exact (flight_frame_spatial_position hm hM (u j)).trans
      ((hu j).mono fun x hx => congrArg (H j x * ·) hx)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ w,ae_all_iff.mpr he] with x h h'
  let P := (fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (z x)).flip (flightFrameJetSlot c i)
  change flightFrameSpatialRead (∑ j, T j) x = P (flightFrameVariation c v (realizeAux a) x)
  rw [map_sum,flight_frame_jet_total P c hv a x]
  change (∑ j, w j) x = _
  rw [h,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h' j

end QG.Scalar.Fields
