import QG.Scalar.Fields.Flight.Corrections.FlightFrameMarch
import QG.Scalar.Fields.Flight.Corrections.FlightFrameNormalized
import QG.Scalar.Fields.Flight.Columns.FlightFrameSchurPrice

/-! A single normalized velocity estimate pays for both signed
defects and every term of the restored Fourier estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul

open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

theorem FlightFrameMarch.price {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    {m n : ℕ} (hm : 3*n+7 ≤ 2*(m+1))
    {v : E → ℝ → (Slots) → amplitudeSpace × amplitudeSpace}
    (hv : FlightFrameMarch K U (fun t => flightFrameNormalized c (z t) (H t) m) (n+5) v) :
    ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
        (∀ i, FlightFrameMoment l p N (u i) L) →
        FlightFrameFourierPrice c U V (z t) (v t l u).1 (v t l u).2 l (C*L) n := by
  refine flight_frame_schur_price (v := fun t l u => (v t l u).1)
    (w := fun t l u => (v t l u).2) hU hV hI hK hKI hH hz hA hN hm hv.1 ?_
  intro s i
  obtain ⟨N,C,hC,h⟩ := hv.2 i
  refine ⟨N,2*C,by positivity,?_⟩
  intro t ht l hl p hp hP u L hL hu
  have hS (a : amplitudeSpace) : flightFrameAct S (U a) = U a := by
    rw [flight_frame_screen_op hU hV,hVU]
  have hr (a b) := (flight_frame_reduced hI hH hz hA hN m a b).2 t (hKI ht) hl
  have hCost := flight_frame_defect_cost c (z t) (H t) m hl _ _
    (hS (v t l u).1) (hS (v t l u).2) (fun a b => (hr a b).2) s i
  rw [mul_assoc 2 C L,mul_assoc 2]
  exact hCost.trans (mul_le_mul_of_nonneg_left (h t ht hl p hp hP hL hu) (by norm_num))

end QG.Scalar.Fields
