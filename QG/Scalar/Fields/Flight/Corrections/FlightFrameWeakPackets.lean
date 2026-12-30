import QG.Scalar.Fields.Flight.Columns.FlightFrameMarchPrice

/-! The same finite constraint polynomial gives both restored
tests, on each compact subchart. The higher range also permits
recovery of the rotated velocity before symbolic extraction. -/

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
open Canonical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem FlightFrameWeak.mono {c : Constants} {y v w : Amp} {p : Aux} {A B : ℝ}
    (h : FlightFrameWeak c y p v w A) (he : A ≤ B) : FlightFrameWeak c y p v w B := by
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨a,fun d hd => (ha d hd).trans
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)),?_⟩
  exact fun z hz => (hb z hz).trans
    (mul_le_mul_of_nonneg_right he (add_nonneg (xNorm_nonneg ..) (xNorm_nonneg ..)))

theorem flight_frame_weak_packets {c : Constants} (B : StationaryEnergy c)
    {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp}, IsOpen I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 2 (y t) ≤ r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let H := fun t => baseDensityValues c (y t) (B.lift (y t))
      let z := fun t => flightFrameBase c (y t) (B.lift (y t))
      (∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3)) →
      (∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
        (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0)) →
      (∀ i j, FlightFrameSeparable I (fun t x k => flightFramePlaneN c (H t x) k i j)
        (fun k => flightFramePlaneN c flatValues k i j)) →
      ∀ {K : Set E}, IsCompact K → K ⊆ I →
      ∀ {n : ℕ}, n ≤ 104 →
      ∀ {v : E → ℝ → (Slots) → amplitudeSpace × amplitudeSpace},
      FlightFrameMarch K U (fun t => flightFrameNormalized c (z t) (H t) 159) (n+5) v →
      ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      FlightFrameWeak c (y t) (B.lift (y t))
        (flightFrameRestore c l (v t l u).1) (flightFrameRestore c l (v t l u).2) (C*L*(l⁻¹)^n) := by
  filter_upwards [flight_frame_fourier_price (E := E) B hU hV] with r hr
  intro I y hI hy hc H z hH hA hN K hK hKI n hn v hv
  have hz (t : E) (_ : t ∈ I) (x : Space3) :
      ∃ A : DensityRates, z t x = ((H t x).coords,A.entry) :=
    ⟨baseDensityRates c (y t) (B.lift (y t)) x,rfl⟩
  have hm : 3*n+7 ≤ 2*(159+1) := by omega
  obtain ⟨N,C,hC,h⟩ := hv.price hU hV hVU hI hK hKI hH hz hA hN hm
  obtain ⟨D,hD,g⟩ := hr hI hy hc hK hKI
  refine ⟨N,D*C,one_le_mul_of_one_le_of_one_le hD hC,?_⟩
  intro t ht l hl p hp hp' u L hL hu
  rw [mul_assoc D C]
  exact g t ht hl (mul_nonneg (zero_le_one.trans hC) hL) _ _ n (h t ht hl p hp hp' hL hu)

end QG.Scalar.Fields
