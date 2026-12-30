import QG.Scalar.Fields.Flight.Corrections.FlightFrameSignedSlice
import QG.Scalar.Fields.Flight.Corrections.FlightFrameFreeRecovery
import QG.Scalar.Fields.Flight.Corrections.FlightFrameFreeCovariant
import QG.Scalar.Fields.Flight.Corrections.FlightFrameNormalizedPlane

/-! The normalized operator obtained from the actual Einstein
lift satisfies the uniform physical tests on compact sets.
Rotation comparison is needed only on a singleton. -/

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

local notation "Model" => Space3 → Plane
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "rot" => flightFrameRotateSlots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Out} {V : In}


theorem flight_frame_physical_velocity {c : Constants} (F : EinsteinFlow c)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I : Set E} {y : E → Amp}, IsOpen I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 6 (y t) < r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let H := fun t => baseDensityValues c (y t) (F.base.lift (y t))
      let z := fun t => flightFrameBase c (y t) (F.base.lift (y t))
      (∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3)) →
      (∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
        (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0)) →
      (∀ i j, FlightFrameSeparable I (fun t x k => flightFramePlaneN c (H t x) k i j)
        (fun k => flightFramePlaneN c flatValues k i j)) →
      let R := fun t => flightFrameNormalized c (z t) (H t) 159
      (∀ t ∈ I, (∀ O : Rot, QG.Scalar.Laboratory.facePastRotateAmp O (y t) =ᵐ[volume] y t) →
        FlightFrameCovariant R t) ∧
      (∀ {K : Set E}, IsCompact K → K ⊆ I → ∀ {n : ℕ}, n ≤ 104 →
      ∀ {v : E → ℝ → (Slots) → amplitudeSpace × amplitudeSpace},
      FlightFrameMarch K U R (n+5) v →
      ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      FlightFrameWeak c (y t) (F.base.lift (y t))
        (flightFrameRestore c l (v t l u).1) (flightFrameRestore c l (v t l u).2) (C*L*(l⁻¹)^n)) := by
  obtain ⟨e,hg,_⟩ := flight_frame_evolution F
  obtain ⟨δ,hδ,recov⟩ := flight_frame_free_recovery (E := E) F.gradient hU hV
  have hcap := lt_min hδ (lt_min e.positive.1 F.gradient.positive)
  filter_upwards [flight_frame_weak_packets (E := E) F.base hU hV hVU,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hcap)] with r hWeak hr
  intro I y hI hy hc H z hH hA hN R
  have hLower (t) (ht : t ∈ I) {n : ℕ} (hn : n ≤ 6) : xNorm n (y t) < r :=
    (lower_X hn ((hy t ht).1 6)).2.trans_lt (hy t ht).2
  have hWeak' {K : Set E} := hWeak (K := K) hI (fun t ht => ⟨(hy t ht).1,(hLower t ht (by decide)).le⟩)
    hc hH hA hN
  refine ⟨?_,hWeak'⟩
  have hz (t) (_ : t ∈ I) (x) :
      ∃ A : DensityRates, z t x = ((H t x).coords,A.entry) :=
    ⟨baseDensityRates c (y t) (F.base.lift (y t)) x,rfl⟩
  have hHam (t) (ht : t ∈ I) (l) (hl : 2 ≤ l) : FlightFrameHamiltonian (R t l) :=
    flight_frame_normalized hI hH hz hA hN 159 t ht hl
  have hR := flight_frame_normalized_plane hI hH hz hA hN 159
  intro t ht hRad
  have hδ' := lt_min_iff.mp hr
  obtain ⟨he,hG⟩ := lt_min_iff.mp hδ'.2
  have h₂ := hLower t ht (by decide : 2 ≤ 6)
  have he' : inBall e.radius (y t) := ⟨(hy t ht).1 2,h₂.trans he⟩
  have hG' : inBall F.gradient.radius (y t) := ⟨(hy t ht).1 2,h₂.trans hG⟩
  have hsub := singleton_subset_iff.mpr ht
  refine flight_frame_free_covariant (R := R) (t := t) (y := y)
    e F.gradient hg hU hV he' hG' hRad (hHam t ht)
    (fun _ hl => flight_frame_normalized_band c (z t) (H t) 159 hl) ?_
  intro v hv
  refine recov (v := v) (y := y) hI isCompact_singleton hsub ?_ hHam hR
    (hWeak' isCompact_singleton hsub (n := 104) le_rfl) hv
  rintro q hq
  obtain rfl := mem_singleton_iff.mp hq
  exact ⟨hG',(hy _ ht).1,((hLower _ ht (by decide)).trans hδ'.1).le⟩

end QG.Scalar.Fields
