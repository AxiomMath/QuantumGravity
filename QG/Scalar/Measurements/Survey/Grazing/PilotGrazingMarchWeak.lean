import QG.Scalar.Fields.Flight.Corrections.FlightFrameWeakPackets

/-! One smallness threshold for the two restored weak tests on physical charts. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Matrix ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

attribute [local instance] flightFrameTopology

local notation "Time" => Param × ℝ
local notation "Slots" => QG.ScalarModel.Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)

theorem pilotGrazingMarchWeak {c : Constants} (F : EinsteinFlow c) :
    ∃ ε > (0:ℝ), ∀ V : In,
    (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∃ U : Out, (∀ (u : amplitudeSpace) (i : Component), ⇑(U u i) =ᵐ[volume] fun k => frameRep u.val k i) ∧
    (∀ u : amplitudeSpace, V (U u) = u) ∧
    ∀ {I K : Set (Time)} {y : Time → Amp},
      let H := fun q => baseDensityValues c (y q) (F.base.lift (y q))
      let z := fun q => flightFrameBase c (y q) (F.base.lift (y q))
      let A := fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
      let M := fun (P : DensityValues) (k : Space3) => flightFramePlaneMatrix c P (fun i => k i)
      IsOpen I → IsCompact K → K ⊆ I →
      (∀ q ∈ I, SmoothEnergy (y q) ∧ xNorm 6 (y q) < ε) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      (∀ q ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H q x).metric = ψ^4 • (1:Mat3)) →
      (∀ u v : Jet, FlightFrameAtInfinity I (fun q x => A (z q x) u v)
        (A (flatValues.coords,0) u v)) →
      (∀ i j, FlightFrameSeparable I (fun q x k => ((M (H q x) k)⁻¹ i j : ℂ))
        (fun k => ((M flatValues k)⁻¹ i j : ℂ))) →
      ∀ r : ℕ, r ≤ 42 → ∀ v : Time → ℝ → (Slots) → amplitudeSpace × amplitudeSpace,
      FlightFrameMarch K U (fun t => flightFrameNormalized c (z t) (H t) 159) (2*r+20+5) v →
      ∃ m : ℕ, ∀ L ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop,
      ∀ t ∈ K, ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      ∀ u : Slots, (∀ i, FlightFrameMoment l p m (u i) L) →
        FlightFrameWeak c (y t) (F.base.lift (y t))
          (flightFrameRestore c l (v t l u).1) (flightFrameRestore c l (v t l u).2)
          (M*(l⁻¹)^(2*r+20)) := by
  obtain ⟨U,V₀,hU,hV₀,hV₀U⟩ := flight_frame_slots
  have hPositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,weak⟩ := (hPositive.and
    (flight_frame_weak_packets (E := Time) F.base hU hV₀ hV₀U)).exists
  refine ⟨ε,hε,?_⟩
  intro V hV
  have hProjection : V = V₀ := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hV v, hV₀ v] with k hk hk₀
    exact hk.trans hk₀.symm
  subst V
  refine ⟨U,hU,hV₀U,?_⟩
  intro I K y H z A M hI hK hKI hy hc hH hJet hInv r hr v hv
  have hySmall (q : Time) (hq : q ∈ I) : SmoothEnergy (y q) ∧ xNorm 2 (y q) ≤ ε :=
    ⟨(hy q hq).1, (lower_X (by decide) ((hy q hq).1 6)).2.trans (hy q hq).2.le⟩
  have hA (i j) : FlightFrameAtInfinity I (fun q => flightFrameJetEntry c (z q) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0) :=
    hJet (flightFrameJetSlot c j) (flightFrameJetSlot c i)
  have hN (i j) : FlightFrameSeparable I (fun q x k => flightFramePlaneN c (H q x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j) := hInv i j
  obtain ⟨m,C,hC,hPrice⟩ := weak hI hySmall hc hH hA hN hK hKI
    (n := 2*r+20) (by omega) hv
  refine ⟨m,?_⟩
  intro L hL
  refine ⟨C*L,one_le_mul_of_one_le_of_one_le hC hL,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with l hl
  intro t ht p hp hP u hu
  exact hPrice t ht hl p hp hP (zero_le_one.trans hL) hu

end QG.Scalar.Measurements.Stations
