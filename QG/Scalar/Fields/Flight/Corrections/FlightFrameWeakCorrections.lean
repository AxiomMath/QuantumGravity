import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMarchCorrections
import QG.Scalar.Fields.Flight.Columns.FlightFrameCentralPhysical
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogOrdered
import QG.Scalar.Fields.Flight.Corrections.FlightFramePhysicalVelocity
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSignedSlice
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentUse

/-! The ordered pilot on a signed Einstein chart. Both tests
use the same twenty corrections, logarithm and lower series. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Time" => Param × ℝ

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

open Metric QG.Scalar.Binding.PressureFillingGateCovariance
open scoped Matrix
attribute [local instance] flightFrameTopology frameTangentTopology
set_option maxRecDepth 8192

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)
local notation "Factor" => (FrameOp) × (FrameOp)

/-- One smallness choice works for every physical projection
and every signed pilot chart on the same evolution and lift. -/
theorem flight_frame_march_corrections (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ κ > (0:ℝ), ∀ V : In,
    (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∀ U : Out, (∀ (u : amplitudeSpace) (i : Component),
      ⇑(U u i) =ᵐ[volume] fun k => frameRep u.val k i) →
    ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    ∀ {ρ : ℝ} (J : SeedPilotAnnulus B), PilotGrazingMarchCorrections F J ρ κ U V := by
  obtain ⟨U,V₀,hU,hV₀,hVU⟩ := flight_frame_slots
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨κ,hκ,physical⟩ := (hpos.and
    (flight_frame_physical_velocity (E := Time) F hU hV₀ hVU)).exists
  refine ⟨κ,hκ,?_⟩
  intro V hV U₀ hU₀
  have hOut : U₀ = U := by
    apply ContinuousLinearMap.ext
    intro u
    funext i
    exact Lp.ext ((hU₀ u i).trans (hU u i).symm)
  subst U₀
  have hEq : V = V₀ := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hV v,hV₀ v] with k hk hk₀
    exact hk.trans hk₀.symm
  subst V
  intro x e χ hχ b center B hFlow hLift ρ J
  let Z := cthickening ρ (closedBall center B.r)
  intro O _ hInside hCover I K y H ψ A M p hI hK hKI hy hc hFreq hValue _ _
    hSpeed hp hJet _ hMatrixInv hRead
  let z := fun t => flightFrameBase c (y t) (F.base.lift (y t))
  let q := fun t x => fderiv ℝ (fun s => p s x) t (0,1)
  have hq : FlightFrameCoefficient I q := hp.parameter hI (0,1)
  have hH (t) (ht : t ∈ I) (a) : ∃ r > (0:ℝ), (H t a).metric = r^4 • (1:Mat3) :=
    ⟨_,(hValue t ht a).1,(hValue t ht a).2.1⟩
  have hz (t) (_ : t ∈ I) (a) : ∃ D : DensityRates, z t a = ((H t a).coords,D.entry) :=
    ⟨baseDensityRates c (y t) (F.base.lift (y t)) a,rfl⟩
  have hA (i j) : FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0) :=
    hJet (flightFrameJetSlot c j) (flightFrameJetSlot c i)
  have hN (i j) : FlightFrameSeparable I (fun t a k => flightFramePlaneN c (H t a) k i j)
      (fun k => flightFramePlaneN c flatValues k i j) := hMatrixInv i j
  obtain ⟨hCov,_⟩ := physical hI hy hc hH hA hN
  let Ω := Z ×ˢ Ioo (-(τ/2)) (τ/2)
  have hΩ : Ω ⊆ K := fun _ ht => ⟨ht.1,Ioo_subset_Icc_self ht.2⟩
  have hNear (t) (ht : t ∈ Ω) : ∀ᶠ s in 𝓝 t.2, (t.1,s) ∈ Ω := by
    filter_upwards [isOpen_Ioo.mem_nhds ht.2] with s hs
    exact ⟨ht.1,hs⟩
  have hSlice (t) (ht : t ∈ Ω) :=
    flight_frame_signed_slice F B hFlow hLift (hInside (hCover ht.1)).1 (hKI (hΩ ht)).2
  have hpRad (t) (ht : t ∈ Ω) (Q : Rot) (a) : p t (Q a) = p t a := by
    by_cases ha : a = 0
    · rw [ha,map_zero]
    have he := (hRead t.1 ht.1).2 t.2 (abs_lt.mpr ht.2)
    exact (he (Q a) (by simpa only [map_zero] using Q.injective.ne ha)).trans (by rw [Q.norm_map]; exact (he a ha).symm)
  have hqRad (t) (ht : t ∈ Ω) (Q : Rot) (a) : q t (Q a) = q t a := by
    refine flight_frame_radial_slope hI hp (θ := t.1) (t := t.2) (hKI (hΩ ht)) Q ?_ a
    filter_upwards [hNear t ht] with s hs
    exact hpRad _ hs Q
  obtain ⟨T,hT,C,g,G,hRad,hg,hG,hZero,hMarch⟩ :=
    flight_frame_log_ordered (H := H) (p := p) (q := q) (c := c) (z := z)
      hU hV₀ hVU hI hK hKI hSpeed hΩ hNear
      (fun t ht => (hSlice t ht).2) hFreq hValue hz hA hN hp hq (fun _ _ _ => rfl)
      hpRad hqRad (fun t ht => hCov t (hKI (hΩ ht)) (hSlice t ht).1)
      (flight_frame_central_physical hI hValue hz hA hN 159)
  have hBall : closedBall center B.r ⊆ Z := self_subset_cthickening _
  have hTime : Icc (0:ℝ) J.T ⊆ Icc (-(τ/2)) (τ/2) :=
    Icc_subset_Icc (neg_nonpos.mpr (half_pos hτ).le) (J.cap.le.trans (min_le_right ..))
  have march (m : ℕ) (hm : m ≤ 42) :
      FlightFrameMarch K U (fun t => flightFrameNormalized c (z t) (H t) 159)
        m (pilotGrazingMarchState F χ (pilotGrazingCorrections g) V₀ G p) := by
    refine (hMarch m hm).congr ?_
    intro t ht l _ u
    have ht' := hKI ht
    rw [hT t ht' _ _ (pilotGrazingLogOp_kernel hI hp ht').1
      (pilotGrazingLogOp_kernel hI hq ht').1]
    rfl
  refine ⟨20,C,g,20,G,?_,hg,hG,?_,
    ⟨K,hK,hKI,Set.prod_mono (Subset.refl Z) hTime,march 25 (by decide)⟩,
    ⟨K,hK,hKI,Set.prod_mono hBall hTime,march 41 (by decide)⟩⟩
  · intro θ hθ i
    exact hRad i (θ,0) ⟨hBall hθ,neg_lt_zero.mpr (half_pos hτ),half_pos hτ⟩
  · intro θ hθ t ht a k _ hk j hj
    exact hZero (θ,t) (hKI ⟨hBall hθ,abs_le.mp ht.le⟩) a k hk j hj

/-- Restore both weak estimates on the same physical logarithm and list. -/
theorem flight_frame_weak_corrections (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ κ > (0:ℝ), ∀ V : In,
    (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    ∀ {ρ : ℝ} (J : SeedPilotAnnulus B), PilotGrazingWeakCorrections F J ρ κ V := by
  obtain ⟨ε,hε,tests⟩ := flight_frame_march_corrections F hτ
  obtain ⟨κ,hκ,restore⟩ := pilotGrazingMarchCorrections F hε
  refine ⟨κ,hκ,?_⟩
  intro V hV x e χ hχ b center B hFlow hLift ρ J
  obtain ⟨U,hU,_,weak⟩ := restore V hV
  exact weak (tests V hV U hU B hFlow hLift J)

end QG.Scalar.Fields
