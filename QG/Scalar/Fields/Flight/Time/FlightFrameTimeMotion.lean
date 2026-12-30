import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRecovery
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGain
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOrdered
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickData
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMarchState
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdered
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! A single physical threshold for the signed adjoint probes. The
order of recovery is chosen after the strip and before the incident
frequencies and optical dates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint}

/-- On the actual signed chart the normalized generator produces a
velocity with arbitrarily small energy and amplitude errors. -/
theorem flight_frame_time_motion (F : EinsteinFlow c) (hτ : 0 < τ)
    {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∃ cap₀ > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O Q},
      StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
      e.flow = F.flow → e.lift = F.base.lift →
    ∃ I : Set (Time), IsOpen I ∧ closedBall center B.r ×ˢ Ioo (-τ) τ ⊆ I ∧
      FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) ∧
    ∃ p : Time → Function3, FlightFrameCoefficient I p ∧
      (∀ θ ∈ closedBall center B.r, ∀ z : Space3, z ≠ 0 →
        p (θ,0) z = Real.log ((B.A θ).ψ (0,‖z‖)^4)) ∧
    ∀ {σ : ℝ}, 0 < σ → σ < τ → ∀ n : ℕ,
    let m := 2*n+2
    let K := closedBall center B.r ×ˢ Icc (-σ) σ
    ∃ (P : Fin (m+12) → Time → Space3 → Space3 → Mat)
      (g : Fin (m+12) → Param → ℝ → Factor)
      (G : Component → Component → Fin (m+12+1) → Time → Symbol),
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) ∧
      (∀ i j r, FlightFrameSeparable I (G i j r) 0) ∧
      (∀ i, FlightFramePacket K (fun t l u =>
        U (pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p t l u).1 i)) ∧
      ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ θ ∈ closedBall center B.r, ∀ t, |t| ≤ σ →
        ∀ {l : ℝ}, 2 ≤ l → ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
        ∀ {u : Slots} {L : ℝ}, 0 ≤ L → (∀ i, FlightFrameMoment l k N (u i) L) →
        let v := pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p (θ,t) l u
        let y := F.flow (energyData c (B.z θ)) t
        let d := flightFrameRestore c l v.2 -
          vectorField (F.gradient.linearization y (flightFrameRestore c l v.1))
        ‖v.1‖ ≤ C*L ∧ ‖v.2‖ ≤ C*L*l^2 ∧ normAmp d ≤ C*L*(l⁻¹)^m ∧
          Amplitude (toAmp c d) ∧ normAmp (toAmp c d) ≤ C*L*(l⁻¹)^n := by
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,physical⟩ := (hpos.and
    (flight_frame_time_recovery (E := Time) F hU hV hVU)).exists
  obtain ⟨d,hd,chart⟩ := pilotGrazingThickData F hτ (lt_min hr F.gradient.positive)
  refine ⟨d,hd,?_⟩
  intro x e χ hχ b center B ε cap O Q A hCap hFlow hLift
  let Z := closedBall center B.r
  have hZ : cthickening 0 Z = Z := (cthickening_zero _).trans isClosed_closedBall.closure_eq
  have hIn : Z ⊆ B.V ∩ {θ : Param | 0 < θ.1} := fun _ hθ => ⟨B.covers hθ,B.pilot_positive hθ⟩
  have hSmall (θ) (hθ : θ ∈ Z) : xNorm 6 (energyData c (seedLabel c χ θ)) < d := by
    rw [← B.label θ (B.covers hθ)]
    exact (A.small.size θ hθ).trans_le hCap
  have hData := chart B hFlow hLift (ρ := 0)
  rw [hZ] at hData
  obtain ⟨O',_,_,hCover,hData⟩ := hData hIn hSmall
  let I := O' ×ˢ Ioo (-τ) τ
  let y := fun t : Time => F.flow (energyData c (seedLabel c χ t.1)) t.2
  let H := fun t => baseDensityValues c (y t) (F.base.lift (y t))
  let z := fun t => flightFrameBase c (y t) (F.base.lift (y t))
  let p := fun t x => Real.log ((H t x).metric 0 0)
  let q := fun t x => fderiv ℝ (fun s => p s x) t (0,1)
  obtain ⟨hI,_,_,hy,hc,hFreq,hValue,_,_,hSpeed,hp,hJet,_,hInv,hRead⟩ := hData
  have hSub : Z ×ˢ Ioo (-τ) τ ⊆ I := Set.prod_mono hCover Subset.rfl
  refine ⟨I,hI,hSub,hFreq,p,hp,fun θ hθ =>
    (hRead θ hθ).2 0 (by rw [abs_zero]; exact half_pos hτ),?_⟩
  intro σ _ hστ n m K
  have hK : IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  have hKI : K ⊆ I := fun _ ht => hSub ⟨ht.1,abs_lt.mp ((abs_le.mpr ht.2).trans_lt hστ)⟩
  have hq : FlightFrameCoefficient I q := hp.parameter hI (0,1)
  have hH (t) (ht : t ∈ I) (a) : ∃ v > (0:ℝ), (H t a).metric = v^4 • (1:Mat3) :=
    ⟨_,(hValue t ht a).1,(hValue t ht a).2.1⟩
  have hz (t) (_ : t ∈ I) (a) : ∃ D : DensityRates, z t a = ((H t a).coords,D.entry) :=
    ⟨baseDensityRates c (y t) (F.base.lift (y t)) a,rfl⟩
  have hA (i j) : FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0) :=
    hJet (flightFrameJetSlot c j) (flightFrameJetSlot c i)
  have hN (i j) : FlightFrameSeparable I (fun t a k => flightFramePlaneN c (H t a) k i j)
      (fun k => flightFramePlaneN c flatValues k i j) := hInv i j
  have hBall (t) (ht : t ∈ K) : inBall F.gradient.radius (y t) := by
    obtain ⟨hs,hsz⟩ := hy t (hKI ht)
    exact ⟨hs 2,(lower_X (by decide : 2 ≤ 6) (hs 6)).2.trans_lt (lt_min_iff.mp hsz).2⟩
  obtain ⟨A₁,hA₁,gain⟩ := flight_frame_time_gain F hK hBall ((hc 2).continuousOn.mono hKI)
  obtain ⟨T,hT,M,g,G,hg,hG,hMarch⟩ :=
    flight_frame_time_ordered (H := H) (p := p) (q := q) (c := c) (z := z)
      (m+12) (3*m+33) hU hV hVU hI hK hKI hSpeed hFreq hValue hz hA hN hp hq (fun _ _ _ => rfl)
  have march : FlightFrameMarch K U (fun t => flightFrameNormalized c (z t) (H t) (3*m+33))
      (2*m+20+5) (pilotGrazingMarchState F χ (pilotGrazingCorrections g) V G p) := by
    refine (hMarch _ (by omega)).congr ?_
    intro t ht l _ u
    have ht' := hKI ht
    rw [hT t ht' _ _ (pilotGrazingLogOp_kernel hI hp ht').1
      (pilotGrazingLogOp_kernel hI hq ht').1]
    rfl
  obtain ⟨N,C,hC,test⟩ := physical (y := y) hI hK hKI
    (fun t ht => ⟨(hy t ht).1,(lt_min_iff.mp (hy t ht).2).1⟩) hc hH hA hN m march
  have hCA : C ≤ A₁*C := le_mul_of_one_le_left (zero_le_one.trans hC) hA₁
  refine ⟨_,g,G,hg,hG,march.1,N,A₁*C,hC.trans hCA,?_⟩
  intro θ hθ t ht l hl k hk hk' u L hL hu
  rw [B.label θ (B.covers hθ)]
  have ht' : (θ,t) ∈ K := ⟨hθ,abs_le.mp ht⟩
  obtain ⟨h₁,h₂,h₃⟩ := test (θ,t) ht' hl k hk hk' hL hu
  have h₄ := gain (θ,t) ht' n hl (mul_nonneg (zero_le_one.trans hC) hL) h₁ h₂ h₃
  have hCL := mul_le_mul_of_nonneg_right hCA hL
  have hl₀ : 0 < l := by linarith
  refine ⟨h₁.trans hCL,h₂.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg _)),
    h₃.trans (mul_le_mul_of_nonneg_right hCL (by positivity)),h₄.1,?_⟩
  rw [mul_assoc A₁ C]
  exact h₄.2

end QG.Scalar.Fields
