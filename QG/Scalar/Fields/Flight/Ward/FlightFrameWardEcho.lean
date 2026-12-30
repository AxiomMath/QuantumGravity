import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEcho
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardShell

/-! Suppress the echo when the incoming packet lies below the observed carrier. -/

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
set_option maxHeartbeats 5100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
  {n N : ℕ} {I : Set (Time)} {p : Time → Function3}
  {P : Fin n → Time → Space3 → Space3 → Mat}
  {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (N+1) → Time → Symbol}
  {V : In} {U : Out} {θ : Param}

local notation "Poly" => MvPolynomial Axis ℂ
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Width" => Matrix Axis Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {m M : ℕ} {D σ T R : ℝ} {K : Set (Time)}

open private time_echo_price from QG.Scalar.Fields.Flight.Time.FlightFrameTimeEcho

def FlightFrameWardEcho (F : EinsteinFlow c) (x : Amp) (V : In) (W : ℝ → FrameOp)
    (s : ℝ) (y : Space3) (n : ℕ) (B l C : ℝ) (m : ℕ) : Prop :=
  ∀ p : Space3, 3/4 ≤ ‖p‖ → ‖p‖ ≤ 1 →
    ∀ P : Poly, P.totalDegree ≤ n → (∀ h, ‖coeff h P‖ ≤ B) →
    ∀ f : Env, (∀ z, f z = pilotGrazingWave l y (l^2 • p)
      (pilotGrazingEval (Complex.I • (1:Width)) P) z) →
    ∀ a : Component, ∀ {z : amplitudeSpace}, ‖z‖ = 1 →
    ∀ {η : ℝ}, 0 < η → η ≤ 1 → ∀ {w w' : Label},
      ‖ampLp (amplitude c.hbar w) - (W 0 z).val‖ ≤ η →
      ‖ampLp (amplitude c.hbar w') - (W 0 (Complex.I • z)).val‖ ≤ η →
      let u := Pi.single a ((faceFlatComplexFourier f).toLp 2 volume)
      let Z := fun b => flightFrameTimeTest F x (energyData c b) (flightFrameTimeCut c l) V W s u
      (∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → ‖k‖ ≤ l^2/4) →
        ‖Z w + Complex.I * Z w'‖ ≤ C * (η + (l⁻¹)^m)

theorem flight_frame_ward_echo (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hF : FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)))
    (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hT : 0 < T) (hTσ : T ≤ σ) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (m M n : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop, ∀ θ, FlightFrameTimeRays F χ θ T R →
      ∀ {x W}, FlightFrameTimeFlow F χ x V W G θ σ D m M →
      ‖W 0‖ ≤ D → (∀ v, SmoothEnergy v → F.tangent x v 0 =ᵐ[volume] v) →
      (∀ u v, (⟪W 0 u,W 0 v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) →
      ∀ s : ℝ, |s| < T → (∀ t ∈ Icc (-T) T, (θ,s+t) ∈ K) →
      ∀ y : Space3, ‖y‖ ≤ 1 → FlightFrameWardEcho F x V W s y n B l C m := by
  obtain ⟨L,hL,backward⟩ := flight_frame_time_backward hI hK hKI hF hG hT hR m (M+2*m) n B
  have hσ := hT.le.trans hTσ
  let C := 4 * D * L * (‖V‖ + D*(1+2*σ)) + 2 * ‖V‖ * L
  have hL₀ := zero_le_one.trans hL
  have hD₀ := zero_le_one.trans hD
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [backward,eventually_ge_atTop (16:ℝ)] with l solve hl
  intro θ rays x W flow hW hi hw s hs hk y hy p hp hp' Q hQ hcoeff f hf a z hz η hη hη' w w' h₀ h₁ u Z far
  obtain ⟨u₀,hu₀,initial⟩ := flight_frame_time_single (k := m) hB hQ hcoeff a
  obtain ⟨v,hv,q,g,hq,hg,he⟩ := solve θ rays s hs hk y p hy hp hp' u₀ hu₀
  have hv₀ : v 0 = u := he.trans (initial hf hq hg)
  have path : FlightFrameTimePath F χ G θ s L l m M v := by
    intro t ht
    obtain ⟨p,hp,hp',hu,h⟩ := hv t ht
    exact ⟨p,hp,hp',fun j => (hu j).lower (Nat.le_add_right ..),h⟩
  have bound := (flow.branches hσ hD hW hi hw hz hη hη' h₀ h₁).2.2
    (hs.le.trans hTσ) ((by norm_num : (2:ℝ) ≤ 16).trans hl) hL₀ path
  dsimp only at bound
  rw [hv₀] at bound
  have hl₁ : 1 ≤ l := by linarith only [hl]
  have hpow : 0 ≤ (l⁻¹)^m := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hl₁)) _
  have price := time_echo_price hD hL hσ (norm_nonneg V) hpow hη.le
  obtain ⟨k,hk,hk',hv',_⟩ := hv _ right_mem_uIcc
  have shell := flight_frame_ward_shell hV hz hl hL₀
    (far.mono fun _ hk hn => Or.inl (hk hn)) hk hk' (m := m)
    (u := v (-s)) (fun i => (hv' i).lower (Nat.le_add_left ..))
  let b := 2*Complex.I * ⟪z,V (v (-s))⟫_ℂ
  have hb : ‖b‖ ≤ 2 * (‖V‖ * (L*(l⁻¹)^m)) := by
    simp only [b,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left shell zero_le_two
  have htri : ‖Z w + Complex.I * Z w'‖ ≤ ‖Z w + Complex.I * Z w' + b‖ + ‖b‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (Z w + Complex.I * Z w' + b) b
  exact htri.trans ((add_le_add bound.2 hb).trans price)

end QG.Scalar.Fields
