import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBackward
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBranches
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeShell
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSingle

/-! Uniform suppression of the reflected component, and of both
components when the incident shell lies above the ray. Only the
direct component inside the shell needs time integration by parts. -/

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

/-- The phase comparisons for one observation. The labels can be
any sufficiently close representatives of the two inverse images. -/
def FlightFrameTimeEcho (F : EinsteinFlow c) (x : Amp) (V : In) (W : ℝ → FrameOp)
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
      ‖Z w - Complex.I * Z w'‖ ≤ C * (η + (l⁻¹)^m) ∧
        ((∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l^2 ≤ ‖k‖) →
          ‖Z w + Complex.I * Z w'‖ ≤ C * (η + (l⁻¹)^m))

private theorem time_echo_price {L a b t : ℝ}
    (hD : 1 ≤ D) (hL : 1 ≤ L) (hσ : 0 ≤ σ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    let C := 4 * D * L * (a + D*(1+2*σ)) + 2 * a * L
    4 * D * L * (t * a + D * (1+2*σ) * b) + 2 * (a * (L*b)) ≤ C * (t+b) := by
  intro C
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hL' : 0 ≤ L := zero_le_one.trans hL
  calc
    _ ≤ 4 * D * L * ((t+b) * a + D * (1+2*σ) * (t+b)) + 2 * (a * (L*(t+b))) := by
      have h₁ : t ≤ t+b := le_add_of_nonneg_right hb
      have h₂ : b ≤ t+b := le_add_of_nonneg_left ht
      gcongr
    _ = _ := by dsimp only [C]; ring

theorem flight_frame_time_echo (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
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
      ∀ y : Space3, ‖y‖ ≤ 1 → FlightFrameTimeEcho F x V W s y n B l C m := by
  obtain ⟨L,hL,backward⟩ := flight_frame_time_backward hI hK hKI hF hG hT hR m (M+m) n B
  have hσ := hT.le.trans hTσ
  let C := 4 * D * L * (‖V‖ + D*(1+2*σ)) + 2 * ‖V‖ * L
  have hL₀ := zero_le_one.trans hL
  have hD₀ := zero_le_one.trans hD
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [backward,eventually_ge_atTop (2:ℝ)] with l solve hl
  intro θ rays x W flow hW hi hw s hs hk y hy p hp hp' Q hQ hcoeff f hf a z hz η hη hη' w w' h₀ h₁ u Z
  obtain ⟨u₀,hu₀,initial⟩ := flight_frame_time_single (k := m) hB hQ hcoeff a
  obtain ⟨v,hv,q,g,hq,hg,he⟩ := solve θ rays s hs hk y p hy hp hp' u₀ hu₀
  have hv₀ : v 0 = u := he.trans (initial hf hq hg)
  have path : FlightFrameTimePath F χ G θ s L l m M v := by
    intro t ht
    obtain ⟨p,hp,hp',hu,h⟩ := hv t ht
    exact ⟨p,hp,hp',fun j => (hu j).lower (Nat.le_add_right ..),h⟩
  have bound := (flow.branches hσ hD hW hi hw hz hη hη' h₀ h₁).2.2
    (hs.le.trans hTσ) hl hL₀ path
  dsimp only at bound
  rw [hv₀] at bound
  have hl₁ : 1 ≤ l := by linarith only [hl]
  have hpow : 0 ≤ (l⁻¹)^m := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hl₁)) _
  have price := time_echo_price hD hL hσ (norm_nonneg V) hpow hη.le
  refine ⟨bound.1.trans ((le_add_of_nonneg_right (by positivity)).trans price),?_⟩
  intro far
  obtain ⟨k,_,hk',hv',_⟩ := hv _ right_mem_uIcc
  have shell := flight_frame_time_shell hV hz hl₁ hL₀ far hk' (m := m)
    (u := v (-s)) (fun i => (hv' i).lower (Nat.le_add_left ..))
  let b := 2*Complex.I * ⟪z,V (v (-s))⟫_ℂ
  have hb : ‖b‖ ≤ 2 * (‖V‖ * (L*(l⁻¹)^m)) := by
    simp only [b,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left shell zero_le_two
  have htri : ‖Z w + Complex.I * Z w'‖ ≤ ‖Z w + Complex.I * Z w' + b‖ + ‖b‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (Z w + Complex.I * Z w' + b) b
  exact htri.trans ((add_le_add bound.2 hb).trans price)

end QG.Scalar.Fields
