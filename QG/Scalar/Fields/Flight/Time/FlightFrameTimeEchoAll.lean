import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEchoes
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeIntegralRate

/-! Uniform phase comparisons at every allowed scale for a fixed carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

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
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Width" => Matrix Axis Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}


local notation "View" => Param × ℝ × Space3 × Space3
local notation "Phase" => Space3 × Space3
local notation "Readout" => (Slots) →L[ℂ] ℂ
open Records

open private time_carrier_coeff time_carrier_profile
  from QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier

theorem FlightFrameTimeScreen.echo_both (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M) (P : Poly) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    ∃ C ≥ (0:ℝ), ∀ q ∈ K, 3/4 ≤ ‖q.2.2.2‖ → ‖q.2.2.2‖ ≤ 1 →
    ∀ l ≥ (2:ℝ), ∀ t ∈ Icc 0 b, ∀ a : Component,
    ∀ {z : amplitudeSpace}, ‖z‖ = 1 → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
    ∀ {w u : Label}, AmpCore c (energyData c w) → AmpCore c (energyData c u) →
      normAmp (toAmp c (energyData c w)) ≤ M → normAmp (toAmp c (energyData c u)) ≤ M →
      ‖ampLp (amplitude c.hbar w) - (W q.1 0 z).val‖ ≤ η →
      ‖ampLp (amplitude c.hbar u) - (W q.1 0 (Complex.I • z)).val‖ ≤ η →
      let y := flightFrameTimeFocus Q (q,t)
      let v := Pi.single a (flightFrameTimeCarrier l y.2.1 y.2.2 P)
      let Z := fun f => flightFrameTimeTest F (energyData c (B.z q.1)) (energyData c f)
        (flightFrameTimeCut c l) V (W q.1) y.1.2 v
      ‖Z w - Complex.I * Z u‖ ≤ C * (η + (l⁻¹)^m) ∧
        (( (∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l^2 ≤ ‖k‖) ∨
          FlightFrameWardEchoes F V B Q W m ∧
            (∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → ‖k‖ ≤ l^2/4)) →
          ‖Z w + Complex.I * Z u‖ ≤ C * (η + (l⁻¹)^m)) := by
  intro W K
  obtain ⟨_,_,_,_,_,_,⟨δ,hδ,margin⟩,_,⟨N₀,D,hD,flow⟩,_,echo⟩ := h
  obtain ⟨R,hR,hCoeff⟩ := time_carrier_coeff P
  obtain ⟨C₁,hC₁,eventual⟩ := echo P.totalDegree R hR
  obtain ⟨C₂,hC₂,low⟩ : ∃ C₂ ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop,
      FlightFrameWardEchoes F V B Q W m →
      ∀ θ ∈ closedBall center B.r, ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 (2*b),
        ∀ d : Space3, ‖d‖ = 1 →
          let y := Q (θ,s,r)
          FlightFrameWardEcho F (energyData c (B.z θ)) V (W θ) y.1
            (y.2 • d) P.totalDegree R l C₂ m := by
    by_cases hLow : FlightFrameWardEchoes F V B Q W m
    · obtain ⟨C,hC,hPrice⟩ := hLow P.totalDegree R hR
      exact ⟨C,hC,hPrice.mono fun _ hl _ => hl⟩
    exact ⟨0,le_rfl,Eventually.of_forall fun _ h => (hLow h).elim⟩
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (eventual.and low)
  obtain ⟨H,hH,carrier⟩ := flight_frame_time_carrier_moment P 0
  let L := max 2 L₀
  let A₀ := D*M*H
  let C := C₁ + C₂ + 2*A₀*L^m
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 0 ≤ A₀ := mul_nonneg (mul_nonneg hD₀ hM) (zero_le_one.trans hH)
  have hLNonneg : 0 ≤ L := zero_le_two.trans (le_max_left ..)
  have hCost : 0 ≤ 2*A₀*L^m := mul_nonneg (mul_nonneg zero_le_two hA₀) (pow_nonneg hLNonneg _)
  have hC : 0 ≤ C := add_nonneg (add_nonneg hC₁ hC₂) hCost
  refine ⟨C,hC,?_⟩
  intro q hq hp hq₁ l hl t ht a z hz η hη hη₁ w u hw hu hwM huM hNearW hNearU y v Z
  have hlPos : 0 < l := zero_lt_two.trans_le hl
  have hInv : 0 ≤ (l⁻¹)^m := pow_nonneg (inv_nonneg.mpr hlPos.le) _
  have hScale : 0 ≤ η + (l⁻¹)^m := add_nonneg hη.le hInv
  have hd : ‖q.2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2.2.1
  by_cases hLarge : L ≤ l
  · obtain ⟨f,hf⟩ := time_carrier_profile hlPos y.2.1 y.2.2 P
    obtain ⟨high,below⟩ := hL₀ l ((le_max_right ..).trans hLarge)
    have hEcho := high q.1 hq.1 t ht q.2.1 hq.2.1
      q.2.2.1 hd q.2.2.2 hp hq₁ P le_rfl hCoeff f hf a hz hη hη₁ hNearW hNearU
    have hvEq : v = Pi.single a ((faceFlatComplexFourier f).toLp 2 volume) :=
      congrArg (Pi.single a) (flight_frame_time_carrier hlPos hf)
    have hPair :
        ‖Z w - Complex.I * Z u‖ ≤ C₁ * (η + (l⁻¹)^m) ∧
          ((∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l^2 ≤ ‖k‖) →
            ‖Z w + Complex.I * Z u‖ ≤ C₁ * (η + (l⁻¹)^m)) := by
      simpa only [Z,hvEq,W,y,flightFrameTimeFocus] using hEcho
    have hUniform : C₁ * (η + (l⁻¹)^m) ≤ C * (η + (l⁻¹)^m) :=
      mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hC₂).trans (le_add_of_nonneg_right hCost)) hScale
    refine ⟨hPair.1.trans hUniform,?_⟩
    rintro (hFar|⟨hLow,hFar⟩)
    · exact (hPair.2 hFar).trans hUniform
    have hBelow := below hLow q.1 hq.1 t ht q.2.1 hq.2.1
      q.2.2.1 hd q.2.2.2 hp hq₁ P le_rfl hCoeff f hf a hz hη hη₁ hNearW hNearU hFar
    have hPlus : ‖Z w + Complex.I * Z u‖ ≤ C₂ * (η + (l⁻¹)^m) := by
      simpa only [Z,hvEq,W,y,flightFrameTimeFocus] using hBelow
    exact hPlus.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left hC₁).trans (le_add_of_nonneg_right hCost)) hScale)
  · have hDate : |y.1.2| < τ/4 := (margin q.1 hq.1 t ht q.2.1 hq.2.1).1
    have hTime : |y.1.2| ≤ τ/2 := by linarith only [hDate,hτ]
    have hvBound : ‖v‖ ≤ H := by
      simpa only [v,Pi.norm_single] using
        (carrier (one_le_two.trans hl) y.2.1 y.2.2).norm
    have hTest := ((flow q.1 hq.1).2 y.1.2 hTime hl).1
    have hRead (f : Label) (hf : AmpCore c (energyData c f))
        (hfM : normAmp (toAmp c (energyData c f)) ≤ M) : ‖Z f‖ ≤ A₀ := by
      dsimp only [Z]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul ((hTest _ hf).trans (mul_le_mul_of_nonneg_left hfM hD₀)) hvBound
        (norm_nonneg _) (mul_nonneg hD₀ hM)
    have hU : ‖Complex.I * Z u‖ ≤ A₀ := by
      simpa only [norm_mul,Complex.norm_I,one_mul] using hRead u hu huM
    have hTriangle : ‖Z w‖ + ‖Complex.I * Z u‖ ≤ 2*A₀ :=
      (add_le_add (hRead w hw hwM) hU).trans_eq (by ring)
    have hPowers : 1 ≤ L^m * (l⁻¹)^m := calc
      1 = l^m * (l⁻¹)^m := by rw [← mul_pow,mul_inv_cancel₀ hlPos.ne',one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlPos.le (lt_of_not_ge hLarge).le _) hInv
    have hPay : 2*A₀ ≤ C*(η + (l⁻¹)^m) := calc
      _ ≤ 2*A₀ * (L^m * (l⁻¹)^m) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hPowers (mul_nonneg zero_le_two hA₀)
      _ = (2*A₀*L^m) * (l⁻¹)^m := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (add_nonneg hC₁ hC₂)) (le_add_of_nonneg_left hη.le) hInv hC
    exact ⟨(norm_sub_le _ _).trans (hTriangle.trans hPay),
      fun _ => (norm_add_le _ _).trans (hTriangle.trans hPay)⟩

theorem FlightFrameTimeScreen.echo_all (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M) (P : Poly) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    ∃ C ≥ (0:ℝ), ∀ q ∈ K, 3/4 ≤ ‖q.2.2.2‖ → ‖q.2.2.2‖ ≤ 1 →
    ∀ l ≥ (2:ℝ), ∀ t ∈ Icc 0 b, ∀ a : Component,
    ∀ {z : amplitudeSpace}, ‖z‖ = 1 → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
    ∀ {w u : Label}, AmpCore c (energyData c w) → AmpCore c (energyData c u) →
      normAmp (toAmp c (energyData c w)) ≤ M → normAmp (toAmp c (energyData c u)) ≤ M →
      ‖ampLp (amplitude c.hbar w) - (W q.1 0 z).val‖ ≤ η →
      ‖ampLp (amplitude c.hbar u) - (W q.1 0 (Complex.I • z)).val‖ ≤ η →
      let y := flightFrameTimeFocus Q (q,t)
      let v := Pi.single a (flightFrameTimeCarrier l y.2.1 y.2.2 P)
      let Z := fun f => flightFrameTimeTest F (energyData c (B.z q.1)) (energyData c f)
        (flightFrameTimeCut c l) V (W q.1) y.1.2 v
      ‖Z w - Complex.I * Z u‖ ≤ C * (η + (l⁻¹)^m) ∧
        ((∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l^2 ≤ ‖k‖) →
          ‖Z w + Complex.I * Z u‖ ≤ C * (η + (l⁻¹)^m)) := by
  intro W K
  obtain ⟨C,hC,echo⟩ := h.echo_both hτ hM P
  refine ⟨C,hC,?_⟩
  intro q hq hp hp' l hl t ht a z hz η hη hη' w u hw hu hw' hu' h₀ h₁
  obtain ⟨minus,plus⟩ := echo q hq hp hp' l hl t ht a hz hη hη' hw hu hw' hu' h₀ h₁
  exact ⟨minus,fun hFar => plus (Or.inl hFar)⟩

end QG.Scalar.Fields
