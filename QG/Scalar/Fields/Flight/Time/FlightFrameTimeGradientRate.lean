import QG.Scalar.Fields.Flight.Time.FlightFrameTimeProbes
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScoreFit
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePolarRate

/-! Both real gradient equations are tested with the same signed
transport. Polarization recovers the full complex time reading. -/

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
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false


variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Poly" => MvPolynomial Axis ℂ

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}


local notation "View" => Param × ℝ × Space3 × Space3
open Records


local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Place" => Param × ℝ × Space3

theorem FlightFrameTimeScreen.gradient_rate_band (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) (j : ℕ)
    {y : Time → Amp} :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    (∀ t ∈ D, inBall F.base.radius (y t)) →
    ContinuousOn (coordinates 2 ∘ y) D → FlightFrameTimeProbes F D y V W →
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l s η R : Ξ → ℝ) (k : Ξ → ℤ)
      (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, 3/4 ≤ ‖(q x).2.2.2‖) → (∀ x, ‖(q x).2.2.2‖ ≤ 1) →
      (∀ x, 2 ≤ l x) → (∀ x, 1 ≤ R x) → (∀ x, η x + ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹) →
      (∀ x, FlightFrameWardEligible F V B Q W m (q x).1 δ T (k x) (s x) (η x) (w x) (u x)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (η x) (w x) (u x)) →
      ∀ (i : Config) (P : Poly) (a : Axis), FlightFrameTimeRate K q R T 1 (fun x t =>
        let J := flightFrameTimeFocus Q (q x,t)
        let C := flightFrameTimePrimitiveOp a (l x) (flightFrameTimeCarrier (l x) J.2.1 J.2.2 P)
        let Z := fun f => flightFrameTimeGradient F.base i (y J.1) a
          (coordinates 2 (F.tangent (energyData c (B.z (q x).1)) (energyData c f) J.1.2))
        ((((s x)^36:ℝ):ℂ)*(l x:ℂ))⁻¹ * fourier (k x) (t : AddCircle T) *
          (⟪C,Z (w x)⟫_ℂ + Complex.I * ⟪C,Z (u x)⟫_ℂ)) := by
  intro W K D hy hc hProbe
  obtain ⟨δ,hδ,score⟩ := h.score_fit_band hτ A hT hM j
  obtain ⟨hK,_,_,_,_,optics⟩ := h.optics hτ A
  obtain ⟨_,_,_,_,_,_,⟨_,_,margin⟩,_⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro Ξ q l s η R k w u hq hp hp' hl hR hScale hk hArrival i P a
  let J (x : Ξ) (t : ℝ) := flightFrameTimeFocus Q (q x,t)
  let y₀ (x : Ξ) := energyData c (B.z (q x).1)
  let v (f : Ξ → Label) (x : Ξ) (t : ℝ) :=
    F.tangent (y₀ x) (energyData c (f x)) (J x t).1.2
  let L (x : Ξ) (t : ℝ) :=
    flightFrameTimePrimitiveOp a (l x) (flightFrameTimeCarrier (l x) (J x t).2.1 (q x).2.2.2 P)
  let U (f : Ξ → Label) (x : Ξ) (t : ℝ) :=
    ⟪L x t,flightFrameTimeGradient F.base i (y (J x t).1) a (coordinates 2 (v f x t))⟫_ℂ
  let φ (x : Ξ) (t : ℝ) : ℂ := fourier (k x) (t : AddCircle T)
  let X (x : Ξ) := (s x)^36
  have hX (x : Ξ) : 1 ≤ X x := one_le_pow₀ (one_le_two.trans (hArrival x).1)
  have hl' (x : Ξ) : 1 ≤ l x := one_le_two.trans (hl x)
  have hScale' (x : Ξ) : ((l x)⁻¹)^m ≤ 2*(R x)⁻¹ :=
    (le_add_of_nonneg_left (hArrival x).2.1.le).trans (hScale x)
  have hDate (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) : |(J x t).1.2| ≤ τ/4 :=
    (margin (q x).1 (hq x).1 t ⟨ht.1,ht.2.trans hT.2⟩ (q x).2.1 (hq x).2.1).1.le
  have hOpt (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) :=
    optics (q x,t) ⟨hq x,ht.1,ht.2.trans hT.2⟩
  have hJ (x : Ξ) : ContinuousOn (fun t => (J x t).1) (Icc 0 T) := by
    intro t ht
    exact ((hOpt x t ht).1.fst.continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hMap (x : Ξ) : MapsTo (fun t => (J x t).1) (Icc 0 T) D :=
    fun t ht => (hOpt x t ht).2.2.2.1
  have hL (x : Ξ) : ContinuousOn (L x) (Icc 0 T) := by
    refine (flightFrameTimePrimitiveOp a (l x)).continuous.comp_continuousOn ?_
    intro t ht
    exact (flight_frame_time_carrier_deriv (zero_lt_two.trans_le (hl x)) P
      (hOpt x t ht).2.2.2.2.2.1 (q x).2.2.2).continuousAt.continuousWithinAt
  let data := fun f : Ξ → Label => ∀ x, FlightFrameTimeArrivalPath F (y₀ x) τ j M (s x) (η x) (f x)
  have hw : data w := fun x => (hArrival x).2.2.2.1
  have hu : data u := fun x => (hArrival x).2.2.2.2.1
  have hU (f : Ξ → Label) (hf : data f) (x : Ξ) : ContinuousOn (U f x) (Icc 0 T) := by
    have hG : ContinuousOn (fun t => flightFrameTimeGradient F.base i (y (J x t).1) a)
        (Icc 0 T) := (flight_frame_time_gradient_continuous F.base hy hc i a).comp (hJ x) (hMap x)
    have hv : ContinuousOn (fun t => coordinates 2 (v f x t)) (Icc 0 T) :=
      (hf x).2.2.1.comp (hJ x).snd fun t ht => abs_le.mp (hDate x t ht)
    exact (hL x).inner (hG.clm_apply hv)
  have hφ (x : Ξ) : ContinuousOn (φ x) (Icc 0 T) :=
    ((map_continuous (fourier (k x))).comp (AddCircle.continuous_mk' T)).continuousOn
  have hφ₁ (x : Ξ) (t : ℝ) : ‖φ x t‖ = 1 := Circle.norm_coe _
  apply flight_frame_time_complex_rate hq hR hT.1
    (fun x t => ((X x:ℂ)*l x)⁻¹ * φ x t) (U w) (U u)
  intro z
  obtain ⟨Y,hY,C,hC,hRead⟩ := hProbe m i a P z
  let b₀ := Real.sqrt c.hbar / Real.sqrt 2
  let Z (f : Ξ → Label) (x : Ξ) (t : ℝ) :=
    (flightFrameTimeTest F (y₀ x) (energyData c (f x)) (flightFrameTimeCut c (l x))
      V (W (q x).1) (J x t).1.2 (Y (J x t).1 (l x) (J x t).2.1 (J x t).2.2)).re
  have hCont (f : Ξ → Label) (hf : data f) (x : Ξ) :
      ContinuousOn (fun t => (star z * U f x t).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (hU f hf x))
  have hClose (f : Ξ → Label) (hf : data f) (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      |(star z * U f x t).re + c.hbar / b₀ * l x * Z f x t| ≤ C*M * X x * ((l x)⁻¹)^m := by
    obtain ⟨hv,hb,_⟩ := (hf x).2.2.2 _ (hDate x t ht)
    have hEq : Z f x t = (⟪ampLp (toAmp c (v f x t)),
        flightFrameTimeCut c (l x) (W (q x).1 (J x t).1.2
          (V (Y (J x t).1 (l x) (J x t).2.1 (J x t).2.2)))⟫_ℂ).im :=
      StrongDual.re_extendRCLike_apply (𝕜 := ℂ)
        (flightFrameTimeRow F (y₀ x) (energyData c (f x)) (flightFrameTimeCut c (l x))
          V (W (q x).1) (J x t).1.2) _
    rw [hEq]
    have bound := hRead (J x t).1 (hMap x ht) (l x) (hl x) (J x t).2.1 (q x).2.2.2
      ((by norm_num : (1:ℝ)/2 ≤ 3/4).trans (hp x)) ((hp' x).trans one_le_two) (v f x t) hv
    dsimp only [flightFrameTimeProbe] at bound
    rw [map_smul,inner_smul_left] at bound
    refine bound.trans ?_
    rw [mul_assoc C M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC)
      (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hl' x))) _)
  exact flight_frame_time_polar_rate hK hq hR hT.1 hX hl' hScale' hφ hφ₁ (c.hbar / b₀)
    _ _ (Z w) (Z u) (hCont w hw) (hCont u hu) (mul_nonneg hC hM) (hClose w hw)
      (hClose u hu) (score q l s η R k w u hq hp hp' hl hR hScale hk hArrival hY)

theorem FlightFrameTimeScreen.gradient_rate (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) (j : ℕ)
    {y : Time → Amp} :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    (∀ t ∈ D, inBall F.base.radius (y t)) →
    ContinuousOn (coordinates 2 ∘ y) D → FlightFrameTimeProbes F D y V W →
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l s η R : Ξ → ℝ) (k : Ξ → ℤ)
      (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, 3/4 ≤ ‖(q x).2.2.2‖) → (∀ x, ‖(q x).2.2.2‖ ≤ 1) →
      (∀ x, 2 ≤ l x) → (∀ x, 1 ≤ R x) → (∀ x, η x + ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹) →
      (∀ x, 0 ≤ k x ∨ |dialCenteredFreq T (k x)| < δ*(1+(s x)^2)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (η x) (w x) (u x)) →
      ∀ (i : Config) (P : Poly) (a : Axis), FlightFrameTimeRate K q R T 1 (fun x t =>
        let J := flightFrameTimeFocus Q (q x,t)
        let C := flightFrameTimePrimitiveOp a (l x) (flightFrameTimeCarrier (l x) J.2.1 J.2.2 P)
        let Z := fun f => flightFrameTimeGradient F.base i (y J.1) a
          (coordinates 2 (F.tangent (energyData c (B.z (q x).1)) (energyData c f) J.1.2))
        ((((s x)^36:ℝ):ℂ)*(l x:ℂ))⁻¹ * fourier (k x) (t : AddCircle T) *
          (⟪C,Z (w x)⟫_ℂ + Complex.I * ⟪C,Z (u x)⟫_ℂ)) := by
  intro W K D hy hc hProbe
  obtain ⟨δ,hδ,bound⟩ := h.gradient_rate_band hτ A hT hM j hy hc hProbe
  refine ⟨δ,hδ,?_⟩
  intro Ξ q l s η R k w u hq hp hp' hl hR hScale hk
  exact bound q l s η R k w u hq hp hp' hl hR hScale (fun x => Or.inl (hk x))

end QG.Scalar.Fields
