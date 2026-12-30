import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingBanks
import QG.Scalar.Fields.Flight.Screen.FlightFrameOrdinaryInverse

/-! Localize the physical tangent from the ordinary inverse and both signed banks. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations Fields
open QG.Scalar.Geometry
open QG.Scalar.Laboratory.PilotGrazingAmbient
open Barriers (modes)
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Env" => 𝓢(Space3, ℂ)

/-- Apply the compact ordinary inverse profiles on the ray, then use the
screened error with the physical tangent itself as the comparison amplitude. -/
theorem SeedPilotAnnulus.physicalBanks {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
    (J : SeedPilotAnnulus B)
    {hτ : 0 < τ} {C : ℝ} {V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C}
    {I : Band} {hI : I.B ≤ 7*b/8}
    {F : EinsteinFlow c} {O : History → Tangent} {C₀ : ℝ}
    (hF : QG.Scalar.Integration.PilotBounds F e O) (transport : StationAngularTransport O (B.prior hτ V I hI) C₀)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) {M D₀ : ℝ} (hM : 1 ≤ M) (hD₀ : 0 ≤ D₀)
    (r k : ℕ) {d : ℝ} (hd : 0 < d) (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j)
    (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∃ U : Set Env, IsCompact U ∧ ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * ScalarModel.Stations.frequency N i
    let l := Real.sqrt K
    ∀ θ ∈ closedBall center B.r, ∀ t₀ ∈ Ioc 0 J.T, ∀ y p : ℝ → Space3,
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p → ‖p 0‖ = 1 →
    1 - (⟪y 0,p 0⟫_ℝ / ‖y 0‖)^2 = 1/N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∀ {f : Amp}, AmpCore c f → PilotGrazingOddLaunch c f →
    ∀ {Δ K' n y' p' D G X Z u f₀ q m w},
    PilotGrazingSeriesEvolution l Δ K' n r S y' p' D G X Z u f₀ q m w →
    EqOn y' y (Icc 0 t₀) → EqOn p' p (Icc 0 t₀) →
    ∀ t ∈ Icc 0 t₀, |t| < Δ →
    let v := F.tangent (energyData c (seedLabel c χ θ)) f t
    ∀ {Y : FrameOp}, FlightFrameLogAt B θ t D₀ Y →
    ∀ a : List (Factor),
    normAmp (v - flightFrameRestore c l (flightFrameInverse Y a (m t))) ≤ M*(l⁻¹)^8 →
    (∀ g : Component → Env, (∀ j x, g j x = pilotGrazingSeries l (y' t) (p' t) (X t) (q t) (2*r) j x) →
      FlightFrameRows 8 l d M k order T (y' t) (p' t) a (m t) g) →
    PilotGrazingLocalized c 6 U N K (y t) (p t) v := by
  obtain ⟨W,hW,L,_,inverse⟩ :=
    flight_frame_ordinary_inverse B hτ V hI hF transport hLift hRadius κ hκ hM hD₀
      r k hd order T hT S hS
  obtain ⟨U,hU,banks⟩ := J.grazingBanks hF transport κ hκ hW
  refine ⟨U,hU,?_⟩
  filter_upwards [inverse,banks 0 L] with N ordinary bank
  intro i hi K l θ hθ t₀ ht₀ y p ray unit angle strip f hf odd
    Δ K' n y' p' D G X Z u f₀ q m w evolution hy hp t ht hTime v Y hY a hNear rows
  have ht₀Half : t₀ ≤ τ/2 := ht₀.2.trans (J.cap.le.trans (min_le_right _ _))
  have ht₀Bank : t₀ ∈ Ioc 0 (min J.T (τ/2)) := ⟨ht₀.1, le_min ht₀.2 ht₀Half⟩
  have htHalf : t ∈ Icc 0 (τ/2) := ⟨ht.1, ht.2.trans ht₀Half⟩
  obtain ⟨_,hpLower,hpUpper⟩ := strip t ht
  have hyEq := hy ht
  have hpEq := hp ht
  obtain ⟨H,hH,_,_,hScreen⟩ :=
    ordinary i hi θ hθ t htHalf hf odd evolution hTime
      (by simpa only [hpEq] using hpLower) (by simpa only [hpEq] using hpUpper) hY a hNear rows
  obtain ⟨hv,_,screen⟩ := bank i hi θ hθ t₀ ht₀Bank y p ray unit angle strip hf odd t ht
  have hZero : normAmp (v-v) ≤ 0*(l⁻¹)^8 := by
    simp only [sub_self,normAmp_zero,zero_mul,le_rfl]
  have localize := (screen (w := v) hv hZero H hH).2
  exact localize (by simpa only [hyEq,hpEq] using hScreen)

end QG.Scalar.Measurements.Stations
