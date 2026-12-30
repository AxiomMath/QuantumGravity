import QG.Scalar.Fields.Flight.Grazing.FlightGrazingProfile
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingPrincipal

/-! The signed grazing packet on the original annulus. The remaining
symbol input is undifferentiated and acts on the approximate orbit. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open Canonical.BH.RegularFlow Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open QG.Scalar.Measurements.Stations
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {τ : ℝ}

/-- The profiles at one date come from the same two forced launches
and the same projected complex series. -/
def FlightGrazingTrial (F : EinsteinFlow c) {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (D A ρ ε ξ : ℝ) (θ : Param) (t : ℝ) (y p : Space3) (κ : ℝ) (f : Amp) : Prop :=
  let z := energyData c (seedLabel c χ θ)
  let lam := ((B.A θ).ψ (t,‖y‖))^4
  let l := Real.sqrt κ
  xNorm 1 f ≤ A*l^3 ∧
    ∃ (g : Amp) (v w : ℝ → Amp) (m : Amp) (r : ℝ),
      FlightGrazingResidual F z f v D t κ ε ∧
      FlightGrazingResidual F z g w D t κ ε ∧
      |(pairAmp (toAmp c f) (toAmp c g)).im - 1| ≤ ε ∧
      Amplitude m ∧ normAmp (v t) ≤ A*l ∧
      normAmp (toAmp c (v t) - ordinaryPacket lam m) ≤ ε ∧
      normAmp (toAmp c (w t) - ordinaryPacket lam (Complex.I • m)) ≤ ε ∧
      0 < r ∧ 2*r ≤ ‖κ • p‖ ∧
      (∀ a, (∫ k in {k : Space3 | r ≤ ‖k-κ • p‖}, ‖m k a‖^2) ≤ ε^2) ∧
      FlightGrazingPrincipal F B ρ ξ θ t y p κ (v t) ((ball (κ • p) r).indicator m)

/-- Supply the last packet premise of pilotGrazingPacketRank for every
solved direction on its own open set. Both accuracies are fixed before
the frequency, ray, packet and background parameter. -/
theorem flight_grazing_physical (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
        {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
        (B : SeedBox e hχ b τ center),
      (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
      let z := fun β => energyData c (seedLabel c χ β)
      ∃ ρ > (0:ℝ), cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
      ∀ {H : Harmonics} {C : ℝ}
        (_V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
        {I : Band} (_hI : I.B ≤ 7*b/8)
        (E : StationaryEnergy c), e.lift = E.lift → e.radius ≤ E.radius →
      ∀ (J : SeedPilotAnnulus B) {D A : ℝ}, D ∈ Ioc 0 τ →
      ∃ R ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ ε > (0:ℝ), ∃ ξ > (0:ℝ),
      ∀ {θ : Param} {y p : Space3} {t κ : ℝ} {f : Amp},
        θ ∈ closedBall center B.r → t ∈ Icc 0 J.T → |t| < D/2 →
        ‖y‖ ∈ Icc J.lo J.hi → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → 0 < κ →
        FlightGrazingTrial F B D A ρ ε ξ θ t y p κ f →
        ∀ (a : Param), ‖a‖ = 1 → ∀ {O : Set Param} (Y : SolvedDirection F z O τ a), θ ∈ O →
          PilotGrazingPacket F (F.flow (z θ) t) (Y.value (θ,t)) (energyFlight F (z θ) 0 t f)
            κ (fderiv ℝ (fun β => ScalarModel.Stations.coneFrequency (B.D β).g t y p) θ a) R η := by
  obtain ⟨r,hr,hPacket⟩ := flight_grazing_packet F
  obtain ⟨d,C,δ,cap,W,hδ,hδr,hTime,hcap,h⟩ := flight_grazing_principal F hτ hr
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hSize z
  obtain ⟨ρ,hρ,hSub,hKer,hSet⟩ := h B hSize
  refine ⟨ρ,hρ,hSub,?_⟩
  intro H C₀ V I hI E hE hER J D A hD
  obtain ⟨L,hL,hDer⟩ := hSet V hI E hE hER J
  have hD' : 4*D < F.time/δ :=
    (mul_le_mul_of_nonneg_left hD.2 (by norm_num : (0:ℝ) ≤ 4)).trans_lt hTime
  obtain ⟨U,hU,hProfile⟩ := flight_grazing_profile F W hδ hD' hD.1 hL
  let M := max U A
  have hUM : U ≤ M := le_max_left ..
  have hAM : A ≤ M := le_max_right ..
  have hLM := hU.trans hUM
  obtain ⟨R,hR,hTol⟩ := hPacket W hδ hδr hD.1 hD' (hL.trans hLM)
  refine ⟨R,hR,?_⟩
  intro η hη
  obtain ⟨e₀,he₀,hRow⟩ := hTol η hη
  obtain ⟨ε,hε,hMass⟩ := hProfile e₀ he₀
  obtain ⟨ξ,hξ,hSlope⟩ := hDer M hLM e₀ he₀
  refine ⟨ε,hε.1,ξ,hξ,?_⟩
  intro θ y p t κ f hθ ht ht' hy hp₀ hp hκ hT
  have htD := ht'.trans_le (half_le_self hD.1.le)
  obtain ⟨hz,hb,hg⟩ := hKer θ (self_subset_cthickening (closedBall center B.r) hθ)
  have hFlow (s : ℝ) (hs : |s| ≤ D) := hg s (hs.trans hD.2)
  obtain ⟨hl,hlM,hiM,hDir⟩ := hSlope hθ ht hy hp hκ
  obtain ⟨hX,g,v,w,m,r,hv,hw,hPair,hm,hv',hv₀,hw₀,hr,hrp,hTail,hP⟩ := hT
  obtain ⟨hu,hu₀,hu₁,hLow,hHigh,hUnit,hZero,hFit⟩ :=
    hMass hz hb hFlow htD hκ hl hlM hiM hv hw hPair hm hv₀ hw₀ hp₀ hp hr hrp hTail
  intro a ha O Y hO
  obtain ⟨hd,ha',hA,hRate⟩ := hDir ha Y hO
  obtain ⟨ν,hν,hG⟩ := hRate (hv.2.1 t htD).1
    (hv'.trans (mul_le_mul_of_nonneg_right hAM (Real.sqrt_nonneg _))) hu₀
    (hLow.trans (div_le_div_of_nonneg_right hUM (Real.sqrt_nonneg _))) hP
  obtain ⟨hf,hv,b',hb',hc,hvD,hI₀,hI₁,hF⟩ := hv
  have hε' := mul_le_mul_of_nonneg_right hε.2 (Real.sqrt_nonneg κ)
  refine hRow hz hb hFlow hf hv hb' hc hvD ht' ha' hA hκ hl (hlM.trans hLM) (hiM.trans hLM)
    hd hν (hX.trans (mul_le_mul_of_nonneg_right hAM (by positivity))) (hI₀.trans hε.2)
    (hI₁.trans hε') (fun s hs => ⟨(hF s hs).1.trans hε.2,(hF s hs).2.trans hε'⟩)
    hu hu₀ hu₁ (hHigh.trans (mul_le_mul_of_nonneg_right hUM (Real.sqrt_nonneg _)))
    hUnit ?_ hFit hG
  rw [hZero,Complex.zero_re,abs_zero]
  exact he₀.le

end QG.Scalar.Fields
