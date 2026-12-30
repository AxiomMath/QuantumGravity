import QG.Scalar.Fields.Flight.Grazing.FlightGrazingPhysical
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPacketRank

/-! Apply the physical grazing estimates to both arms of the original
phase pair, with the variation, normalization and reflected packet tests
discharged. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Boson
open QG.Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Laboratory.PilotGrazingCenterDerivative
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotChordInverse
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Measurements.Stations
open private grazingRank_window from QG.Scalar.Measurements.Survey.Rim.PilotGrazingRayRank
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

/-- The undivided signed pair on the interior of the same annulus.
The tolerances precede N, the displacement table and both arms. -/
theorem flight_grazing_rank {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
    (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
    ∀ {S : History → Tangent}, QG.Scalar.Integration.PilotBounds F e S →
    ∀ {H : Harmonics} {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    let seed := fun q => energyData c (seedLabel c χ q)
    ∃ ρ > (0:ℝ), cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
    ∀ (E : StationaryEnergy c), e.lift = E.lift → e.radius ≤ E.radius →
    ∀ (J : SeedPilotAnnulus B) (D : PilotSettings.Design)
      {m M Δ : ℝ}, 0 < m → 1 ≤ M → Δ ∈ Ioc 0 τ →
    ∃ t₁ > (0:ℝ), t₁ ≤ J.T ∧ t₁ < Δ/2 ∧ ∀ t₀ ∈ Ioc 0 t₁, t₀ ≤ P.time →
    ∃ μ > (0:ℝ), ∃ U ≥ (0:ℝ), ∀ A ≥ (1:ℝ), ∃ ε > (0:ℝ), ∃ ξ > (0:ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} (T : PilotPlan w P N L C)
      (r : Record) (l : Fin 3), 0 < l.val → 0 < C →
    let K := T.K (leftArm l)
    let β := (T.predict (leftArm l) r).val
    let g := phasePair S T r (leftArm l) (rightArm l)
    1 ≤ K → DifferentiableAt ℝ g β →
    ∀ (y p : ℝ → Space3), ScalarModel.Stations.ray (B.D β).g 0 t₀ y p →
    b - ‖y 0‖ = D.depth / N → ‖p 0‖ = 1 →
    1 - (⟪y 0,p 0⟫_ℝ / ‖y 0‖)^2 = D.grazingSine^2 / N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 ∧
      D.depth / (2*N) ≤ (B.F β).radius t - ‖y t‖ ∧
      (B.F β).radius t - ‖y t‖ ≤ 2*D.depth / N ∧ ⟪y t,p t⟫_ℝ < 0) →
    (∀ i ∈ ({leftArm l,rightArm l} : Finset (Fin 6)),
      m ≤ T.K i / K ∧ T.K i / K ≤ M ∧ (T.predict i r).val = β ∧ pairedFlight S T i r ∧
      ∃ (κ : ℝ → Space3) (E' : Bool → BumpFrame w),
        let u := D.endBump N i
        let date := pilotChosenGrazingDate t₀ i
        let Q := Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i)
        T.sites i r = .grazing y κ u date E' ∧ (∀ side, bumpDates u (date side) ⊆ Q) ∧
        ∃ f : Amp, SmoothEnergy f ∧ normAmp f ≤ A*pilotDecay N (-(9/8)) ∧
        (∀ side t, t ∈ bumpDates u (date side) →
          let z := grazingEnergySynthesis (E' side) (T.K i) ((E' side).coefficients t)
          normAmp z ≤ A*pilotDecay N (-(9/8)) ∧
            normAmp (z - energyFlight F (seed β) 0 t f) ≤ A*pilotDecay N 6) ∧
        (∀ t ∈ Q, FlightGrazingTrial F B Δ A ρ ε ξ β t (y t) (p t) (T.K i) f)) →
    (∀ v : Param, μ*K*‖v‖ ≤ ‖fderiv ℝ g β v‖) ∧ ‖fderiv ℝ g β‖ ≤ U*K := by
  obtain ⟨c₁,hc₁,hRank⟩ := pilotGrazingPacketRank F hτ
  obtain ⟨c₂,hc₂,hPhysical⟩ := flight_grazing_physical F hτ
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,?_⟩
  intro x w e χ hχ b center B hSize S hF H C₀ V I hI P seed
  obtain ⟨O,_,hCover,_,hrank⟩ := hRank (w := w) B
    (fun θ hθ => (hSize θ hθ).trans_le (min_le_left ..)) hF V hI
  obtain ⟨ρ,hρ,hSub,hphys⟩ := hPhysical B
    (fun θ hθ => (hSize θ hθ).trans_le (min_le_right ..))
  refine ⟨ρ,hρ,hSub,?_⟩
  intro E hLift hRadius J D m M Δ hm hM hΔ
  obtain ⟨s,hs,hsJ,hR⟩ := hrank E hLift hRadius J D hm hM
  let t₁ := min s (Δ/2/2)
  have hshort : t₁ < Δ/2 := (min_le_right ..).trans_lt (half_lt_self (half_pos hΔ.1))
  refine ⟨t₁,lt_min hs (half_pos (half_pos hΔ.1)),(min_le_left ..).trans hsJ,hshort,?_⟩
  intro t₀ ht₀ htP
  have hts := ht₀.2.trans (min_le_left ..)
  obtain ⟨μ,hμ,U,hU,hUse⟩ := hR t₀ ⟨ht₀.1,hts⟩ htP
  refine ⟨μ,hμ,U,hU,?_⟩
  intro A hA
  obtain ⟨R,hR₁,hPacket⟩ := hphys V hI E hLift hRadius J (A := A) hΔ
  obtain ⟨η,hη,hN⟩ := hUse R hR₁ A hA
  obtain ⟨ε,hε,ξ,hξ,hApply⟩ := hPacket η hη
  refine ⟨ε,hε,ξ,hξ,?_⟩
  filter_upwards [hN] with N h
  intro L C T r l hl hC K β g hK hg y p hRay hDepth hLaunch hSine hAnn arms
  refine h T r l hl hC hK hg y p hRay hDepth hLaunch hSine hAnn ?_
  intro i hi
  obtain ⟨hLo,hHi,hβ,hPaired,κ,E',hTrial⟩ := arms i hi
  dsimp only at hTrial
  obtain ⟨hSite,hDates,f,hf,hf',hBank,hApprox⟩ := hTrial
  refine ⟨hLo,hHi,hβ,hPaired,κ,E',hSite,hDates,f,hf,hf',hBank,?_⟩
  intro a ha Y t ht
  have ht₀' := grazingRank_window ht₀.1 hl hi ht
  have htJ : t ∈ Icc 0 J.T := ⟨ht₀'.1,ht₀'.2.trans (hts.trans hsJ)⟩
  have htΔ : |t| < Δ/2 := by
    rw [abs_of_nonneg ht₀'.1]
    exact ht₀'.2.trans_lt (ht₀.2.trans_lt hshort)
  have hPos := zero_lt_one.trans_le hK
  have hiK : 0 < T.K i := (mul_pos hm hPos).trans_le ((le_div_iff₀ hPos).mp hLo)
  have hB := (T.predict (leftArm l) r).property
  have hP := hAnn t ht₀'
  exact hApply hB htJ htΔ (Ioo_subset_Icc_self hP.1) hP.2.1 hP.2.2.1 hiK
    (hApprox t ht) a ha Y (hCover hB)

end QG.Scalar.Fields
