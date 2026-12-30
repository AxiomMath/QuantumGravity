import QG.Scalar.Fields.Flight.Grazing.FlightGrazingRank
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingHessianPair
import QG.Scalar.Measurements.Stations.StationPilotPackets
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics

/-! The signed phase rank at the shared predictions and the Hessian bound on the fitting domain. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Boson
open QG.Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.PilotChordInverse QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open QG.ScalarModel.Stations (Record)
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

/-- Installed endpoint banks and trials on the shared ray yield the scheduled grazing rank. -/
theorem pilotInstalledRank {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param} (B : SeedBox e hχ b τ center),
    (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
    ∀ {S : History → Tangent}, QG.Scalar.Integration.PilotBounds F e S →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    let seed := fun q => energyData c (seedLabel c χ q)
    ∃ ρ > (0:ℝ), cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
    (e.lift = F.base.lift → e.radius ≤ F.base.radius →
    ∀ (J : SeedPilotAnnulus B) (D : PilotSettings.Design)
      {M Δ : ℝ}, 1 ≤ M → Δ ∈ Ioc 0 τ →
    ∃ t₁ > (0:ℝ), t₁ ≤ J.T ∧ t₁ < Δ/2 ∧ ∀ t₀ ∈ Ioc 0 t₁, t₀ ≤ P.time →
    ∃ μ > (0:ℝ), ∃ U ≥ (0:ℝ),
    ∀ (cost : Fin 6 → PilotGrazingInstalledCosts) {R : ℝ}, 0 ≤ R →
    ∃ H ≥ (1:ℝ), ∀ {A A' : ℝ}, 1 ≤ A → A ≤ A' → ∃ ε > (0:ℝ), ∃ ξ > (0:ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} (T : PilotPlan w P N L C),
    0 < L → R ≤ C → 0 < C → StationPilotPackets S T cost R A' →
    (∀ i, 1 ≤ T.K i) →
    (∀ i j : Fin 6, 2 ≤ i.val → 2 ≤ j.val → M⁻¹ ≤ T.K i/T.K j ∧ T.K i/T.K j ≤ M) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ s, bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i s) ⊆
      Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i)) →
    (∀ i r, pairedFlight S T i r) →
    (∀ l r, T.predict (rightArm l) r = T.predict (leftArm l) r) →
    ∀ (y p : P.box → ℝ → Space3) (f : Fin 6 → P.box → Amp),
    (∀ θ : P.box, let Y := y θ; let q := p θ
      ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ Y q ∧
      b - ‖Y 0‖ = D.depth/N ∧ ‖q 0‖ = 1 ∧
      1 - (⟪Y 0,q 0⟫_ℝ/‖Y 0‖)^2 = D.grazingSine^2/N ∧
      (∀ t ∈ Icc 0 t₀, ‖Y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖q t‖ ∧ ‖q t‖ ≤ 2 ∧
        D.depth/(2*N) ≤ (B.F θ.val).radius t - ‖Y t‖ ∧
        (B.F θ.val).radius t - ‖Y t‖ ≤ 2*D.depth/N ∧ ⟪Y t,q t⟫_ℝ < 0)) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ r : Record,
      let θ := T.predict i r
      let pulse := D.endBump N i
      let date := pilotChosenGrazingDate t₀ i
      SmoothEnergy (f i θ) ∧ normAmp (f i θ) ≤ A'*pilotDecay N (-(9/8)) ∧
      ∃ E : Bool → BumpFrame w,
        T.sites i r = .grazing (y θ) (fun t => T.K i • p θ t) pulse date E ∧
        ∀ side t, t ∈ bumpDates pulse (date side) →
          let a := grazingEnergySynthesis (E side) (T.K i) ((E side).coefficients t)
          normAmp a ≤ A'*pilotDecay N (-(9/8)) ∧
          normAmp (a - energyFlight F (seed θ.val) 0 t (f i θ)) ≤ A'*pilotDecay N 6) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ θ : P.box, ∀ t ∈ Icc (pilotChosenGrazingStart t₀ i)
        (pilotChosenGrazingStop t₀ i),
      Fields.FlightGrazingTrial F B Δ A ρ ε ξ θ.val t (y θ t) (p θ t) (T.K i) (f i θ)) →
    ∀ (r : Record) (l : Fin 3), 0 < l.val →
    let K := T.K (leftArm l)
    let β := (T.predict (leftArm l) r).val
    let g := phasePair S T r (leftArm l) (rightArm l)
    (∀ v : Param, μ*K*‖v‖ ≤ ‖fderiv ℝ g β v‖) ∧ ‖fderiv ℝ g β‖ ≤ U*K ∧
    ∀ θ ∈ domain T l r, DifferentiableAt ℝ g θ ∧
      DifferentiableAt ℝ (fderiv ℝ g) θ ∧ ‖fderiv ℝ (fderiv ℝ g) θ‖ ≤ H*K^2) := by
  obtain ⟨capRank, hCapRank, rank⟩ := Fields.flight_grazing_rank F hτ
  obtain ⟨capHessian, hCapHessian, hessian⟩ := pilotGrazingHessianPair F hτ
  refine ⟨min capRank capHessian, lt_min hCapRank hCapHessian, ?_⟩
  intro x w e χ hχ b center B hSize S hF C₀ V I hI P seed
  obtain ⟨ρ, hρ, hSub, rankOn⟩ :=
    rank (w := w) B (fun β hβ => (hSize β hβ).trans_le (min_le_left _ _)) hF V hI
  refine ⟨ρ, hρ, hSub, ?_⟩
  intro hLift hRadius J D M Δ hM hΔ
  have hInv : 0 < M⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hM)
  obtain ⟨t₁, ht₁, hJ, hShort, rankAt⟩ := rankOn F.base hLift hRadius J D hInv hM hΔ
  refine ⟨t₁, ht₁, hJ, hShort, ?_⟩
  intro t₀ ht₀ htPrior
  obtain ⟨μ, hμ, U, hU, rankFor⟩ := rankAt t₀ ht₀ htPrior
  refine ⟨μ, hμ, U, hU, ?_⟩
  intro cost R hR
  obtain ⟨H, hH, hessianOn⟩ :=
    hessian (w := w) B (fun β hβ => (hSize β hβ).trans_le (min_le_right _ _))
      hF V hI (stationPilotSpectra cost) hR hM
  refine ⟨H, hH, ?_⟩
  intro A A' hA hAA'
  obtain ⟨ε, hε, ξ, hξ, rankEventually⟩ := rankFor A' (hA.trans hAA')
  refine ⟨ε, hε, ξ, hξ, ?_⟩
  filter_upwards [rankEventually] with N rankAtN
  intro L C T hL hRC hC hPackets hK hRatios hDates hPaired hPredict y p f hRays hBank hTrial
    r l hl K β g
  let θ := T.predict (leftArm l) r
  have hLeft : 2 ≤ (leftArm l).val := by
    change 2 ≤ 2 * l.val
    omega
  have hRight : 2 ≤ (rightArm l).val := by
    change 2 ≤ 2 * l.val + 1
    omega
  have hArm (i : Fin 6) (hi : i ∈ ({leftArm l, rightArm l} : Finset (Fin 6))) :
      T.predict i r = θ ∧ 2 ≤ i.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨rfl, hLeft⟩
    · exact ⟨hPredict l r, hRight⟩
  have hKpos : 0 < K := zero_lt_one.trans_le (hK (leftArm l))
  have hCarrier : T.K (rightArm l) ≤ M*K :=
    (div_le_iff₀ hKpos).mp (hRatios (rightArm l) (leftArm l) hRight hLeft).2
  have hSecond : ∀ γ ∈ domain T l r, DifferentiableAt ℝ g γ ∧
      DifferentiableAt ℝ (fderiv ℝ g) γ ∧ ‖fderiv ℝ (fderiv ℝ g) γ‖ ≤ H*K^2 := by
    apply hessianOn T hL hRC r l hl hCarrier
    intro i hi
    obtain ⟨_, _, E, hSite, _⟩ := hBank i (hArm i hi).2 r
    exact ⟨hK i, y (T.predict i r), (fun t => T.K i • p (T.predict i r) t),
      D.endBump N i, pilotChosenGrazingDate t₀ i, E, hSite, hPackets.force i r hSite⟩
  have hPrediction : β ∈ domain T l r :=
    ⟨θ.property, Or.inr (by
      change ‖β - β‖ ≤ 1 / (C*K)
      rw [sub_self, norm_zero]
      exact div_nonneg zero_le_one (mul_pos hC hKpos).le)⟩
  obtain ⟨hRay, hDepth, hUnit, hSine, hAnn⟩ := hRays θ
  have hFirst := rankAtN T r l hl hC (hK (leftArm l)) (hSecond β hPrediction).1
    (y θ) (p θ) hRay hDepth hUnit hSine hAnn (by
      intro i hi
      obtain ⟨hSame, hIndex⟩ := hArm i hi
      obtain ⟨hSmooth, hLaunch, E, hSite, hApprox⟩ := hBank i hIndex r
      rw [hSame] at hSmooth hLaunch hSite hApprox
      obtain ⟨hLow, hHigh⟩ := hRatios i (leftArm l) hIndex hLeft
      refine ⟨hLow, hHigh, congrArg Subtype.val hSame, hPaired i r, (fun t => T.K i • p θ t), E,
        hSite, hDates i hIndex, f i θ, hSmooth, hLaunch, hApprox, ?_⟩
      intro t ht
      obtain ⟨hX, g', v, w', m, s, hv, hw, hPair, hm, hSize, hV, hW, hs, hsCarrier, hTail, hPrincipal⟩ :=
        hTrial i hIndex θ t ht
      exact ⟨hX.trans (mul_le_mul_of_nonneg_right hAA' (by positivity)), g', v, w', m, s,
        hv, hw, hPair, hm, hSize.trans (mul_le_mul_of_nonneg_right hAA' (Real.sqrt_nonneg _)),
        hV, hW, hs, hsCarrier, hTail, hPrincipal⟩)
  exact ⟨hFirst.1, hFirst.2, hSecond⟩

end QG.Scalar.Measurements.Stations
