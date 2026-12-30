import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPacketRow
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRayRank
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

/-! Rank of the actual grazing phase pair from the two installed packets. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Boson
open QG.Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Laboratory.PilotGrazingCenterDerivative
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotChordInverse
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open QG.ScalarModel.Stations (Record)
open private grazingSynthesis_energy from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private grazingRank_window from QG.Scalar.Measurements.Survey.Rim.PilotGrazingRayRank
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 2800000

/-- The packets on the two physical arms supply the directional rows
for the unit-launch ray and the undivided, matched phase pair. -/
theorem pilotGrazingPacketRank {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
    (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
    ∀ {S : History → Tangent}, QG.Scalar.Integration.PilotBounds F e S →
    ∀ {H : Harmonics} {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    let seed := fun q => energyData c (seedLabel c χ q)
    ∃ O : Set Param, IsOpen O ∧ (↑P.box : Set Param) ⊆ O ∧ O ⊆ B.V ∧
    ∀ (E : StationaryEnergy c), e.lift = E.lift → e.radius ≤ E.radius →
    ∀ (J : SeedPilotAnnulus B) (D : PilotSettings.Design)
      {m M : ℝ}, 0 < m → 1 ≤ M →
    ∃ t₁ > (0:ℝ), t₁ ≤ J.T ∧ ∀ t₀ ∈ Ioc 0 t₁, t₀ ≤ P.time →
    ∃ μ > (0:ℝ), ∃ U ≥ (0:ℝ), ∀ R ≥ (1:ℝ), ∀ A ≥ (1:ℝ), ∃ η > (0:ℝ),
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
        (∀ a : Param, ‖a‖ = 1 → ∀ Y : SolvedDirection F seed O τ a, ∀ t ∈ Q,
          PilotGrazingPacket F (F.flow (seed β) t) (Y.value (β,t))
            (energyFlight F (seed β) 0 t f) (T.K i)
            (fderiv ℝ (fun q => ScalarModel.Stations.coneFrequency (B.D q).g t (y t) (p t)) β a) R η)) →
    (∀ v : Param, μ*K*‖v‖ ≤ ‖fderiv ℝ g β v‖) ∧ ‖fderiv ℝ g β‖ ≤ U*K := by
  obtain ⟨cap,hcap,packetRows⟩ := pilotGrazingPacketRow F hτ
  refine ⟨cap,hcap,?_⟩
  intro x w e χ hχ b center B hSize S hF H C₀ V I hI P seed
  obtain ⟨O,hO,hCover,hInside,Krow,hKrow,rows⟩ :=
    packetRows (w := w) B hSize hF V hI
  refine ⟨O,hO,hCover,hInside,?_⟩
  intro E hLift hRadius J D m M hm hM
  obtain ⟨t₁,ht₁,hJ,rankAt⟩ := B.pilot_grazingRayRank (w := w) hτ V hI E hLift hRadius J D hm hM
  refine ⟨t₁,ht₁,hJ,?_⟩
  intro t₀ ht₀ htPrior
  obtain ⟨ε,hε,μ,hμ,U,hU,rank⟩ := rankAt t₀ ht₀
  refine ⟨μ,hμ,U,hU,?_⟩
  intro R hR A hA
  obtain ⟨η,hη,packetRow⟩ := rows R hR ε hε
  refine ⟨η,hη,?_⟩
  have hDecay : Tendsto (fun N : ℕ => pilotDecay N (39/8)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 39/8)).comp tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun N : ℕ => (Krow * A * (A+A)) * pilotDecay N (39/8)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul (Krow * A * (A+A))
  filter_upwards [rank,hLimit.eventually_lt_const hε,eventually_gt_atTop (0 : ℕ)] with N hRank hSmall hN
  intro L C T r l hl hC K β g hK hDiff y p hRay hDepth hLaunch hSine hAnn arms
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hValue : 0 ≤ A * pilotDecay N (-(9/8)) := mul_nonneg hA₀ (pilotDecay_pos hN _).le
  have hError : 0 ≤ A * pilotDecay N 6 := mul_nonneg hA₀ (pilotDecay_pos hN _).le
  have hBudget : Krow * (A * pilotDecay N 6) *
      (A * pilotDecay N (-(9/8)) + A * pilotDecay N (-(9/8))) ≤ ε * K := by
    calc
      _ = (Krow * A * (A+A)) * (pilotDecay N 6 * pilotDecay N (-(9/8))) := by ring
      _ = (Krow * A * (A+A)) * pilotDecay N (39/8) := by
        rw [pilotDecay_mul hN]
        norm_num
      _ ≤ ε := hSmall.le
      _ ≤ ε * K := le_mul_of_one_le_right hε.le hK
  let φ (i : Fin 6) := Canonical.Stations.phase S P (T.arms i r)
  have hDiv : divisor T r (leftArm l) = 1 ∧ divisor T r (rightArm l) = 1 := by
    constructor <;> unfold divisor <;> apply ite_eq_right <;>
      simp only [leftArm,rightArm] <;> omega
  have hPair : (fun q => (φ (leftArm l) q,φ (rightArm l) q)) = g := by
    funext q
    simp only [φ,g,phasePair,hDiv.1,hDiv.2,div_one]
  have hDiffPair : DifferentiableAt ℝ (fun q => (φ (leftArm l) q,φ (rightArm l) q)) β :=
    hPair.symm ▸ hDiff
  have hDifferentiable (i : Fin 6) (hi : i ∈ ({leftArm l,rightArm l} : Finset (Fin 6))) :
      DifferentiableAt ℝ (φ i) β := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hDiffPair.fst
    · exact hDiffPair.snd
  refine hRank T S r l hl hC hKpos hDiff y p hRay hDepth hLaunch hSine hAnn φ
    (fun q _ => congrFun hPair q) ?_
  intro i hi
  obtain ⟨hLo,hHi,hPredict,paired,κ,E',bank⟩ := arms i hi
  dsimp only at bank
  obtain ⟨site,hDates,f,hf,hfNorm,energy,packets⟩ := bank
  have hCarrier : 0 < T.K i := (mul_pos hm hKpos).trans_le ((le_div_iff₀ hKpos).mp hLo)
  refine ⟨hLo,hHi,⟨y,κ,E',site⟩,hDifferentiable i hi,?_⟩
  intro a ha Q gain
  have hSlab : Q ⊆ Icc 0 P.time :=
    (grazingRank_window ht₀.1 hl hi).trans (Icc_subset_Icc_right htPrior)
  obtain ⟨Y,row⟩ := packetRow a ha
  obtain ⟨response,hInt,hPoint,hRow⟩ := row T i r site hDates hSlab paired hError hValue hValue
    f hf hfNorm p
    (fun side t ht => by simpa only [hPredict, ← grazingSynthesis_energy] using energy side t ht)
    hCarrier (fun t ht => by simpa only [hPredict] using packets a ha Y t ht)
  refine ⟨response,hInt,?_,?_⟩
  · simpa only [hPredict] using hPoint
  · simpa only [φ,hPredict] using hRow.trans hBudget

end QG.Scalar.Measurements.Stations
