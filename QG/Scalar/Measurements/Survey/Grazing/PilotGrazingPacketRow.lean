import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingChronology
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank

/-! Signed packet approximation for the chronological row of the literal grazing phase. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Boson
open QG.Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Laboratory.PilotGrazingCenterDerivative
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Laboratory.PilotGrazingChronologicalRank QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open QG.ScalarModel.Stations (Record)
open private grazingSynthesisLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private measurable_wordPrimitive from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank
open scoped Classical Topology Interval

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1800000

/-- The physical packet and the normalized gradient-rate approximation at a single date. -/
def PilotGrazingPacket {c : Constants} (F : EinsteinFlow c) (Y a z : Amp) (κ d R η : ℝ) : Prop :=
  Amplitude (toAmp c z) ∧ Amplitude (toAmp c (vectorField (gradientRate F Y a z))) ∧
  ∃ lam > (0:ℝ), ∃ v : ℝ, ∃ f : Amp, Amplitude f ∧
    |d| ≤ R ∧ |v| ≤ R ∧ normAmp (ordinaryPacket lam f) ≤ R ∧
    normAmp (ordinaryPacket lam (frozenRate d v f)) ≤ R ∧
    normAmp (toAmp c z - ordinaryPacket lam f) ≤ η ∧
    normAmp (((κ⁻¹ : ℝ) : ℂ) • toAmp c (vectorField (gradientRate F Y a z)) -
      ordinaryPacket lam (frozenRate d v f)) ≤ η ∧
    |(normAmp f)^2 - 1| ≤ η ∧ |(pairAmp f (realMate f)).re| ≤ η

/-- The chronological scalar row approximates the cone-frequency derivative at
the unit launch. The site itself carries the full physical covector. -/
theorem pilotGrazingPacketRow {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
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
    ∃ K ≥ (1:ℝ), ∀ R ≥ (1:ℝ), ∀ ρ > (0:ℝ), ∃ η > (0:ℝ), ∀ a : Param, ‖a‖ = 1 →
    ∃ Y : SolvedDirection F seed O τ a, ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C)
      (i : Fin 6) (r : Record) {y κ : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
      {E : Bool → BumpFrame w}, T.sites i r = .grazing y κ u date E →
    ∀ {s₀ t₀ : ℝ}, (∀ side, bumpDates u (date side) ⊆ Icc s₀ t₀) →
      Icc s₀ t₀ ⊆ Icc 0 P.time → pairedFlight S T i r →
    ∀ {ε M U : ℝ}, 0 ≤ ε → 0 ≤ M → 0 ≤ U → ∀ f : Amp, SmoothEnergy f → normAmp f ≤ U →
    let β := (T.predict i r).val
    let z := seed β
    let Z (q : ℝ) := energyFlight F z 0 q f
    let h := (T.arms i r).h
    let g := fun t => (wordPrimitive h t)^2
    ∀ (p : ℝ → Space3),
    let d := fun t => fderiv ℝ (fun q =>
      ScalarModel.Stations.coneFrequency (B.D q).g t (y t) (p t)) β a
    (∀ side t, t ∈ bumpDates u (date side) →
      let v := energyData c (grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t))
      normAmp v ≤ M ∧ normAmp (v - Z t) ≤ ε) →
    0 < T.K i →
    (∀ q ∈ Icc s₀ t₀, PilotGrazingPacket F (F.flow z q) (Y.value (β,q)) (Z q)
      (T.K i) (d q) R η) →
    ∃ v : ℝ → ℝ, IntegrableOn (fun t => g t * v t) (Icc s₀ t₀) ∧
      (∀ t ∈ Icc s₀ t₀, |v t - d t| ≤ ρ) ∧
      ‖fderiv ℝ (Canonical.Stations.phase S P (T.arms i r)) β a -
        T.K i * (∫ t in Icc s₀ t₀, g t * v t)‖ ≤ K*ε*(M+U) := by
  obtain ⟨cap, hcap, chronological⟩ := pilotGrazingChronology F hτ
  refine ⟨cap, hcap, ?_⟩
  intro x w e χ hχ b center B hSize S hF H C₀ V I hI P seed
  obtain ⟨O, hO, hCover, hInside, K, hK, rows⟩ := chronological (w := w) B hSize hF V hI
  refine ⟨O, hO, hCover, hInside, K, hK, ?_⟩
  intro R hR ρ hρ
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hDen : 0 < 4*R+1 := by positivity
  let η := min 1 (ρ / (4*R+1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hρ hDen)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hTol : η * (4*R+1) ≤ ρ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hDen.le).trans_eq
      (div_mul_cancel₀ _ hDen.ne')
  refine ⟨η, hη, ?_⟩
  intro a ha
  obtain ⟨Y, hRow⟩ := rows a ha
  refine ⟨Y, ?_⟩
  intro N L C T i r y κ u date E site s₀ t₀ dates slab paired ε M U hε hM hU f hf hfU
    β z Z h g p d banks hCarrier packets
  let Ω (t : ℝ) := 2 * (pairAmp (toAmp c (Z t))
    (toAmp c (vectorField (gradientRate F (F.flow z t) (Y.value (β,t)) (Z t))))).im
  let v (t : ℝ) := -Ω t / (2 * T.K i)
  obtain ⟨hΩ, hEstimate⟩ := hRow T i r site dates slab paired hε hM hU f hf hfU banks
  have hv : ContinuousOn v (Icc s₀ t₀) := hΩ.neg.div_const _
  have hGainMeasurable : Measurable g :=
    (measurable_wordPrimitive ((T.arms i r).valid.1 0).continuous.measurable).pow_const 2
  have hGain (t : ℝ) : ‖g t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg (wordPrimitive h t))]
    have hSquare := pow_le_pow_left₀ (abs_nonneg _) ((grazing_word_primitive i r site).2 t) 2
    simpa only [g, sq_abs, one_pow] using hSquare
  have hIntegral : IntegrableOn (fun t => g t * v t) (Icc s₀ t₀) :=
    hv.integrableOn_Icc.bdd_mul (c := 1) hGainMeasurable.aestronglyMeasurable
      (Eventually.of_forall hGain)
  refine ⟨v, hIntegral, ?_, ?_⟩
  · intro t ht
    obtain ⟨hz, hg, lam, hlam, ν, f₀, hf₀, hd, hν, hPacket, hRate, hp, he, hm, hr⟩ :=
      packets t ht
    have hSymbol := grazing_scaled_omega_error F (F.flow z t) (Y.value (β,t)) (Z t) f₀
      hCarrier hlam hf₀ hz hg hp he hm hr
    calc
      |v t - d t| ≤ η * (R + η) + R * η + (R * η + R * η) := hSymbol.trans
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hRate _) hη.le)
            (mul_le_mul_of_nonneg_right hPacket hη.le))
          (add_le_add (mul_le_mul_of_nonneg_right hd hη.le)
            (mul_le_mul_of_nonneg_right hν hη.le)))
      _ ≤ η * (4*R+1) := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
      _ ≤ ρ := hTol
  · have hNormalize : T.K i * (∫ t in Icc s₀ t₀, g t * v t) =
        (-(1/2 : ℝ)) * ∫ t in Icc s₀ t₀, (wordPrimitive h t)^2 * Ω t := by
      rw [← integral_const_mul, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only [g, v]
      field_simp [hCarrier.ne']
    rw [hNormalize]
    exact hEstimate

end QG.Scalar.Measurements.Stations
