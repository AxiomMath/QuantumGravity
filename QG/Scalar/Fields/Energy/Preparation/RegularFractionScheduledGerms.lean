import QG.Scalar.Fields.Energy.Preparation.RegularFractionPaidRatioSymbol
import QG.Scalar.Fields.Energy.Preparation.RegularFractionScheduledCollar
import QG.Scalar.Fields.Energy.Preparation.RegularFractionLaunchGerms

/-! One compact fraction symbol on every translated launch germ. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (FittedPath native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
  NativeCoefficientPlacedCover NativeRadialRatio
open NativeFractionFit (launchCentres nativePlane)
open QG.Scalar.Integration (ScheduleInputs)
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private launchProbeCost from QG.Scalar.Fields.Energy.Preparation.RegularFractionActivationCollar
open private tubeRatio_subpower_add
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option maxHeartbeats 1300000

private theorem probe_eq_at_of_heq {m n : ℕ} {p : Fin m → Amp} {q : Fin n → Amp}
    (hCount : m = n) (hEqual : HEq p q) (i : Fin m) : p i = q (Fin.cast hCount i) := by
  subst n
  simpa using congrFun (eq_of_heq hEqual) i

/-- The literal translated launch germs at both original paths have
the same compact fraction symbol. The stage admission uses the
quantitative aperture and radial overlap on the placed reference
charts. The Fourier mesh rates provide the full active collar and
the fixed probe list provides the native multiplier prices.
The resulting symbol and its selected-depth derivative bounds
are chosen before the annular probe directions. -/
theorem regularFraction_scheduled_launch_germs {J : ℝ} (pair : QG.Canonical.BH.Pair J) :
    ∃ ε : ℕ → Bool → ℝ, ∃ W : ℕ → ℝ,
      (∀ n i, 0 < ε n i ∧ ((ε n i)⁻¹) ^ (2 : ℕ) ≤ W n) ∧ (∀ n, 0 ≤ W n) ∧
      ∀ {s : Schedule} (P : FittedPath s pair) (S : ∀ j, Stage s j) (mReg : ℕ → ℕ)
        {n : ℕ} (p : Fin n → Amp) {cut : ℝ → ℝ} {e : ℝ},
      0 < e → step cut e (2*e) →
      (∀ i, Annular (p i) ∧ radialScalar (p i) ∧ scalar (p i) = p i) →
      (∀ j, (S j).count = n) → (∀ j, HEq (S j).probe p) →
      (∀ j, (S j).cutoff = cut) →
      (∀ᶠ j in atTop, e ≤ (S j).edge) →
      (∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes) →
      (∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
        (r j ^ ScheduleInputs.exponent (s.m j))) →
      (∀ᶠ j in atTop, W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j)) →
      (∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
        (2 : ℝ) ^ (j / mReg j) ≤ s.band j) →
      (∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
        scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) →
      (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        lpNorm (fun k => toAmp units (P.z i R t - referencePath pair i t) k sc) 2 volume ≤ R⁻¹) →
      (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath pair i t)) + 1) →
      ∀ (H l : ℕ → ℝ) {R₁ : ℝ},
      (∀ᶠ j in atTop, 0 ≤ H j ∧ 0 < l j) →
      subpower atTop r H 0 → subpower atTop r (fun j => (l j)⁻¹) 0 →
      (∀ᶠ j in atTop, (S j).valid ∧
        ∀ γ : regularHeatScheduledTubeActivationIndex s R₁ j,
          (pair.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
            regularHeatScheduledTubeSlab pair (s.m j) γ.val.2.1 ∧
          ∀ q ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ)
              (s.band j) (1 / s.band j ^ (8 : ℕ)),
            amplitude (S j) q ∈ (S j).tube ∧ l j ≤ aperture (S j) q ∧
            Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) q)) ⊆
              closedBall (0 : Space3) (H j + s.band j) ∧
            xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum (S j) q)) -
              referencePath pair γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
      ∃ (B : ∀ j, MeshSpace (S j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0),
        (∀ j, ContDiff ℝ (s.m j) (B j)) ∧ (∀ j, HasCompactSupport (B j)) ∧
        (∀ j, ∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k (B j) w‖ ≤ D j k) ∧
        (∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, ContDiff ℝ k (B j) ∧
          ∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (B j) w‖ ≤ D j i) ∧
        ∀ k (v : Fin k → Amp), (∀ i, Annular (v i)) →
          ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
            ∃ b > (0 : ℝ), ∀ q ∈ closedBall (0 : Fin k → ℝ) b, ∀ u : Space3,
              let z := DS.translate u (nativePlane R j y v q)
              B j (label (S j).modes z) = (S j).localSymbol ((S j).project z) := by
  obtain ⟨ε, W, hWidth, hW, hSymbol⟩ := regularFraction_compact_symbol_of_paid_ratio pair
  refine ⟨ε, W, hWidth, hW, ?_⟩
  intro s P S mReg n p cut e he hCut hp hCount hProbes hSame hEdge hModes
    hCost hPaid hReg hProj hMatch hNorm H l R₁ hMargin hH hL hAdmit
  let identify j := Fin.cast (hCount j)
  have hIdentify j q : (S j).probe q = p (identify j q) :=
    probe_eq_at_of_heq (hCount j) (hProbes j) q
  have hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0 := by
    apply tubeRatio_subpower_of_paid_le (regularHeatScheduledTube_rank_subpower s)
    filter_upwards [hModes] with j hj
    exact ⟨Nat.cast_nonneg _, by rw [hj]⟩
  obtain ⟨R₀, hR₀, σ, hσ, hσSlow, hCollar⟩ :=
    regularFraction_scheduled_activation_collar P S mReg p identify
      (fun j => (hCount j).le) hp hIdentify hCost hReg hProj hMatch hNorm he hEdge hRank
  let R₂ := max R₀ R₁
  have hR₂ : 0 < R₂ := hR₀.trans_le (le_max_left _ _)
  let U j := cthickening (σ j) (closure (regularHeatScheduledTubeRaw P (S j) R₂))
  have hBand : subpower atTop r s.band 0 := (s.slow s.band (by simp)).2.1
  have hBand₀ j : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  let ρ j := 1 / s.band j ^ (8 : ℕ)
  obtain ⟨start, hStart⟩ := eventually_atTop.mp (hCollar.and hAdmit)
  obtain ⟨B, D, hB, hSupp, hBounds, hD, hAgree⟩ :=
    hSymbol S hR₂ U σ σ s.band ρ H l p he hCut hCount hSame (Eventually.of_forall hProbes)
      hModes hCost hPaid (Eventually.of_forall fun j => by simp [ρ])
      (hMargin.mono fun j h => ⟨add_nonneg h.1 (hBand₀ j).le, h.2⟩)
      (tubeRatio_subpower_add hH hBand) hL hσ hσ hσSlow hσSlow start
      (fun j hj => (hStart j hj).2.1)
      (fun j hj => ((hStart j hj).1 R₂ (le_max_left _ _)).1)
      (fun j hj => ((hStart j hj).1 R₂ (le_max_left _ _)).2)
      (fun j hj γ => (hStart j hj).2.2
        ⟨γ.val, (le_max_right _ _).trans γ.property.1, γ.property.2⟩)
  refine ⟨B, D, hB, hSupp, hBounds, hD, ?_, ?_⟩
  · intro k
    filter_upwards [((s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop (k : ℝ))]
      with j hj
    have hDepth : k ≤ s.m j := by exact_mod_cast hj
    exact ⟨(hB j).of_le (by exact_mod_cast hDepth), fun i hi w => hBounds j i (hi.trans hDepth) w⟩
  · have hAmp : ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, Amplitude (toAmp units y) := by
      filter_upwards [P.follows false, P.follows true] with R hF hT y hy
      rcases hy with ⟨i,t,ht,rfl | rfl⟩
      · cases i
        · exact (hF t ht).2.1
        · exact (hT t ht).2.1
      · exact ((pair.ref i).evolution.lift _).2.2.1
    exact regularFraction_paid_germ_agreement P S B R₂ start (σ := σ)
      (fun j _ => hσ j) hAmp hAgree

/-- A different bank at each depth uses its own paid cutoff and multiplier
prices. The compact symbol still agrees on both complete launch paths. -/
theorem regularFraction_scheduled_launch_germs_of_stage_prices {J : ℝ} (pair : QG.Canonical.BH.Pair J) :
    ∃ ε : ℕ → Bool → ℝ, ∃ W : ℕ → ℝ,
      (∀ n i, 0 < ε n i ∧ ((ε n i)⁻¹) ^ (2 : ℕ) ≤ W n) ∧ (∀ n, 0 ≤ W n) ∧
      ∀ {s : Schedule} (P : FittedPath s pair) (S : ∀ j, Stage s j),
      (subpower atTop r (fun j => (S j).edge⁻¹) 0) →
      (subpower atTop r (fun j => launchProbeCost (S j)) 0) →
      (subpower atTop r (fun j => ∑ i, normAmp ((S j).probe i)) 0) →
      (∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
        ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y ∉ closedBall (0 : Space3) (s.band j),
        let z := native R j (regularHeatScheduledPath (referencePath pair) P.z f i R t)
        probePower (S j).probe ((S j).project (DS.translate y z)) ≤ (S j).edge / 2) →
      ∀ C : ℕ → ℝ, (∀ j, 1 ≤ C j) → subpower atTop r C 0 →
      (∀ j k, 1 ≤ k → k ≤ s.m j + 1 → ∀ u : Fin (S j).count → ℂ,
        ‖iteratedFDeriv ℝ k (fun v : Fin (S j).count → ℂ =>
          (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C j) →
      (∀ j k, k ≤ s.m j → ∀ p : Coeff (S j),
        ‖iteratedFDeriv ℝ k (regularHeatNativeMultiplier (S j)) p‖ ≤
          C j * ((∑ i, normAmp ((S j).probe i)) * ((S j).modes.d : ℝ)) ^ k) →
      (∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes) →
      (∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j
        (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j))) →
      (∀ᶠ j in atTop, W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j)) →
      (∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
        scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) →
      (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        lpNorm (fun k => toAmp units (P.z i R t - referencePath pair i t) k sc) 2 volume ≤ R⁻¹) →
      (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath pair i t)) + 1) →
      ∀ (H l : ℕ → ℝ) {R₁ : ℝ},
      (∀ᶠ j in atTop, 0 ≤ H j ∧ 0 < l j) →
      subpower atTop r H 0 → subpower atTop r (fun j => (l j)⁻¹) 0 →
      (∀ᶠ j in atTop, (S j).valid ∧
        ∀ γ : regularHeatScheduledTubeActivationIndex s R₁ j,
          (pair.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
            regularHeatScheduledTubeSlab pair (s.m j) γ.val.2.1 ∧
          ∀ q ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference pair γ)
              (s.band j) (1 / s.band j ^ (8 : ℕ)),
            amplitude (S j) q ∈ (S j).tube ∧ l j ≤ aperture (S j) q ∧
            Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) q)) ⊆
              closedBall (0 : Space3) (H j + s.band j) ∧
            xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum (S j) q)) -
              referencePath pair γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
      ∃ (B : ∀ j, MeshSpace (S j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0),
        (∀ j, ContDiff ℝ (s.m j) (B j)) ∧ (∀ j, HasCompactSupport (B j)) ∧
        (∀ j, ∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k (B j) w‖ ≤ D j k) ∧
        (∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, ContDiff ℝ k (B j) ∧
          ∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (B j) w‖ ≤ D j i) ∧
        ∀ k (v : Fin k → Amp), (∀ i, Annular (v i)) →
          ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
            ∃ b > (0 : ℝ), ∀ q ∈ closedBall (0 : Fin k → ℝ) b, ∀ u : Space3,
              let z := DS.translate u (nativePlane R j y v q)
              B j (label (S j).modes z) = (S j).localSymbol ((S j).project z) := by
  obtain ⟨ε, W, hWidth, hW, hSymbol⟩ := regularFraction_compact_symbol_of_stage_prices pair
  refine ⟨ε, W, hWidth, hW, ?_⟩
  intro s P S hEdge hProbeCost hProbeNorm hTail C hC hCS hCut hMult hModes
    hCost hPaid hProj hMatch hNorm H l R₁ hMargin hH hL hAdmit
  have hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0 := by
    apply tubeRatio_subpower_of_paid_le (regularHeatScheduledTube_rank_subpower s)
    filter_upwards [hModes] with j hj
    exact ⟨Nat.cast_nonneg _, by rw [hj]⟩
  obtain ⟨R₀, hR₀, σ, hσ, hσSlow, hCollar⟩ :=
    regularFraction_scheduled_activation_collar_of_prices P S hCost hProj
      hMatch hNorm hEdge hProbeCost hTail hRank
  let R₂ := max R₀ R₁
  have hR₂ : 0 < R₂ := hR₀.trans_le (le_max_left _ _)
  let U j := cthickening (σ j) (closure (regularHeatScheduledTubeRaw P (S j) R₂))
  have hBand : subpower atTop r s.band 0 := (s.slow s.band (by simp)).2.1
  have hBand₀ j : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  let ρ j := 1 / s.band j ^ (8 : ℕ)
  obtain ⟨start, hStart⟩ := eventually_atTop.mp (hCollar.and hAdmit)
  have hCut' n : ∀ᶠ j in atTop, 1 ≤ C j ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ u : Fin (S j).count → ℂ,
        ‖iteratedFDeriv ℝ k (fun v : Fin (S j).count → ℂ =>
          (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C j := by
    filter_upwards [((s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop (n : ℝ))]
      with j hj
    have hDepth : n ≤ s.m j := by exact_mod_cast hj
    exact ⟨hC j, fun k hk hn => hCut j k hk (by omega)⟩
  obtain ⟨B, D, hB, hSupp, hBounds, hD, hAgree⟩ :=
    hSymbol S hR₂ U σ σ s.band ρ H l hProbeNorm (fun _ => C) (fun j _ => C j)
      (fun _ => hCS) hCut' (fun j _ => zero_le_one.trans (hC j)) (fun _ => hCS)
      hMult hModes (hCost.mono fun _ h => referenceActivationCost_mono h (min_le_left _ _))
      hPaid (Eventually.of_forall fun j => by simp [ρ])
      (hMargin.mono fun j h => ⟨add_nonneg h.1 (hBand₀ j).le, h.2⟩)
      (tubeRatio_subpower_add hH hBand) hL hσ hσ hσSlow hσSlow start
      (fun j hj => (hStart j hj).2.1)
      (fun j hj => ((hStart j hj).1 R₂ (le_max_left _ _)).1)
      (fun j hj => ((hStart j hj).1 R₂ (le_max_left _ _)).2.1)
      (fun j hj γ => (hStart j hj).2.2
        ⟨γ.val, (le_max_right _ _).trans γ.property.1, γ.property.2⟩)
  refine ⟨B, D, hB, hSupp, hBounds, hD, ?_, ?_⟩
  · intro k
    filter_upwards [((s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop (k : ℝ))]
      with j hj
    have hDepth : k ≤ s.m j := by exact_mod_cast hj
    exact ⟨(hB j).of_le (by exact_mod_cast hDepth), fun i hi w => hBounds j i (hi.trans hDepth) w⟩
  · have hAmp : ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, Amplitude (toAmp units y) := by
      filter_upwards [P.follows false, P.follows true] with R hF hT y hy
      rcases hy with ⟨i,t,ht,rfl | rfl⟩
      · cases i
        · exact (hF t ht).2.1
        · exact (hT t ht).2.1
      · exact ((pair.ref i).evolution.lift _).2.2.1
    exact regularFraction_paid_germ_agreement P S B R₂ start (σ := σ)
      (fun j _ => hσ j) hAmp hAgree

end QG.Scalar.Fields
