import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAperture
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubePaidRead

/-! The paid ratio profile on the actual placed coefficient charts. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH
open QG.Canonical.BH (FittedPath)
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeRadialRatio OuterSixSphereDifferential
open NativeCoefficientPlacedCover NativeMeshInputSymbol NativePlaneLocality

open private tubeRatio_subpower_pow tubeRatio_subpower_sum
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option maxHeartbeats 1200000

/-- Compose both reciprocals and the sphere-area price on an admitted open
coefficient chart. The original installed ADM mass is used in the numerator,
and the original Lebesgue aperture is the final denominator. -/
theorem regularHeatScheduledTube_ratio_of_paid_jets {s : Schedule} {j : ℕ} (S : Stage s j)
    {U : Set (Coeff S)} {O : Set (Coeff S × ℝ)} (hU : IsOpen U) (hO : IsOpen O)
    (hValid : S.valid) (hTube : ∀ p ∈ U, amplitude S p ∈ S.tube)
    {B δa δm H : ℝ} (hB : 1 ≤ B) (ha : 0 < δa) (hm : 0 < δm)
    (hSupport : ∀ p ∈ U, Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆
      closedBall (0 : Space3) H)
    (hVolume : volume.real (closedBall (0 : Space3) H) ≤ B)
    (hProbe : (∑ i, normAmp (S.probe i)) ≤ B) (hRank : (S.modes.d : ℝ) ≤ B)
    (hCut : ∀ m, 1 ≤ m → m ≤ 4 → ∀ u : Fin S.count → ℂ,
      ‖iteratedFDeriv ℝ m (fun v : Fin S.count → ℂ => S.cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ B)
    (hApertureFloor : ∀ p ∈ U, δa ≤ aperture S p)
    (hADMFloor : ∀ p ∈ U, δm ≤ adm S p)
    (hGraph : MapsTo (fun p => (p, radius S p)) U O)
    (hF : ContDiffOn ℝ 5 (equation (conformalTrace S)) O)
    (hADM : ContDiffOn ℝ 4 (adm S) U) (hArea : ContDiffOn ℝ 4 (area S) O)
    (hFJet : ∀ i, 1 ≤ i → i ≤ 5 → ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i (equation (conformalTrace S)) (p, radius S p)‖ ≤ B)
    (hADMJet : ∀ i, 1 ≤ i → i ≤ 4 → ∀ p ∈ U, ‖iteratedFDeriv ℝ i (adm S) p‖ ≤ B)
    (hAreaJet : ∀ i ≤ 4, ∀ p ∈ U, ‖iteratedFDeriv ℝ i (area S) (p, radius S p)‖ ≤ B) :
    let D := regularHeatScheduledTubeRatioPrice δa δm (B ^ 4) B B B
    ContDiffOn ℝ 4 (ratio S) U ∧ (∀ n, 0 ≤ D n) ∧
      ∀ n ≤ 4, ∀ p ∈ U, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n := by
  intro D
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hSum₀ : 0 ≤ ∑ i, normAmp (S.probe i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hAperture (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ 4) (p : Coeff S) (hp : p ∈ U) :
      ‖iteratedFDeriv ℝ i (aperture S) p‖ ≤ (B ^ 4) ^ i := by
    have h := regularHeatScheduled_aperture_paid_coeff_deriv_le S hU hSupport i hp hB₀ (hCut i hi₁ hi)
    refine h.trans ?_
    calc
      _ ≤ (B * (B * B) ^ i) * B := by gcongr
      _ ≤ (B ^ i * (B * B) ^ i) * B ^ i := by
        gcongr <;> exact le_self_pow₀ hB (by omega)
      _ = _ := by simp only [← mul_pow]; ring
  have hADM' (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ 4) (p : Coeff S) (hp : p ∈ U) :
      ‖iteratedFDeriv ℝ i (adm S) p‖ ≤ B ^ i :=
    (hADMJet i hi₁ hi p hp).trans (le_self_pow₀ hB (by omega))
  obtain ⟨hρ, hρPrice⟩ := regularHeatScheduled_radius_price S hU hO 4 hValid hTube
    hADM.continuousOn hGraph (by simpa using hF) hB₀ hFJet
  let Br := regularHeatScheduledImplicitBase (1 / 2) B 5
  let N := regularHeatScheduledSixPrice δm B Br B
  have hBr : 0 ≤ Br := zero_le_one.trans (regularHeatScheduled_implicit_base_one_le _ _ _)
  obtain ⟨hSix, hN₀, hN⟩ := regularHeatScheduled_six_price S hU hO 4
    (hρ.of_le (by norm_num)) hArea hADM hGraph hm hB₀ hBr hB₀ hADMFloor hADM'
    (fun i hi₁ hi => hρPrice i hi₁ (hi.trans (by decide))) hAreaJet
  exact regularHeatScheduled_ratio_price S hU 4 hSix ha (pow_nonneg hB₀ _) hApertureFloor N hN₀ hN hAperture

private theorem tubeRatio_subpower_of_paid_le {F B : ℕ → ℝ}
    (hB : subpower atTop r B 0) (hF : ∀ᶠ j in atTop, 0 ≤ F j ∧ F j ≤ B j) :
    subpower atTop r F 0 := by
  intro ε hε
  filter_upwards [hF, hB ε hε] with j hj hB'
  exact (abs_of_nonneg hj.1).trans_le (hj.2.trans ((le_abs_self _).trans hB'))

/-- A common paid budget produces one fourth-order profile for both reference
families on the growing activation slabs. The supplied placed-chart admission
is for the installed tube, and the equation and area jets use the installed
greatest radius. `V` is the closed set of active coefficient labels used by
the registered read. -/
theorem regularHeatScheduledTube_activation_ratio_of_paid_jets {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) (S : ∀ j, Stage s j) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (X ρ H B δa δm : ℕ → ℝ) (hSlow : subpower atTop r B 0)
    (hValid : ∀ j, (S j).valid)
    (hPaid : ∀ᶠ j in atTop, 0 < ρ j ∧ 1 ≤ B j ∧ 0 < δa j ∧ 0 < δm j ∧
      (δa j)⁻¹ ≤ B j ∧ (δm j)⁻¹ ≤ B j ∧ volume.real (closedBall (0 : Space3) (H j)) ≤ B j ∧
      (∑ i, normAmp ((S j).probe i)) ≤ B j ∧ ((S j).modes.d : ℝ) ≤ B j ∧
      (∀ m, 1 ≤ m → m ≤ 4 → ∀ u : Fin (S j).count → ℂ,
        ‖iteratedFDeriv ℝ m (fun v : Fin (S j).count → ℂ =>
          (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ B j))
    (hCover : ∀ᶠ j in atTop,
      let U := closure (regularHeatScheduledTubeRaw P (S j) R₀)
      let V := closure (projectCoefficients (S j) '' {v ∈ U |
        (S j).edge < probePower (S j).probe (amplitude (S j) (projectCoefficients (S j) v))})
      let b := ρ j / (16 * (((S j).modes.d : ℝ) + 1))
      ∀ p ∈ cthickening (4 * b) V, ∃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        p ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference a γ) (X j) (ρ j))
    (hAdmit : ∀ᶠ j in atTop, ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
      ∀ p ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference a γ) (X j) (ρ j),
        amplitude (S j) p ∈ (S j).tube ∧ δa j ≤ aperture (S j) p ∧ δm j ≤ adm (S j) p ∧
        Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
          closedBall (0 : Space3) (H j))
    (hJets : ∀ᶠ j in atTop, ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
      let T := S j
      let I := placedCoefficients T (regularHeatScheduledTubeReference a γ) (X j) (ρ j)
      ∃ O : Set (Coeff T × ℝ), IsOpen O ∧ MapsTo (fun p => (p, radius T p)) I O ∧
        ContDiffOn ℝ 5 (equation (conformalTrace T)) O ∧
        ContDiffOn ℝ 4 (adm T) I ∧ ContDiffOn ℝ 4 (area T) O ∧
        (∀ i, 1 ≤ i → i ≤ 5 → ∀ p ∈ I,
          ‖iteratedFDeriv ℝ i (equation (conformalTrace T)) (p, radius T p)‖ ≤ B j) ∧
        (∀ i, 1 ≤ i → i ≤ 4 → ∀ p ∈ I, ‖iteratedFDeriv ℝ i (adm T) p‖ ≤ B j) ∧
        (∀ i ≤ 4, ∀ p ∈ I, ‖iteratedFDeriv ℝ i (area T) (p, radius T p)‖ ≤ B j)) :
    let D j := regularHeatScheduledTubeRatioPrice (δa j) (δm j) (B j ^ 4) (B j) (B j) (B j)
    let E j := ∑ n ∈ Finset.range 5, D j n
    subpower atTop r E 0 ∧
    ∀ᶠ j in atTop,
      let U := closure (regularHeatScheduledTubeRaw P (S j) R₀)
      let V := closure (projectCoefficients (S j) '' {v ∈ U |
        (S j).edge < probePower (S j).probe (amplitude (S j) (projectCoefficients (S j) v))})
      let b := ρ j / (16 * (((S j).modes.d : ℝ) + 1))
      (∀ p ∈ cthickening (4 * b) V, amplitude (S j) p ∈ (S j).tube) ∧
      ContDiffOn ℝ 4 (ratio (S j)) (thickening (4 * b) V) ∧
      (∀ n, 0 ≤ D j n) ∧
      (∀ n ≤ 4, D j n ≤ E j ∧ ∀ p ∈ cthickening (4 * b) V,
        ‖iteratedFDeriv ℝ n (ratio (S j)) p‖ ≤ D j n) := by
  classical
  intro D E
  have ha := tubeRatio_subpower_of_paid_le hSlow
    (hPaid.mono fun j h => ⟨(inv_pos.mpr h.2.2.1).le, h.2.2.2.2.1⟩)
  have hm := tubeRatio_subpower_of_paid_le hSlow
    (hPaid.mono fun j h => ⟨(inv_pos.mpr h.2.2.2.1).le, h.2.2.2.2.2.1⟩)
  refine ⟨tubeRatio_subpower_sum (Finset.range 5) (fun n _ =>
    regularHeatScheduledTube_ratio_price_subpower δa δm _ B B B ha hm
      (tubeRatio_subpower_pow hSlow 4) hSlow hSlow hSlow n), ?_⟩
  filter_upwards [hPaid, hCover, hAdmit, hJets] with j hPay hCover hAdm hGeo
  intro U V b
  obtain ⟨_, hB, ha₀, hm₀, _, _, hVol, hProbe, hRank, hCut⟩ := hPay
  have hD₀ (n : ℕ) : 0 ≤ D j n := by
    have hB₀ := zero_le_one.trans hB
    have hBr : 0 ≤ regularHeatScheduledImplicitBase (1 / 2) (B j) 5 :=
      zero_le_one.trans (regularHeatScheduled_implicit_base_one_le _ _ _)
    dsimp only [D, regularHeatScheduledTubeRatioPrice, regularHeatScheduledQuotientPrice,
      regularHeatScheduledSixPrice, regularHeatScheduledReciprocalPrice]
    refine Finset.sum_nonneg fun i _ => ?_
    have hN : 0 ≤ (if i = 0 then (1 : ℝ) else 0) := by split <;> norm_num
    have hQ : 0 ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
        ((k ! : ℝ) * B j * max 1 (regularHeatScheduledImplicitBase (1 / 2) (B j) 5) ^ k) *
        (((i - k) ! : ℝ) * (((i - k) ! : ℝ) * max 1 (δm j)⁻¹ ^ (i-k+1)) * B j ^ (i-k)) := by
      exact Finset.sum_nonneg fun k _ => by positivity
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hN hQ)) (by positivity)
  have hLocal (p : Coeff (S j)) (hp : p ∈ cthickening (4 * b) V) :
      amplitude (S j) p ∈ (S j).tube ∧ ContDiffAt ℝ 4 (ratio (S j)) p ∧
        ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (ratio (S j)) p‖ ≤ D j n := by
    obtain ⟨γ, hγ⟩ := hCover p hp
    have hRef : Amplitude (regularHeatScheduledTubeReference a γ) :=
      amplitude_native (hR₀.trans_le γ.property.1) j ((a.ref γ.val.2.1).evolution.lift _).2.2.1
    have hI := isOpen_placedCoefficients (S j) hRef (X j) (ρ j)
    obtain ⟨O, hO, hGraph, hF, hM, hA, hf, hm, hs⟩ := hGeo γ
    obtain ⟨hDiff, _, hBound⟩ := regularHeatScheduledTube_ratio_of_paid_jets (S j) hI hO
      (hValid j) (fun q hq => (hAdm γ q hq).1) hB ha₀ hm₀
      (fun q hq => (hAdm γ q hq).2.2.2) hVol hProbe hRank hCut
      (fun q hq => (hAdm γ q hq).2.1) (fun q hq => (hAdm γ q hq).2.2.1)
      hGraph hF hM hA hf hm hs
    exact ⟨(hAdm γ p hγ).1, (hDiff p hγ).contDiffAt (hI.mem_nhds hγ),
      fun n hn => hBound n hn p hγ⟩
  refine ⟨fun p hp => (hLocal p hp).1, fun p hp => ?_, hD₀, fun n hn => ?_⟩
  · exact (hLocal p (thickening_subset_cthickening _ _ hp)).2.1.contDiffWithinAt
  · refine ⟨Finset.single_le_sum (fun i _ => hD₀ i) (Finset.mem_range.mpr (by omega)), ?_⟩
    exact fun p hp => (hLocal p hp).2.2 n hn

end QG.Scalar.Fields
