import QG.Scalar.Measurements.Stations.Recovery.StationWeightedRead
import QG.Scalar.Measurements.Stations.Recovery.StationDecoded
import QG.Scalar.Measurements.Stations.Recovery.StationBandTransfer
import QG.Scalar.Measurements.Stations.Recovery.StationFresh
import QG.Scalar.Measurements.Stations.Readout.StationRawComparison

/-! Keep all record weights when applying the common final decoder. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.Null QG.Canonical.Stations QG.Canonical.StationRows
open QG.Scalar.Laboratory.ReferenceCompression (pushed pushed_reduced)
open private stationLocalReadChannel stationLocalReadChannel_pull
  from QG.Scalar.Measurements.Stations.Recovery.StationDecoded
open private station_bell_transfer from QG.Scalar.Measurements.Stations.Recovery.StationBandTransfer
open private station_completeError_le_two from QG.Scalar.Measurements.Stations.Recovery.StationFresh

set_option autoImplicit false

private theorem stationRecordedBell_le_two {H : Hilbert} (C : Channel H H) :
    BellError C.pull 2 := by
  refine ⟨⟨C, fun _ => rfl⟩, ?_⟩
  intro I _ v hv
  obtain ⟨σ, hσ, _⟩ := extendedState C (Density.pure v hv)
  let F : Op (joint H I) := InnerProductSpace.rankOne ℂ v v
  have hF : IsStarProjection F := InnerProductSpace.isStarProjection_rankOne_self hv
  have hbound := (Complex.abs_re_le_norm (σ.read F)).trans
    ((readBound σ F).trans (IsStarProjection.norm_le F hF))
  exact ⟨C, fun _ => rfl, σ, hσ, by
    change 1 - (σ.read F).re ≤ 2
    linarith only [(abs_le.mp hbound).1]⟩

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅}
  {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {A : Slots P k} {T : PilotPlan w P N L C} {M Q : Mask}

/-- Transfer both final tests through the complete receiver comparison.
Exceptional records carry their original weight at loss two. -/
theorem stationRecordedRecovery {ι : Type} [Fintype ι] {D : Reader w S A T}
    (d : ReadDecoder D E M Q)
    (w₀ : ι → ℝ) (hw : ∀ i, 0 ≤ w₀ i) (h₁ : ∑ i, w₀ i = 1)
    (A₀ : ι → Channel k.Message D.output) (C₀ : Channel k.Message D.output)
    (hC : ∀ X, C₀.pull X = ∑ i, (w₀ i : ℂ) • (A₀ i).pull X)
    {Φ : Pull k.Message D.output} {η : ℝ} (hΦ : ErrorLE Φ C₀.pull η)
    (good : ι → Prop) (δ : ι → ℝ)
    (h : ∀ i, good i →
      let Z := (A₀ i).pull ∘ oneKraus (D.record.right.pull (unitaryOp d.undo))
      BellError (Z ∘ d.checked.message) (δ i) ∧
        ∀ ρ : State k.Message, (ρ.read (Z d.checked.failed)).re ≤ δ i) :
    let Z := Φ ∘ oneKraus (D.record.right.pull (unitaryOp d.undo))
    let loss := (∑ i, w₀ i * (if good i then δ i else 2)) + η
    BellError (Z ∘ d.checked.message) loss ∧
      ∀ ρ : State k.Message, (ρ.read (Z d.checked.failed)).re ≤ loss := by
  let run := stationLocalReadChannel d
  let decoder := postChannel run d.checked.split.left
  let F := d.checked.split.right.pull d.checked.failure
  let price := fun i => if good i then δ i else 2
  have hDecoder : (decoder.pull : Pull D.output k.Message) =
      oneKraus (D.record.right.pull (unitaryOp d.undo)) ∘ d.checked.message := by
    funext X
    exact stationLocalReadChannel_pull d (d.checked.split.left.pull X)
  have hF : run.pull F = oneKraus (D.record.right.pull (unitaryOp d.undo)) d.checked.failed :=
    stationLocalReadChannel_pull d F
  have hProjection : IsStarProjection F :=
    split_left_projection (swapLegs d.checked.split) (split_left_projection d.checked.retained
      ⟨d.checked.flagProjection.2, d.checked.flagProjection.1⟩)
  have hBell (i : ι) : BellError (postChannel (A₀ i) decoder).pull (price i) := by
    by_cases hi : good i
    · have hPull : ((postChannel (A₀ i) decoder).pull : Pull k.Message k.Message) =
          ((A₀ i).pull ∘ oneKraus (D.record.right.pull (unitaryOp d.undo))) ∘
            d.checked.message := by
        rw [Function.comp_assoc, ← hDecoder]
        rfl
      simpa only [hPull, price, ite_eq_left hi] using (h i hi).1
    · simpa only [price, ite_eq_right hi] using stationRecordedBell_le_two (postChannel (A₀ i) decoder)
  have hMixBell : BellError (C₀.pull ∘ decoder.pull) (∑ i, w₀ i * price i) :=
    stationWeightedBell w₀ price hw h₁ (fun i => (postChannel (A₀ i) decoder).pull)
      (C₀.pull ∘ decoder.pull) (fun X => hC (decoder.pull X)) hBell
  have hActualBell := station_bell_transfer (ErrorLE_post decoder hΦ) hMixBell
  rw [hDecoder, ← Function.comp_assoc] at hActualBell
  refine ⟨hActualBell, ?_⟩
  intro ρ
  have hBranch (i : ι) : (ρ.read ((A₀ i).pull (run.pull F))).re ≤ price i := by
    by_cases hi : good i
    · rw [hF]
      simpa only [price, ite_eq_left hi, Function.comp_apply] using (h i hi).2 ρ
    · let B := postChannel (A₀ i) run
      have hRead : ρ.read ((A₀ i).pull (run.pull F)) = (pushed B ρ).read F :=
        (pushed_reduced B ρ F).symm
      rw [hRead]
      simp only [price, ite_eq_right hi]
      exact ((Complex.re_le_norm _).trans ((readBound _ _).trans
        (IsStarProjection.norm_le F hProjection))).trans (by norm_num)
  have hMix : (ρ.read (C₀.pull (run.pull F))).re ≤ ∑ i, w₀ i * price i := by
    rw [hC]
    change (readFunctional ρ (∑ i, (w₀ i : ℂ) • (A₀ i).pull (run.pull F))).re ≤ _
    simp only [map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hBranch i) (hw i)
  obtain ⟨G, J, hGJ, hError⟩ := ErrorLE_post run hΦ
  have hDist := predual_of_error
    (show ErrorLE G.pull J.pull η from ⟨G, J, fun _ => ⟨rfl, rfl⟩, hError⟩)
    (Set.mem_univ ρ) (pushed_reduced G ρ) (pushed_reduced J ρ)
  have hNorm : ‖(pushed G ρ).read F - (pushed J ρ).read F‖ ≤ η :=
    (le_csSup (unitBound _ _) ⟨F, Set.mem_univ _, IsStarProjection.norm_le F hProjection, rfl⟩).trans
      hDist
  have hNear := (Complex.re_le_norm _).trans hNorm
  rw [Complex.sub_re, pushed_reduced G ρ, pushed_reduced J ρ,
    ← (hGJ F).1, ← (hGJ F).2, Function.comp_apply, Function.comp_apply] at hNear
  change (ρ.read (Φ (oneKraus (D.record.right.pull (unitaryOp d.undo)) d.checked.failed))).re ≤
    (∑ i, w₀ i * price i) + η
  rw [← hF]
  linarith only [hNear, hMix]

/-- The two receiver mixtures retain the same weights on the restricted algebra. -/
theorem stationRecordedRestricted {ι : Type} [Fintype ι] {H K : Hilbert}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (A B : ι → Channel H K) (C D : Channel H K) (M : Algebra K)
    (hC : ∀ X, C.pull X = ∑ i, (w i : ℂ) • (A i).pull X)
    (hD : ∀ X, D.pull X = ∑ i, (w i : ℂ) • (B i).pull X)
    (good : ι → Prop) (δ : ι → ℝ)
    (h : ∀ i, good i → restrictedError (A i).pull (B i).pull M (δ i)) :
    restrictedError C.pull D.pull M (∑ i, w i * (if good i then δ i else 2)) := by
  refine stationWeightedRestricted w (fun i => if good i then δ i else 2) hw h₁
    (fun i => (A i).pull) (fun i => (B i).pull) C.pull D.pull M hC hD (fun i => ?_)
  by_cases hi : good i
  · simpa only [ite_eq_left hi] using h i hi
  · have hError : ErrorLE (A i).pull (B i).pull 2 :=
      ⟨A i, B i, fun _ => ⟨rfl, rfl⟩, station_completeError_le_two (A i) (B i)⟩
    simpa only [ite_eq_right hi] using station_restrictedError_of_errorLE (M := M) hError

end QG.Scalar.Measurements.Stations
