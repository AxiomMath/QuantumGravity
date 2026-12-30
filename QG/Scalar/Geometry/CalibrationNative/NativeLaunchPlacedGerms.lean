import QG.Scalar.Geometry.CalibrationNative.NativeCompactDateStage
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! Exact germ admission for fitted and reference launch centres. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (neighbouring referencePath active_neighbouring)
open NativeAperture NativePlaneLocality NativeRatioExtension NativeRadialRatio NativeStageDifferentiation
open private nativePlane_onTube_of_ratio from QG.Scalar.Geometry.CalibrationNative.NativePlacedStageValidity
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private scalar_L2_triangle from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The scalar mismatch of the centre and the mesh defect of the reference
can spend any strict fraction of the placed width. After shrinking the
annular germ, exact tube admission and the original fitted integral follow. -/
theorem nativePlane_onTube_and_contDiffAt_of_placed_reference {s : Schedule} {j : ℕ}
    (S : Stage s j) (hValid : S.valid) {R : ℝ} (hR : 0 < R) {y w : Amp}
    (hy : Amplitude (toAmp units y)) (hw : Amplitude w)
    {H ρ δ E : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hClose : lpNorm (fun k => native R j y k sc - w k sc) 2 volume < min δ (ρ - E))
    (hBound : ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - w k sc) 2 volume < δ →
      ∀ a, S.edge < probePower S.probe (S.project (DS.translate a z)) →
        a ∈ closedBall (0 : Space3) H)
    (hMesh : ∀ a ∈ closedBall (0 : Space3) H,
      lpNorm (fun k => S.project (DS.translate a w) k sc - DS.translate a w k sc) 2 volume ≤ E)
    (hTube : ∀ z : Amp, Amplitude z → ∀ a ∈ closedBall (0 : Space3) H,
      lpNorm (fun k => z k sc - DS.translate a w k sc) 2 volume < ρ → z ∈ S.tube)
    (k : ℕ) (hRatio : ∀ c ∈ placedCoefficients S w H ρ, ContDiffAt ℝ (k : ℕ∞ω) (ratio S) c)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) :
    (∀ᶠ p : Fin n → ℝ in 𝓝 0, S.onTube (nativePlane R j y v p)) ∧
      ContDiffAt ℝ (k : ℕ∞ω) (fun p => S.fitted (nativePlane R j y v p)) 0 := by
  let D := lpNorm (fun k => native R j y k sc - w k sc) 2 volume
  let ε := (min δ (ρ - E) - D) / 2
  let η := D + ε + E
  have hε : 0 < ε := half_pos (sub_pos.mpr hClose)
  have hSlack : D + ε < min δ (ρ - E) := by
    dsimp only [ε]
    linarith only [hClose]
  have hη : η < ρ := by
    dsimp only [η]
    linarith only [hSlack.trans_le (min_le_right δ (ρ - E))]
  have hGerm := nativePlane_scalar_L2_germ hR j hy hv ε hε
  obtain ⟨d, hd, hD⟩ := eventually_nhds_iff_ball.mp hGerm
  have hNative : Amplitude (native R j y) := amplitude_native hR j hy
  have hNear (p : Fin n → ℝ) (hp : p ∈ closedBall (0 : Fin n → ℝ) (d / 2)) :
      Amplitude (nativePlane R j y v p) ∧
      lpNorm (fun k => nativePlane R j y v p k sc - w k sc) 2 volume < D + ε := by
    obtain ⟨hpAmp, hpNear⟩ := hD p (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (half_lt_self hd)))
    refine ⟨hpAmp, (scalar_L2_triangle hpAmp hNative hw).trans_lt ?_⟩
    have hp' : lpNorm (fun k => nativePlane R j y v p k sc - native R j y k sc) 2 volume < ε := by
      simpa only [nativePlane_eq_affine, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
        using hpNear
    simpa only [add_comm D] using (add_lt_add_right hp' D)
  obtain ⟨hCompact, hCover⟩ := activeCoefficients_placedCover S hR hy hv hw (d := d / 2) hη (by
    intro p hp a ha
    obtain ⟨hAmp, hp'⟩ := hNear p hp
    have hBall := hBound _ hAmp (hp'.trans (hSlack.trans_le (min_le_left _ _))) a ha
    refine ⟨hBall, (stage_project_translation_error S hAmp hw a).trans ?_⟩
    exact add_le_add hp'.le (hMesh a hBall))
  have hProjected (p : Fin n → ℝ) (hp : p ∈ closedBall (0 : Fin n → ℝ) (d / 2))
      (a : Space3) (ha : S.edge < projectedPower S (nativePlane R j y v) (p, a)) :
      S.project (DS.translate a (nativePlane R j y v p)) ∈ S.tube := by
    let c := coefficients S (DS.translate a (nativePlane R j y v p))
    obtain ⟨b, hb, hc⟩ := hCover (subset_closure ⟨p, hp, a, ha, rfl⟩ :
      c ∈ closure (activeCoefficients S (R := R) y v (d / 2)))
    have h := hTube _ (amplitude_valid S c) b hb hc
    simpa only [c, coefficients_project] using h
  constructor
  · filter_upwards [closedBall_mem_nhds (0 : Fin n → ℝ) (half_pos hd)] with p hp
    obtain ⟨hAmp, hp'⟩ := hNear p hp
    have hInput := hTube _ hAmp 0 (by simpa using hH) (by
      rw [translate_zero_amp]
      exact hp'.trans_le (by linarith only [hη, hE, show η = D + ε + E from rfl]))
    exact nativePlane_onTube_of_ratio S hR hy hv hValid hCompact hp hInput (hProjected p hp)
      (fun c hc => (hRatio c (hCover hc)).of_le (by simp))
  · exact fitted_contDiffAt_of_ratio S hR hy hv hValid k (half_pos hd) hCompact hProjected
      (fun c hc => hRatio c (hCover hc))

/-- Compact continuation dates give one inverse overlap width for the
prescribed ratio regularity on any locally placed finite mesh. -/
theorem continuation_compact_ratio_overlap
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) (hKn : K.Nonempty) (k : ℕ) :
    ∃ ε > (0 : ℝ), ∀ (t : K) {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {L : ℝ}, 0 < L → ∀ {I : Set (Coeff S)}, IsOpen I →
        (∀ p ∈ I, amplitude S p ∈ S.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S p)) - A.y t) < ε) →
        ∀ p ∈ I, ContDiffAt ℝ (↑k + 1) (ratio S) p := by
  obtain ⟨I, _, _, hKI, _, _, _, b, hb, _, _, _, ⟨B, hBranch⟩, _⟩ := A.moves K hK
  have hOne (t : K) := continuation_native_ratio_contDiffAt_of_positive_inverse_overlap A t k
    hb (hBranch t (hKI t.property))
  choose D hD hRatio using hOne
  obtain ⟨ε, hε, U, hCover⟩ := continuation_compact_selected_charts A hK hKn D hD
  refine ⟨ε, hε, fun t s j S hValid L hL I hI hChart => ?_⟩
  obtain ⟨τ, _, hτ⟩ := hCover t
  apply hRatio τ S hValid hL hI
  intro p hp
  let Y := dilatedEnergy L⁻¹ (toEnergy units (datum S p))
  have hSmooth : SmoothEnergy Y := fun m =>
    (dilatedEnergy_X_of_pos (inv_pos.mpr hL) (stage_radialData_smoothEnergy S (amplitude_valid S p) m)).1
  exact ⟨(hChart p hp).1, hτ Y hSmooth (hChart p hp).2⟩

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
