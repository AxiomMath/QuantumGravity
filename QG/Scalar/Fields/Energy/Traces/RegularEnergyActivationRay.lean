import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarScheduledSymbol
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeExterior
import QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice
import QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy

/-! The compact prepared symbol and its exact weighted agreement along
retained native rays through the original activation labels. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
  NativeCoefficientPlacedCover

open private amplitude_translated normAmp_translate_exact
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_affine lowEnergy_project_affine low_translate_probePower_eq
  nativeLow_project_support from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

private theorem translated_affine_label_dist_le (S : Stage s j) {z v : Amp}
    (hz : Amplitude z) (hv : Amplitude v) (τ : ℝ) (x : Space3) :
    dist (label S.modes (DS.translate x (z + τ • v))) (label S.modes (DS.translate x z)) ≤
      |τ| * normAmp v := by
  let f := DS.translate x (z + τ • v)
  let g := DS.translate x z
  have hf : Amplitude f := amplitude_translated (amplitude_add hz (amplitude_smul (τ : ℂ) hv)) x
  have hg : Amplitude g := amplitude_translated hz x
  have hg' : Amplitude (DS.translate x v) := amplitude_translated hv x
  have hSub : f - g = τ • DS.translate x v := by
    dsimp only [f, g]
    rw [translate_affine, add_comm, add_sub_cancel_right]
  change dist (label S.modes f) (label S.modes g) ≤ _
  rw [dist_eq_norm, ← labelLinear_ampLp_eq _ hf, ← labelLinear_ampLp_eq _ hg,
    ← map_sub, ← ampLp_sub hf hg, labelLinear_ampLp_eq _ (amplitude_sub hf hg), hSub]
  refine (label_norm_le _ (amplitude_smul (τ : ℂ) hg')).trans_eq ?_
  rw [← ampLp_norm (amplitude_smul (τ : ℂ) hg')]
  rw [ampLp_smul _ hg', norm_smul, Complex.norm_real, Real.norm_eq_abs,
    ampLp_norm hg', normAmp_translate_exact]

private theorem projected_retained_probePower_eq (S : Stage s j)
    (hInstalled : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) {ρ : ℝ}
    (hLow : ∀ k, ρ < ‖k‖ → v k = 0)
    (hProbe : ∀ i k, ‖k‖ ≤ 4 * ρ → S.probe i k = 0)
    (τ : ℝ) (x : Space3) :
    probePower S.probe (S.project (DS.translate x (z + τ • v))) =
      probePower S.probe (S.project (DS.translate x z)) := by
  have hProj (k : Space3) (hk : 4 * ρ < ‖k‖) : S.project (DS.translate x v) k = 0 :=
    nativeLow_project_support S hInstalled (amplitude_translated hv x)
      (fun p hp => by simp [DS.translate, hLow p hp]) hk
  have hZero (q : Amp) : DS.translate (0 : Space3) q = q := by
    funext k i
    simp [DS.translate, cis]
  have hPower := low_translate_probePower_eq S (stage_project_amplitude S (DS.translate x z))
    (stage_project_amplitude S (DS.translate x v)) hProj hProbe 0 τ
  simp only [hZero, regularEnergyProbePower_eq_stage] at hPower
  rw [translate_affine, lowEnergy_project_affine S (amplitude_translated hz x)
    (amplitude_translated hv x), hPower]

/-- An explicit bound on the ray parameter keeps every initially active
translation inside both plateaux of the same compact symbol. The
projected probe power is constant, so inactive translations give zero
from the literal cutoff, including the entire exterior of the spatial
activation strip. The weight is the original unprojected probe power. -/
theorem regularEnergyCompact_weighted_retained_ray_of_budget
    (S : Stage s j)
    (hInstalled : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    (F : Amp → ℝ) (B : MeshSpace S.modes → ℝ) {U : Set (MeshSpace S.modes)} {a b H : ℝ}
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hLow : ∀ k, ρ < ‖k‖ → v k = 0)
    (hProbe : ∀ i k, ‖k‖ ≤ 4 * ρ → S.probe i k = 0) :
    let V := closure (projectCoefficients S '' {w ∈ U |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S w))})
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
    (∀ w ∈ cthickening b U, projectCoefficients S w ∈ cthickening a V →
      B w = Q (amplitude S (projectCoefficients S w))) →
    (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) →
    (∀ x : Space3, S.edge < probePower S.probe (S.project (DS.translate x z)) →
      x ∈ closedBall 0 H ∧ label S.modes (DS.translate x z) ∈ U) →
    ∀ τ : ℝ, |τ| * normAmp v ≤ min a b →
      let u (x : Space3) := DS.translate x (z + τ • v)
      let w (x : Space3) := label S.modes (u x)
      let power (x : Space3) := regularEnergyProbePower S.probe (u x)
      (∀ x : Space3, power x ^ 2 * B (w x) = power x ^ 2 * Q (S.project (u x))) ∧
      (∀ x ∉ closedBall (0 : Space3) H, B (w x) = 0 ∧ Q (S.project (u x)) = 0) := by
  intro V Q hAgree hZero hBase τ hτ u w power
  have hProject (x : Space3) : amplitude S (projectCoefficients S (w x)) = S.project (u x) := rfl
  have hProbeEq (x : Space3) :
      probePower S.probe (S.project (u x)) =
        probePower S.probe (S.project (DS.translate x z)) :=
    projected_retained_probePower_eq S hInstalled hz hv hLow hProbe τ x
  have hOff (x : Space3) (hx : probePower S.probe (S.project (u x)) ≤ S.edge) :
      B (w x) = 0 ∧ Q (S.project (u x)) = 0 := by
    refine ⟨hZero _ (by rwa [hProject]), ?_⟩
    simp only [Q, regularEnergyLocalQuotient, regularEnergyProbePower_eq_stage,
      S.cutoffStep.2.2.2.1 _ hx, zero_div, zero_mul]
  constructor
  · intro x
    by_cases hx : S.edge < probePower S.probe (S.project (u x))
    · let w₀ := label S.modes (DS.translate x z)
      have hAct : S.edge < probePower S.probe (S.project (DS.translate x z)) := hProbeEq x ▸ hx
      have hw₀ : w₀ ∈ U := (hBase x hAct).2
      have hV₀ : projectCoefficients S w₀ ∈ V := subset_closure ⟨w₀, ⟨hw₀, hAct⟩, rfl⟩
      have hDist : dist (w x) w₀ ≤ min a b :=
        (translated_affine_label_dist_le S hz hv τ x).trans hτ
      have hw : w x ∈ cthickening b U :=
        mem_cthickening_of_dist_le _ _ _ _ hw₀ (hDist.trans (min_le_right _ _))
      let T := regularHeatMeshProjection S
      have hpDist : dist (projectCoefficients S (w x)) (projectCoefficients S w₀) ≤ a := by
        change dist (T (w x)) (T w₀) ≤ a
        rw [dist_eq_norm, ← map_sub]
        have hT := T.le_of_opNorm_le (regularHeatMeshProjection_norm_le_one S) (w x - w₀)
        rw [one_mul, ← dist_eq_norm] at hT
        exact hT.trans (hDist.trans (min_le_left _ _))
      have hp : projectCoefficients S (w x) ∈ cthickening a V :=
        mem_cthickening_of_dist_le _ _ _ _ hV₀ hpDist
      rw [hAgree _ hw hp, hProject]
    · obtain ⟨hB, hQ⟩ := hOff x (le_of_not_gt hx)
      rw [hB, hQ]
  · intro x hx
    apply hOff x
    rw [hProbeEq]
    exact le_of_not_gt (fun h => hx (hBase x h).1)

/-- Uniform agreement on the entire retained ray germ through either of
the original activation paths. The only exterior premise is the original
placed active-read strip, which is supplied by the scheduled exterior
probe estimate. The symbol and the quotient both vanish outside that
strip throughout the same germ. -/
theorem regularEnergyPrepared_activation_weighted_ray
    {J : ℝ} {pair : QG.Canonical.BH.Pair J} (P : FittedPath s pair) (S : Stage s j)
    (hInstalled : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    (F : Amp → ℝ) (B : MeshSpace S.modes → ℝ) {R₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let U := closure (regularHeatScheduledTubeRaw P S R₀)
    let V := closure (projectCoefficients S '' {w ∈ U |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S w))})
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)
    (∀ w ∈ cthickening b U, projectCoefficients S w ∈ cthickening a V →
      B w = Q (amplitude S (projectCoefficients S w))) →
    (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) →
    ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath pair) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      Amplitude z →
      (∀ x : Space3, S.edge < probePower S.probe (S.project (DS.translate x z)) →
        x ∈ closedBall 0 (s.band j)) →
      ∀ {v : Amp}, Amplitude v →
      ∀ {ρ : ℝ}, (∀ k, ρ < ‖k‖ → v k = 0) →
      (∀ i k, ‖k‖ ≤ 4 * ρ → S.probe i k = 0) →
      ∀ᶠ τ in 𝓝 (0 : ℝ),
        let u (x : Space3) := DS.translate x (z + τ • v)
        let w (x : Space3) := label S.modes (u x)
        let power (x : Space3) := regularEnergyProbePower S.probe (u x)
        (∀ x : Space3, power x ^ 2 * B (w x) = power x ^ 2 * Q (S.project (u x))) ∧
        (∀ x ∉ closedBall (0 : Space3) (s.band j), B (w x) = 0 ∧ Q (S.project (u x)) = 0) := by
  intro U V Q hAgree hZero γ f z hz hExterior v hv ρ hLow hProbe
  have hCont : ContinuousAt (fun τ : ℝ => |τ| * normAmp v) (0 : ℝ) :=
    (continuous_abs.mul continuous_const).continuousAt
  have hNear := hCont.eventually_lt_const (show |(0 : ℝ)| * normAmp v < min a b by
    simpa only [abs_zero, zero_mul] using lt_min ha hb)
  filter_upwards [hNear] with τ hτ
  exact regularEnergyCompact_weighted_retained_ray_of_budget
    S hInstalled F B hz hv hLow hProbe hAgree hZero
    (fun x hx => ⟨hExterior x hx, subset_closure ⟨γ, f, x, rfl⟩⟩) τ hτ.le

end QG.Scalar.Fields
