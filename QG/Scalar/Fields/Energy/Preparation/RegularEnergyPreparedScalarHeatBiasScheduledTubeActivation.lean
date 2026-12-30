import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoverage
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps

/-! The literal reference and fitted labels on the entire activation slab. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeCoefficientPlacedCover
  NativeMeshInputSymbol NativePlaneLocality NativeFractionFit
open QG.Scalar.Integration (ScheduleInputs)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

/-- A radius and a relative date from one actual activation slab at this dyad. -/
abbrev regularHeatScheduledTubeActivationIndex (s : Schedule) (R₀ : ℝ) (j : ℕ) :=
  {p : ℝ × Bool × ℝ // R₀ ≤ p.1 ∧ active p.1 j ∧ p.2.2 ∈ Icc 0 (2 * activation s p.1 / p.1)}

/-- The untranslated reference at the same dyad, physical radius and date. -/
def regularHeatScheduledTubeReference {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {s : Schedule} {R₀ : ℝ} {j : ℕ} (γ : regularHeatScheduledTubeActivationIndex s R₀ j) : Amp :=
  native γ.val.1 j (referencePath a γ.val.2.1 γ.val.2.2)

/-- Both physical paths and every translation, before closure and projection. -/
def regularHeatScheduledTubeRaw {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} {j : ℕ} (P : FittedPath s a) (S : Stage s j) (R₀ : ℝ) :
    Set (MeshSpace S.modes) :=
  {w | ∃ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool) (x : Space3),
    w = label S.modes (DS.translate x (native γ.val.1 j
      (regularHeatScheduledPath (referencePath a) P.z f γ.val.2.1 γ.val.1 γ.val.2.2)))}

/-- The physical occupation cap controls both the translated label norm and the original
undilated amplitudes on all active dates. The closed label set is compact with the same
native Fourier norm cap. -/
theorem regularHeatScheduledTube_paid_caps {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) (S : ∀ j, Stage s j)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (hAmp : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1) :
    ∃ R₀ > (0 : ℝ), ∃ K : ℕ → ℝ, subpower atTop r (fun j => K j + 1) 0 ∧
      ∀ j ≥ s.floor,
        (∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
          let y := toAmp units (regularHeatScheduledPath (referencePath a) P.z f
            γ.val.2.1 γ.val.1 γ.val.2.2)
          Amplitude y ∧ normAmp y ≤ 4 * Real.sqrt (K j)) ∧
        IsCompact (closure (regularHeatScheduledTubeRaw P (S j) R₀)) ∧
        ∀ w ∈ closure (regularHeatScheduledTubeRaw P (S j) R₀), ‖w‖ ≤ Real.sqrt (K j) := by
  obtain ⟨_, _, K, _, _, _, hK, hLate⟩ := launchCentres_paid_physical_caps P hCost hAmp
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hLate
  let R₀ := max 1 R₁
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R₀, hR₀, K, hK, fun j hj => ?_⟩
  have hNorm (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool) :
      let y := toAmp units (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      Amplitude y ∧ γ.val.1 / r j * normAmp y ≤ Real.sqrt (K j) := by
    let y := regularHeatScheduledPath (referencePath a) P.z f γ.val.2.1 γ.val.1 γ.val.2.2
    have hMem : y ∈ launchCentres P γ.val.1 := by
      refine ⟨γ.val.2.1, γ.val.2.2, γ.property.2.2, ?_⟩
      cases f
      · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨_, hy, _, hPay⟩ := hR₁ γ.val.1 ((le_max_right _ _).trans γ.property.1) y hMem
    exact ⟨hy, Real.le_sqrt_of_sq_le (by
      rw [mul_pow]
      exact (hPay j hj (Or.inl γ.property.2.1)).2)⟩
  have hClosed : closure (regularHeatScheduledTubeRaw P (S j) R₀) ⊆
      closedBall (0 : MeshSpace (S j).modes) (Real.sqrt (K j)) := by
    apply closure_minimal _ isClosed_closedBall
    rintro w ⟨γ, f, x, rfl⟩
    obtain ⟨hy, hPay⟩ := hNorm γ f
    have hR := hR₀.trans_le γ.property.1
    have hL := div_pos hR (show 0 < r j by unfold r; positivity)
    refine mem_closedBall_zero_iff.mpr ((label_norm_le _ (amplitude_translated
      (amplitude_native hR j hy) x)).trans ?_)
    rw [normAmp_translate_exact]
    unfold native
    rw [normAmp_smul_real (dilate_valid hL hy) hL.le, normAmp_dilate hL]
    exact hPay
  refine ⟨?_, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hClosed, ?_⟩
  · intro γ f
    obtain ⟨hy, hPay⟩ := hNorm γ f
    refine ⟨hy, ?_⟩
    have hRatio := (active_ratio _ _ γ.property.2.1).1
    have hNon : 0 ≤ normAmp (toAmp units (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)) := by
      rw [← ampLp_norm hy]
      exact norm_nonneg _
    have h := (mul_le_mul_of_nonneg_right hRatio hNon).trans hPay
    linarith
  · exact fun w hw => mem_closedBall_zero_iff.mp (hClosed hw)

/-- Exact active projected labels of both paths enter the half-width
placed neighborhoods by scalar contraction. The resulting closed collar
lies in full coefficient charts of the installed tube. -/
theorem regularHeatScheduledTube_activation_cover {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} {j : ℕ} (P : FittedPath s a) (S : Stage s j) {R₀ H ρ : ℝ}
    (hR₀ : 0 < R₀) (hρ : 0 < ρ)
    (hAmp : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      Amplitude (toAmp units (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)))
    (hMismatch : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      lpNorm (fun k => z k sc - regularHeatScheduledTubeReference a γ k sc) 2 volume < ρ / 4)
    (hBall : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool) (x : Space3),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      S.edge < probePower S.probe (S.project (DS.translate x z)) → x ∈ closedBall 0 H)
    (hMesh : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (x : Space3), x ∈ closedBall 0 H →
      let w := DS.translate x (regularHeatScheduledTubeReference a γ)
      lpNorm (fun k => S.project w k sc - w k sc) 2 volume ≤ ρ / 4)
    (Q : regularHeatScheduledTubeActivationIndex s R₀ j → Coeff S → Prop)
    (hChart : ∀ γ, ∀ p ∈ placedCoefficients S (regularHeatScheduledTubeReference a γ) H ρ,
      amplitude S p ∈ S.tube ∧ Q γ p) :
    let U := closure (regularHeatScheduledTubeRaw P S R₀)
    let V := closure (projectCoefficients S '' {v ∈ U |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S v))})
    let b := ρ / (16 * ((S.modes.d : ℝ) + 1))
    0 < b ∧ ∀ p ∈ cthickening (4 * b) V,
      ∃ γ : regularHeatScheduledTubeActivationIndex s R₀ j, ∃ I : Set (Coeff S),
        IsOpen I ∧ p ∈ I ∧ ∀ q ∈ I, amplitude S q ∈ S.tube ∧ Q γ q := by
  intro U V b
  have hw (γ : regularHeatScheduledTubeActivationIndex s R₀ j) :
      Amplitude (regularHeatScheduledTubeReference a γ) :=
    amplitude_native (hR₀.trans_le γ.property.1) j ((a.ref γ.val.2.1).evolution.lift _).2.2.1
  apply regularHeatScheduledTube_installed_cover S (regularHeatScheduledTubeReference a) hw hρ _ Q hChart
  rintro v ⟨γ, f, x, rfl⟩ hActive
  let z := native γ.val.1 j (regularHeatScheduledPath (referencePath a) P.z f
    γ.val.2.1 γ.val.1 γ.val.2.2)
  have hProject : amplitude S (projectCoefficients S (label S.modes (DS.translate x z))) =
      S.project (DS.translate x z) := rfl
  rw [hProject] at hActive
  have hx := hBall γ f x hActive
  refine ⟨γ, x, hx, ?_⟩
  rw [hProject]
  have hz := amplitude_native (hR₀.trans_le γ.property.1) j (hAmp γ f)
  have hNear := stage_project_translation_error S hz (hw γ) x
  exact hNear.trans_lt (by linarith only [hMismatch γ f, hMesh γ x hx])

end QG.Scalar.Fields
