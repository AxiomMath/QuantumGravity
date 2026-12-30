import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation

/-! The enlarged support used by a single fraction symbol on launch germs. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeCoefficientPlacedCover
  NativeMeshInputSymbol NativePlaneLocality
open private translate_displacement_zero normAmp_scalar_part_le amplitude_translated
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private pair_scalar mesh_pair_translate from QG.Scalar.Geometry.CalibrationNative.NativeAperture

set_option maxHeartbeats 900000

variable {s : Schedule} {j : ℕ}

private def launchProbePower (S : Stage s j) (w : MeshSpace S.modes) : ℝ :=
  probePower S.probe (amplitude S (projectCoefficients S w))

private def launchProbeCost (S : Stage s j) : ℝ :=
  ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2

private theorem launchProbePower_sub_le (S : Stage s j) (w z : MeshSpace S.modes)
    {Q σ : ℝ} (hQ : ‖z‖ ≤ Q) (hσ : dist w z ≤ σ) :
    |launchProbePower S w - launchProbePower S z| ≤ σ * (2 * Q + σ) * launchProbeCost S := by
  let T := regularHeatMeshProjection S
  let v := amplitude S (T w)
  let u := amplitude S (T z)
  have hv : Amplitude v := amplitude_valid S _
  have hu : Amplitude u := amplitude_valid S _
  have hNorm : normAmp u ≤ Q := (regularHeatScheduled_projected_amplitude_le S z).trans hQ
  have hSub : v - u = amplitude S (projectCoefficients S (w - z)) := by
    rw [show projectCoefficients S (w - z) = T w - T z by exact T.map_sub w z]
    simp only [v, u, NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  let D := lpNorm (fun k => v k sc - u k sc) 2 volume
  let B := lpNorm (fun k => u k sc) 2 volume
  have hD : D ≤ σ := by
    change lpNorm (fun k => (v - u) k sc) 2 volume ≤ σ
    rw [← normAmp_scalar_eq_lpNorm (amplitude_sub hv hu)]
    refine (normAmp_scalar_part_le (amplitude_sub hv hu)).trans ?_
    rw [hSub]
    exact (regularHeatScheduled_projected_amplitude_le S (w - z)).trans
      (by simpa only [dist_eq_norm] using hσ)
  have hB : B ≤ Q := by
    change lpNorm (fun k => u k sc) 2 volume ≤ Q
    rw [← normAmp_scalar_eq_lpNorm hu]
    exact (normAmp_scalar_part_le hu).trans hNorm
  have hD₀ : 0 ≤ D := lpNorm_nonneg
  have hB₀ : 0 ≤ B := lpNorm_nonneg
  have h := stage_probePower_sub_bound S hv hu (0 : Space3)
  rw [translate_displacement_zero, translate_displacement_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact mul_le_mul hD (by linarith only [hB, hD]) (by positivity) (hD₀.trans hD)

/-- The compact enlargement admits perturbed labels activated on a boundary
of the strict probe gate. A strict exterior gap and the Fourier placement
margin pay the same coefficient charts after enlargement. Each
coefficient in the closed collar retains a nearby projected label
from an actual launch date, with its translation still in the ball. -/
theorem regularFraction_activation_collar {J : ℝ} {A : QG.Canonical.BH.Pair J}
    (P : FittedPath s A) (S : Stage s j) {R₀ H Q e σ a ρ : ℝ}
    (hR₀ : 0 < R₀) (hσ : 0 < σ) (ha : 0 < a)
    (hMargin : ρ / 2 + (4 * a + σ + a) * (S.modes.d : ℝ) ≤ ρ)
    (hGap : e + σ * (2 * Q + σ) * launchProbeCost S ≤ S.edge)
    (hAmp : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      Amplitude (toAmp units (regularHeatScheduledPath (referencePath A) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)))
    (hMismatch : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool),
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath A) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      lpNorm (fun k => z k sc - regularHeatScheduledTubeReference A γ k sc) 2 volume < ρ / 4)
    (hMesh : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (x : Space3), x ∈ closedBall 0 H →
      let z := DS.translate x (regularHeatScheduledTubeReference A γ)
      lpNorm (fun k => S.project z k sc - z k sc) 2 volume ≤ ρ / 4)
    (hTail : ∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool) (x : Space3),
      x ∉ closedBall 0 H →
      let z := native γ.val.1 j (regularHeatScheduledPath (referencePath A) P.z f
        γ.val.2.1 γ.val.1 γ.val.2.2)
      probePower S.probe (S.project (DS.translate x z)) ≤ e)
    (hNorm : ∀ w ∈ regularHeatScheduledTubeRaw P S R₀, ‖w‖ ≤ Q) :
    let U := cthickening σ (closure (regularHeatScheduledTubeRaw P S R₀))
    let V := closure (projectCoefficients S '' {w ∈ U | S.edge < launchProbePower S w})
    IsCompact U ∧
      cthickening (4 * a) V ⊆ (⋃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        placedCoefficients S (regularHeatScheduledTubeReference A γ) H ρ) ∧
      ∀ p ∈ cthickening (4 * a) V,
        ∃ (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool)
          (x : Space3), x ∈ closedBall (0 : Space3) H ∧
          let z := native γ.val.1 j (regularHeatScheduledPath (referencePath A) P.z f
            γ.val.2.1 γ.val.1 γ.val.2.2)
          dist p (projectCoefficients S (label S.modes (DS.translate x z))) < 4 * a + σ + a := by
  intro U V
  let Y := regularHeatScheduledTubeReference A (s := s) (R₀ := R₀) (j := j)
  let z (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (f : Bool) :=
    native γ.val.1 j (regularHeatScheduledPath (referencePath A) P.z f
      γ.val.2.1 γ.val.1 γ.val.2.2)
  let G : Set (MeshSpace S.modes) := {w | ∃ γ f x, x ∈ closedBall (0 : Space3) H ∧
    w = label S.modes (DS.translate x (z γ f))}
  let F : Set (MeshSpace S.modes) := {w | ∃ γ f x, x ∉ closedBall (0 : Space3) H ∧
    w = label S.modes (DS.translate x (z γ f))}
  let K := closure (regularHeatScheduledTubeRaw P S R₀)
  have hSplit : regularHeatScheduledTubeRaw P S R₀ = G ∪ F := by
    ext w
    constructor
    · rintro ⟨γ, f, x, rfl⟩
      by_cases hx : x ∈ closedBall (0 : Space3) H
      · exact Or.inl ⟨γ, f, x, hx, rfl⟩
      · exact Or.inr ⟨γ, f, x, hx, rfl⟩
    · rintro (⟨γ, f, x, _, rfl⟩ | ⟨γ, f, x, _, rfl⟩) <;> exact ⟨γ, f, x, rfl⟩
  have hKQ : K ⊆ closedBall (0 : MeshSpace S.modes) Q :=
    closure_minimal (fun w hw => mem_closedBall_zero_iff.mpr (hNorm w hw)) isClosed_closedBall
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hKQ
  have hY (γ : regularHeatScheduledTubeActivationIndex s R₀ j) : Amplitude (Y γ) :=
    amplitude_native (hR₀.trans_le γ.property.1) j ((A.ref γ.val.2.1).evolution.lift _).2.2.1
  have hGPlaced (p : Coeff S) (hp : p ∈ projectCoefficients S '' G) :
      ∃ y ∈ range Y, p ∈ placedCoefficients S y H (ρ / 2) := by
    rcases hp with ⟨_, ⟨γ, f, x, hx, rfl⟩, rfl⟩
    refine ⟨Y γ, mem_range_self γ, x, hx, ?_⟩
    change lpNorm (fun k => S.project (DS.translate x (z γ f)) k sc -
      DS.translate x (Y γ) k sc) 2 volume < ρ / 2
    have hz := amplitude_native (hR₀.trans_le γ.property.1) j (hAmp γ f)
    have hPrice := stage_project_translation_error S hz (hY γ) x
    exact hPrice.trans_lt (by linarith only [hMismatch γ f, hMesh γ x hx])
  have hF : closure F ⊆ {w | launchProbePower S w ≤ e} := by
    have hAt (i : Fin S.count) (p : Coeff S) :
        pairAmp (S.probe i) (scalar (amplitude S p)) =
          ∑ l, p l * pairAmp (S.probe i) (S.modes.b l) := by
      rw [pair_scalar (S.probes i).2]
      simpa only [translate_displacement_zero] using mesh_pair_translate S (S.probes i).1.1 p 0
    have hCont : Continuous (launchProbePower S) := by
      unfold launchProbePower probePower
      simp only [hAt]
      refine continuous_finsetSum _ fun i _ => Continuous.pow (Continuous.norm
        (continuous_finsetSum _ fun l _ => ?_)) _
      exact ((continuous_apply l).comp (projectCoefficients_contDiff S 0).continuous).mul continuous_const
    apply closure_minimal _ (isClosed_Iic.preimage hCont)
    rintro _ ⟨γ, f, x, hx, rfl⟩
    exact hTail γ f x hx
  let W := closure (projectCoefficients S '' G)
  have hV : V ⊆ cthickening σ W := by
    apply closure_minimal _ isClosed_cthickening
    rintro _ ⟨w, ⟨hw, hActive⟩, rfl⟩
    change w ∈ cthickening σ K at hw
    rw [hK.cthickening_eq_biUnion_closedBall hσ.le] at hw
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.mp hw
    have hwv' := mem_closedBall.mp hwv
    have hvQ := mem_closedBall_zero_iff.mp (hKQ hv)
    have hvGF : v ∈ closure G ∪ closure F := by simpa only [K, hSplit, closure_union] using hv
    have hvG : v ∈ closure G := by
      rcases hvGF with hvG | hvF
      · exact hvG
      have hOsc := launchProbePower_sub_le S w v hvQ hwv'
      have hLow : launchProbePower S v ≤ e := hF hvF
      have hUpper : launchProbePower S w ≤ launchProbePower S v +
          σ * (2 * Q + σ) * launchProbeCost S := by
        have hDiff := (le_abs_self _).trans hOsc
        linarith only [hDiff]
      exact ((not_le_of_gt hActive) (hUpper.trans ((add_le_add_left hLow _).trans hGap))).elim
    have hvW : projectCoefficients S v ∈ W :=
      image_closure_subset_closure_image (projectCoefficients_contDiff S 0).continuous
        (mem_image_of_mem _ hvG)
    have hDist : dist (projectCoefficients S w) (projectCoefficients S v) ≤ σ := by
      let T := regularHeatMeshProjection S
      change dist (T w) (T v) ≤ σ
      rw [dist_eq_norm, ← T.map_sub]
      exact ((T.le_opNorm (w - v)).trans (mul_le_of_le_one_left (norm_nonneg _)
        (regularHeatMeshProjection_norm_le_one S))).trans (by simpa only [dist_eq_norm] using hwv')
    exact mem_cthickening_of_dist_le _ _ _ _ hvW hDist
  have hCollar : cthickening (4 * a) V ⊆ thickening (4 * a + σ + a)
      (projectCoefficients S '' G) := by
    have hEnlarged : cthickening (4 * a) V ⊆ cthickening (4 * a + σ) W :=
      (cthickening_subset_of_subset (4 * a) hV).trans
        (cthickening_cthickening_subset (by positivity) hσ.le W)
    rw [show thickening (4 * a + σ + a) (projectCoefficients S '' G) =
      thickening (4 * a + σ + a) W from thickening_closure.symm]
    exact hEnlarged.trans (cthickening_subset_thickening' (by positivity) (by linarith) W)
  refine ⟨hK.cthickening, ?_, ?_⟩
  · intro p hp
    have hCover := regularHeatScheduled_thickening_placed S
      (Y := range Y) (fun _ ⟨γ, hγ⟩ => hγ ▸ hY γ)
      (H := H) (η := ρ / 2) (ρ := ρ) (a := (4 * a + σ + a) / 4)
      (by simpa only [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hMargin) hGPlaced
    obtain ⟨y, ⟨γ, rfl⟩, hpγ⟩ := mem_iUnion₂.mp
      (hCover (by simpa only [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hCollar hp))
    exact mem_iUnion.mpr ⟨γ, hpγ⟩
  · intro p hp
    obtain ⟨_, ⟨_, ⟨γ, f, x, hx, rfl⟩, rfl⟩, hp⟩ := mem_thickening_iff.mp (hCollar hp)
    exact ⟨γ, f, x, hx, hp⟩

end QG.Scalar.Fields
