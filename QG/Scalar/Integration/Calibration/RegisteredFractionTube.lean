import QG.Scalar.Fields.Energy.Preparation.RegularFractionSelectDepthSchedule
import QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment

/-! Membership and integrability on all the translated perturbation germs
of the installed fraction. The same collar controls the two continuations. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture
  NativeMeshInputSymbol NativeCoefficientPlacedCover
open NativeFractionFit (launchCentres nativePlane)
open private scalar_L2_triangle from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private launchProbeCost from QG.Scalar.Fields.Energy.Preparation.RegularFractionActivationCollar

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}

/-- One compact extension on the original labels before projection.
All fixed orders use the same function at each dyad. -/
structure RegisteredFractionExtension (P : FittedPath s a) (S : ∀ j, Stage s j) where
  symbol : ∀ j, MeshSpace (S j).modes → ℝ
  price : ℕ → ℕ → ℝ≥0
  smooth : ∀ j, ContDiff ℝ (s.m j) (symbol j)
  support : ∀ j, HasCompactSupport (symbol j)
  bound : ∀ j k, k ≤ s.m j → ∀ w, ‖iteratedFDeriv ℝ k (symbol j) w‖ ≤ price j k
  slow : ∀ k, subpower atTop r (fun j => (price j k : ℝ)) 0
  agrees : ∀ k (v : Fin k → Amp), (∀ i, Annular (v i)) →
    ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
      ∃ b > (0 : ℝ), ∀ p ∈ closedBall (0 : Fin k → ℝ) b, ∀ u : Space3,
        let z := DS.translate u (nativePlane R j y v p)
        symbol j (label (S j).modes z) = (S j).localSymbol ((S j).project z)

variable {P : FittedPath s a} {S : ∀ j, Stage s j}

private theorem integrable_at_label (Z : RegisteredFractionExtension P S)
    (j : ℕ) {z : Amp} (hz : Amplitude z)
    (hEq : ∀ u : Space3, Z.symbol j (label (S j).modes (DS.translate u z)) =
      (S j).localSymbol ((S j).project (DS.translate u z))) :
    Integrable (fun u : Space3 => probePower (S j).probe (DS.translate u z)^2 *
      (S j).localSymbol ((S j).project (DS.translate u z))) := by
  have hL : Continuous (fun u : Space3 => label (S j).modes (DS.translate u z)) := by
    have h := (affine_label_contDiff (S j) hz (v := (Fin.elim0 : Fin 0 → Amp))
      (fun i => i.elim0) 0).continuous.comp
        (show Continuous (fun u : Space3 => ((0 : Fin 0 → ℝ), u)) from
          continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using h
  have hB (w) : ‖Z.symbol j w‖ ≤ (Z.price j 0 : ℝ) := by
    simpa only [norm_iteratedFDeriv_zero] using Z.bound j 0 (Nat.zero_le _) w
  simp_rw [← hEq]
  exact (NativeProbeRegularity.integrable_native_probe_square (S j) hz).mul_bdd
    ((Z.smooth j).continuous.comp hL).aestronglyMeasurable (.of_forall fun u => hB _)

private theorem projected_in_tube (P : FittedPath s a) {R R₀ : ℝ} (hR : 0 < R)
    (hR₀ : R₀ ≤ R) {y : Amp} (hy : y ∈ launchCentres P R)
    (hyA : Amplitude (toAmp units y)) {j : ℕ} (hj : active R j)
    (T : Stage s j) {σ : ℝ} (hσ : 0 < σ)
    (hInside : ∀ w ∈ cthickening σ (closure (regularHeatScheduledTubeRaw P T R₀)),
      let z := amplitude T (projectCoefficients T w)
      T.edge < probePower T.probe z → z ∈ T.tube)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) :
    ∀ᶠ p : Fin n → ℝ in 𝓝 0, ∀ u : Space3,
      let z := T.project (DS.translate u (nativePlane R j y v p))
      T.edge < probePower T.probe z → z ∈ T.tube := by
  let C := (R / r j) * ∑ i, normAmp (v i)
  have hCont : Continuous (fun p : Fin n → ℝ => C * ‖p‖) :=
    continuous_const.mul continuous_norm
  have hSmall : ∀ᶠ p : Fin n → ℝ in 𝓝 0, C * ‖p‖ < σ :=
    hCont.continuousAt (x := (0 : Fin n → ℝ))
      (Iio_mem_nhds (show C * ‖(0 : Fin n → ℝ)‖ < σ by simpa using hσ))
  filter_upwards [hSmall] with p hp u
  let w := label T.modes (DS.translate u (native R j y))
  have hw : w ∈ closure (regularHeatScheduledTubeRaw P T R₀) := by
    apply subset_closure
    obtain ⟨i,t,ht,h⟩ := hy
    let γ : regularHeatScheduledTubeActivationIndex s R₀ j := ⟨(R,i,t), hR₀, hj, ht⟩
    rcases h with rfl | rfl
    · exact ⟨γ,true,u,rfl⟩
    · exact ⟨γ,false,u,rfl⟩
  obtain ⟨L, hL, hAffine⟩ :=
    native_label_linear_norm_le T.modes hR j hyA (fun i => (hv i).1) u
  have hd : dist (label T.modes (DS.translate u (nativePlane R j y v p))) w ≤ σ := by
    change dist (label T.modes (DS.translate u
      (NativePlaneLocality.nativePlane R j y v p))) w ≤ σ
    rw [hAffine, dist_eq_norm]
    change ‖w + L p - w‖ ≤ σ
    rw [add_sub_cancel_left]
    exact (L.le_opNorm p).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans hp.le)
  let z := DS.translate u (nativePlane R j y v p)
  have hLabel : label T.modes z ∈ cthickening σ (closure (regularHeatScheduledTubeRaw P T R₀)) :=
    mem_cthickening_of_dist_le _ _ _ _ hw hd
  have hProject : amplitude T (projectCoefficients T (label T.modes z)) = T.project z := rfl
  simpa only [hProject] using hInside _ hLabel

/-- The installed tubes include the whole perturbation plane near zero
and every translated projection on which the cutoff can contribute. -/
theorem RegisteredFractionExtension.onTube (Z : RegisteredFractionExtension P S)
    {R₁ : ℝ} (hTube : ∀ᶠ j in atTop, (S j).tube =
      regularHeatScheduledTubePlacedAmplitudes a s j R₁ (s.band j) (1 / s.band j ^ (8 : ℕ)))
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)))
    (hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (hMatch : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹)
    (hNorm : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1)
    (hEdge : subpower atTop r (fun j => (S j).edge⁻¹) 0)
    (hProbe : subpower atTop r (fun j => launchProbeCost (S j)) 0)
    (hTail : ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y ∉ closedBall (0 : Space3) (s.band j),
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      probePower (S j).probe ((S j).project (DS.translate y z)) ≤ (S j).edge / 2)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0)
    (n : ℕ) (v : Fin n → Amp) (hv : ∀ i, Annular (v i)) :
    ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
      ∀ᶠ p : Fin n → ℝ in 𝓝 0, (S j).onTube (nativePlane R j y v p) := by
  obtain ⟨R₀, hR₀, σ, hσ, _, hCollar⟩ := regularFraction_scheduled_activation_collar_of_prices
    P S hCost hProj hMatch hNorm hEdge hProbe hTail hRank
  let R₂ := max R₀ R₁
  have hStages := eventually_active_stage_of_eventually
    ((hTube.and hCollar).mono fun _ h _ _ => h)
  filter_upwards [hStages, P.follows false, P.follows true,
    regularHeatScheduledTube_mismatch_eighth P hMatch, Z.agrees n v hv, eventually_ge_atTop R₂]
    with R hLate hF hT hNear hGerm hR₂ y hy j hj
  have hR : 0 < R := hR₀.trans_le ((le_max_left R₀ R₁).trans hR₂)
  have hb := (s.slow s.band (by simp)).2.2 j
  let ρ := 1 / s.band j ^ (8 : ℕ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨hTubeEq, hCover⟩ := hLate j hj
  have hInside : ∀ w ∈ cthickening (σ j) (closure (regularHeatScheduledTubeRaw P (S j) R₂)),
      let z := amplitude (S j) (projectCoefficients (S j) w)
      (S j).edge < probePower (S j).probe z → z ∈ (S j).tube := by
    intro w hw z hz
    let q := projectCoefficients (S j) w
    have hPlace := (hCover R₂ (le_max_left _ _)).2.1
    have hq := hPlace (mem_cthickening_of_dist_le _ _ _ _
      (subset_closure ⟨w, ⟨hw, hz⟩, rfl⟩) (show dist q q ≤ 4 * σ j by
        rw [dist_self]; exact mul_nonneg (by norm_num) (hσ j).le))
    obtain ⟨γ, x, hx, hDist⟩ := mem_iUnion.mp hq
    rw [hTubeEq]
    exact ⟨amplitude_valid (S j) q,
      ⟨γ.val, (le_max_right _ _).trans γ.property.1, γ.property.2⟩, x, hx, hDist⟩
  obtain ⟨b, hb', hEq⟩ := hGerm y hy j hj
  obtain ⟨i, t, ht, hChoice⟩ := hy
  let w := native R j (referencePath a i t)
  have hRef := ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.2.1
  have hw : Amplitude w := NativePlaneLocality.amplitude_native hR j hRef
  have hyA : Amplitude (toAmp units y) := by
    rcases hChoice with rfl | rfl
    · cases i
      · exact (hF t ht).2.1
      · exact (hT t ht).2.1
    · exact hRef
  have hDist : lpNorm (fun k => native R j y k sc - w k sc) 2 volume < ρ / 4 := by
    rcases hChoice with rfl | rfl
    · exact hNear j hj i true t ht
    · exact hNear j hj i false t ht
  have hProjected := projected_in_tube P hR hR₂ (y := y) ⟨i, t, ht, hChoice⟩ hyA
    hj (S j) (hσ j) hInside hv
  filter_upwards [hProjected, closedBall_mem_nhds (0 : Fin n → ℝ) hb',
    NativePlaneLocality.nativePlane_scalar_L2_germ hR j hyA hv (ρ / 4) (by positivity)]
    with p hAll hp hSmall
  let z := nativePlane R j y v p
  refine ⟨?_, hAll, integrable_at_label Z j hSmall.1 (hEq p hp)⟩
  rw [hTubeEq]
  let γ : regularHeatScheduledTubeActivationIndex s R₁ j :=
    ⟨(R,i,t), (le_max_right _ _).trans hR₂, hj, ht⟩
  refine ⟨hSmall.1, γ, 0, by simpa using hb.le, ?_⟩
  rw [translate_zero_amp]
  have hd : lpNorm (fun k => z k sc - native R j y k sc) 2 volume < ρ / 4 := by
    simpa only [z, nativePlane, NativePlaneLocality.nativePlane, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, add_zero] using hSmall.2
  refine (scalar_L2_triangle hSmall.1 (NativePlaneLocality.amplitude_native hR j hyA) hw).trans_lt ?_
  exact (add_lt_add hd hDist).trans (show ρ / 4 + ρ / 4 < ρ by linarith)

end QG.Scalar.Integration
