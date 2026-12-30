import QG.Scalar.Geometry.CalibrationNative.NativeRatioExtension
import QG.Scalar.Geometry.Radial.Mesh.RadialCommonStageAperture
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedStrongStage

/-! Open placed coefficient neighborhoods of the actual active native germ. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Geometry QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open NativeAperture NativePlaneLocality NativeStageDifferentiation NativeRatioExtension
open Dirichlet (continuation_selected_scalar_phaseSix_lift continuationCentre_phaseSix_radial_scalar_slots)

open private amplitude_translated scalar_L2_eq_dist from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
open private partialD_dilation from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private regularSolve_of_scalar_fields from QG.Scalar.Geometry.Radial.Evolution.RadialSolve
open private conformal_momentum_limit_of_derivative_end from QG.Scalar.Geometry.Radial.Evolution.RadialContinuation

variable {s : Schedule} {j : ℕ}

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- Coefficients whose original finite-mesh amplitudes lie within the
scalar Fourier Lebesgue L² radius of a bounded translate of one reference. -/
def placedCoefficients (S : Stage s j) (w : Amp) (H ρ : ℝ) : Set (Coeff S) :=
  {c | ∃ a ∈ closedBall (0 : Space3) H,
    lpNorm (fun k => amplitude S c k sc - DS.translate a w k sc) 2 volume < ρ}

private theorem coefficientScalar_continuous (S : Stage s j) :
    Continuous (fun c => ampLp (scalar (amplitude S c))) := by
  let M : NNReal := ⟨∑ i, lpNorm (fun k => S.modes.b i k sc) 2 volume,
    Finset.sum_nonneg (fun _ _ => lpNorm_nonneg)⟩
  apply (show LipschitzWith M (fun c => ampLp (scalar (amplitude S c))) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro c d
  rw [scalar_L2_eq_dist (amplitude_valid S c) (amplitude_valid S d), dist_eq_norm]
  exact (scalar_L2_le S c d).trans_eq (mul_comm _ _)

/-- Strict placement gives an open condition on the full finite mesh. -/
theorem isOpen_placedCoefficients (S : Stage s j) {w : Amp} (hw : Amplitude w) (H ρ : ℝ) :
    IsOpen (placedCoefficients S w H ρ) := by
  have hEq : placedCoefficients S w H ρ =
      ⋃ a ∈ closedBall (0 : Space3) H,
        (fun c => ampLp (scalar (amplitude S c))) ⁻¹' ball (ampLp (scalar (DS.translate a w))) ρ := by
    ext c
    simp only [placedCoefficients, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_ball, exists_prop]
    exact exists_congr (fun a => and_congr_right (fun _ => by
      rw [scalar_L2_eq_dist (amplitude_valid S c) (amplitude_translated hw a)]))
  rw [hEq]
  exact isOpen_biUnion (fun _ _ => isOpen_ball.preimage (coefficientScalar_continuous S))

/-- A closed placement margin below the open tube width survives passage
to the closure of the active coefficients. The active translation is
retained as the placement witness at every limit. -/
theorem activeCoefficients_placedCover (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i))
    {w : Amp} (hw : Amplitude w) {d H η ρ : ℝ} (hMargin : η < ρ)
    (hActive : ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a : Space3,
      S.edge < projectedPower S (nativePlane R j y v) (p,a) →
      a ∈ closedBall (0 : Space3) H ∧
        lpNorm (fun k => S.project (DS.translate a (nativePlane R j y v p)) k sc -
          DS.translate a w k sc) 2 volume ≤ η) :
    IsCompact (closure (activeCoefficients S (R := R) y v d)) ∧
      closure (activeCoefficients S (R := R) y v d) ⊆ placedCoefficients S w H ρ := by
  let C (p : (Fin n → ℝ) × Space3) := coefficients S (DS.translate p.2 (nativePlane R j y v p.1))
  have hC : Continuous C := (nativeCoefficients_contDiff S hR hy hv 0).continuous
  let D (p : (Fin n → ℝ) × Space3) :=
    dist (ampLp (scalar (amplitude S (C p)))) (ampLp (scalar (DS.translate p.2 w)))
  have hTranslate : Continuous (fun a : Space3 => ampLp (scalar (DS.translate a w))) := by
    simpa only [scalar_translate] using ampLp_translate_continuous (amplitude_scalar_part hw)
  have hD : Continuous D :=
    ((coefficientScalar_continuous S).comp hC).dist (hTranslate.comp continuous_snd)
  let K := (closedBall (0 : Fin n → ℝ) d ×ˢ closedBall (0 : Space3) H) ∩ D ⁻¹' Iic η
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_Iic.preimage hD)
  have hImage : IsCompact (C '' K) := hK.image hC
  have hClosure : closure (activeCoefficients S (R := R) y v d) ⊆ C '' K := by
    apply closure_minimal _ hImage.isClosed
    rintro c ⟨p, hp, a, ha, rfl⟩
    obtain ⟨hBall, hBound⟩ := hActive p hp a ha
    refine ⟨(p,a), ⟨⟨hp,hBall⟩,?_⟩, rfl⟩
    change D (p,a) ≤ η
    rw [show D (p,a) = lpNorm (fun k =>
      S.project (DS.translate a (nativePlane R j y v p)) k sc - DS.translate a w k sc)
      2 volume by
        simpa only [D, C, coefficients_project] using
          scalar_L2_eq_dist (amplitude_valid S (C (p,a))) (amplitude_translated hw a)]
    exact hBound
  refine ⟨hImage.of_isClosed_subset isClosed_closure hClosure, ?_⟩
  intro c hc
  obtain ⟨p, hp, rfl⟩ := hClosure hc
  refine ⟨p.2, hp.1.2, ?_⟩
  rw [← scalar_L2_eq_dist (amplitude_valid S (C p)) (amplitude_translated hw p.2)]
  exact (show D p ≤ η from hp.2).trans_lt hMargin

/-- The actual mesh projection is a scalar contraction. If its error on
the bounded reference orbit is at most half the tube width, shrinking
only the original finite germ gives a closed margin of three quarters
of that width for all active projected outputs. -/
theorem native_activeCoefficients_placedCover_of_mesh (S : Stage s j) {R : ℝ}
    (hR : 0 < R) {y : Amp} (hy : Amplitude (toAmp units y)) {n : ℕ}
    {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) {H ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hBound : ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - native R j y k sc) 2 volume < δ →
      ∀ a, S.edge < probePower S.probe (S.project (DS.translate a z)) →
        a ∈ closedBall (0 : Space3) H)
    (hMesh : ∀ a ∈ closedBall (0 : Space3) H,
      lpNorm (fun k => S.project (DS.translate a (native R j y)) k sc -
        DS.translate a (native R j y) k sc) 2 volume ≤ ρ / 2) :
    ∃ d > (0 : ℝ), IsCompact (closure (activeCoefficients S (R := R) y v d)) ∧
      closure (activeCoefficients S (R := R) y v d) ⊆
        placedCoefficients S (native R j y) H ρ := by
  have hw := amplitude_native hR j hy
  have hε : 0 < min δ (ρ / 4) := lt_min hδ (by positivity)
  obtain ⟨d, hd, hdNear⟩ := eventually_nhds_iff_ball.mp
    (nativePlane_scalar_L2_germ hR j hy hv _ hε)
  refine ⟨d / 2, half_pos hd, ?_⟩
  apply activeCoefficients_placedCover S hR hy hv hw (η := 3 * ρ / 4) (by linarith)
  intro p hp a ha
  have hp' := hdNear p (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (half_lt_self hd)))
  have hNear : lpNorm (fun k => nativePlane R j y v p k sc - native R j y k sc) 2 volume <
      min δ (ρ / 4) := by
    simpa only [nativePlane_eq_affine, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      using hp'.2
  have hBall := hBound _ hp'.1 (hNear.trans_le (min_le_left _ _)) a ha
  refine ⟨hBall, (stage_project_translation_error S hp'.1 hw a).trans ?_⟩
  have hInput := hNear.trans_le (min_le_right _ _)
  linarith only [hInput, hMesh a hBall]

variable {P : ScalarModel.BH.Shape} {Δ J : ℝ} {g : ScalarModel.BH.Geometry P Δ}

/-- On the native scalar mesh with the given fixed probes, the bounded
relative translations and inverse-band chart overlap supply the actual
open coefficient neighborhood. The order-eight mesh estimate pays half
of the order-seven Fourier width on a common active tail. Each local
chart uses its stage's own scale `R / r j` and the same selected date. -/
theorem continuation_native_activeCoefficients_placedCover
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) (S : ∀ j, Stage s j) {j₁ : ℕ}
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    {b : ℝ} (hb : 0 < b) {N : ℕ} (probe : Fin N → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (probe i) ∧ scalar (probe i) = probe i ∧ radialScalar (probe i))
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * e ≤ probePower probe (L • dilate L (toAmp units (A.y t)))) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hp
    ∃ c > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ (n : ℕ) (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ j, active R j →
      let w := native R j (A.y t)
      let ρ := c / s.band j ^ (7 : ℕ)
      let I := placedCoefficients (T j) w H ρ
      ∃ d > (0 : ℝ), IsOpen I ∧ IsCompact (closure (activeCoefficients (T j) (R := R) (A.y t) v d)) ∧
        closure (activeCoefficients (T j) (R := R) (A.y t) v d) ⊆ I ∧
        ∀ u ∈ I,
          amplitude (T j) u ∈ nativePlacedScalarTube A t H ρ ∧
          let Y := dilatedEnergy (R / r j)⁻¹
            (toEnergy units ((T j).radialData (amplitude (T j) u)))
          SmoothEnergy Y ∧ xNorm 6 (Y - A.y t) < b := by
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hp
  have hTProject (j : ℕ) (hj : j ≥ j₁) (z : Amp) (hz : Amplitude z) :
      scalar ((T j).project z) = scalar (nativeRadialPhysicalProject s j z) :=
    hProject j hj z hz
  have hConv (z : Amp) (hz : Amplitude z) :=
    stage_scalar_strong_of_native_action T (j₀ := j₁) hTProject hz
  obtain ⟨δ, hδ, H, hH, hRadius⟩ :=
    continuation_uniform_active_projected_radius A t (T 0) T (fun _ _ => rfl) (fun _ => rfl) hConv
  obtain ⟨c, hc, hOverlap⟩ := continuation_native_chart_overlap_inverse_power A t S 6
    (d := b / (2 * 4 ^ (6 : ℕ))) (by positivity) probe he hp hpower
  obtain ⟨C, _, j₀, hMesh⟩ :=
    continuation_compact_stage_scalar_projection A (I := {t}) isCompact_singleton
      (p := 8) T (by decide) hTProject
  let width (j : ℕ) (_ : ℝ) := c / s.band j ^ (7 : ℕ)
  have hMesh' := continuation_active_native_mesh_moving_halfWidth A t T
    (fun _ _ => H) width (p := 8) (q := 7) (C := C) hc (by decide)
    (.of_forall fun _ _ _ => le_rfl) (by
      filter_upwards [eventually_ge_atTop j₀, (s.slow s.band (by simp)).1.eventually_ge_atTop H]
        with j hj hBH R hR a ha
      have hNorm : ‖a‖ ≤ H := by simpa only [mem_closedBall, dist_zero_right] using ha
      exact hMesh j hj t (by simp) R hR a (hNorm.trans hBH))
  have hOverlap' := eventually_active_stage_of_eventually
    (hOverlap.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hRadius' := eventually_active_stage_of_eventually
    (hRadius.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  refine ⟨c,hc,H,hH,fun n v hv => ?_⟩
  filter_upwards [hMesh', hOverlap', hRadius'] with R hM hO hRad j hR
  let w := native R j (A.y t)
  let ρ := width j R
  have hρ : 0 < ρ := div_pos hc (pow_pos ((s.slow s.band (by simp)).2.2 j) _)
  have hL := active_ratio R j hR
  have hRpos : 0 < R := by
    have hr : 0 < r j := by unfold r; positivity
    linarith [hR.2]
  have hCenter : Amplitude w := (continuation_active_native_fourier A t R j hR).1
  have hB (z : Amp) (hz : Amplitude z)
      (hNear : lpNorm (fun k => z k sc - w k sc) 2 volume < δ) (a : Space3)
      (ha : (T j).edge < probePower (T j).probe ((T j).project (DS.translate a z))) :
      a ∈ closedBall (0 : Space3) H := by
    have h := hRad j hR z 0 hz (by simpa only [translate_zero_amp, w, native] using hNear) a ha
    simpa only [add_zero] using h
  obtain ⟨d, hd, hCompact, hCover⟩ :=
    native_activeCoefficients_placedCover_of_mesh (T j) hRpos
      (A.lift t).2.2.1 hv hρ hδ hB (hM j hR)
  refine ⟨d,hd,isOpen_placedCoefficients (T j) hCenter H ρ,hCompact,hCover,fun u hu => ?_⟩
  obtain ⟨a, ha, hNear⟩ := hu
  have hAmp := amplitude_valid (T j) u
  refine ⟨⟨hAmp, R / r j, hL, a, ha, hNear⟩,?_⟩
  exact continuation_inverse_dilated_overlap A t hL
    (hO j hR _ a hAmp hNear).1 (hO j hR _ a hAmp hNear).2

/-- The inverse-dilated physical chart inclusion is enough to construct
the selected regular radial solve. The strong scalar graph gives
radiality, and the selected stationary chart supplies the derivative end. -/
theorem continuation_selected_radialSolve_of_inverse_overlap
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {b : ℝ} (hb : 0 < b) {C : ℕ → ℝ}
    (chart : onBranch (A.y t) (A.a t) 6 b C (A.solve t)) :
    ∃ ε > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {q : Amp},
      radialScalar q → ScalarOnly (toEnergy units q) → SmoothEnergy (toEnergy units q) →
      let Y := dilatedEnergy L⁻¹ (toEnergy units q)
      SmoothEnergy Y → xNorm 6 (Y - A.y t) < ε →
      let a := dilatedSolve L (A.solve t) (toEnergy units q)
      regularSolve q a (radialFourthRoot a) := by
  obtain ⟨_,_,B,hB⟩ := A.stationary {t} isCompact_singleton 6
  have hInv := (hB t (mem_singleton t)).2.2.1
  obtain ⟨d,hd,hRadial⟩ := continuationCentre_phaseSix_radial_scalar_slots A t hInv
  obtain ⟨ε,hε,hεb,hLift⟩ := continuation_selected_scalar_phaseSix_lift A t hb chart hd
  refine ⟨ε,hε,?_⟩
  intro L hL q hq hS hSmooth Y hY hNear a
  have hLi := inv_pos.mpr hL
  have hYS : ScalarOnly Y := dilatedEnergy_scalarOnly hLi.ne' hS
  obtain ⟨v,hBall,hRep⟩ := hLift Y hY hYS hNear
  have hNear' : xNorm 6 (Y - A.y t) < b := hNear.trans_le hεb
  have hStat := (chart.2 _ hY hNear').1
  have hPos (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      position Y sc (U x) = position Y sc x := by
    simp only [Y,dilatedEnergy_position hLi,← map_smul]
    exact (radial_scalar_fields hq U (L⁻¹⁻¹ • x)).1
  have hVel (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      velocity Y sc (U x) = velocity Y sc x := by
    simp only [Y,dilatedEnergy_velocity hLi,← map_smul]
    exact congrArg (L⁻¹⁻¹ * ·) (radial_scalar_fields hq U (L⁻¹⁻¹ • x)).2
  have hCoord : coordinates 6 (A.y t) + (coordinates 6 Y - coordinates 6 (A.y t)) =
      coordinates 6 Y := by abel
  have hSpheres := hRadial hBall hY hYS hCoord hRep hStat hPos hVel
  have haRadial (x x' : Space3) (hh : ‖x‖ = ‖x'‖) : a.1.1 x = a.1.1 x' :=
    (hSpheres (L⁻¹ • x) (L⁻¹ • x') (by rw [norm_smul,norm_smul,hh])).1
  have ha := dilatedSolve_stationary hL chart hY hNear'
  have hConf := stationary_radialFourthRoot ha hS haRadial
  have hNon (x : Space3) : 0 ≤ radialFourthRoot a ‖x‖ := radialFourthRoot_nonneg a _
  have hEnd (i k : Axis) : Tendsto (partialD (a.1.2 i) k) (Bornology.cobounded Space3) (𝓝 0) := by
    have h := onBranch_partialD_tendsto_cobounded chart hY hNear' (false,some i) k
    have hScale : Tendsto (fun x : Space3 => L⁻¹ • x) (Bornology.cobounded Space3)
        (Bornology.cobounded Space3) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.smulOfNeZero (α := Space3) L⁻¹ hLi.ne').isClosedEmbedding.tendsto_cocompact
    change Tendsto (partialD (fun x => (A.solve t Y).1.2 i (L⁻¹ • x)) k) _ _
    rw [partialD_dilation]
    simpa only [mul_zero, Function.comp_apply, auxiliarySlot] using (h.comp hScale).const_mul L⁻¹
  exact regularSolve_of_scalar_fields hSmooth ha hS hConf hNon
    (fun U x => (radial_scalar_fields hq U x).1) (fun U x => (radial_scalar_fields hq U x).2)
    (conformal_momentum_limit_of_derivative_end ha hS hConf hNon hEnd)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
