import QG.Scalar.Geometry.CalibrationNative.NativeStageOverlapRegularity
import QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStageMargins

/-! Fixed-date stage validity on the placed inverse-dilation chart. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open NativeAperture NativePlaneLocality NativeRatioExtension NativeRadialRatio
open NativeProbeRegularity NativeStageDifferentiation
open private scalarSliceEnergy_dilated onBranch_stationary_aux_value_upper
  from QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStageMargins
open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- One order-six inverse-dilated width gives uniform physical ADM and
six-mass sphere margins on all ratios in the active range at a fixed
date. The regular solve is constructed from the selected branch. -/
theorem continuation_selected_radialMargins_of_inverse_overlap
    (A : Canonical.BH.Continuation g J) (t : ℝ) {b : ℝ} (hb : 0 < b)
    {B : ℕ → ℝ} (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 b B (A.solve t)) :
    ∃ ε > (0 : ℝ), ∃ lower > (0 : ℝ), ∀ {L : ℝ}, L ∈ Icc (1 / 4 : ℝ) 4 →
      ∀ {q : Amp}, radialScalar q → ScalarOnly (toEnergy units q) →
        SmoothEnergy (toEnergy units q) →
        let Y := dilatedEnergy L⁻¹ (toEnergy units q)
        SmoothEnergy Y → xNorm 6 (Y - A.y t) < ε →
        let a := dilatedSolve L (A.solve t) (toEnergy units q)
        let ψ := radialFourthRoot a
        regularSolve q a ψ ∧ lower ≤ mass ψ ∧
        IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
        1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ)) := by
  obtain ⟨ε, hε, hSolve⟩ := continuation_selected_radialSolve_of_inverse_overlap A t hb chart
  obtain ⟨d, hd, m, hm, hFloor⟩ := continuation_scalarSliceEnergy_floor A (K := {t}) isCompact_singleton
  obtain ⟨M, hM, hUpper⟩ := onBranch_stationary_aux_value_upper B
  let lower := (m / 4) / (2 * M ^ 7)
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hl : 0 < lower := by dsimp [lower]; positivity
  refine ⟨min ε (min d b), lt_min hε (lt_min hd hb), lower, hl, ?_⟩
  intro L hL q hRad hScalar hSmooth Y hY hNear a ψ
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have ha := hSolve hLp hRad hScalar hSmooth hY (hNear.trans_le (min_le_left _ _))
  have hCap (x : Space3) : ψ ‖x‖ ≤ M := by
    have hNearB := hNear.trans_le ((min_le_right _ _).trans (min_le_right _ _) : _ ≤ b)
    have h := hUpper chart hY hNearB (L⁻¹ • x)
    change 1 + a.1.1 x ≤ M at h
    have hψ := (ha.2.2.1 x).2.1
    change a.1.1 x = ψ ‖x‖ ^ 4 - 1 at hψ
    rw [hψ] at h
    exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hMp.le
      ((by linarith : ψ ‖x‖ ^ 4 ≤ M).trans (le_self_pow₀ hM (by decide : 4 ≠ 0)))
  have hEnergy : m / 4 ≤ scalarSliceEnergy (toEnergy units q) := by
    have hf := hFloor t (mem_singleton t) Y hY
      (hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hdil := scalarSliceEnergy_dilated hLp Y
    rw [show dilatedEnergy L Y = toEnergy units q from dilatedEnergy_inv hLp _] at hdil
    rw [hdil]
    calc
      m / 4 ≤ L * m := by nlinarith only [mul_le_mul_of_nonneg_right hL.1 hm.le]
      _ ≤ L * scalarSliceEnergy Y := mul_le_mul_of_nonneg_left hf hLp.le
  have hMass : lower ≤ mass ψ :=
    (div_le_div_of_nonneg_right hEnergy (by positivity)).trans
      (regularSolve_adm_lower_of_scalarSliceEnergy ha hM hCap)
  exact ⟨ha, hMass, regularSolve_outerSixSphere ha (hl.trans_le hMass)⟩

private theorem nativePlane_onTube_of_ratio {s : Schedule} {j : ℕ}
    (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude (toAmp units y))
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) (hValid : S.valid)
    {d : ℝ} (hCompact : IsCompact (closure (activeCoefficients S (R := R) y v d)))
    {p : Fin n → ℝ} (hp : p ∈ closedBall (0 : Fin n → ℝ) d)
    (hInput : nativePlane R j y v p ∈ S.tube)
    (hProjected : ∀ a, S.edge < projectedPower S (nativePlane R j y v) (p, a) →
      S.project (DS.translate a (nativePlane R j y v p)) ∈ S.tube)
    (hRatio : ∀ c ∈ closure (activeCoefficients S (R := R) y v d),
      ContDiffAt ℝ 0 (ratio S) c) :
    S.onTube (nativePlane R j y v p) := by
  obtain ⟨F, hF, hFEq⟩ := smooth_extension_of_compact (f := ratio S) hCompact 0 hRatio
  let z : (Fin n → ℝ) → Amp := nativePlane R j y v
  let C (a : Space3) := coefficients S (DS.translate a (z p))
  let power (a : Space3) := projectedPower S z (p, a)
  have hPath : Continuous (fun a : Space3 => (p, a)) := continuous_const.prodMk continuous_id
  have hCfull : Continuous (fun a : (Fin n → ℝ) × Space3 =>
      coefficients S (DS.translate a.2 (z a.1))) :=
    (nativeCoefficients_contDiff S (y := y) (v := v) hR hy hv 0).continuous
  have hC : Continuous C := by
    change Continuous ((fun a : (Fin n → ℝ) × Space3 =>
      coefficients S (DS.translate a.2 (z a.1))) ∘ fun a => (p, a))
    exact hCfull.comp hPath
  have hPlane : z = (fun p => QG.Canonical.BH.native R j y +
      ∑ i, p i • QG.Canonical.BH.native R j (toEnergy units (v i))) :=
    funext (nativePlane_eq_affine R j y v)
  have hPower : Continuous power := by
    have h : ContDiff ℝ 0 (projectedPower S z) := by
      rw [hPlane]
      exact affine_projectedPower_contDiff S (amplitude_native hR j hy)
        (fun i => amplitude_native_direction hR j (hv i).1) 0
    exact h.continuous.comp hPath
  have hCont : Continuous (fun a => S.cutoff (power a) / (power a)^2 * F (C a)) :=
    ((cutoff_div_sq_contDiff S 0).continuous.comp hPower).mul (hF.continuous.comp hC)
  have hEq (a : Space3) :
      S.localSymbol (S.project (DS.translate a (z p))) =
      S.cutoff (power a) / (power a)^2 * F (C a) := by
    by_cases hActive : S.edge < power a
    · have hTube := hProjected a hActive
      have hMember : C a ∈ closure (activeCoefficients S (R := R) y v d) :=
        subset_closure ⟨p, hp, a, hActive, rfl⟩
      have hFValue := hFEq hMember
      have hValue : F (C a) = S.six (S.project (DS.translate a (z p))) /
          normalization S.probe S.cutoff (S.project (DS.translate a (z p))) := by
        simpa only [ratio, aperture, C, coefficients_project] using hFValue
      obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
      rw [hValue]
      exact (hLaw _ hTube).2.2.2.2.2.2.2.2
    · have hOff : power a ≤ S.edge := le_of_not_gt hActive
      rw [hValid.1 _ hOff, S.cutoffStep.2.2.2.1 _ hOff, zero_div, zero_mul]
  have hInputAmp := nativePlane_amplitude hR j hy (fun i => (hv i).1) p
  have hLocal : Continuous (fun a => S.localSymbol (S.project (DS.translate a (z p)))) := by
    rw [funext hEq]
    exact hCont
  exact stage_onTube_of_continuous_active_projected S hInputAmp hValid hInput hProjected hLocal

/-- Install one stage family at a fixed selected date, with the native
mesh and probe cutoff preserved at every stage. Each datum selects an
admissible dilation in the fixed active range. Positivity, a uniform
ADM bound and the greatest transverse six-mass sphere give stage
validity on the full placed tube. Every original finite annular germ
then has each prescribed differentiability order on the active tail. -/
theorem continuation_install_placed_radialStages
    (A : Canonical.BH.Continuation g J) (t : ℝ) {b : ℝ} (hb : 0 < b)
    {B : ℕ → ℝ} (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 b B (A.solve t))
    {s : Schedule} (S : ∀ j, Stage s j) {j₁ : ℕ}
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    {N : ℕ} (probe : Fin N → Amp) {e : ℝ} (he : 0 < e)
    (hProbe : ∀ i, Annular (probe i) ∧ scalar (probe i) = probe i ∧ radialScalar (probe i))
    (hPower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * e ≤ probePower probe (L • dilate L (toAmp units (A.y t)))) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hProbe
    ∃ c > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∃ V : ∀ j, Stage s j,
      (∀ j, (V j).project = (S j).project ∧ HEq (V j).probe (T j).probe ∧
        (V j).cutoff = (T j).cutoff ∧ (V j).radialData = (T j).radialData ∧
        (V j).tube = nativePlacedScalarTube A t H (c / s.band j ^ (7 : ℕ))) ∧
      (∀ᶠ j in atTop, (V j).valid) ∧
      ∀ (k n : ℕ) (v : Fin n → Amp), (∀ i, Annular (v i)) →
        ∀ᶠ R in atTop, ∀ j, active R j →
          (∀ᶠ p : Fin n → ℝ in 𝓝 0, (V j).onTube (nativePlane R j (A.y t) v p)) ∧
          ContDiffAt ℝ (↑k + 1) (fun p => (V j).fitted (nativePlane R j (A.y t) v p)) 0 := by
  classical
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hProbe
  have hTProject (j : ℕ) (hj : j ≥ j₁) (z : Amp) (hz : Amplitude z) :
      scalar ((T j).project z) = scalar (nativeRadialPhysicalProject s j z) :=
    hProject j hj z hz
  have hConv (z : Amp) (hz : Amplitude z) :=
    stage_scalar_strong_of_native_action T (j₀ := j₁) hTProject hz
  obtain ⟨d₀, hd₀, H, hH, hRadius⟩ :=
    continuation_uniform_active_projected_radius A t (T 0) T (fun _ _ => rfl) (fun _ => rfl) hConv
  obtain ⟨dP, hdP, lowerP, hLowerP, K, hK, hProbes⟩ :=
    continuation_stage_probe_margins A t (T 0) H hPower
  obtain ⟨ε, hε, lowerA, hLowerA, hMargins⟩ :=
    continuation_selected_radialMargins_of_inverse_overlap A t hb chart
  obtain ⟨c₀, hc₀, hOverlap⟩ := continuation_native_chart_overlap_inverse_power A t S 6
    (d := ε / (2 * 4 ^ (6 : ℕ))) (by positivity) probe he hProbe hPower
  let c := min c₀ dP
  have hc : 0 < c := lt_min hc₀ hdP
  let width (j : ℕ) := c / s.band j ^ (7 : ℕ)
  let Y (q : Amp) (L : ℝ) := dilatedEnergy L⁻¹ (toEnergy units q)
  let admits (q : Amp) (L : ℝ) :=
    L ∈ Icc (1 / 4 : ℝ) 4 ∧ SmoothEnergy (Y q L) ∧ xNorm 6 (Y q L - A.y t) < ε
  let solve (q : Amp) : Aux :=
    if h : ∃ L, admits q L then dilatedSolve h.choose (A.solve t) (toEnergy units q) else 0
  let U (j : ℕ) : Stage s j := { T j with
    tube := nativePlacedScalarTube A t H (width j)
    solve := solve
    conformal := fun q => radialFourthRoot (solve q) }
  let V (j : ℕ) : Stage s j := { U j with
    localSymbol := fun z =>
      let Pz := probePower (T j).probe z
      (T j).cutoff Pz / Pz ^ 2 * ((U j).six z / normalization (T j).probe (T j).cutoff z) }
  have hVProject (j : ℕ) (hj : j ≥ j₁) (z : Amp) (hz : Amplitude z) :
      scalar ((V j).project z) = scalar (nativeRadialPhysicalProject s j z) :=
    hProject j hj z hz
  have hBandPos (j : ℕ) := (s.slow s.band (by simp)).2.2 j
  have hBand : ∀ᶠ j in atTop, 1 ≤ s.band j :=
    (s.slow s.band (by simp)).1.eventually_ge_atTop 1
  have hValid : ∀ᶠ j in atTop, (V j).valid := by
    filter_upwards [hOverlap, hBand] with j hj hBj
    constructor
    · intro z hz
      change probePower (T j).probe z ≤ (T j).edge at hz
      change (T j).cutoff (probePower (T j).probe z) / _ * _ = 0
      rw [(T j).cutoffStep.2.2.2.1 _ hz, zero_div, zero_mul]
    · let lower := min lowerP (min lowerA (1 / 2))
      refine ⟨lower, lt_min hLowerP (lt_min hLowerA (by norm_num)), K, hK, ?_⟩
      intro z hz
      change z ∈ nativePlacedScalarTube A t H (width j) at hz
      obtain ⟨hAmp, L, hL, a, ha, hNear⟩ := hz
      have hWidth : width j ≤ dP :=
        (div_le_self hc.le (one_le_pow₀ hBj)).trans (min_le_right _ _)
      obtain ⟨hSupport, hInt, hMoment, hNorm⟩ :=
        hProbes z hAmp ⟨L, hL, a, ha, hNear.trans_le hWidth⟩
      have hWidth' : width j ≤ c₀ / s.band j ^ (7 : ℕ) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (pow_nonneg (hBandPos j).le _)
      let q := (T j).radialData z
      have hChart := hj L hL z a hAmp (hNear.trans_le hWidth')
      have hY := continuation_inverse_dilated_overlap A t hL hChart.1 hChart.2
      have hAdm : ∃ l, admits q l := ⟨L, hL, hY⟩
      have hChosen : admits q hAdm.choose := hAdm.choose_spec
      have hPhysical := hMargins hChosen.1 (spherical_is_radial _)
        (scalarOnly_spherical_energy _) hChart.1 hChosen.2.1 hChosen.2.2
      have hSolve : solve q = dilatedSolve hAdm.choose (A.solve t) (toEnergy units q) :=
        dite_eq_left hAdm
      change
        Function.support (weight (T j).probe (T j).cutoff z) ⊆ closedBall 0 K ∧
        Integrable (weight (T j).probe (T j).cutoff z) ∧
        Integrable (fun y => weight (T j).probe (T j).cutoff z y • y) ∧
        lower ≤ normalization (T j).probe (T j).cutoff z ∧
        regularSolve q (solve q) (radialFourthRoot (solve q)) ∧
        lower ≤ mass (radialFourthRoot (solve q)) ∧
        IsGreatest (sixSphere (radialFourthRoot (solve q)))
          (sSup (sixSphere (radialFourthRoot (solve q)))) ∧
        lower ≤ deriv (areaRadius (radialFourthRoot (solve q)))
          (sSup (sixSphere (radialFourthRoot (solve q)))) ∧ _ = _
      rw [hSolve]
      exact ⟨hSupport, hInt, hMoment, (min_le_left _ _).trans hNorm, hPhysical.1,
        ((min_le_right _ _).trans (min_le_left _ _)).trans hPhysical.2.1, hPhysical.2.2.1,
        ((min_le_right _ _).trans (min_le_right _ _)).trans hPhysical.2.2.2, rfl⟩
  refine ⟨c, hc, H, hH, V, fun _ => ⟨rfl, HEq.rfl, rfl, rfl, rfl⟩, hValid, ?_⟩
  intro k n v hv
  obtain ⟨εk, hεk, hRatio⟩ :=
    continuation_native_ratio_contDiffAt_of_inverse_overlap A t k hb chart
  obtain ⟨ck, hck, hOverlapk⟩ := continuation_native_chart_overlap_inverse_power A t S 6
    (d := εk / (2 * 4 ^ (6 : ℕ))) (by positivity) probe he hProbe hPower
  obtain ⟨C, _, j₀, hMesh⟩ := continuation_compact_stage_scalar_projection A (I := {t}) isCompact_singleton
    (p := 8) V (by decide) hVProject
  let wk (j : ℕ) (_ : ℝ) := min c ck / s.band j ^ (7 : ℕ)
  have hwk : 0 < min c ck := lt_min hc hck
  have hMesh' := continuation_active_native_mesh_moving_halfWidth A t V (fun _ _ => H)
    wk (p := 8) (q := 7) (C := C) hwk (by decide) (.of_forall fun _ _ _ => le_rfl) (by
      filter_upwards [eventually_ge_atTop j₀, (s.slow s.band (by simp)).1.eventually_ge_atTop H]
        with j hj hBH R hR a ha
      have hNorm : ‖a‖ ≤ H := by simpa only [mem_closedBall, dist_zero_right] using ha
      exact hMesh j hj t (by simp) R hR a (hNorm.trans hBH))
  have hOverlap' := eventually_active_stage_of_eventually
    (hOverlapk.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hRadius' := eventually_active_stage_of_eventually
    (hRadius.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hValid' := eventually_active_stage_of_eventually (hValid.mono fun _ hj _ _ => hj)
  filter_upwards [hMesh', hOverlap', hRadius', hValid'] with R hM hO hRad hV j hR
  let w := QG.Canonical.BH.native R j (A.y t)
  let ρ := wk j R
  let I := placedCoefficients (V j) w H ρ
  have hρ : 0 < ρ := div_pos hwk (pow_pos (hBandPos j) _)
  have hL := active_ratio R j hR
  have hRpos : 0 < R := by
    have hr : 0 < r j := by unfold r; positivity
    linarith [hR.2]
  have hCenter : Amplitude w := (continuation_active_native_fourier A t R j hR).1
  have hB (z : Amp) (hz : Amplitude z)
      (hNear : lpNorm (fun k => z k sc - w k sc) 2 volume < d₀) (a : Space3)
      (ha : (V j).edge < probePower (V j).probe ((V j).project (DS.translate a z))) :
      a ∈ closedBall (0 : Space3) H := by
    have h := hRad j hR z 0 hz (by simpa only [translate_zero_amp, w, QG.Canonical.BH.native] using hNear) a ha
    simpa only [add_zero] using h
  obtain ⟨d, hd, hCompact, hCover⟩ :=
    native_activeCoefficients_placedCover_of_mesh (V j) hRpos (A.lift t).2.2.1 hv hρ hd₀ hB
      (hM j hR)
  have hChart (u : Coeff (V j)) (hu : u ∈ I) :
      amplitude (V j) u ∈ (V j).tube ∧
      xNorm 6 (dilatedEnergy (R / r j)⁻¹ (toEnergy units (NativeRadialRatio.datum (V j) u)) -
        A.y t) < εk := by
    obtain ⟨a, ha, hNear⟩ := hu
    have hAmp := amplitude_valid (V j) u
    have hTube : ρ ≤ width j :=
      div_le_div_of_nonneg_right (min_le_left _ _) (pow_nonneg (hBandPos j).le _)
    have hChartWidth : ρ ≤ ck / s.band j ^ (7 : ℕ) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg (hBandPos j).le _)
    have h := hO j hR (amplitude (V j) u) a hAmp (hNear.trans_le hChartWidth)
    exact ⟨⟨hAmp, R / r j, hL, a, ha, hNear.trans_le hTube⟩,
      (continuation_inverse_dilated_overlap A t hL h.1 h.2).2⟩
  have hProjected (p : Fin n → ℝ) (hp : p ∈ closedBall (0 : Fin n → ℝ) d) (a : Space3)
      (ha : (V j).edge < projectedPower (V j) (nativePlane R j (A.y t) v) (p, a)) :
      (V j).project (DS.translate a (nativePlane R j (A.y t) v p)) ∈ (V j).tube := by
    let u := coefficients (V j) (DS.translate a (nativePlane R j (A.y t) v p))
    have h := (hChart u
      (hCover (subset_closure ⟨p, hp, a, ha, rfl⟩ : u ∈ closure (activeCoefficients (V j)
        (R := R) (A.y t) v d)))).1
    simpa only [u, coefficients_project] using h
  have hRatioAt (u : Coeff (V j)) (hu : u ∈ closure (activeCoefficients (V j)
      (R := R) (A.y t) v d)) : ContDiffAt ℝ (↑k + 1) (ratio (V j)) u :=
    hRatio (V j) (hV j hR) hL (isOpen_placedCoefficients (V j) hCenter H ρ) hChart u (hCover hu)
  have hSource := nativePlane_scalar_L2_germ hRpos j (A.lift t).2.2.1 hv (width j)
    (div_pos hc (pow_pos (hBandPos j) _))
  constructor
  · filter_upwards [hSource, closedBall_mem_nhds (0 : Fin n → ℝ) hd] with p hp hBall
    have hInput : nativePlane R j (A.y t) v p ∈ (V j).tube := by
      refine ⟨hp.1, R / r j, hL, 0, ?_, ?_⟩
      · simpa only [mem_closedBall, dist_self] using hH
      · simpa only [translate_zero_amp, nativePlane_eq_affine, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero, add_zero, QG.Canonical.BH.native] using hp.2
    exact nativePlane_onTube_of_ratio (V j) hRpos (A.lift t).2.2.1 hv (hV j hR) hCompact
      hBall hInput (hProjected p hBall) (fun u hu => (hRatioAt u hu).of_le (by simp))
  · rw [show (↑k + 1 : ℕ∞ω) = ↑(k + 1 : ℕ) by exact_mod_cast rfl]
    exact fitted_contDiffAt_of_ratio (V j) hRpos (A.lift t).2.2.1 hv (hV j hR)
      (k + 1) hd hCompact hProjected (fun u hu => by simpa only [Nat.cast_succ] using hRatioAt u hu)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
