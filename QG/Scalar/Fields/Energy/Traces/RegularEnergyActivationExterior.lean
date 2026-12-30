import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthExterior
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeEnergy
import QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy

/-! The projected exterior probe on the literal mesh is controlled by the
Fourier energy discrepancy, even before an ordinary-amplitude comparison. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativePlaneLocality
open private amplitude_translated normAmp_translate_exact normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private normAmp_toEnergy_native from QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeEnergy
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open private lowEnergy_project_affine native_affine from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy

set_option maxHeartbeats 1300000

private theorem activationExterior_high_split {u : Amp} {a : ℝ} (ha : 0 < a) :
    let w := ({k : Space3 | a ≤ ‖k‖} : Set Space3).indicator
      (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
    u = lowAmplitude a u + weightedAmp (toEnergy units u) w := by
  intro w
  funext k i
  by_cases hk : ‖k‖ < a
  · have hn : ¬ a ≤ ‖k‖ := not_le_of_gt hk
    simp [lowAmplitude, weightedAmp, w, hk, hn]
  · have hka : a ≤ ‖k‖ := le_of_not_gt hk
    have hn : 0 < Real.sqrt (units.hbar * ‖k‖) :=
      Real.sqrt_pos.2 (mul_pos units.quantum (ha.trans_le hka))
    have hmem : k ∈ {k : Space3 | a ≤ ‖k‖} := hka
    have hl : lowAmplitude a u k = 0 := by
      have hm : k ∉ {k : Space3 | ‖k‖ < a} := hk
      exact indicator_of_notMem hm u
    have hw : w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ := indicator_of_mem hmem _
    change u k i = lowAmplitude a u k i + w k • (Real.sqrt (units.hbar * ‖k‖) • u k i)
    rw [hl, hw, Pi.zero_apply, zero_add, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]

/-- A probe above the enlarged low-frequency support reads the exact
projected difference with a translation-independent energy bound. -/
theorem regularEnergyActivationExterior_probe_error {s : Schedule} {j : ℕ}
    (S : Stage s j) {p u : Amp} (hp : Amplitude p) (hu : Amplitude u)
    (he : Amplitude (toEnergy units u)) {a : ℝ} (ha : 0 < a)
    (hOff : ∀ k, ‖k‖ ≤ 4 * a → p k = 0)
    (hMesh : ∀ w, Amplitude w →
      scalar (S.project w) = scalar (nativeRadialPhysicalProject s j w))
    (x : Space3) :
    ‖pairAmp p (scalar (S.project (DS.translate x u)))‖ ≤
      normAmp p * (Real.sqrt (units.hbar * a))⁻¹ * normAmp (toEnergy units u) := by
  let l := lowAmplitude a u
  let w := ({k : Space3 | a ≤ ‖k‖} : Set Space3).indicator
    (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
  let v := weightedAmp (toEnergy units u) w
  let K := (Real.sqrt (units.hbar * a))⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hw : Measurable w :=
    (by fun_prop : Measurable (fun k : Space3 => (Real.sqrt (units.hbar * ‖k‖))⁻¹)).indicator
      (measurableSet_le measurable_const measurable_norm)
  have hwB (k : Space3) : |w k| ≤ K := by
    by_cases hk : a ≤ ‖k‖
    · have hm : k ∈ {k : Space3 | a ≤ ‖k‖} := hk
      rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hm _,
        abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos units.quantum ha))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le))
    · have hm : k ∉ {k : Space3 | a ≤ ‖k‖} := hk
      rw [show w k = 0 from indicator_of_notMem hm _, abs_zero]
      exact hK
  have hv := weighted_amp_of_bound he hw hK hwB
  have hl := lowAmplitude_valid a hu
  have hlT := amplitude_translated hl x
  have hvT := amplitude_translated hv x
  have hSplit : u = l + v := activationExterior_high_split ha
  have hProjectedLow (k : Space3) (hk : 4 * a < ‖k‖) :
      scalar (S.project (DS.translate x l)) k = 0 := by
    rw [hMesh _ hlT]
    have hScreen := nativeRadialMeshCoordinate_project_eq_screen
      (nativeRadialMeshSpeciesCoordinates s j) hlT k
    have hScalarScreen := congrArg (fun v : Component → ℂ => v sc) hScreen
    change (fun i => (scalar (nativeRadialPhysicalProject s j (DS.translate x l))) k i) = 0
    funext i
    cases i with
    | inl ij => simp [scalar]
    | inr t =>
      cases t
      change meshProject (nativeRadialMeshSpeciesCoordinates s j).modes
        (radialMeshGram (nativeRadialMeshSpeciesCoordinates s j).coordinate) (DS.translate x l) k sc = 0
      rw [hScalarScreen]
      have hEach (i : Component) :
          radialMeshScalarOperator (nativeRadialMeshWindows s j)
            (fun p => DS.translate x l p i) k = 0 := by
        exact nativeRadialMeshScalar_zero_above_of_low s j
          (fun p hp => by
            have hn : ¬ ‖p‖ < a := not_lt_of_ge hp.le
            simp [DS.translate, l, lowAmplitude, hn]) hk
      have hFibre : (fun i : Component =>
          radialMeshScalarOperator (nativeRadialMeshWindows s j)
            (fun p => DS.translate x l p i) k) = 0 := funext hEach
      rw [hFibre]
      simp [radialMeshFibreProjection]
  have hLowZero :
      pairAmp p (scalar (S.project (DS.translate x l))) = 0 := by
    rw [pairAmp, ← integral_zero (α := Space3) (μ := volume) (G := ℂ)]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      by_cases hk : ‖k‖ ≤ 4 * a
      · simp [hOff k hk]
      · simp [hProjectedLow k (lt_of_not_ge hk)]
  have hTranslate : DS.translate x u = DS.translate x l + DS.translate x v := by
    rw [hSplit]
    funext k i
    simp [DS.translate, mul_add]
  have hProject : S.project (DS.translate x u) =
      S.project (DS.translate x l) + S.project (DS.translate x v) := by
    rw [hTranslate]
    simpa only [one_smul] using lowEnergy_project_affine S hlT hvT 1
  have hScalar : scalar (S.project (DS.translate x u)) =
      scalar (S.project (DS.translate x l)) + scalar (S.project (DS.translate x v)) := by
    rw [hProject]
    funext k i
    cases i <;> simp [scalar]
  rw [hScalar, pair_add_right
    (amplitude_scalar_part (stage_project_amplitude S _))
    (amplitude_scalar_part (stage_project_amplitude S _)) hp, hLowZero, zero_add]
  have hNorm : normAmp (scalar (S.project (DS.translate x v))) ≤ K * normAmp (toEnergy units u) :=
    (normAmp_scalar_part_le (stage_project_amplitude S _)).trans
      ((S.normControl _ hvT).trans
        ((normAmp_translate_exact v x).le.trans (normAmp_weighted_le he hw hK hwB)))
  simpa only [K, mul_assoc] using
    (pair_bound hp (amplitude_scalar_part (stage_project_amplitude S _))).trans
      (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _))

/-- Apply the retained probe bound to the actual fitted/reference difference. -/
theorem regularEnergyActivationExterior_probe_sub {s : Schedule} {j : ℕ}
    (S : Stage s j) {p z w : Amp} (hp : Amplitude p)
    (hz : Amplitude z) (hw : Amplitude w)
    (he : Amplitude (toEnergy units (z - w))) {a : ℝ} (ha : 0 < a)
    (hOff : ∀ k, ‖k‖ ≤ 4 * a → p k = 0)
    (hMesh : ∀ u, Amplitude u →
      scalar (S.project u) = scalar (nativeRadialPhysicalProject s j u))
    (x : Space3) :
    ‖pairAmp p (scalar (S.project (DS.translate x z))) -
      pairAmp p (scalar (S.project (DS.translate x w)))‖ ≤
      normAmp p * (Real.sqrt (units.hbar * a))⁻¹ * normAmp (toEnergy units (z - w)) := by
  have hSubT : DS.translate x (z - w) = DS.translate x z - DS.translate x w := by
    funext k i
    simp [DS.translate, mul_sub]
  have hSub : S.project (DS.translate x (z - w)) =
      S.project (DS.translate x z) - S.project (DS.translate x w) := by
    rw [hSubT]
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using lowEnergy_project_affine S
      (amplitude_translated hz x) (amplitude_translated hw x) (-1)
  have hScalar : scalar (S.project (DS.translate x (z - w))) =
      scalar (S.project (DS.translate x z)) - scalar (S.project (DS.translate x w)) := by
    rw [hSub]
    funext k i
    cases i <;> simp [scalar]
  have hPZ := amplitude_scalar_part (stage_project_amplitude S (DS.translate x z))
  have hPW := amplitude_scalar_part (stage_project_amplitude S (DS.translate x w))
  have hPair :
      pairAmp p (scalar (S.project (DS.translate x (z - w)))) =
        pairAmp p (scalar (S.project (DS.translate x z))) -
          pairAmp p (scalar (S.project (DS.translate x w))) := by
    rw [hScalar, ← ampLp_inner hp (amplitude_sub hPZ hPW), ampLp_sub hPZ hPW,
      inner_sub_right, ampLp_inner hp hPZ, ampLp_inner hp hPW]
  rw [← hPair]
  exact regularEnergyActivationExterior_probe_error S hp (amplitude_sub hz hw) he ha hOff hMesh x

private theorem activationExterior_probe_clearance {p : Amp} (hp : Annular p) :
    ∃ a > (0 : ℝ), ∀ k, ‖k‖ ≤ 4 * a → p k = 0 := by
  obtain ⟨lo, hi, hlo, _, hSupport⟩ := hp.2.2
  refine ⟨lo / 8, by positivity, fun k hk => hSupport k ?_⟩
  intro h
  linarith [h.1]

/-- The same depth template excludes all projected reads outside the
original bandwidth using the native energy mismatch of the fitted centre. -/
theorem regularEnergyActivationExterior_template_price {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s₀ : Schedule} {j₀ : ℕ} (T : Stage s₀ j₀) :
    ∃ W ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      (hCount : S.count = T.count),
      (∀ q, S.probe q = T.probe (Fin.cast hCount q)) → S.edge = T.edge →
      1 ≤ s.m j → W ≤ s.band j → W ≤ r j →
      (∀ z : Amp, Amplitude z →
        scalar (S.project z) = scalar (nativeRadialPhysicalProject s j z)) →
      ReferenceActivationCost a s 10 j (2 * s.band j) →
      ∀ {R : ℝ}, active R j → ∀ (i : Bool) {z : Amp}, Amplitude z →
      ∀ t ∈ Icc 0 (2 * activation s R / R),
        let w := native R j (referencePath a i t)
        Amplitude (toEnergy units (z - w)) →
        normAmp (toEnergy units (z - w)) ≤ 1 / s.band j →
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        probePower S.probe (S.project (DS.translate y z)) ≤ S.edge / 2 := by
  classical
  choose V hV lo hi hlo hMesh using fun q =>
    regularHeatScheduledTube_probe_native_mesh_price (T.probes q).1 (T.radial q)
  choose D hD hRead using fun q =>
    regularHeatScheduledTube_probe_exterior_of_mesh_price a (T.probes q).1 (T.probes q).2 (hV q)
  choose a₀ ha₀ hOff using fun q => activationExterior_probe_clearance (T.probes q).1
  let C q := normAmp (T.probe q) * (Real.sqrt (units.hbar * a₀ q))⁻¹
  let A q := D q + C q
  let E := (T.count : ℝ) * (∑ q, A q)^2
  let L := ∑ q, max 0 (max (lo q)⁻¹ (hi q))
  let W := L + 2 * E / T.edge
  have hC q : 0 ≤ C q := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hA q : 0 ≤ A q := add_nonneg (hD q) (hC q)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hW : 0 ≤ W := add_nonneg hL (div_nonneg (mul_nonneg (by norm_num) hE) T.edgePositive.le)
  refine ⟨W, hW, ?_⟩
  intro s j S hc hp he hm hBand hR hProj hRef R hActive i z hz t ht w hwE hErr y hy
  have hw : Amplitude w := amplitude_native (active_real_pos hActive) j
    ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.2.1
  let b := s.band j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hEndpoints q : (lo q)⁻¹ ≤ W ∧ hi q ≤ W := by
    have hq : max 0 (max (lo q)⁻¹ (hi q)) ≤ L :=
      Finset.single_le_sum (f := fun l => max 0 (max (lo l)⁻¹ (hi l)))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ q)
    have hLW : L ≤ W := le_add_of_nonneg_right (div_nonneg (by positivity) T.edgePositive.le)
    exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (hq.trans hLW)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (hq.trans hLW))⟩
  have hEach (q : Fin S.count) :
      ‖pairAmp (S.probe q) (scalar (S.project (DS.translate y z)))‖ ≤ (∑ l, A l) / b := by
    let l := Fin.cast hc q
    have hP := hp q
    have hProj' (k : Space3) :
        S.project (T.probe l) k sc = nativeRadialPhysicalProject s j (T.probe l) k sc :=
      congrFun (congrFun (hProj _ (T.probes l).1.1) k) sc
    have hMesh' : lpNorm (fun k => S.project (T.probe l) k sc - (T.probe l) k sc) 2 volume ≤
        V l / b ^ (31 : ℕ) := by
      simpa only [hProj'] using hMesh l s j ((hEndpoints l).2.trans hBand) ((hEndpoints l).1.trans hR) hm
    have href : ‖pairAmp (T.probe l) (scalar (S.project (DS.translate y w)))‖ ≤ D l / b := by
      have h := hRead l S q hP hMesh' hRef hActive i t ht (z := w) hw y hy
      change _ ≤ D l / b + normAmp (T.probe l) *
        lpNorm (fun k => w k sc - w k sc) 2 volume at h
      rw [show (fun k => w k sc - w k sc) = (0 : Space3 → ℂ) from
        funext fun _ => sub_self _, lpNorm_zero, mul_zero, add_zero] at h
      exact h
    have hmismatch := regularEnergyActivationExterior_probe_sub S
      (T.probes l).1.1 hz hw hwE (ha₀ l) (hOff l) hProj y
    rw [hP]
    let Z := pairAmp (T.probe l) (scalar (S.project (DS.translate y z)))
    let Y := pairAmp (T.probe l) (scalar (S.project (DS.translate y w)))
    change ‖Z‖ ≤ _
    calc
      _ ≤ ‖Y‖ + ‖Z - Y‖ := by
        have h := norm_add_le (Z - Y) Y
        rw [sub_add_cancel, add_comm] at h
        exact h
      _ ≤ D l / b + C l * (1 / b) :=
        add_le_add href (hmismatch.trans (mul_le_mul_of_nonneg_left hErr (hC l)))
      _ = A l / b := by dsimp only [A]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun q _ => hA q) (Finset.mem_univ l)) hb₀.le
  calc
    _ ≤ ∑ _q : Fin S.count, ((∑ l, A l) / b) ^ (2 : ℕ) :=
      Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hEach q) 2
    _ = E / b ^ (2 : ℕ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hc, E, div_pow, mul_div_assoc]
    _ ≤ S.edge / 2 := by
      have hW' : 2 * E / T.edge ≤ b ^ (2 : ℕ) :=
        ((le_add_of_nonneg_left hL).trans hBand).trans (le_self_pow₀ hb (by decide))
      have hEE := (div_le_iff₀ T.edgePositive).mp hW'
      rw [he]
      apply (div_le_iff₀ (pow_pos hb₀ _)).mpr
      linarith only [hEE]


/-- The fitted path's existing order-zero energy accuracy pays the
native exterior error simultaneously on both paths and all radius-active dyads. -/
theorem regularEnergyActivationExterior_mismatch_of_accuracy {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool), ∀ t ∈ Icc 0 (2 * activation s R / R),
      let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      let w := native R j (referencePath a i t)
      Amplitude z ∧ Amplitude (toEnergy units (z - w)) ∧
        normAmp (toEnergy units (z - w)) ≤ 1 / s.band j := by
  have hBand : ∀ᶠ j in atTop, s.band j ≤ r j := by
    filter_upwards [(s.slow s.band (by simp)).2.1 1 zero_lt_one] with j h
    simpa only [abs_of_pos ((s.slow s.band (by simp)).2.2 j), zero_add, Real.rpow_one] using h
  have hPaid := eventually_active_stage_of_eventually (hBand.mono fun _ h _ _ => h)
  filter_upwards [hPaid, P.follows false, P.follows true,
    P.accuracy false 0 2, P.accuracy true 0 2, eventually_ge_atTop (8 : ℝ)]
    with R hPaid hF hT hAccF hAccT hLarge j hj i f t ht
  have hR := active_real_pos hj
  have hb := (s.slow s.band (by simp)).2.2 j
  have hW : Amplitude (toAmp units (referencePath a i t)) :=
    ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.2.1
  cases f
  · simp only [regularHeatScheduledPath, Bool.false_eq_true, ite_false, sub_self]
    have hZero : toEnergy units 0 = 0 := by
      funext k i
      simp [toEnergy, weightedAmp]
    rw [hZero, normAmp_zero]
    exact ⟨amplitude_native hR j hW, zero_amplitude, by positivity⟩
  · simp only [regularHeatScheduledPath, ite_true]
    have hMotion : motion s P.symbols R (P.z i R) t := by
      cases i
      · exact hF t ht
      · exact hT t ht
    have hRef := ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.1
    have hA : Amplitude (P.z i R t - referencePath a i t) :=
      amplitude_sub (smooth_amplitude hMotion.1) (smooth_amplitude hRef)
    have hErr : normAmp (P.z i R t - referencePath a i t) ≤ (R ^ (2 : ℕ))⁻¹ := by
      rw [← xNorm_zero_eq_normAmp]
      cases i
      · exact hAccF t ht
      · exact hAccT t ht
    have hSub : native R j (P.z i R t - referencePath a i t) =
        native R j (P.z i R t) - native R j (referencePath a i t) := by
      simpa only [neg_smul, one_smul, sub_eq_add_neg] using
        native_affine R j (P.z i R t) (referencePath a i t) (-1)
    obtain ⟨hE, hN⟩ := normAmp_toEnergy_native hR j hA
    refine ⟨amplitude_native hR j hMotion.2.1, ?_, ?_⟩
    · rwa [← hSub]
    rw [← hSub, hN]
    have hRatio := Real.sqrt_le_sqrt (active_ratio R j hj).2
    have hFour : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hFour] at hRatio
    calc
      _ ≤ 2 * (R ^ (2 : ℕ))⁻¹ := mul_le_mul hRatio hErr (Real.sqrt_nonneg _) (by norm_num)
      _ = 2 / R ^ (2 : ℕ) := by ring
      _ ≤ 1 / s.band j := by
        apply (div_le_div_iff₀ (pow_pos hR _) hb).mpr
        have hStage : s.band j ≤ 4 * R := (hPaid j hj).trans hj.2
        have hSquare : 0 ≤ R * (R - 8) := mul_nonneg hR.le (sub_nonneg.mpr hLarge)
        nlinarith only [hStage, hSquare]


end QG.Scalar.Fields
