import QG.Scalar.Fields.Energy.Traces.RegularEnergyActivationExterior
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh

/-! Exterior probe exclusion for the fitted energy gate and the original
finite annular probe templates. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule r units decay)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private gateRatio_pos gateNative_amplitude from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh
open private activationExterior_probe_clearance from QG.Scalar.Fields.Energy.Traces.RegularEnergyActivationExterior
open private scalar_probe_pair_fourier from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private sliceProfile physicalEnergy physicalEnergy_eq flux_on_ray native_normalization
  from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularUnit_pos angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private scheduledTube_probe_multiplier scheduledTube_probe_multiplier_smooth
  scheduledTube_slice_price scheduledTube_fourier_sub_sum
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeNativeTail
open private amplitude_translated scalar_part_sub normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private native_project_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private weighted_amp_of_bound normAmp_weighted_le weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

private theorem gateExterior_reference_probe_tail {p : Amp} (hp : Annular p)
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ C ≥ (0 : ℝ), ∀ {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
      (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {B : ℝ}, 0 ≤ B → decay (A.y t) 0 B → decay (A.y t) 1 B →
      ∀ (R : ℝ) (j : ℕ), R / r j ∈ Icc H⁻¹ H → ∀ y : Space3,
      ‖y‖ ^ 2 * ‖pairAmp p (scalar (DS.translate y (native R j (A.y t))))‖ ≤ C * B := by
  let M (i : Option Axis) := (scheduledTube_probe_multiplier_smooth hp i).2.toSchwartzMap
    (scheduledTube_probe_multiplier_smooth hp i).1
  let lo := H⁻¹ / angularUnit
  let hi := H / angularUnit
  let K (i : Option Axis) := (lo ^ 3)⁻¹ * (max 1 hi) ^ 2 *
    ∫ u, (1 + ‖u‖) ^ 2 * ‖(𝓕 (M i)) u‖
  let N := K none + ∑ i : Axis, K (some i)
  let U := angularFactor⁻¹ * (angularUnit ^ 3)⁻¹
  let E := H ^ 2 / Real.sqrt units.hbar * |U| * ‖Complex.I / (Real.sqrt 2 : ℂ)‖
  have hlo : 0 < lo := div_pos (inv_pos.mpr (zero_lt_one.trans_le hH)) angularUnit_pos
  have hK (i : Option Axis) : 0 ≤ K i := by
    dsimp only [K]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hN : 0 ≤ N := add_nonneg (hK none) (Finset.sum_nonneg fun i _ => hK (some i))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨angularUnit ^ 2 * E * (2 * N), by positivity, ?_⟩
  intro P δ J g A t B hB h₀ h₁ R j hRatio y
  let L := R / r j
  let a := L / angularUnit
  let w := angularUnit⁻¹ • y
  let f (i : Option Axis) (x : Space3) : ℂ := sliceProfile (A.y t) i x
  let X (i : Option Axis) (k : Space3) := M i k * 𝓕 (f i) (a • k)
  let α := L ^ 2 / Real.sqrt units.hbar * U
  let c : ℂ := (α : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ))
  have hL : 0 < L := gateRatio_pos hH hRatio
  have ha : a ∈ Icc lo hi :=
    ⟨div_le_div_of_nonneg_right hRatio.1 angularUnit_pos.le,
      div_le_div_of_nonneg_right hRatio.2 angularUnit_pos.le⟩
  have hf (i : Option Axis) := scheduledTube_slice_price (A.lift t).2.1 h₀ h₁ i
  have hX (i : Option Axis) : Integrable (X i) := by
    have hF : Continuous (𝓕 (f i)) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hf i).1
    have hCM : HasCompactSupport (fun k => M i k) := (scheduledTube_probe_multiplier_smooth hp i).2
    exact ((M i).continuous.mul (hF.comp (continuous_id.const_smul a))).integrable_of_hasCompactSupport
      hCM.mul_right
  have hProd : (fun k => conj (p k sc) * native R j (A.y t) k sc) =ᵐ[volume]
      fun k => c * (X none k - ∑ i : Axis, X (some i) k) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (physicalEnergy_eq A t), Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hEq hk
    have hScale : angularUnit⁻¹ • (L • k) = a • k := by
      rw [smul_smul]
      congr 1
      change angularUnit⁻¹ * L = L / angularUnit
      rw [div_eq_inv_mul]
    have hNorm : native R j (A.y t) k sc =
        (L ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • physicalEnergy (A.y t) (L • k) :=
      (native_normalization R j _ k hL (norm_pos_iff.mpr hk)).trans (congrArg (fun v : ℂ => _ • v) hEq.symm)
    have hM (i : Option Axis) : M i k = scheduledTube_probe_multiplier p i k := rfl
    change conj (p k sc) * native R j (A.y t) k sc = c * (X none k - ∑ i : Axis, X (some i) k)
    rw [hNorm]
    simp only [physicalEnergy, physicalForward, f, hScale, flux_on_ray _ k hL,
      X, hM, scheduledTube_probe_multiplier, Option.elim, Complex.real_smul, c, α, U,
      Complex.ofReal_mul, Complex.ofReal_div, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hPrice (i : Option Axis) : (1 + ‖w‖) ^ 2 * ‖𝓕 (X i) w‖ ≤ K i * (2 * B) :=
    regularHeatScheduledTube_localized_fourier_tail (M i) (hf i).1 hlo (by positivity)
      (hf i).2 ha w
  have hc : ‖c‖ ≤ E := by
    dsimp only [c, α]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ L ^ 2 / Real.sqrt units.hbar)]
    dsimp only [E]
    have hL₂ : L ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hL.le hRatio.2 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hL₂ (Real.sqrt_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
  have hRead := scheduledTube_fourier_sub_sum (X none) (fun i : Axis => X (some i))
    (hX none) (fun i => hX (some i)) c w
  rw [scalar_probe_pair_fourier]
  change ‖y‖ ^ 2 * ‖𝓕 (fun k => conj (p k sc) * native R j (A.y t) k sc) w‖ ≤ _
  rw [Real.fourier_congr_ae hProd, hRead, norm_mul]
  have hSum :
      (1 + ‖w‖) ^ 2 * ‖𝓕 (X none) w - ∑ i : Axis, 𝓕 (X (some i)) w‖ ≤ N * (2 * B) := by
    calc
      _ ≤ (1 + ‖w‖) ^ 2 * (‖𝓕 (X none) w‖ + ∑ i : Axis, ‖𝓕 (X (some i)) w‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add_right (norm_sum_le _ _) _)) (by positivity)
      _ ≤ _ := by
        dsimp only [N]
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        exact add_le_add (hPrice none) (Finset.sum_le_sum fun i _ => hPrice (some i))
  have hW : ‖y‖ ^ 2 ≤ angularUnit ^ 2 * (1 + ‖w‖) ^ 2 := by
    have hEq : ‖y‖ = angularUnit * ‖w‖ := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr angularUnit_pos.le), ← mul_assoc,
        mul_inv_cancel₀ angularUnit_pos.ne', one_mul]
    rw [hEq, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (by positivity)
  calc
    _ ≤ (angularUnit ^ 2 * (1 + ‖w‖) ^ 2) *
        (E * ‖𝓕 (X none) w - ∑ i : Axis, 𝓕 (X (some i)) w‖) :=
      mul_le_mul hW (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by positivity) (by positivity)
    _ = (angularUnit ^ 2 * E) *
        ((1 + ‖w‖) ^ 2 * ‖𝓕 (X none) w - ∑ i : Axis, 𝓕 (X (some i)) w‖) := by ring
    _ ≤ (angularUnit ^ 2 * E) * (N * (2 * B)) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

private theorem gateExterior_date_caps {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Continuation g J) {I : Set ℝ} (hI : IsCompact I) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ I,
      (∀ n ≤ 2, decay (A.y t) n B) ∧ normAmp (toAmp units (A.y t)) ≤ B := by
  obtain ⟨N, hN, hX⟩ := continuation_compact_xNorm_bound A hI 0
  choose d hd M hM using fun n => A.stationary I hI n
  obtain ⟨K, hK, hAmp⟩ := continuation_clock_amplitude_le_of_decay (g := g) (J := J)
  let D := N + ∑ n : Fin 3, |M n 0|
  have hD : 0 ≤ D := add_nonneg hN (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hND : N ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hDecay (t : ℝ) (ht : t ∈ I) (n : ℕ) (hn : n ≤ 2) : decay (A.y t) n D := by
    let l : Fin 3 := ⟨n, by omega⟩
    have hMD : M n 0 ≤ D := (le_abs_self (M n 0)).trans
      ((Finset.single_le_sum (f := fun q : Fin 3 => |M q 0|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans (le_add_of_nonneg_left hN))
    exact fun x w hw => ((hM n t ht).1 x w hw).trans hMD
  refine ⟨D + K * D, add_nonneg hD (mul_nonneg hK hD), fun t ht => ?_⟩
  exact ⟨fun n hn x w hw => (hDecay t ht n hn x w hw).trans (le_add_of_nonneg_right (mul_nonneg hK hD)),
    (hAmp A t hD (hDecay t ht) ((hX t ht).trans hND)).trans (le_add_of_nonneg_left hD)⟩

private theorem gateExterior_native_scalar_norm {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Continuation g J) (t R : ℝ) (j : ℕ)
    {H B : ℝ} (hH : 1 ≤ H) (hL : R / r j ∈ Icc H⁻¹ H)
    (hNorm : normAmp (toAmp units (A.y t)) ≤ B) :
    normAmp (scalar (native R j (A.y t))) ≤ H * B := by
  have hL₀ := gateRatio_pos hH hL
  have hAmp := (A.lift t).2.2.1
  have hNative : normAmp (native R j (A.y t)) = (R / r j) * normAmp (toAmp units (A.y t)) := by
    unfold native
    rw [normAmp_smul_real (dilate_valid hL₀ hAmp) hL₀.le, normAmp_dilate hL₀]
  exact (normAmp_scalar_part_le (gateNative_amplitude A t R j hL₀)).trans
    (hNative.le.trans (mul_le_mul hL.2 hNorm (Real.sqrt_nonneg _) (zero_le_one.trans hH)))

private theorem gateExterior_probe_toAmp {p : Amp} (hp : Amplitude p) {a : ℝ} (ha : 0 < a)
    (hOff : ∀ k, ‖k‖ ≤ 4 * a → p k = 0) :
    Amplitude (toAmp units p) ∧
      normAmp (toAmp units p) ≤ normAmp p * (Real.sqrt (units.hbar * a))⁻¹ := by
  let w := ({k : Space3 | a ≤ ‖k‖} : Set Space3).indicator
      (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
  let C := (Real.sqrt (units.hbar * a))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hw : Measurable w :=
    (by fun_prop : Measurable (fun k : Space3 => (Real.sqrt (units.hbar * ‖k‖))⁻¹)).indicator
      (measurableSet_le measurable_const measurable_norm)
  have hBound (k : Space3) : |w k| ≤ C := by
    by_cases hk : k ∈ {k : Space3 | a ≤ ‖k‖}
    · rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _,
        abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos units.quantum ha))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le))
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hC
  have he : toAmp units p = weightedAmp p w := by
    funext k
    by_cases hk : k ∈ {k : Space3 | a ≤ ‖k‖}
    · change (Real.sqrt (units.hbar * ‖k‖))⁻¹ • p k = w k • p k
      rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _]
    · have hka : ‖k‖ < a := lt_of_not_ge hk
      have hz := hOff k (by linarith only [ha, hka])
      simp [toAmp, weightedAmp, hz]
  rw [he]
  exact ⟨weighted_amp_of_bound hp hw hC hBound,
    (normAmp_weighted_le hp hw hC hBound).trans_eq (mul_comm _ _)⟩

private theorem gateExterior_pair_energy {p u : Amp} (hp : Amplitude (toAmp units p))
    (he : Amplitude (toEnergy units u)) :
    ‖pairAmp p (scalar u)‖ ≤ normAmp (toAmp units p) * normAmp (toEnergy units u) := by
  let w (k : Space3) := (Real.sqrt (units.hbar * ‖k‖))⁻¹
  have hScalar : weightedAmp (scalar (toEnergy units u)) w =
      scalar (toAmp units (toEnergy units u)) := by
    funext k i
    rcases i with ⟨i, j⟩ | ⟨⟩
    · simp [scalar, weightedAmp]
    · rfl
  have hPair : pairAmp (toAmp units p) (scalar (toEnergy units u)) = pairAmp p (scalar u) := by
    unfold toAmp
    rw [weighted_amp_pair, show (fun k : Space3 => (Real.sqrt (units.hbar * ‖k‖))⁻¹) = w from rfl]
    exact (congrArg (pairAmp p) hScalar).trans (realFrame_pair_congr EventuallyEq.rfl
      ((toAmp_toEnergy units u).mono fun k hk => by simp only [scalar, hk]))
  rw [← hPair]
  exact (pair_bound hp (amplitude_scalar_part he)).trans
    (mul_le_mul_of_nonneg_left (normAmp_scalar_part_le he) (Real.sqrt_nonneg _))

/-- An unchanged finite template pays exterior exclusion on both compact
gate date families. Its price is chosen before the dyadic schedule.
The fitted input is charged in the full projected order-zero Fourier
energy norm, with no ordinary-amplitude accuracy requirement. -/
theorem regularEnergyGate_template_exterior_price {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (d : ℕ) {H M : ℝ} (hH : 1 ≤ H) (hM : 0 ≤ M)
    {s₀ : Schedule} {j₀ : ℕ} (T : Stage s₀ j₀) :
    ∃ W ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      (hc : S.count = T.count),
      (∀ q, S.probe q = T.probe (Fin.cast hc q)) → S.edge = T.edge →
      1 ≤ s.m j → W ≤ s.band j → W ≤ r j →
      (∀ u : Amp, Amplitude u →
        scalar (S.project u) = scalar (nativeRadialPhysicalProject s j u)) →
      ∀ (i : Bool) (t : ℝ), t ∈ regularEnergyActivationDates a d i →
      ∀ {R : ℝ}, R / r j ∈ Icc H⁻¹ H → ∀ {z : Amp}, Amplitude z →
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        let v := native R j ((a.ref i).evolution.y t)
        let u := nativeRadialPhysicalProject s j (DS.translate y z) -
          nativeRadialPhysicalProject s j (DS.translate y v)
        X 0 (toEnergy units u) →
        xNorm 0 (toEnergy units u) ≤ M / s.band j →
        probePower S.probe (S.project (DS.translate y z)) ≤ S.edge / 2 := by
  classical
  have hCompact (i : Bool) : IsCompact (regularEnergyActivationDates a d i) := isCompact_Icc
  choose N hN hCap using fun i => gateExterior_date_caps (a.ref i).evolution (hCompact i)
  choose V hPrice lo hi hlo hMesh using fun q =>
    regularHeatScheduledTube_probe_native_mesh_price (T.probes q).1 (T.radial q)
  choose D hD hTail using fun q => gateExterior_reference_probe_tail (T.probes q).1 hH
  choose a₀ ha₀ hOff using fun q => activationExterior_probe_clearance (T.probes q).1
  let B := max (N false) (N true)
  let C q := normAmp (T.probe q) * (Real.sqrt (units.hbar * a₀ q))⁻¹
  let A q := D q * B + V q * (H * B) + C q * M
  let E := (T.count : ℝ) * (∑ q, A q)^2
  let L := ∑ q, max 0 (max (lo q)⁻¹ (hi q))
  let W := L + 2 * E / T.edge
  have hB : 0 ≤ B := (hN false).trans (le_max_left _ _)
  have hHB : 0 ≤ H * B := mul_nonneg (zero_le_one.trans hH) hB
  have hC q : 0 ≤ C q := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hA q : 0 ≤ A q := add_nonneg
    (add_nonneg (mul_nonneg (hD q) hB) (mul_nonneg (hPrice q) hHB)) (mul_nonneg (hC q) hM)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hW : 0 ≤ W := add_nonneg hL (div_nonneg (mul_nonneg (by norm_num) hE) T.edgePositive.le)
  refine ⟨W, hW, ?_⟩
  intro s j S hc hp he hm hBand hR hProj i t ht R hRatio z hz y hy v u hFitX hFitN
  have hRatio₀ := gateRatio_pos hH hRatio
  have hv : Amplitude v := gateNative_amplitude (a.ref i).evolution t R j hRatio₀
  have hNcap : N i ≤ B := by cases i <;> simp [B]
  have hNormV : normAmp (scalar v) ≤ H * B :=
    gateExterior_native_scalar_norm (a.ref i).evolution t R j hH hRatio
      ((hCap i t ht).2.trans hNcap)
  have hDecay (n : ℕ) (hn : n ≤ 2) : decay ((a.ref i).evolution.y t) n B :=
    fun x w hw => ((hCap i t ht).1 n hn x w hw).trans hNcap
  let b := s.band j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hY : b < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)
  have hEndpoints q : (lo q)⁻¹ ≤ W ∧ hi q ≤ W := by
    have hq : max 0 (max (lo q)⁻¹ (hi q)) ≤ L :=
      Finset.single_le_sum (f := fun l => max 0 (max (lo l)⁻¹ (hi l)))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ q)
    have hLW : L ≤ W := le_add_of_nonneg_right (div_nonneg (by positivity) T.edgePositive.le)
    exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (hq.trans hLW)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (hq.trans hLW))⟩
  have hFitValid : Amplitude (toEnergy units u) := by
    change Amplitude (xWeight 0 (toEnergy units u)) at hFitX
    convert hFitX using 1
    funext k
    simp [xWeight, weightedAmp]
  have hFitNorm : normAmp (toEnergy units u) ≤ M / b := by
    rw [← xNorm_zero_eq_normAmp]
    exact hFitN
  have hZP := hProj _ (amplitude_translated hz y)
  have hVP := hProj _ (amplitude_translated hv y)
  have hZ := amplitude_scalar_part (stage_project_amplitude S (DS.translate y z))
  have hV := amplitude_scalar_part (stage_project_amplitude S (DS.translate y v))
  have hScalar : scalar u = scalar (S.project (DS.translate y z)) -
      scalar (S.project (DS.translate y v)) := by rw [hZP, hVP, ← scalar_part_sub]
  have hEach (q : Fin S.count) :
      ‖pairAmp (S.probe q) (scalar (S.project (DS.translate y z)))‖ ≤ (∑ l, A l) / b := by
    let l := Fin.cast hc q
    let p := T.probe l
    have hp₁ : Amplitude p := (T.probes l).1.1
    have hP : S.probe q = p := hp q
    have hProj' (k : Space3) :
        S.project p k sc = nativeRadialPhysicalProject s j p k sc :=
      congrFun (congrFun (hProj _ hp₁) k) sc
    have hMesh' : lpNorm (fun k => S.project p k sc - p k sc) 2 volume ≤ V l / b ^ (31 : ℕ) := by
      simpa only [hProj'] using hMesh l s j ((hEndpoints l).2.trans hBand) ((hEndpoints l).1.trans hR) hm
    have hUnproj : ‖pairAmp p (scalar (DS.translate y v))‖ ≤ (D l * B) / b := by
      apply (le_div_iff₀ hb₀).mpr
      have hTail' := hTail l (a.ref i).evolution t hB (hDecay 0 (by decide)) (hDecay 1 (by decide)) R j hRatio y
      exact (mul_comm _ _).le.trans (le_trans
        (mul_le_mul_of_nonneg_right
          ((le_self_pow₀ hb (by decide : (2 : ℕ) ≠ 0)).trans
            (pow_le_pow_left₀ hb₀.le hY.le 2)) (norm_nonneg _)) hTail')
    have hE' : normAmp (scalar (S.project p) - p) ≤ V l / b ^ (31 : ℕ) := by
      have hSub : scalar (S.project p) - p = scalar (S.project p - p) := by
        rw [scalar_part_sub, (T.probes l).2]
      rw [hSub, normAmp_scalar_eq_lpNorm (amplitude_sub (stage_project_amplitude S p) hp₁)]
      exact hMesh'
    have hProjection :
        ‖pairAmp p (scalar (S.project (DS.translate y v))) - pairAmp p (scalar (DS.translate y v))‖ ≤
          (V l * (H * B)) / b := by
      have h := regularHeatScheduledTube_projected_probe_error S hv q y
      rw [hP] at h
      have hMeshNonneg : 0 ≤ V l / b ^ (31 : ℕ) := div_nonneg (hPrice l) (pow_nonneg hb₀.le _)
      refine h.trans ((mul_le_mul hE' hNormV (Real.sqrt_nonneg _) hMeshNonneg).trans ?_)
      calc
        _ ≤ (V l / b) * (H * B) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (hPrice l) hb₀
              (le_self_pow₀ hb (by decide : (31 : ℕ) ≠ 0))) hHB
        _ = _ := by ring
    have hPair :
        pairAmp p (scalar (S.project (DS.translate y z))) -
          pairAmp p (scalar (S.project (DS.translate y v))) = pairAmp p (scalar u) := by
      rw [hScalar, ← ampLp_inner hp₁ hZ, ← ampLp_inner hp₁ hV,
        ← ampLp_inner hp₁ (amplitude_sub hZ hV), ampLp_sub hZ hV, inner_sub_right]
    have hMismatch :
        ‖pairAmp p (scalar (S.project (DS.translate y z))) -
          pairAmp p (scalar (S.project (DS.translate y v)))‖ ≤ C l * (M / b) := by
      obtain ⟨hpE, hpN⟩ := gateExterior_probe_toAmp hp₁ (ha₀ l) (hOff l)
      rw [hPair]
      exact (gateExterior_pair_energy hpE hFitValid).trans
        (mul_le_mul hpN hFitNorm (Real.sqrt_nonneg _) (hC l))
    rw [hP]
    let U₀ := pairAmp p (scalar (DS.translate y v))
    let U₁ := pairAmp p (scalar (S.project (DS.translate y v)))
    let U₂ := pairAmp p (scalar (S.project (DS.translate y z)))
    change ‖U₂‖ ≤ _
    calc
      ‖U₂‖ = ‖(U₂ - U₁) + (U₁ - U₀) + U₀‖ := by congr 1; abel
      _ ≤ ‖U₂ - U₁‖ + ‖U₁ - U₀‖ + ‖U₀‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ C l * (M / b) + (V l * (H * B)) / b + (D l * B) / b :=
        add_le_add (add_le_add hMismatch hProjection) hUnproj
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

end QG.Scalar.Fields
