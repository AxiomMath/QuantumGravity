import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeNativeTail
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeProbeMesh
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeMeshBudget
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockReferenceBounds
import QG.Scalar.Geometry.CalibrationNative.NativeProbeUniformPrice

/-! Pointwise exterior price and read localization on the installed bandwidth. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativePlaneLocality
open QG.Scalar.Integration (ScheduleInputs)
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated scalar_part_sub normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open private native_project_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private native_scalar_lpNorm_eq from QG.Scalar.Geometry.CalibrationNative.NativeProbeUniformPrice

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

private theorem scheduledTube_native_norm_le {J : ℝ} (a : QG.Canonical.BH.Pair J) :
    ∃ K ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} {B : ℝ}, 0 ≤ B →
      ReferenceActivationCost a s 10 j B → ∀ {R : ℝ}, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R),
        normAmp (scalar (native R j (referencePath a i t))) ≤ K * B := by
  have hOne (i : Bool) : ∃ K ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} {B : ℝ}, 0 ≤ B →
      ReferenceActivationCost a s 10 j B → ∀ {R : ℝ}, active R j →
      ∀ t ∈ Icc 0 (2 * activation s R / R),
        normAmp (scalar (native R j (referencePath a i t))) ≤ K * B := by
    obtain ⟨K, hK, hNorm⟩ := continuation_clock_amplitude_le_of_decay
      (g := (a.ref i).g) (J := J)
    refine ⟨4 * K, by positivity, ?_⟩
    intro s j B hB hPaid R hAct t ht
    let A := (a.ref i).evolution
    let T := A.launch 8 + t
    have hy : Amplitude (toAmp units (A.y T)) := (A.lift T).2.2.1
    have hR : 0 < R := active_real_pos hAct
    obtain ⟨hd, hX⟩ := hPaid i t ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hAct)⟩
    have hX₀ := (lower_X (show (0 : ℕ) ≤ 10 by decide) ((A.lift T).2.1 10)).2.trans hX
    have hD : normAmp (toAmp units (A.y T)) ≤ K * B := hNorm A T hB hd hX₀
    change normAmp (scalar (native R j (A.y T))) ≤ 4 * K * B
    rw [normAmp_scalar_eq_lpNorm (amplitude_native hR j hy), native_scalar_lpNorm_eq hR j hy,
      ← normAmp_scalar_eq_lpNorm hy]
    exact (mul_le_mul (active_ratio R j hAct).2
      ((normAmp_scalar_part_le hy).trans hD) (by unfold normAmp; positivity) (by norm_num)).trans_eq (by ring)
  obtain ⟨K₀, hK₀, h₀⟩ := hOne false
  obtain ⟨K₁, hK₁, h₁⟩ := hOne true
  refine ⟨max K₀ K₁, hK₀.trans (le_max_left _ _), ?_⟩
  intro s j B hB hCost R hAct i t ht
  cases i
  · exact (h₀ hB hCost hAct t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  · exact (h₁ hB hCost hAct t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

private theorem scheduledTube_probe_mismatch {s : Schedule} {j : ℕ} (S : Stage s j)
    {z w p : Amp} (hz : Amplitude z) (hw : Amplitude w) (hp : Amplitude p) (y : Space3) :
    ‖pairAmp p (scalar (S.project (DS.translate y z))) -
        pairAmp p (scalar (S.project (DS.translate y w)))‖ ≤
      normAmp p * lpNorm (fun k => z k sc - w k sc) 2 volume := by
  let u := S.project (DS.translate y z)
  let v := S.project (DS.translate y w)
  have hu : Amplitude u := stage_project_amplitude S _
  have hv : Amplitude v := stage_project_amplitude S _
  have h₁ := amplitude_scalar_part hu
  have h₂ := amplitude_scalar_part hv
  have hSub : pairAmp p (scalar u) - pairAmp p (scalar v) = pairAmp p (scalar (u - v)) := by
    rw [scalar_part_sub, ← ampLp_inner hp h₁, ← ampLp_inner hp h₂,
      ← ampLp_inner hp (amplitude_sub h₁ h₂), ampLp_sub h₁ h₂, inner_sub_right]
  rw [hSub]
  refine (pair_bound hp (amplitude_scalar_part (amplitude_sub hu hv))).trans
    (mul_le_mul_of_nonneg_left ?_ (by unfold normAmp; positivity))
  rw [normAmp_scalar_eq_lpNorm (amplitude_sub hu hv)]
  exact (stage_project_scalar_contract S (amplitude_translated hz y)
    (amplitude_translated hw y)).trans_eq (scalar_L2_distance_translate hz hw y)

/-- At one activation stage, combine the native exterior reference
estimate, projection error of that stage's own probe and fitted mismatch. -/
theorem regularHeatScheduledTube_probe_exterior_of_mesh_price {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {p : Amp} (hp : Annular p) (hScalar : scalar p = p)
    {V : ℝ} (hV : 0 ≤ V) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) (q : Fin S.count),
    S.probe q = p →
    lpNorm (fun k => S.project p k sc - p k sc) 2 volume ≤ V / s.band j ^ (31 : ℕ) →
    ReferenceActivationCost a s 10 j (2 * s.band j) →
    ∀ {R : ℝ}, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ {z : Amp}, Amplitude z →
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        ‖pairAmp p (scalar (S.project (DS.translate y z)))‖ ≤
          C / s.band j + normAmp p *
            lpNorm (fun k => z k sc - native R j (referencePath a i t) k sc) 2 volume := by
  obtain ⟨C, hC, hTail⟩ := regularHeatScheduledTube_reference_probe_tail hp
  obtain ⟨K, hK, hNorm⟩ := scheduledTube_native_norm_le a
  refine ⟨2 * C + 2 * K * V, by positivity, ?_⟩
  intro s j S q hq hMesh hP R hAct i t ht z hz y hy
  let b := s.band j
  let w := native R j (referencePath a i t)
  let A := (a.ref i).evolution
  let T := A.launch 8 + t
  have hR : 0 < R := active_real_pos hAct
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hB : 0 ≤ 2 * b := by positivity
  have hw : Amplitude w := amplitude_native hR j (A.lift T).2.2.1
  obtain ⟨hd, _⟩ := hP i t ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hAct)⟩
  have hY : b < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)
  have hT : ‖pairAmp p (scalar (DS.translate y w))‖ ≤ 2 * C / b := by
    apply (le_div_iff₀ hb₀).mpr
    have h := hTail A T hB (hd 0 (by decide)) (hd 1 (by decide)) R j hAct y
    have hRead : b ^ 2 * ‖pairAmp p (scalar (DS.translate y w))‖ ≤ C * (2 * b) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb₀.le hY.le 2) (norm_nonneg _)).trans
        h
    apply le_of_mul_le_mul_left (a := b) _ hb₀
    nlinarith only [hRead]
  have hE : normAmp (scalar (S.project p) - p) ≤ V / b ^ (31 : ℕ) := by
    have hSub : scalar (S.project p) - p = scalar (S.project p - p) := by
      rw [scalar_part_sub, hScalar]
    rw [hSub, normAmp_scalar_eq_lpNorm (amplitude_sub (stage_project_amplitude S p) hp.1)]
    exact hMesh
  have hP' :
      ‖pairAmp p (scalar (S.project (DS.translate y w))) -
        pairAmp p (scalar (DS.translate y w))‖ ≤ (2 * K * V) / b := by
    have hNormW : normAmp (scalar w) ≤ K * (2 * b) :=
      hNorm hB hP hAct i t ht
    have h := regularHeatScheduledTube_projected_probe_error S hw q y
    rw [hq] at h
    refine h.trans ((mul_le_mul hE hNormW (by unfold normAmp; positivity) (by positivity)).trans ?_)
    calc
      _ ≤ (V / b ^ (2 : ℕ)) * (K * (2 * b)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hV (by positivity) (pow_le_pow_right₀ hb (by decide))) (by positivity)
      _ = _ := by field_simp
  let u₀ := pairAmp p (scalar (DS.translate y w))
  let u₁ := pairAmp p (scalar (S.project (DS.translate y w)))
  let u₂ := pairAmp p (scalar (S.project (DS.translate y z)))
  have hFit := scheduledTube_probe_mismatch S hz hw hp.1 y
  calc
    ‖u₂‖ = ‖(u₂ - u₁) + (u₁ - u₀) + u₀‖ := by congr 1; abel
    _ ≤ ‖u₂ - u₁‖ + ‖u₁ - u₀‖ + ‖u₀‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ normAmp p * lpNorm (fun k => z k sc - w k sc) 2 volume +
          (2 * K * V) / b + 2 * C / b := by
      exact add_le_add (add_le_add hFit hP') hT
    _ = _ := by ring


/-- For one actual probe in the common finite list, the reference term
outside the scheduled band is inverse-band. The physical mesh and scalar
fit contribute the displayed separate prices, uniformly in translation. -/
theorem regularHeatScheduledTube_scheduled_probe_exterior {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {s : Schedule} (S : ∀ j, Stage s j) (mReg : ℕ → ℕ) {p : Amp}
    (hp : Annular p) (hradial : radialScalar p) (hscalar : scalar p = p)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (hReg : ∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
      (2 : ℝ) ^ (j / mReg j) ≤ s.band j)
    (hProj : ∀ᶠ j in atTop,
      scalar ((S j).project p) = scalar (nativeRadialPhysicalProject s j p)) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ i : Bool,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ {z : Amp}, Amplitude z →
      ∀ (q : Fin (S j).count), (S j).probe q = p →
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        ‖pairAmp p (scalar ((S j).project (DS.translate y z)))‖ ≤
          D / s.band j + normAmp p *
            lpNorm (fun k => z k sc - native R j (referencePath a i t) k sc) 2 volume := by
  obtain ⟨V, hV, hMesh⟩ := regularHeatScheduledTube_probe_native_mesh_rate s hp hradial
  obtain ⟨D, hD, hRead⟩ := regularHeatScheduledTube_probe_exterior_of_mesh_price a hp hscalar hV
  refine ⟨D, hD, eventually_active_stage_of_eventually ?_⟩
  filter_upwards [hCost, hReg, hProj, hMesh] with j hP hReg hProj hMesh R hAct i t ht z hz q hq y hy
  have hMesh' : lpNorm (fun k => (S j).project p k sc - p k sc) 2 volume ≤ V / s.band j ^ (31 : ℕ) := by
    have hEq k := congrFun (congrFun hProj k) sc
    have hPoint k : (S j).project p k sc = nativeRadialPhysicalProject s j p k sc := hEq k
    simpa only [hPoint] using hMesh
  exact hRead (S j) q hq hMesh'
    (referenceActivationCost_mono hP (activation_clockCap_le_band s j _ hReg.1 hReg.2.1 hReg.2.2))
    hAct i t ht hz y hy


end QG.Scalar.Fields
