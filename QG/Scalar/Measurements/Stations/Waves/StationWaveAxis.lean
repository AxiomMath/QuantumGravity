import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentAxis

/-! Continuous physical energy and flux on the closed wave triangle. -/

open MeasureTheory QG.Scalar.Laboratory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterCurrent_axis_angular_continuous
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentAxis
open private continuousOn_unitIntegral_compact unitIntegral_integrable
  from QG.Scalar.Geometry.Flow.ParameterIntegral

set_option autoImplicit false

theorem stationWaveAxis {R : ℝ} (hR : 0 < R) (W Y : ℝ × ℝ → ℝ)
    (k : ℝ × ℝ → ℝ) (hk : ContinuousOn k (seedMasterGraphTriangle 1 R))
    (hw : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → k p = p.2^2 * W p)
    (hY : ∀ p ∈ seedMasterGraphTriangle 1 R, ContDiffAt ℝ 1 Y p)
    (hAxis : ∀ t ∈ Icc 0 R, Y (t,0) = 0) :
    ∃ E₀ F₀ : ℝ × ℝ → ℝ, ContinuousOn E₀ (seedMasterGraphTriangle 1 R) ∧
      ContinuousOn F₀ (seedMasterGraphTriangle 1 R) ∧
      (∀ t ∈ Icc 0 R, F₀ (t,0) = 0) ∧
      ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
        E₀ p = stationWaveDensity W Y p ∧ F₀ p = stationWaveFlux Y p := by
  let T := seedMasterGraphTriangle 1 R
  have hTime {p : ℝ × ℝ} (hp : p ∈ T) : p.1 ∈ Icc 0 R := by
    obtain ⟨hx, ht⟩ := hp
    exact ⟨ht.1, (ht.2.trans_eq (one_mul _)).trans (sub_le_self _ hx.1)⟩
  have hClosed : IsClosed T :=
    (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst (continuous_const.mul (continuous_const.sub continuous_snd))))
  have hCompact : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hClosed fun _ hp => ⟨hTime hp, hp.1⟩
  have hRadial : ContinuousOn (radialSliceDeriv Y) T := fun p hp =>
    (radialSliceDeriv_contDiffAt (m := 0) (hY p hp)).continuousAt.continuousWithinAt
  have hAngular : ContinuousOn (angularSliceDeriv Y) T := fun p hp =>
    (seedMasterCurrent_axis_angular_continuous (hY p hp)).continuousWithinAt
  have hSegment {p : ℝ × ℝ} (hp : p ∈ T) {z : ℝ} (hz : z ∈ Icc 0 1) :
      (p.1,z*p.2) ∈ T := by
    obtain ⟨hx, ht⟩ := hp
    have hzx : z*p.2 ≤ p.2 := (mul_le_mul_of_nonneg_right hz.2 hx.1).trans_eq (one_mul _)
    exact ⟨⟨mul_nonneg hz.1 hx.1, hzx.trans hx.2⟩,
      ht.1, ht.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hzx R) zero_le_one)⟩
  let Z (p : ℝ × ℝ) := ∫ z in (0:ℝ)..1, radialSliceDeriv Y (p.1,z*p.2)
  have hParam : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => radialSliceDeriv Y (q.1.1,q.2*q.1.2))
      (T ×ˢ Icc 0 1) :=
    hRadial.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst))).continuousOn
      (fun _ hq => hSegment hq.1 hq.2)
  have hZ : ContinuousOn Z T := continuousOn_unitIntegral_compact hCompact hParam
  have hFactor {p : ℝ × ℝ} (hp : p ∈ T) : p.2 * Z p = Y p := by
    have hDeriv (z : ℝ) (hz : z ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun s => Y (p.1,s*p.2))
          (p.2 * radialSliceDeriv Y (p.1,z*p.2)) z := by
      rw [uIcc_of_le zero_le_one] at hz
      have hSlice := seedUpper_sliceR (hY _ (hSegment hp hz)).differentiableAt_one
      have h := hSlice.comp z ((hasDerivAt_id' z).mul_const p.2)
      simpa only [Function.comp_def, one_mul, mul_comm (radialSliceDeriv Y _) p.2] using h
    calc
      p.2 * Z p = ∫ z in (0:ℝ)..1, p.2 * radialSliceDeriv Y (p.1,z*p.2) := by
        simp only [Z, intervalIntegral.integral_const_mul]
      _ = Y p := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
          ((unitIntegral_integrable hParam hp).const_mul p.2)]
        simp only [one_mul, zero_mul, hAxis p.1 (hTime hp), sub_zero]
  have hAngularAxis (t : ℝ) (ht : t ∈ Icc 0 R) : angularSliceDeriv Y (t,0) = 0 := by
    have htT : (t,(0:ℝ)) ∈ T := ⟨⟨le_rfl, hR.le⟩, by simpa only [sub_zero, one_mul] using ht⟩
    have hSlice := seedUpper_sliceU (hY (t,0) htT).differentiableAt_one
    have hZero : HasDerivWithinAt (fun u => Y (u,0)) 0 (Icc 0 R) t :=
      (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr_of_mem hAxis ht
    have hUnique := uniqueDiffOn_Icc hR t ht
    exact (hSlice.hasDerivWithinAt.derivWithin hUnique).symm.trans (hZero.derivWithin hUnique)
  let E₀ (p : ℝ × ℝ) := (angularSliceDeriv Y p)^2 + (radialSliceDeriv Y p)^2 + k p * (Z p)^2
  refine ⟨E₀, stationWaveFlux Y, ((hAngular.pow 2).add (hRadial.pow 2)).add (hk.mul (hZ.pow 2)),
    (continuousOn_const.mul hAngular).mul hRadial, ?_, ?_⟩
  · intro t ht
    simp [stationWaveFlux, hAngularAxis t ht]
  · intro p hp hr
    have hPotential : k p * (Z p)^2 = W p * (Y p)^2 := by
      rw [hw p hp hr, ← hFactor hp, mul_pow]
      ac_rfl
    exact ⟨by simp only [E₀, stationWaveDensity, hPotential], rfl⟩


end QG.Scalar.Measurements.Stations
