import QG.Scalar.Scattering.Radial.OccupationLogMass
import QG.Scalar.Scattering.Radial.RadialLegMeasure
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

/-! Local finiteness and weak regularity of the triple packet measure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private unitEnergyLegs measurableSet_unitEnergyLegs occupationLegMeasure_unitEnergyLegs_lt_top
  from QG.Scalar.Scattering.Radial.OccupationRestMeasure
open private lintegral_spectatorMomentumMeasure_snoc
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

private theorem softLeg_ball_measure {D : ℝ} (hD : 0 < D) :
    occupationLegMeasure (Metric.closedBall (0 : Space3) D) =
      ENNReal.ofReal (D ^ 2) * occupationLegMeasure unitEnergyLegs := by
  let S := Metric.closedBall (0 : Space3) D
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hpre (k : Space3) : D • k ∈ S ↔ k ∈ unitEnergyLegs := by
    change dist (D • k) 0 ≤ D ↔ ‖k‖ ≤ 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hD.le]
    simpa only [mul_one] using
      (mul_le_mul_iff_right₀ hD : D * ‖k‖ ≤ D * 1 ↔ ‖k‖ ≤ 1)
  change radialLegMeasure S = _
  rw [← lintegral_indicator_one hS, lintegral_radialLegMeasure_dilate hD (measurable_one.indicator hS),
    ← lintegral_indicator_one measurableSet_unitEnergyLegs]
  congr 1
  apply lintegral_congr
  intro k
  simp only [indicator_apply, hpre, Pi.one_apply]

private def packetBox (n : ℕ) (R : ℝ) : Set (Shell n) :=
  univ.pi (fun _ => Metric.closedBall (0 : Space3) R)

private theorem packetBox_measurable (n : ℕ) (R : ℝ) :
    MeasurableSet (packetBox n R) :=
  MeasurableSet.pi countable_univ fun _ _ => Metric.isClosed_closedBall.measurableSet

private theorem packetBox_snoc {n : ℕ} {R : ℝ} (p : Shell n) (k : Space3) :
    Fin.snoc p k ∈ packetBox (n+1) R ↔
      p ∈ packetBox n R ∧ k ∈ Metric.closedBall (0 : Space3) R := by
  simp only [packetBox, mem_univ_pi, Fin.forall_iff_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  exact and_comm

private theorem packetBox_measure (n : ℕ) (R : ℝ) :
    spectatorMomentumMeasure n (packetBox n R) =
      occupationLegMeasure (Metric.closedBall (0 : Space3) R) ^ n := by
  induction n with
  | zero =>
    have hW : (fun p : Shell 0 => ENNReal.ofReal (onShell p)) = 1 := by
      funext p
      simp [onShell]
    have hBox : packetBox 0 R = univ := by
      ext p
      simp [packetBox]
    rw [spectatorMomentumMeasure, hW, withDensity_one, Measure.volume_pi_eq_dirac (0 : Shell 0),
      hBox, measure_univ, pow_zero]
  | succ n ih =>
    let B := Metric.closedBall (0 : Space3) R
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hBox := packetBox_measurable (n + 1) R
    rw [← lintegral_indicator_one hBox,
      lintegral_spectatorMomentumMeasure_snoc n (measurable_one.indicator hBox)]
    have hInner (k : Space3) :
        (∫⁻ p, ((packetBox (n + 1) R).indicator (1 : Shell (n + 1) → ℝ≥0∞))
          (Fin.snoc p k) ∂spectatorMomentumMeasure n) =
          B.indicator (fun _ => spectatorMomentumMeasure n (packetBox n R)) k := by
      by_cases hk : k ∈ B
      · rw [indicator_of_mem hk, ← lintegral_indicator_one (packetBox_measurable n R)]
        apply lintegral_congr
        intro p
        simp only [indicator_apply, packetBox_snoc, show k ∈ Metric.closedBall 0 R from hk,
          and_true, Pi.one_apply]
      · rw [indicator_of_notMem hk]
        simp only [indicator_apply, packetBox_snoc, show k ∉ Metric.closedBall 0 R from hk,
          and_false, ↓reduceIte, lintegral_zero]
    simp_rw [hInner]
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, ih, pow_succ]

/-- The invariant triple packet measure is weakly regular, since every
configuration has a neighbourhood with finite measure. -/
theorem softPacketMeasure_regular : (occupationPacketMeasure 1).WeaklyRegular := by
  have : IsLocallyFiniteMeasure (occupationPacketMeasure 1) := ⟨fun p => by
    let R : ℝ := ‖p‖ + 1
    have hR : 0 < R := by positivity
    have hball : Metric.ball (0 : Shell 3) R ∈ 𝓝 p :=
      Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, dist_zero_right, R])
    refine ⟨packetBox 3 R, mem_of_superset hball ?_, ?_⟩
    · intro q hq
      have hq' : ‖q‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hq
      exact mem_univ_pi.mpr fun i =>
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (norm_le_pi_norm q i).trans hq'.le)
    · change spectatorMomentumMeasure 3 (packetBox 3 R) < ∞
      rw [packetBox_measure]
      rw [softLeg_ball_measure hR]
      exact ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        occupationLegMeasure_unitEnergyLegs_lt_top)⟩
  exact Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite _

end QG.Scalar.Scattering
