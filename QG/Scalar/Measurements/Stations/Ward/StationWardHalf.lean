import QG.Boson.RealFrame.Space
import QG.Scalar.Measurements.Stations.Ward.StationWardBand

/-! Inhomogeneous half weights on the ambient radial frame and their pairing identities. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def StationWardDomain (f : RealFrameAmbient) : Prop :=
  MemLp (fun p : Space3 => Real.sqrt (1+‖p‖) • f p) 2 (volume : Measure Space3)

private theorem stationWardSqrt_one_le (p : Space3) : 1 ≤ Real.sqrt (1+‖p‖) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [one_pow] using le_add_of_nonneg_right (norm_nonneg p)

private theorem stationWardDown_memLp (f : RealFrameAmbient) :
    MemLp (fun p : Space3 => (Real.sqrt (1+‖p‖))⁻¹ • f p) 2 (volume : Measure Space3) := by
  have hWeight : Measurable (fun p : Space3 => (Real.sqrt (1+‖p‖))⁻¹) :=
    ((continuous_const.add continuous_norm).sqrt.measurable).inv
  refine (Lp.memLp f).of_le (hWeight.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)) ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (stationWardSqrt_one_le p))

def stationWardUp (f : RealFrameAmbient) : RealFrameAmbient := by
  classical
  exact if h : StationWardDomain f then MemLp.toLp _ h else 0

def stationWardDown (f : RealFrameAmbient) : RealFrameAmbient :=
  (stationWardDown_memLp f).toLp _

theorem stationWardUp_apply {f : RealFrameAmbient} (hf : StationWardDomain f) :
    ∀ᵐ p ∂(volume : Measure Space3), stationWardUp f p = Real.sqrt (1+‖p‖) • f p := by
  classical
  unfold stationWardUp
  rw [dite_eq_left hf]
  exact MemLp.coeFn_toLp hf

theorem stationWardDown_apply (f : RealFrameAmbient) :
    ∀ᵐ p ∂(volume : Measure Space3), stationWardDown f p = (Real.sqrt (1+‖p‖))⁻¹ • f p :=
  (stationWardDown_memLp f).coeFn_toLp

theorem StationWardDomain.left {f : RealFrameAmbient} (hf : StationWardDomain f)
    (g : RealFrameAmbient) :
    ⟪f,g⟫_ℂ = ⟪stationWardUp f,stationWardDown g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [stationWardUp_apply hf, stationWardDown_apply g] with p hUp hDown
  rw [hUp, hDown]
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hWeight : Real.sqrt (1+‖p‖) ≠ 0 := (zero_lt_one.trans_le (stationWardSqrt_one_le p)).ne'
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hWeight, Complex.ofReal_one, one_mul]

theorem StationWardDomain.right {g : RealFrameAmbient} (hg : StationWardDomain g)
    (f : RealFrameAmbient) :
    ⟪f,g⟫_ℂ = ⟪stationWardDown f,stationWardUp g⟫_ℂ := by
  exact (inner_conj_symm (𝕜 := ℂ) f g).symm.trans
    ((congrArg (starRingEnd ℂ) (StationWardDomain.left hg f)).trans
      (inner_conj_symm (𝕜 := ℂ) _ _))

end QG.Scalar.Measurements.Stations
