import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.Laboratory.NewtonEscapeSensor

/-! Small positive momentum loads in the physical Einstein chart. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry
open QG.Scalar.Geometry (energyData_smul xNorm_smul)
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq)
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private energyData_ray_chart from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false

/-- Along the ray of a nonzero momentum pulse, small positive strengths
stay in the chart and have positive energy below the weighted threshold. -/
theorem newton_momentum_small (c : Constants) {a : ℝ} (ha : 0 < a) {p : Test} (hp : p ≠ 0) :
    ∀ᶠ α : ℝ in 𝓝[>] 0,
      let z := α • momentumPulse p
      commutingShift z = 0 ∧ smallData (QG.Geometry.einsteinChart c).radius z ∧
        0 < normAmp (energyData c z) ∧
        xNorm 2 (energyData c z) < Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)) := by
  let r := Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2))
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hy := Canonical.CarrierLabels.smoothLabels c (momentumPulse p) 2
  have hpulse : momentumPulse p ≠ 0 := fun h => hp (congrArg (fun z : Label => z.2.2) h)
  have hCont : Continuous (fun α : ℝ => |α| * xNorm 2 (energyData c (momentumPulse p))) := by
    fun_prop
  have hSize := (hCont.continuousAt (x := (0 : ℝ))).eventually_lt_const
    (show |(0 : ℝ)| * xNorm 2 (energyData c (momentumPulse p)) < r by simpa only [abs_zero, zero_mul])
  have hPos : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α := self_mem_nhdsWithin
  filter_upwards [hPos, (energyData_ray_chart c (momentumPulse p)).filter_mono nhdsWithin_le_nhds,
    hSize.filter_mono nhdsWithin_le_nhds] with α hα hChart hBound
  let z := α • momentumPulse p
  have hz : z ≠ 0 := smul_ne_zero hα.ne' hpulse
  have hNorm : 0 < normAmp (energyData c z) := by
    apply lt_of_le_of_ne (show 0 ≤ normAmp (energyData c z) from Real.sqrt_nonneg _)
    intro hzero
    apply hz ((freeEnergy_eq_zero_iff z).mp ?_)
    rw [freeEnergy_eq_normAmp_sq c z, ← hzero, zero_pow (by decide)]
  refine ⟨?_, hChart, hNorm, ?_⟩
  · rw [show α • momentumPulse p = momentumPulse (α • p) by simp [momentumPulse]]
    exact momentum_shift_zero _
  · simpa only [energyData_smul, xNorm_smul α hy] using hBound

end QG.Scalar.Fields
