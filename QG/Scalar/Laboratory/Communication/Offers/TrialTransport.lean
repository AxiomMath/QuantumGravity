import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingTransport
import QG.Scalar.Laboratory.Controls.LabFreshCalibration

/-! Exact comparison of each supplementary flag row under any working gauge. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.TrialTransport

open ScalarModel ScalarModel.Lab Recognition Canonical.Timing QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type} [Fintype ι] [Fintype β]
  {A : OscFrame w ι} {D : Ordinary A} {J : Unitary x.H x.H} {P : Pilot ι}
  {press : β → (ι → ℕ) → (ι → ℕ)} {o : Fresh A press} {W : Dials A P}
  {n : ℕ} {S t : ℝ} {tag : ℤ}

theorem comparedTrial_rows (hJ : LabWorkingGauge A J)
    (E : ComparedTrial D o W n S tag t) (l : β) (f : Option β) :
    carry J (E.row l f) = freshBranch o l f := by
  have hMeter := WorkingTransport.meter_transport hJ E.meter W E.axes
  have hWriter := WorkingTransport.writer_transport hJ (press l) (E.write l) (o.write l)
    (E.doubles l) (o.doubles l)
  have hCarry (g : ℝ → ℝ) (hg : Continuous g) (hAbs : ∀ u, |g u| ≤ 1) :
      carry J (E.meter.bounded (fun y => (g (E.angle y) : ℂ))) =
        W.joint.bounded (fun y => (g (E.angle y) : ℂ)) := by
    have hBorel : IsBoundedBorel (fun y => (g (E.angle y) : ℂ)) :=
      ⟨(Complex.continuous_ofReal.comp (hg.comp (E.smooth 0).continuous)).measurable, 1,
        fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hAbs (E.angle y)⟩
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := J.surjective v
    rw [carryAt, QG.Spectral.transportBounded hMeter hBorel]
  cases f with
  | none =>
    rw [ComparedTrial.row, freshBranch, E.accept]
    exact (ContinuousLinearMap.ext (carryMul J _ _)).trans
      (congrArg₂ (· * ·) hWriter (hCarry Real.sin Real.continuous_sin Real.abs_sin_le_one))
  | some k =>
    by_cases he : k = l
    · simpa only [ComparedTrial.row, freshBranch, ite_eq_left he, E.reject] using
        hCarry Real.cos Real.continuous_cos Real.abs_cos_le_one
    · simp only [ComparedTrial.row, freshBranch, ite_eq_right he, ← ScaledGate.carryLinear_apply, map_zero]

theorem comparedTrial_adjoint_rows (hJ : LabWorkingGauge A J)
    (E : ComparedTrial D o W n S tag t) (l : β) (f : Option β) :
    carry J (E.row l f).adjoint = (freshBranch o l f).adjoint := by
  rw [carryAdj, comparedTrial_rows hJ E]

end QG.Scalar.Measurements.Laboratory.TrialTransport
