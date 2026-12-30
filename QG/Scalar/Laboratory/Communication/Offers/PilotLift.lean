import QG.Scalar.Laboratory.Dials.LabCircleLiftNorm
import QG.Scalar.Laboratory.Dials.LabCircleReachedBranch

/-! A uniform bound on differences of two inputs to the same pulse lift. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Means Ordinary Step Frequency ω)
open private labCircle_fibre_symm_continuous from QG.Scalar.Laboratory.Dials.LabCircleReachedBranch

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {slots : List (ℝ × ℝ)} {C : Circle D S ε y g slots} {r : ℕ}

private theorem liftPacket_sub (B : DialBank x r) (s : Preset) (a : ℝ)
    {f h : ℝ → x.H.E} (hf : Continuous f) (hh : Continuous h) :
    liftPacket B C s a (fun θ => f θ - h θ) =
      liftPacket B C s a f - liftPacket B C s a h := by
  have hPhase (k : Frequency r) : Continuous (QG.Scalar.Laboratory.labCirclePhase C (ω k) a) := by
    unfold QG.Scalar.Laboratory.labCirclePhase cis
    have hψ : Continuous C.ψ := (C.pulse.1 0).continuous
    fun_prop
  unfold liftPacket
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change B.V s k ((4 * C.weight r : ℝ)⁻¹ •
    (∫ θ in (-C.Δ)..C.Δ, QG.Scalar.Laboratory.labCirclePhase C (ω k) a θ • (f θ - h θ))) = _
  have hF : Continuous (fun θ => QG.Scalar.Laboratory.labCirclePhase C (ω k) a θ • f θ) := (hPhase k).smul hf
  have hH : Continuous (fun θ => QG.Scalar.Laboratory.labCirclePhase C (ω k) a θ • h θ) := (hPhase k).smul hh
  simp_rw [smul_sub]
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hH.intervalIntegrable _ _), smul_sub, map_sub]
  rfl

/-- Differences are measured on the pulse interval at the original date.
The bound has no additional dependence on the dial rank or stock dimension. -/
theorem liftPacket_sub_norm_le (P : Trajectory C) (hS : 0 < S) (a : Icc (-S) (4 * S))
    (B : DialBank x r) (s : Preset) (hw : 0 < C.weight r)
    {f h : ℝ → x.H.E} (hf : Continuous f) (hh : Continuous h)
    {R : ℝ} (hR : 0 ≤ R) (hBound : ∀ θ, |θ| ≤ C.Δ → ‖f θ - h θ‖ ≤ R) :
    ‖liftPacket B C s a f - liftPacket B C s a h‖ ≤ R / C.weight r := by
  let v (θ : ℝ) := (P.U θ a).symm (f θ - h θ)
  have hv : Continuous v :=
    Recognition.continuousAction (fun θ => (P.U θ a).symm)
      (labCircle_fibre_symm_continuous P a) (hf.sub hh)
  have hV (θ : ℝ) (hθ : |θ| ≤ C.Δ) : ‖v θ‖ ≤ R := by
    rw [show ‖v θ‖ = ‖f θ - h θ‖ from (P.U θ a).symm.norm_map _]
    exact hBound θ hθ
  rw [← liftPacket_sub B s a hf hh]
  simpa only [v, LinearIsometryEquiv.apply_symm_apply] using
    QG.Scalar.Laboratory.labCircleLiftPacket_norm_le P hS a hv hR hV B s hw

end QG.Scalar.Measurements.Laboratory
