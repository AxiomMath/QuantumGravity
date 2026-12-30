import QG.Scalar.Integration.ClockLines.RegisteredLineRecoil
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellFourierL1
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

/-! The release Fourier kernel on compactly supported sections of the original
label and recoil coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (ReleaseIndex releaseFourier)
open QG.Scalar.Binding.PressureHardWindow (transform window)

set_option autoImplicit false

/-- Compact support makes the square-integrable recoil sections integrable.
For almost every label and recoil frequency, the release Fourier value is the
canonical recoil transform times the hard window factor for every hard frequency. -/
theorem lineKernel_ae (H : Hilbert) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (g : 𝓢(ℝ, ℝ)) (b : ℝ) (f : ReleaseIndex → H.E) (hf : MemLp f 2 (μ.prod volume))
    (N : ℕ) (hN : ∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → f (q, u, X) = 0) :
    ∀ᵐ q ∂μ, ∃ h : MemLp (fun y : Four => f (q, y)) 2 volume,
      ∀ᵐ y : Four ∂volume, ∀ d : ℝ,
        releaseFourier (H := H) g b f (q, d, y) =
          (cis (b * d ^ 2 / 2) * transform (window g (K q.1)) (d - y.1)) •
            (QG.Scalar.Microscopic.RecoilTransform.canonical H).fourier (h.toLp _) y := by
  have hfibre : ∀ᵐ q ∂μ, MemLp (fun y : Four => f (q, y)) 2 volume :=
    Records.RotorFubini.ae_memLp_fibreSection hf
  filter_upwards [hfibre] with q h
  have h₁ : Integrable (fun y : Four => f (q, y)) := by
    let S := Metric.closedBall (0 : Four) (N : ℝ)
    let _ : IsFiniteMeasure ((volume : Measure Four).restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hS : S.indicator (fun y : Four => f (q, y)) = fun y => f (q, y) := by
      funext y
      by_cases hy : y ∈ S
      · exact Set.indicator_of_mem hy _
      · rw [Set.indicator_of_notMem hy]
        simp only [S, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
          not_le, lt_max_iff] at hy
        exact (hN q y.1 y.2 hy).symm
    rw [← hS]
    have hOn : IntegrableOn (fun y : Four => f (q, y)) S :=
      (h.restrict S).integrable (by norm_num)
    exact hOn.integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hsections : ∀ᵐ X : Space3 ∂volume, Integrable (fun u : ℝ => f (q, u, X)) :=
    h₁.prod_left_ae
  have hK : 0 < K q.1 := by
    unfold K r
    positivity
  refine ⟨h, ?_⟩
  filter_upwards [QG.Scalar.Microscopic.RecoilTransform.kernel_of_memLp H h h₁] with y hy d
  rw [QG.Scalar.Binding.PressureHardCentre.releaseFourier_integrable (H := H) g g.continuous g.integrable b f
    (q, d, y) hK hsections, lineRecoil_eq (H := H) h₁, ← hy]

end QG.Scalar.Integration.RegisteredClockBlocks
