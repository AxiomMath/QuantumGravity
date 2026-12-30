import QG.Spectral.Calculus
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.Dini

/-! Complex differentiability of a curve in a maximal spectral graph. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel QG.Spectral QG.Recognition

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

/-- The norm continuity of the graph values makes the holomorphic spectral
cuts converge locally uniformly. -/
theorem differentiable_graph (A : Spectrum H) {X Y : ℂ → H.E}
    (hX : Differentiable ℂ X) (hY : Continuous (fun z => ‖Y z‖ ^ 2))
    (hGraph : ∀ z, Graph A.operator (X z) (Y z)) :
    Differentiable ℂ Y := by
  let F (n : ℕ) (z : ℂ) : H.E := A.bounded (cut freq n) (X z)
  have hBand (n : ℕ) (z : ℂ) : F n z = A.P (band freq n) (Y z) :=
    (graphBandIff A freqMeas).mp (hGraph z) n
  have hDiff (n : ℕ) : Differentiable ℂ (F n) :=
    (A.bounded (cut freq n)).differentiable.comp hX
  have hLimit (z : ℂ) : Tendsto (fun n => F n z) atTop (𝓝 (Y z)) := by
    simpa only [hBand] using bandLimit A freqMeas (Y z)
  have hMono : Monotone (fun n (z : ℂ) => ‖F n z‖ ^ 2) := by
    intro n m hnm z
    let := A.finite (Y z)
    change ‖F n z‖ ^ 2 ≤ ‖F m z‖ ^ 2
    rw [hBand n z, hBand m z, ← A.mass _ _ (bandMeas freqMeas n),
      ← A.mass _ _ (bandMeas freqMeas m)]
    exact measureReal_mono fun t ht => (show ‖freq t‖ ≤ (n : ℝ) from ht).trans (Nat.cast_le.mpr hnm)
  have hSquared : TendstoLocallyUniformly (fun n (z : ℂ) => ‖F n z‖ ^ 2)
      (fun z => ‖Y z‖ ^ 2) atTop :=
    Monotone.tendstoLocallyUniformly_of_forall_tendsto
      (fun n => (hDiff n).continuous.norm.pow 2) hMono hY (fun z => (hLimit z).norm.pow 2)
  have hTail (n : ℕ) (z : ℂ) : dist (Y z) (F n z) ^ 2 = ‖Y z‖ ^ 2 - ‖F n z‖ ^ 2 := by
    rw [hBand n z, dist_eq_norm]
    let s := band freq n
    let v := Y z
    change ‖v - A.P s v‖ ^ 2 = ‖v‖ ^ 2 - ‖A.P s v‖ ^ 2
    have hs : MeasurableSet s := bandMeas freqMeas n
    have hId : A.P s (A.P s v) = A.P s v := by
      simpa only [Set.inter_self, mul_apply_eq_comp] using
        (DFunLike.congr_fun (A.inter s s hs hs) v).symm
    have hOrth : ⟪A.P s v, v - A.P s v⟫_ℂ = 0 := calc
      _ = ⟪v, A.P s (v - A.P s v)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, (A.symm s hs).adjoint_eq]
      _ = 0 := by rw [map_sub, hId, sub_self, inner_zero_right]
    have hPythagoras := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜 := ℂ) (A.P s v) (v - A.P s v) hOrth
    rw [show A.P s v + (v - A.P s v) = v by abel] at hPythagoras
    linarith only [hPythagoras]
  have hUniform : TendstoLocallyUniformly F Y atTop := by
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε z
    obtain ⟨U, hU, hEventually⟩ :=
      Metric.tendstoLocallyUniformly_iff.mp hSquared (ε ^ 2) (sq_pos_of_pos hε) z
    refine ⟨U, hU, hEventually.mono fun n hn u hu => ?_⟩
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    rw [hTail]
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hn u hu)
  exact differentiableOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hUniform).differentiableOn
    (.of_forall fun n => (hDiff n).differentiableOn) isOpen_univ)

end QG.Scalar.Measurements.Laboratory
