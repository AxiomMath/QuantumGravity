import QG.Approximation.FiniteNets.AmplitudeGauge
import QG.Approximation.FiniteNets.GaugeTests
import QG.Approximation.Symbols.MetricTests
import QG.Boson.LabelBounds

/-! Increasing label tests with totally bounded weighted amplitude images. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Approximation
open Boson.Labels (fieldScale)

set_option autoImplicit false

/-- For each weight order, one increasing family eventually contains every
Schwartz label and has totally bounded images in the weighted amplitude norm. -/
theorem broad_compact_labels (c : Constants) (m : ℕ) :
    ∃ E : ℕ → Set Label, Monotone E ∧ (∀ z : Label, ∀ᶠ n in atTop, z ∈ E n) ∧
      ∀ n, TotallyBounded ((fun z => ampLp (weightAmp (labelWeight m) (amplitude c.hbar z))) '' E n) := by
  obtain ⟨tests, hTests⟩ := gauge_lists (fun _ => m)
  refine ⟨tests.sets 0, tests.grows 0, ?_, ?_⟩
  · intro z
    obtain ⟨j, hj⟩ := tests.cover 0 z
    exact (eventually_ge_atTop j).mono fun n hn => tests.grows 0 hn (mem_of_mem_nhds hj)
  · intro n
    have hScale : 0 < ‖fieldScale c.hbar‖ := by
      unfold fieldScale
      exact norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (mul_pos (by norm_num) c.quantum)).ne'))
    apply tb_lipschitz (hTests 0 n) (mul_pos (by norm_num : (0:ℝ) < 8) hScale)
    intro z _ w _
    have hz := weighted_amplitude_valid m c.quantum z
    have hw := weighted_amplitude_valid m c.quantum w
    rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub hz hw, ampLp_norm (amplitude_sub hz hw),
      ← weightAmp_sub, ← amplitude_sub_label, ← map_sub]
    exact amplitude_gauge c.quantum m (z-w)

end QG.Scalar.Dynamics.Radiation
