import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

/-! Finite annular nets for totally bounded amplitude sequences. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private amplitude_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false

/-- Density of annular amplitudes gives a finite annular net for a sequence
whose Lebesgue amplitude classes have totally bounded range. -/
theorem orbit_probe_net {v : ℕ → Amp} (hv : ∀ n, Amplitude (v n))
    (hCompact : TotallyBounded (range fun n => ampLp (v n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set Amp, S.Finite ∧ (∀ g ∈ S, Annular g) ∧
      ∀ n, ∃ g ∈ S, normAmp (v n - g) ≤ ε := by
  obtain ⟨J, hSubset, hFinite, hCover⟩ :=
    Metric.finite_approx_of_totallyBounded hCompact (ε / 2) (half_pos hε)
  let : Finite J := hFinite
  have hApprox (z : J) : ∃ g, Annular g ∧ dist z.val (ampLp g) < ε / 2 := by
    obtain ⟨n, hn⟩ := hSubset z.property
    obtain ⟨g, hg, hNear⟩ := annular_approx_amp (hv n) (half_pos hε)
    exact ⟨g, hg, by rwa [← hn, amplitude_dist (hv n) hg.1]⟩
  choose g hg hNear using hApprox
  refine ⟨range g, finite_range g, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hg z
  · intro n
    obtain ⟨a, ha, hBall⟩ := mem_iUnion₂.mp (hCover (mem_range_self n))
    let z : J := ⟨a, ha⟩
    refine ⟨g z, mem_range_self z, ?_⟩
    rw [← amplitude_dist (hv n) (hg z).1]
    exact ((dist_triangle _ z.val _).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hBall) (hNear z)).trans_eq (add_halves ε))).le

end QG.Scalar.Dynamics.Einstein
