import QG.Scalar.Dynamics.Einstein.MovingFrames.HighCore
import QG.Scalar.Dynamics.Einstein.MovingFrames.HighInterpolate
import QG.Scalar.Dynamics.Einstein.MovingFrames.HighResidual
import QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion

/-! Repeated and mixed generators on the zero-strength physical word
supply the fixed-scale slope and all high-incident remainders. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private responseActualMarkLetters responseExperimentLetters_valid
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

/-- The two-generator part of Volume II, physical propagation, restricted to the actual
zero-strength suffixes on the finite laboratory bands. -/
def ResponseCorePairs (w : Field x) (s : TestsAtMarks) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
    ∀ v ∈ responseFiniteBands x.F.energy, ∀ y, Graph (x.F.energy.power (46/15)) v y →
      ResponsePairPrice w v (C * L^(46/15 : ℝ) * ‖y‖) (s.flatMap (responseActualMarkLetters w L))

/-- The very same repeated generator which supplies the Taylor coefficient
also prices each one-letter graph on the larger slope domain. -/
theorem response_lab_price_of_pairs (w : Field x) (s : TestsAtMarks) {C L : ℝ}
    (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hPair : ∀ v y, Graph (x.F.energy.power (46/15)) v y →
      ResponsePairPrice w v (C * L^(46/15 : ℝ) * ‖y‖) (s.flatMap (responseActualMarkLetters w L))) :
    ResponseLaboratoryStonePrice w s L (23/15) ((1+C) * L^(23/15 : ℝ)) := by
  intro front rear f hSplit _ _ hy
  have hLp := zero_lt_one.trans_le hL
  apply response_stone_of_square x.F.energy (w.Φ f) (freeOrbit x.F c.quantum).positive
    (responseWordUnitary w 0 rear) (Real.rpow_pos_of_pos hLp _) hC _ hy
  intro v y hv
  obtain ⟨z, z', hz, hz', hzN, _⟩ := hPair v y hv front rear f hSplit
  refine ⟨z, z', hz, hz', ?_⟩
  rw [← Real.rpow_mul_natCast hLp.le, show (23/15 : ℝ) * (↑(2 : ℕ)) = 46/15 by norm_num]
  exact hzN

/-- No strength away from zero occurs in the pair hypothesis. The
resulting derivative is strong on the full 23/15 domain for every scale.
The high estimate includes both signs of every nonzero strength. -/
theorem response_slope_high_of_pairs (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : TestsAtMarks) (hCore : ResponseCorePairs w s) :
    let D (L : ℝ) (v : x.H.E) := deriv (fun b => quantumResponse w s L b v) 0
    (∀ L : ℝ, 1 ≤ L → SlopeAt w s L (D L)) ∧
    ∃ B ≥ (0 : ℝ), ∀ {L b : ℝ}, 1 ≤ L → b ≠ 0 → ∀ {v z : x.H.E},
      (∀ᵐ r ∂x.F.energy.law v, L ≤ r) → Graph (x.F.energy.power (46/15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ B * ‖z‖ := by
  intro D
  obtain ⟨C, hC, hPair⟩ := hCore
  have hFull (L : ℝ) (hL : 1 ≤ L) (v y : x.H.E) (hy : Graph (x.F.energy.power (46/15)) v y) :=
    response_pair_of_core w (s.flatMap (responseActualMarkLetters w L))
      (mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hL) (46/15 : ℝ)))
      (responseFiniteBands_core x.F.energy _) (hPair L hL) hy
  have hSlope (L : ℝ) (hL : 1 ≤ L) : SlopeAt w s L (D L) := by
    have hLp := zero_lt_one.trans_le hL
    have hLab := response_lab_price_of_pairs w s hC hL (hFull L hL)
    have hP : 0 ≤ (1+C) * L^(23/15 : ℝ) := by positivity
    exact (responseSlope_of_finiteBandInsertions w s hLp hP
      (response_finiteBandStone_of_lab w s S hF hL hP hLab)).1
  let N := (s.map fun a => 4 * a.1.length + 1).sum
  have hM : 0 ≤ (N : ℝ)^2 * C := by positivity
  refine ⟨hSlope, ?_⟩
  have hHigh := high_residual_of_taylor w e s S hF hM
  obtain ⟨B, hB, hEstimate⟩ := hHigh (by
    intro L hL v y hy letters
    have hLp := zero_lt_one.trans_le hL
    have hValid (a : ResponseLetter x) (ha : a ∈ letters) : responseLetterValid a :=
      responseExperimentLetters_valid w hLp s a
        (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
    have hN : letters.length = N := by
      have hLen := responseExperimentLetters_length w L s
      simp only [responseExperimentLetters, List.length_cons, List.length_append,
        List.length_nil] at hLen
      dsimp only [letters, N]
      omega
    obtain ⟨d, hd⟩ := response_pair_taylor w v letters (by positivity) hValid (hFull L hL v y hy)
    refine ⟨d, fun r => (hd r).trans_eq ?_⟩
    rw [hN]
    ring)
  exact ⟨B, hB, fun {L b} hL hb => hEstimate D hL hb (hSlope L hL)⟩

end QG.Scalar.Fields
