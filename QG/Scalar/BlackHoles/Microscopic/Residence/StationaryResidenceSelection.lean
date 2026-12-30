import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroEffect
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceBudget

/-! The Haar failure event for the physical opening cutoff, with every
lower contact held fixed. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Matrix

namespace QG.Scalar.Microscopic

open StationaryFirstZeroEffect
open private U from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence

variable {s : IdleLaw.Setting} {d : Mesh s}

/-- Install the variable Haar matrix at the initial level and keep the
same matrices at every other level. -/
def StationaryContactData.withInitial (G : StationaryContactData d) (initial : ℕ)
    (u : LevelMixer (dimension d initial)) : StationaryContactData d :=
  let mixer (m : ℕ) : LevelMixer (dimension d m) :=
    if h : m = initial then h.symm ▸ u else ⟨G.mix m, G.unitary m⟩
  { G with mix := fun m => (mixer m).val, unitary := fun m => (mixer m).property }

theorem StationaryContactData.withInitial_mix_self (G : StationaryContactData d) (initial : ℕ)
    (u : LevelMixer (dimension d initial)) : (G.withInitial initial u).mix initial = u.val := by
  simp [StationaryContactData.withInitial]

theorem StationaryContactData.withInitial_mix_other (G : StationaryContactData d) {initial m : ℕ}
    (u : LevelMixer (dimension d initial)) (hm : m ≠ initial) :
    (G.withInitial initial u).mix m = G.mix m := by
  simp [StationaryContactData.withInitial, hm]

/-- Conditional on the normalized first-zero trace, the literal installed
first-arrival cutoff fails with at most (R^{-q}) Haar mass. The trace is
taken with the initial mixer set to the identity, so it is common to the
whole initial-level Haar experiment. -/
theorem eventually_stationaryResidence_cutoff_budget {ρ a α : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hα : 0 < α) (q : ℝ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (initial : ℕ),
    ρ ≤ d.rate → a * r j ^ α ≤ mass s initial →
    ∀ {c : Constants} (x : Realized c) (H : Null.Harmonics) (G : StationaryContactData d)
      (A : Allocation d) (F : Barrier) (B : ExteriorFallbackMargins d) (p : ℝ),
    main d initial ∨ lowRange d initial →
    Real.sqrt ((initial + 1 : ℕ) + 1) ≤ r s.1 ^ p →
    (effect x H (unmixedAt G initial) A F B initial (initial + 1)).trace.re /
        (dimension d initial : ℝ) ≤ stationaryResidenceThreshold (r s.1) / 8 →
    levelMixerHaar (dimension d initial)
      {u | ¬ StationaryTerminalCutoff x H (U x H (G.withInitial initial u) A F B)
                initial (initial + 1) p} ≤
      ENNReal.ofReal (r s.1 ^ (-q)) := by
  filter_upwards [eventually_stationaryResidence_haar_budget hρ ha hα q] with
    j hj s hs d initial hrate hmass c x H G A F B p hmain hslots htrace
  let E := effect x H (unmixedAt G initial) A F B initial (initial + 1)
  refine (MeasureTheory.measure_mono ?_).trans
    (hj s hs d initial hrate hmass E
      (effect_pos x H (unmixedAt G initial) A F B initial (initial + 1))
      (effect_le_one x H (unmixedAt G initial) A F B initial (initial + 1)) htrace)
  intro u hfail
  by_contra h
  change ¬ ∃ i, stationaryResidenceThreshold (r s.1) < haarBasisDiagonal E u i at h
  apply hfail
  apply StationaryUpperResidence.terminalCutoff_of_firstZero x H (G.withInitial initial u) A F B
    initial hslots
  intro i
  have hbase : unmixedAt (G.withInitial initial u) initial = unmixedAt G initial :=
    unmixedAt_congr initial fun _ hm => G.withInitial_mix_other u hm
  have hdiag := congrArg (fun M => (M i i).re)
    (ordinary_effect_conjugate x H (G.withInitial initial u) A F B initial (initial + 1) hmain)
  rw [hbase, G.withInitial_mix_self, effect_diagonal] at hdiag
  exact hdiag.trans_le (le_of_not_gt (not_exists.mp h i))

end QG.Scalar.Microscopic
