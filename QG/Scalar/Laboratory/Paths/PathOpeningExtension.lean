import QG.Scalar.Laboratory.Paths.PathOpeningDiagonal
import QG.Scalar.Laboratory.Paths.PathOpeningGraph
import QG.Spectral.Comparison
import QG.Spectral.Core

/-! The controlled value test of Volume III, Value and slope, on the full joint graph. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- The sector approximation in both coordinates gives a closed graph core
for the shifted joint power, including order zero. -/
private theorem jointPower_annularCore (S : Sectors H) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    IsGraphCore ((S.jointEnergy h 1).power m) (S.annularSpan h : Set H.E) := by
  let A := (S.jointEnergy h 1).power m
  intro v w
  constructor
  · rintro ⟨hv, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu, he⟩ := (S.joint_power_core hh zero_le_one (Nat.cast_nonneg m)).2 ⟨v, hv⟩ ε hε
    refine ⟨(u.val, A u), ⟨hu, u.property, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨(sq_lt_sq₀ (norm_nonneg _) hε.le).mp
        ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt he),
      (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
        ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt he)⟩
  · exact fun hv => graphMem.mpr (closure_minimal (fun _ hp => graphMem.mp hp.2)
      (powerClosed _ _) hv)

/-- Close the shifted physical generator at the same fitted centre as the
annular comparison. No bound on the centre enters the extension constant. -/
theorem pathOpening_extend (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (D : Spectrum H) (U : Unitary H H) (a : ℝ) {C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    (bound : ∀ v ∈ S.annularSpan h, ∀ y, Graph ((S.jointEnergy h 1).power m) v y →
      ∃ z, Graph D.operator (U v) z ∧ ‖z - a • U v‖ ≤ C * ‖y‖)
    (v y : H.E) (hy : Graph ((S.jointEnergy h 1).power m) v y) :
    ∃ z, Graph D.operator (U v) z ∧ ‖z - a • U v‖ ≤ C * ‖y‖ := by
  have hshift (u : H.E) (hu : u ∈ S.annularSpan h) (t : H.E)
      (ht : Graph ((S.jointEnergy h 1).power m) u t) :
      ∃ z, Graph (addSpectrum D (-a)).operator (U u) z ∧ ‖z‖ ≤ C * ‖t‖ := by
    obtain ⟨z, hz, hzn⟩ := bound u hu t ht
    refine ⟨z - a • U u, ?_, hzn⟩
    simpa only [neg_smul, sub_eq_add_neg] using (addSpectrumGraph D (-a) (U u) z).mpr hz
  obtain ⟨z, hz, hn⟩ := extendGraphBound (jointPower_annularCore S hh m)
    (T := (addSpectrum D (-a)).operator) (multClosed _ freqMeas)
    (unitaryOp U) hC hshift hy
  refine ⟨z + a • U v, ?_, by rwa [add_sub_cancel_right]⟩
  apply (addSpectrumGraph D (-a) _ _).mp
  rw [neg_smul, add_neg_cancel_right]
  exact hz

variable {c : Constants} {x : Realized c} {w : Field x} {S : Sectors x.H}
    {l : Layout} {r : ℝ}

/-- It suffices to test the value on controlled annular families. Both the
finite loss and the extension to every residual are consequences. -/
theorem pathOpeningGraph_of_controlled
    (controlled : ∀ i : Path, ∃ a : ℝ → ℝ, ∀ v : ℝ → x.H.E,
      (∀ L, v L ∈ S.annularSpan c.hbar) →
      (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, (S.jointEnergy c.hbar 1).graphBound j (v L) 1) →
      ∀ᶠ L : ℝ in atTop,
        let u := pathResetLoadChart S w l r L i (v L)
        ∃ z, Graph x.D.energy.operator u z ∧ ‖z - a L • u‖ ≤ Real.sqrt (Real.sqrt L)) :
    PathOpeningGraph w S l r := by
  intro i
  let U (L : ℝ) := pathResetLoadChart S w l r L i
  obtain ⟨a, h⟩ := controlled i
  obtain ⟨m, hm⟩ := pathOpening_annular_of_controlled S c.quantum x.D.energy U a h
  refine ⟨m, ?_⟩
  filter_upwards [hm] with L hL
  exact ⟨a L, pathOpening_extend S c.quantum x.D.energy (U L) (a L) (Real.sqrt_nonneg _) hL⟩

end QG.Scalar.Laboratory
