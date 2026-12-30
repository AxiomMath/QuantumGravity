import QG.Approximation.Regulators.ActiveModels

/-! Accumulate the assigned errors from the first endpoint to any even intermediate cutoff. One and the same benchmark works at all cutoffs, with or without their walls. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {c : Constants} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} {L : Bands} {s : Site} {i d : ℕ}

namespace TestedSeries
variable (b : TestedSeries c P L t m)

theorem arrived (hs : InBox ((counts s).index+1) s) :
    L.Approx c s (t (counts s)).toWordTest (b.jet s (b.degrees.J (counts s).index))
      ((t (counts s)).ε / 4) := by
  have he : (counts s).index - 1 + 1 = (counts s).index :=
    Nat.sub_add_cancel (counts s).pos
  have h := (b.built.tests ((counts s).index-1)).1 s he.symm (hs.mono (by omega))
  rw [he] at h
  exact h

variable {x : Outcome (oscillatorSpace (s.g+s.s))}

theorem endpoints (hs : InBox ((counts s).index+1) s)
    (h : Charge c.quantum (coordinates (s.g+s.s)) (t (counts s)).toWordTest
      (outcome (b.bare s (b.degrees.J (counts s).index))) x ((t (counts s)).ε/4))
    (hi : (counts s).index ≤ i) :
    Charge c.quantum (coordinates (s.g+s.s)) (t (counts s)).toWordTest
      (outcome (b.bare s (b.degrees.J i))) x ((t (counts s)).total i) := by
  induction i, hi using Nat.le_induction with
  | base => exact h.mono ((t (counts s)).first _)
  | succ i hi ih =>
    have h₁ := (b.step_charge hi (hs.mono (Nat.succ_le_succ hi))
      (b.degrees.increasing (Nat.lt_succ_self _)) le_rfl (b.degrees.even _)).1
    exact (h₁.trans ih).mono ((t (counts s)).succ i).le

theorem accumulated (hs : InBox ((counts s).index+1) s)
    (h : Charge c.quantum (coordinates (s.g+s.s)) (t (counts s)).toWordTest
      (outcome (b.bare s (b.degrees.J (counts s).index))) x ((t (counts s)).ε/4))
    (hd : Even d) (hi : b.degrees.J (counts s).index ≤ d) :
    ∃ i, Charge c.quantum (coordinates (s.g+s.s)) (t (counts s)).toWordTest
      (outcome (b.bare s d)) x ((t (counts s)).total i) := by
  have hj := b.degrees.stage_ge hi
  obtain ⟨hl,hu⟩ := b.degrees.stage_interval
    ((b.degrees.increasing.monotone (Nat.zero_le _)).trans hi)
  have he := b.endpoints hs h hj
  rcases hl.eq_or_lt with hl|hl
  · exact ⟨_,hl ▸ he⟩
  have h₁ := (b.step_charge hj (hs.mono (Nat.succ_le_succ hj)) hl hu.le hd).1
  exact ⟨_,(h₁.trans he).mono ((t (counts s)).succ _).le⟩

theorem benchmark (hs : InBox ((counts s).index+1) s) :
    ∃ x, (L.input (counts s)).Benchmark c (L.δ (counts s)) (siteParameters s) x ∧
      ∀ d, Even d → b.degrees.J (counts s).index ≤ d →
        Charge c.quantum (coordinates (s.g+s.s)) (t (counts s)).toWordTest
          (outcome (b.bare s d)) x (t (counts s)).ε ∧
        ∀ w : Wall, Charge c.quantum (coordinates (s.g+s.s)) (t (counts s)).toWordTest
          (outcome (b.sealedAt s d w)) x (t (counts s)).ε := by
  obtain ⟨x,hx,ho⟩ := b.arrived hs
  have hb := b.sees_bare (b.degrees.even (counts s).index) le_rfl
    (hs.mono (Nat.succ_le_succ (b.degrees.stage_ge le_rfl)))
  refine ⟨x,hx,fun d hd hi => ?_⟩
  obtain ⟨i,h⟩ := b.accumulated hs (ho _ hb) hd hi
  have hf := (t (counts s)).last i
  exact ⟨h.mono ((le_add_of_nonneg_left (div_pos (t _).accuracy
    (by norm_num : (0:ℝ) < 8)).le).trans hf),fun w =>
    ((b.wall_charge hd hi (hs.mono (Nat.succ_le_succ (b.degrees.stage_ge hi))) w).1.trans h).mono hf⟩

end TestedSeries

end QG.Approximation
