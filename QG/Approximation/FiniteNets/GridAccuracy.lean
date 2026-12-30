import QG.Approximation.FiniteNets.ColumnBounds

/-! Telescope at each intermediate suffix. A small error in Hilbert norm is lifted by the independently bounded higher graph before the next unbounded operation. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {x : H.E}
    {p q k j n : ℕ} {K : Set Label} {C t ε : ℝ} {d : Levels k} {v : Fin k → H.E}

theorem Controlled.accuracy (h : Controlled D K p n) (hx : x ∈ regularSet D.energy) (j : ℕ)
    (hε : 0 < ε) :
    ∃ η > 0, ∀ {k : ℕ} {t : ℝ} {d : Levels k} {v : Fin k → H.E}, t ≤ η →
      GridLines D.energy t d v → v d.base = x → Aims v t (testedSet D x K j n) →
      ∀ w, InList K j n w → dist (d.run (current D) v w) (column D x w) ≤ ε := by
  induction h generalizing ε with
  | nil =>
    refine ⟨1,one_pos,?_⟩
    intro k t d v _ _ hb _ w hw
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw.1), Levels.run, hb, column, dist_self]
    exact hε.le
  | @cons p q n C hs hc ih =>
    obtain ⟨R,hr⟩ := hc.columns hx j
    have hR := hr.nonneg
    have hε' := half_pos hε
    obtain ⟨δ,hδ,hsmall⟩ := grade_uniform D.positive hr.nonneg
      (zero_lt_one.trans_le hs.ones) q hε'
    obtain ⟨η,hη,ha⟩ := ih hδ
    let M := (1 + 2 * (j:ℝ)) * R + 2
    have hM : 0 < M := by unfold M; positivity
    refine ⟨min η (ε/2/M),lt_min hη (div_pos hε' hM),?_⟩
    intro k t d v ht g hv hfit w hw
    cases w with
    | nil => rw [Levels.run,hv,column,dist_self]; exact hε.le
    | cons l w =>
      have hl := hw.2 l List.mem_cons_self
      have hw' : InList K j n w :=
        ⟨Nat.le_of_succ_le_succ hw.1, fun a ha' => hw.2 a (List.mem_cons_of_mem _ ha')⟩
      have h₁ : column D x w ∈ testedSet D x K j n := ⟨w,hw',rfl⟩
      have h₂ := hr.bounded h₁
      have ha' := ha (ht.trans (min_le_left ..)) g hv
        (fun _ hy => hfit _ (tested_mono D x K _ _ hy)) w hw'
      have hd := step_distance (hs.rank hl.1 g) D.positive (hr.rank g hv w hw').1 h₂.1
      have he := hd.trans (hsmall _ (hr.rank g hv w hw') _ h₂ ha')
      have he' := (g.mark_error (A := current D) hl.2 h₂.1
        ((le_grade D.positive h₂.1 _).trans h₂.2) (hfit _ (tested_mono D x K j n h₁))
        (hfit _ ⟨l::w,hw,rfl⟩)).trans ((le_div_iff₀ hM).mp (ht.trans (min_le_right ..)))
      have hf := (dist_triangle _ _ _).trans ((add_le_add he he').trans_eq (add_halves _))
      cases l <;> exact hf

end QG.Approximation
