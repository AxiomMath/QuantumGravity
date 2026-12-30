import QG.Approximation.FiniteNets.MatrixMark
import QG.Approximation.FiniteNets.ContinuumColumn

/-! Estimates through each suffix on a test set. The next input order is twice the order needed for one mark. This leaves room for midpoint interpolation in the true energy. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {x : H.E}
    {p q k j n : ℕ} {K : Set Label} {C t : ℝ} {d : Levels k} {v : Fin k → H.E}

inductive Controlled (D : Dynamics H hbar) (K : Set Label) : ℕ → ℕ → Prop
  | nil (p : ℕ) : Controlled D K p 0
  | cons {p q n : ℕ} {C : ℝ} : PulseBound D.energy (current D) K p q C →
      Controlled D K (2*q) n → Controlled D K p (n+1)

theorem PulseBound.orbit (h : PulseBound D.energy (current D) K p q C)
    (x : H.E) (hx : x ∈ regularSet D.energy) (j : ℕ) :
    TotallyBounded ((fun l => realAction (current D) D.energy l x) '' marks K j) := by
  have hs := (compact_dates j).image ((continuous_flight D.energy).comp
    (continuous_id.prodMk (continuous_const (y := x))))
  apply ((totallyBounded_singleton (applied D.energy.operator x)).union
    (hs.totallyBounded.union (h.small x hx))).subset
  rintro _ ⟨l,hl,rfl⟩
  cases l with
  | generator => exact .inl rfl
  | time ζ => exact .inr (.inl ⟨ζ,hl.2,rfl⟩)
  | displacement z => exact .inr (.inr ⟨.move z,hl.1,rfl⟩)
  | field z => exact .inr (.inr ⟨.field z,hl.1,rfl⟩)

structure ColumnBounds (D : Dynamics H hbar) (K : Set Label) (p j n : ℕ) (x : H.E)
    (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  bounded : testedSet D x K j n ⊆ graphBall D.energy p R
  compact : TotallyBounded (testedSet D x K j n)
  rank : ∀ {k : ℕ} {t : ℝ} {d : Levels k} {v : Fin k → H.E}, GridLines D.energy t d v →
    v d.base = x → ∀ w, InList K j n w → d.run (current D) v w ∈ graphBall D.energy p R

namespace ColumnBounds
variable {R : ℝ}

theorem base (hx : x ∈ regularSet D.energy) : ColumnBounds D K p j 0 x (grade D.energy p x) := by
  have hs : testedSet D x K j 0 ⊆ {x} := by
    rintro _ ⟨w,h,rfl⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1)]
    exact rfl
  refine ⟨grade_nonneg ..,fun y hy => ?_,(totallyBounded_singleton _).subset hs,?_⟩
  · rw [Set.mem_singleton_iff.mp (hs hy)]
    exact ⟨hx,le_rfl⟩
  intro k t d v _ hv w hw
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw.1),Levels.run,hv]
  exact ⟨hx,le_rfl⟩

theorem insert {f : H.E → H.E} {y : H.E} (h : PulseBound D.energy (current D) K p q C)
    (hf : StepBound D.energy p q C f) (hy : y ∈ graphBall D.energy (2*q) R) :
    f y ∈ graphBall D.energy p (C * R) := by
  obtain ⟨hz,hb⟩ := hf.1 _ hy.1
  exact ⟨hz,hb.trans (mul_le_mul_of_nonneg_left
    ((grade_mono D.positive hy.1 (by omega : q ≤ 2*q)).trans hy.2) (zero_le_one.trans h.ones))⟩

theorem extend (h : PulseBound D.energy (current D) K p q C) (hx : x ∈ regularSet D.energy)
    (b : ColumnBounds D K (2*q) j n x R) : ColumnBounds D K p j (n+1) x (C * R) := by
  have hC := zero_lt_one.trans_le h.ones
  have hn : x ∈ graphBall D.energy p (C*R) := by
    have hb := b.bounded (Set.mem_image_of_mem (column D x) (show [] ∈ {w | InList K j n w}
      from ⟨Nat.zero_le _,fun _ h => by cases h⟩))
    have := h.higher
    exact ⟨hx, ((grade_mono D.positive hx (by omega : p ≤ 2*q)).trans hb.2).trans
      (le_mul_of_one_le_left b.nonneg h.ones)⟩
  refine ⟨mul_nonneg hC.le b.nonneg,?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    cases w with
    | nil => exact hn
    | cons l w =>
      exact insert h (h.real D.positive (hw.2 l List.mem_cons_self).1)
        (b.bounded ⟨w,⟨Nat.le_of_succ_le_succ hw.1,fun a ha =>
          hw.2 a (List.mem_cons_of_mem _ ha)⟩,rfl⟩)
  · have ht := compact_action (f := realAction (current D) D.energy) D.positive b.nonneg
      hC b.bounded b.compact (fun y hy => h.orbit y (b.bounded hy).1 j) (fun l hl _ _ =>
        step_distance (h.real D.positive hl.1) D.positive)
    apply ((totallyBounded_singleton x).union ht).subset
    rintro _ ⟨w,hw,rfl⟩
    cases w with
    | nil => exact .inl rfl
    | cons l w =>
      exact .inr ⟨l,hw.2 _ List.mem_cons_self,_,⟨w,⟨Nat.le_of_succ_le_succ hw.1,
        fun a ha => hw.2 a (List.mem_cons_of_mem _ ha)⟩,rfl⟩,rfl⟩
  intro k t d v g hv w hw
  cases w with
  | nil => rw [Levels.run,hv]; exact hn
  | cons l w =>
    have hb := b.rank g hv w ⟨Nat.le_of_succ_le_succ hw.1,
      fun a ha => hw.2 a (List.mem_cons_of_mem _ ha)⟩
    have hi := insert h (h.rank (hw.2 l List.mem_cons_self).1 g) hb
    cases l <;> exact hi

end ColumnBounds

theorem Controlled.columns (h : Controlled D K p n) (hx : x ∈ regularSet D.energy) (j : ℕ) :
    ∃ R, ColumnBounds D K p j n x R := by
  induction h with
  | nil => exact ⟨_,ColumnBounds.base hx⟩
  | cons hm _ ih =>
    obtain ⟨R,hR⟩ := ih
    exact ⟨_, hR.extend hm hx⟩

end QG.Approximation
