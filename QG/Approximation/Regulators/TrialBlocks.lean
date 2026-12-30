import QG.Approximation.Regulators.BandCost
import QG.Approximation.Symbols.Schedule

/-! Pass from one padded block per step, with the old sum fixed on the inner box, to strict bounds at every intermediate degree. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}

structure PreparedBlock (g : Reference hh U) (T : CoreOp n) (E : ℕ → CoreOp n)
    (k u : ℕ) (μ ε : ℝ) : Prop where
  base : g.Trial T
  cost : quadratic hh U g.r T + μ * g.cost k u + ε ≤ g.limit
  errors : ∀ j ∈ Ioc k u, PairBound hh U j (E j)

theorem PreparedBlock.intermediate {g : Reference hh U} {T : CoreOp n} {E : ℕ → CoreOp n}
    {k u m : ℕ} {μ ε : ℝ} (h : PreparedBlock g T E k u μ ε) (hn : 0 < n)
    (hμ : 0 < μ) (hε : 0 < ε) (hm : m ∈ Ioc k u) :
    let A := Reference.padded hbar T k m μ E
    g.StrictTrial A m (μ * ((1/2) * (hbar/2)^m)) ∧ quadratic hh U g.r A + ε ≤ g.limit := by
  obtain ⟨hk,hu⟩ := mem_Ioc.mp hm
  exact ⟨h.base.padding hn h.errors hμ (by linarith [h.cost]) hk hu,
    (add_le_add_left (Reference.padded_cap_le g T h.errors hμ hu) ε).trans h.cost⟩

variable {c : Constants} (p : Plan c)

abbrev References := ∀ a, Reference c.quantum (p.coordinates a)

def bareOp (a : Site) (d : ℕ) : CoreOp (a.g+a.s) :=
  polyQuant c.hbar (jetList p.chart p.series (p.basis a) d)

/-- The new rectangle needs the completed replacement. For an old
rectangle in the inner box every intermediate even jet comes from the
same preceding endpoint and divided errors. -/
def BlockIdentity (q : Degrees) (a : Site) (i : ℕ) (μ : ℝ)
    (T : CoreOp (a.g+a.s)) (E : ℕ → CoreOp (a.g+a.s)) : Prop :=
  bareOp p a (q.J (i+1)) =
    Reference.padded c.hbar T (q.J i/2) (q.J (i+1)/2) μ E ∧
  ((counts a).index ≤ i → InBox (i+1) a →
    T = bareOp p a (q.J i) ∧ ∀ d, Even d → q.J i < d → d ≤ q.J (i+1) →
      bareOp p a d = Reference.padded c.hbar T (q.J i/2) (d/2) μ E)

/-- A single μ at each stage. The slack and occupation cutoff may
depend on the rectangle. All shapes use the same reference family. -/
structure PaddedStages (q : Degrees) (g : References p) : Prop where
  threshold : p.series.threshold = q.threshold
  band : ∀ A : Counts, ∃ l, ∀ a, counts a = A →
    InBand c.quantum (p.coordinates a) l (g a).r
  step : ∀ i, ∃ μ : ℝ, 0 < μ ∧ ∀ A : Counts, A.index ≤ i+1 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, counts a = A → InBox (i+2) a →
      ∃ T E, PreparedBlock (g a) T E (q.J i/2) (q.J (i+1)/2) μ ε ∧
        BlockIdentity p q a i μ T E

namespace PaddedStages
variable {p} {q : Degrees} {g : References p} (h : PaddedStages p q g)
include h

theorem bare (A : Counts) {d : ℕ} (hd : Even d) (had : q.J A.index ≤ d) :
    ∃ σ ε : ℝ, 0 < σ ∧ 0 < ε ∧ ∀ a, counts a = A → InBox (q.stage d + 1) a →
      (g a).StrictTrial (bareOp p a d) (d/2) σ ∧
      quadratic c.quantum (p.coordinates a) (g a).r (bareOp p a d) + ε ≤ (g a).limit := by
  have h0 : q.J 0 ≤ d := (q.increasing.monotone (Nat.zero_le _)).trans had
  obtain ⟨hl,hu⟩ := q.stage_interval h0
  have ha := q.stage_ge had
  have hp := A.pos
  obtain ⟨i,hi⟩ : ∃ i, q.J i < d ∧ d ≤ q.J (i+1) ∧ q.stage d ≤ i+1 ∧
      (d = q.J (i+1) ∨ q.stage d = i) := by
    rcases hl.eq_or_lt with he|he
    · have hpos : 0 < q.stage d := hp.trans_le ha
      have hj : q.stage d - 1 + 1 = q.stage d := Nat.sub_add_cancel hpos
      refine ⟨q.stage d - 1,(q.increasing (Nat.sub_lt hpos one_pos)).trans_eq he,?_,hj.ge,?_⟩
      · rw [hj,he]
      · left; rw [hj,he]
    · exact ⟨q.stage d,he,hu.le,Nat.le_succ _,Or.inr rfl⟩
  obtain ⟨μ,hμ,hm⟩ := h.step i
  obtain ⟨ε,hε,hs⟩ := hm A (ha.trans hi.2.2.1)
  have hc := c.quantum
  refine ⟨μ * ((1/2) * (c.hbar/2)^(d/2)), ε, by positivity, hε, fun a hea hbox => ?_⟩
  obtain ⟨T,E,ht,he⟩ := hs a hea (hbox.mono (Nat.succ_le_succ hi.2.2.1))
  have hw : bareOp p a d = Reference.padded c.hbar T (q.J i/2) (d/2) μ E := by
    rcases hi.2.2.2 with hd'|hd'
    · rw [hd']
      exact he.1
    · have hb : (counts a).index ≤ i := by rw [hea,← hd']; exact ha
      rw [hd'] at hbox
      exact (he.2 hb hbox).2 d hd hi.1 hi.2.1
  rw [hw]
  refine ht.intermediate (Nat.add_pos_left a.hg _) hμ hε (mem_Ioc.mpr ⟨?_,Nat.div_le_div_right hi.2.1⟩)
  have heven := Nat.two_mul_div_two_of_even hd
  omega

end PaddedStages
end QG.Approximation
