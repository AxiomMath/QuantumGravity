import QG.Cutoffs.Adapters

/-! Quantitative passage from the costs of each finite preparation,
replacement, extension and temporary wall to the two count rectangles. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel

variable {E : Type*} [PseudoMetricSpace E] {q : Approximation.Degrees}
    {a : ℕ} {ε δ : ℝ} {P : ℕ → E} {X : ℕ × Wall → E} {z : E}

/-- Costs of the finite comparison after applying the one site isometry. P is the bare
column. A test can use its own slack. -/
structure StageCosts (q : Approximation.Degrees) (a : ℕ) (ε δ : ℝ) (P : ℕ → E)
    (X : ℕ × Wall → E) (z : E) : Prop where
  slack : 0 ≤ ε
  initial : ∃ u v, dist z u + ε/2 ≤ δ ∧ dist u v ≤ ε/8 ∧ dist v (P (q.J a)) ≤ ε/8
  subsequent : ∀ i ≥ a, ∀ d ∈ q.block i, Even d →
    dist (P (q.J i)) (P d) ≤ dyadic (i+1-a+3) * ε
  wall : ∀ d, Even d → q.J a ≤ d → ∀ t, dist (P d) (X (d,t)) ≤ ε/8

namespace StageCosts

variable (h : StageCosts q a ε δ P X z)
include h

theorem bare {d : ℕ} (hd : Even d) (hl : q.J a ≤ d) :
    dist (P (q.J a)) (P d) ≤ ε/8 := by
  have he (i : ℕ) (hi : a ≤ i) :
      dist (P (q.J a)) (P (q.J i)) + dyadic (i-a+3) * ε ≤ ε/8 := by
    induction hi with
    | refl => rw [dist_self]; norm_num [dyadic]; linarith
    | @step i hi ih =>
      have hm := h.subsequent i hi _ (q.mem_block.mpr
        ⟨q.increasing (Nat.lt_succ_self i),le_rfl⟩) (q.even (i+1))
      have heq : i+1-a+3 = i-a+3+1 := by rw [Nat.succ_sub hi]
      rw [heq, dyadic,pow_succ] at hm ⊢
      rw [dyadic] at ih
      linarith [dist_triangle (P (q.J a)) (P (q.J i)) (P (q.J (i+1)))]
  obtain ⟨hi,hj⟩ := q.stage_interval ((q.increasing.monotone (Nat.zero_le a)).trans hl)
  have hh := he _ (q.stage_ge hl)
  rcases hi.eq_or_lt with ht|ht
  · conv_lhs => rhs; rw [← ht]
    exact (le_add_of_nonneg_right
      (mul_nonneg (by unfold dyadic; positivity) h.slack)).trans hh
  have hm := h.subsequent _ (q.stage_ge hl) d (q.mem_block.mpr ⟨ht,hj.le⟩) hd
  have hw : dyadic (q.stage d+1-a+3) ≤ dyadic (q.stage d-a+3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (dist_triangle _ (P (q.J (q.stage d))) _).trans
    ((add_le_add le_rfl (hm.trans (mul_le_mul_of_nonneg_right hw h.slack))).trans hh)

theorem finalBound {d : ℕ} (hd : Even d) (hl : q.J a ≤ d) (t : Wall) :
    dist (X (d,t)) z ≤ δ := by
  obtain ⟨u,v,hu,hv,hi⟩ := h.initial
  rw [dist_comm]
  linarith [dist_triangle4 z u v (P (q.J a)),dist_triangle4 z (P (q.J a)) (P d) (X (d,t)),
    h.bare hd hl,h.wall d hd hl t]

end StageCosts

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar}
    {V : Placement r C} {Y : FiniteValues r} {Z : Values C.H}

def StageTests.ofCosts (hq : r.series.threshold = q.threshold) (m : ℕ → ℕ)
    (L : ∀ n, Mixed n → ℕ → Set (Sample n))
    (nested : ∀ n w, Monotone (L n w))
    (cover : ∀ n w z, ∃ k, L n w k ∈ nhds z)
    (cost : ∀ n w (a : Site), let j := eligible m a.g a.s
      0 < j → m j ≤ min a.g a.s → InBox a j → ∀ z ∈ L n w j, ∃ ε P,
        StageCosts q (Approximation.countIndex a.g a.s) ε (j : ℝ)⁻¹ P
          (fun t => V a (Y a t n w z)) (Z n w z)) : StageTests r C V Y Z :=
  .ofLists m L nested cover fun n w a hj hm hb z hz d hd hl t => by
    rw [hq] at hl
    obtain ⟨_,_,h⟩ := cost n w a hj hm hb z hz
    exact h.finalBound hd hl t

end QG.Cutoffs
