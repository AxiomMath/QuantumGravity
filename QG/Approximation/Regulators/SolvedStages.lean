import QG.Approximation.Regulators.Endpoints

/-! The constructed series on the fixed axes. A single global wall sequence can pay any extra tests eventual at positive zero. It is installed after the pre-wall induction. -/

noncomputable section
open Filter Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Geometry QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β : Series} {q : Degrees}
    {r : Permanent c} {t : BlockTests} {m : ℕ → ℕ}

def solvedPlan (P : WeightedAxes) (C : Chart c) (β : Series) :=
  P.plan C β (fun _ => plane_bounds C _)

def changeWalls (β : Series) (η : ℕ → ℝ)
    (hη : ∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d:ℝ)+2)^2)) :=
  { β with wall := η, confine := hη }

namespace Built

variable (h : Built r P C t m q β)
include h

theorem padded : PaddedStages (solvedPlan P C β) q r.ref := by
  refine ⟨h.threshold,r.band,fun i => ?_⟩
  obtain ⟨μ,hμ,_,hs⟩ := h.reached i
  refine ⟨μ,hμ,fun A ha => ?_⟩
  obtain ⟨ε,hε,hb⟩ := hs A ha
  refine ⟨ε,hε,fun s he ht => ?_⟩
  obtain ⟨T,E,hb',hd,ho⟩ := (hb s he ht).block
  exact ⟨T,E,hb',hd,fun hj hu => ⟨(ho ⟨hj,hu⟩).1,
    fun d hd h₁ h₂ => (ho ⟨hj,hu⟩).2 d (mem_Ioc.mpr ⟨h₁,h₂⟩) hd⟩⟩

theorem prices : BlockPrices (solvedPlan P C β) q := by
  intro i s ha hb d hd
  obtain ⟨_,_,_,hs⟩ := h.reached i
  obtain ⟨_,_,h'⟩ := hs (counts s) (ha.trans (Nat.le_succ _))
  rw [q.block_eq] at hd
  obtain ⟨v,hv,he,hp⟩ :=
    (h' s rfl (hb.mono (Nat.le_succ _))).small ⟨ha,hb⟩ d hd
  refine ⟨v,hv,?_,hp⟩
  funext z
  rw [← eval_symbol,← eval_symbol,he]
  rfl

theorem tests (i : ℕ) : Performs t P C β i (q.J i) (q.J (i+1)) := by
  obtain ⟨_,_,_,hs⟩ := h.reached i
  constructor
  · intro s he hb
    obtain ⟨_,_,h'⟩ := hs (counts s) he.le
    exact (h' s rfl hb).first he
  intro s ha hb
  obtain ⟨_,_,h'⟩ := hs (counts s) (ha.trans (Nat.le_succ _))
  exact (h' s rfl (hb.mono (Nat.le_succ _))).later ⟨ha,hb⟩

theorem change (η : ℕ → ℝ) (hη : ∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d:ℝ)+2)^2)) :
    Built r P C t m q (changeWalls β η hη) :=
  ⟨h.start,h.threshold,h.price,h.floor,fun i =>
    (h.reached i).freeze (fun _ _ => rfl) (q.increasing.monotone (Nat.le_succ _))⟩

theorem walls (W : Counts → ℕ → ℝ → Prop)
    (hw : ∀ A d, Even d → q.J A.index ≤ d → ∀ᶠ ρ in 𝓝[>] (0:ℝ), W A d ρ) :
    ∃ β' : Series, Built r P C t m q β' ∧ β'.coeff = β.coeff ∧
      WallFits (p := solvedPlan P C β') q r.ref β'.wall ∧
      ∀ A d, Even d → q.J A.index ≤ d → ∀ w : Wall,
        W A d (w.val * β'.wall d) ∧ w.val * β'.wall d *
          radialCeiling c.hbar (A.g+A.s) (d/2+1) d < Cutoffs.dyadic d := by
  obtain ⟨η,hη,ht,hw'⟩ := h.padded.walls W hw
  exact ⟨_,h.change η hη,rfl,ht,hw'⟩

end Built

theorem series_walls (hi : Interpolates P c) (h : CanCompare r P C t) (m : ℕ → ℕ) :
    ∃ q β, Built r P C t m q β ∧ WallFits (p := solvedPlan P C β) q r.ref β.wall ∧
      ∀ (A : Counts) d, Even d → q.J A.index ≤ d → ∀ w : Wall,
        w.val * β.wall d * radialCeiling c.hbar (A.g+A.s) (d/2+1) d < Cutoffs.dyadic d := by
  obtain ⟨q,β,hb⟩ := construct_series hi h m
  obtain ⟨γ,hγ,_,hw,ht⟩ := hb.walls (fun _ _ _ => True)
    (fun _ _ _ _ => Eventually.of_forall fun _ => trivial)
  exact ⟨q,γ,hγ,hw,fun _ _ he hd w => (ht _ _ he hd w).2⟩

end QG.Approximation
