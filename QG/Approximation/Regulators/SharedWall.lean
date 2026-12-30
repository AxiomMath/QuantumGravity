import QG.Approximation.Regulators.TrialBlocks
import QG.Cutoffs.Blocks
import QG.Oscillator.Sites

/-! A single degree wall for every active count, the whole next box, the finite occupations and the additional word tests. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Geometry

variable {c : Constants} {p : Plan c} {q : Degrees} {g : References p}

def setWalls (p : Plan c) (η : ℕ → ℝ)
    (hη : ∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d:ℝ)+2)^2)) : Plan c :=
  {p with series := {p.series with wall := η, confine := hη}}

def WallCap (q : Degrees) (g : References p) (A : Counts) (d : ℕ) (ρ : ℝ) : Prop :=
  ∀ a, counts a = A → InBox (q.stage d + 1) a →
    quadratic c.quantum (p.coordinates a) (g a).r (bareOp p a d) +
      ρ * quadratic c.quantum (p.coordinates a) (g a).r (radialOp c.hbar (d/2+1)) <
      (g a).limit

def WallFits (q : Degrees) (g : References p) (η : ℕ → ℝ) : Prop :=
  ∀ A : Counts, ∀ d, Even d → q.J A.index ≤ d → WallCap q g A d (2 * η d)

namespace PaddedStages
variable (h : PaddedStages p q g)
include h

theorem small_wall (A : Counts) (d : ℕ) (hd : Even d) (had : q.J A.index ≤ d) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), WallCap q g A d ρ := by
  obtain ⟨l,hl⟩ := h.band A
  obtain ⟨_,ε,_,hε,ht⟩ := h.bare A hd had
  filter_upwards [self_mem_nhdsWithin,
    small_cost hε (radialCeiling c.hbar (A.g+A.s) (d/2+1) l)] with ρ hρ hc
  intro a ha ha'
  have hr := (hl a ha).radial_form_le (d/2+1)
  rw [(g a).unit, one_pow, mul_one] at hr
  rw [← ha] at hc
  change ρ * radialCeiling c.hbar (a.g+a.s) (d/2+1) l < ε at hc
  have hb := (mul_le_mul_of_nonneg_left hr (le_of_lt (show 0 < ρ from hρ))).trans_lt hc
  exact (add_lt_add_right hb _).trans_le (ht a ha ha').2

theorem walls (P : Counts → ℕ → ℝ → Prop)
    (ht : ∀ A d, Even d → q.J A.index ≤ d → ∀ᶠ ρ in 𝓝[>] (0:ℝ), P A d ρ) :
    ∃ η : ℕ → ℝ, (∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d:ℝ)+2)^2)) ∧
      WallFits q g η ∧ ∀ A d, Even d → q.J A.index ≤ d → ∀ w : Wall,
        P A d (w.val * η d) ∧ w.val * η d *
          radialCeiling c.hbar (A.g+A.s) (d/2+1) d < Cutoffs.dyadic d := by
  have hd (d : ℕ) : 0 < Cutoffs.dyadic d := by unfold Cutoffs.dyadic; positivity
  obtain ⟨η,hη,hr⟩ := chooseWalls q (fun A d ρ => WallCap q g A d ρ ∧ P A d ρ ∧
    ρ * radialCeiling c.hbar (A.g+A.s) (d/2+1) d < Cutoffs.dyadic d)
    (fun A d he hi => (h.small_wall A d he hi).and
      ((ht A d he hi).and (small_cost (hd d) _)))
  exact ⟨η,hη,fun A d he hi => (hr A d he hi ⟨2,by norm_num⟩).1,
    fun A d he hi w => (hr A d he hi w).2⟩

theorem core_trial (hw : WallFits q g p.series.wall) (a : Site) (j : ℕ) (ha : InBox j a)
    (d : ℕ) (hd : Even d) (had : q.J (max (counts a).index j) ≤ d) (w : Wall) :
    CoreTrial c.quantum (p.coordinates a)
      (addWall p.series d w (jetList p.chart p.series (p.basis a) d)) (g a).r (g a).κ (g a).Δ := by
  have h0 := (q.increasing.monotone (le_max_left _ _)).trans had
  have hb := ha.mono ((le_of_max_le_right (q.stage_ge had)).trans (Nat.le_succ _))
  obtain ⟨_,_,_,_,ht⟩ := h.bare (counts a) hd h0
  exact ((ht a rfl hb).1.trial.wall p.series d (hw _ d hd h0 a rfl hb) w).coreTrial

/-- Construct the finite operators before comparing their phases. The terminal phase is the
sole phase hypothesis. -/
def trials (hw : WallFits q g p.series.wall) (L : InfiniteLaws p)
    (hL : ∀ a, Cutoffs.Oriented (L.law a).dyn (core c.quantum (p.coordinates a) (g a).r)) :
    Cutoffs.TrialFamily (siteOperators p (fun a =>
      core c.quantum (p.coordinates a) (g a).r) L).regulator
      (Cutoffs.ofDegrees q h.threshold) :=
  trialFamily p L (fun a => (g a).r) (fun a => (g a).κ) (fun a => (g a).Δ)
    _ hL (fun a j _ ha d hd hi w => h.core_trial hw a j ha d hd hi w)

theorem replace (η : ℕ → ℝ) (hη : ∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d:ℝ)+2)^2)) :
    PaddedStages (setWalls p η hη) q g :=
  ⟨h.threshold, h.band, h.step⟩

end PaddedStages
end QG.Approximation
