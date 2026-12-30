import QG.Approximation.Regulators.Retain
import QG.Approximation.Regulators.ChosenSeries

/-! One common wall price at every active degree, uniform over its whole box and the strength interval. Use the latest completed stage to select the box. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Geometry

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β : Series} {t : Counts → Demand}
    {m : ℕ → ℕ} {q : Degrees} {L : Bands}

def wallTests (L : Bands) (P : WeightedAxes) (C : Chart c) (β : Series)
    (t : Counts → Demand) (q : Degrees) (A : Counts) (d : ℕ) (μ : ℝ) :=
  ∀ s : Site, counts s = A → InBox (q.stage d + 1) s →
    let r := (L.permanent c).ref s
    let T := siteJet P C β d s
    let W := T + μ • radialOp c.hbar (d/2+1)
    Pays r (t A).toWordTest W T ((t A).ε / 8) ∧
      Pays r (largeTest d) W T (Cutoffs.dyadic d / 2)

theorem Built.small_walls
    (h : Built (L.permanent c) P C (wordTests L c t) m q β)
    (A : Counts) (d : ℕ) (hd : Even d) (hi : q.J A.index ≤ d) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), wallTests L P C β t q A d μ := by
  obtain ⟨σ,_,_,_,ht⟩ := h.padded.bare A hd hi
  have hj : 4 ≤ d := q.first.trans ((q.increasing.monotone (Nat.zero_le _)).trans hi)
  have hm := jet_control P C β (L.permanent c) A hd hj
    (a := q.stage d + 1) (b := q.stage d + 1) (σ := σ)
    (fun θ => (ht (A.box θ) rfl (A.square _ θ)).1)
  filter_upwards [hm.wall L (d/2+1) (t A).toWordTest (div_pos (t A).accuracy
    (by norm_num : (0:ℝ) < 8)),hm.wall L (d/2+1) (largeTest d) (half_pos (dyadic_pos d))]
    with μ ha hb s hs hb'
  subst A
  exact ⟨ha (inside s hb'),hb (inside s hb')⟩

structure TestedSeries (c : Constants) (P : WeightedAxes) (L : Bands)
    (t : Counts → Demand) (m : ℕ → ℕ) extends ChosenSeries c P L (wordTests L c t) m where
  last : ∀ A d, Even d → degrees.J A.index ≤ d → ∀ w : Wall,
    wallTests L P (einsteinChart c) series t degrees A d (w.val * series.wall d)

theorem Interpolates.tested (hp : Interpolates P c) (L : Bands) (t : Counts → Demand)
    (m : ℕ → ℕ) : Nonempty (TestedSeries c P L t m) := by
  obtain ⟨q,β,hb⟩ := construct_series hp (L.canCompare c P (einsteinChart c) t) m
  obtain ⟨γ,hγ,he,hw,ht⟩ := hb.walls (wallTests L P (einsteinChart c) β t q) hb.small_walls
  refine ⟨⟨⟨q,γ,hγ,hw,fun A d hd hi w => (ht A d hd hi w).2⟩,?_⟩⟩
  intro A d hd hi w s hs hr
  have hc := (ht A d hd hi w).1 s hs hr
  dsimp only
  rw [siteJet_agree (D := d) (γ := β) (fun j _ => congrFun he j) le_rfl]
  exact hc

theorem tested_series (c : Constants) :
    ∃ P, Interpolates P c ∧ ∀ L t m, Nonempty (TestedSeries c P L t m) := by
  obtain ⟨P,h⟩ := interpolating_axes c
  exact ⟨P,h,h.tested⟩

end QG.Approximation
