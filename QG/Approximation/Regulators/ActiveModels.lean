import QG.Approximation.Regulators.TestedSeries

/-! Fix the bare realization once at every active degree. The fallback slots have no occurrence in either comparison. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {c : Constants} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} {L : Bands} {s : Site} {i d : ℕ}

namespace TestedSeries

variable (b : TestedSeries c P L t m)

abbrev jet (s : Site) (d : ℕ) := siteJet P (QG.Geometry.einsteinChart c) b.series d s

abbrev sealedAt (s : Site) (d : ℕ) (w : Wall) : SiteModel c s := b.visits.walled s (d,w)

def bare (s : Site) (d : ℕ) : SiteModel c s := by
  classical
  exact if h : ∃ O : SiteModel c s, ((L.permanent c).ref s).Sees (b.jet s d) O then h.choose
    else b.sealedAt s d ⟨1,by norm_num⟩

theorem sees_bare (hd : Even d) (hi : b.degrees.J (counts s).index ≤ d)
    (hs : InBox (b.degrees.stage d+1) s) :
    ((L.permanent c).ref s).Sees (b.jet s d) (b.bare s d) := by
  obtain ⟨_,_,_,_,ht⟩ := b.built.padded.bare (counts s) hd hi
  have hj : 4 ≤ d := b.degrees.first.trans
    ((b.degrees.increasing.monotone (Nat.zero_le _)).trans hi)
  have he : ∃ O : SiteModel c s, ((L.permanent c).ref s).Sees (b.jet s d) O :=
    (ht s rfl hs).1.realize (P.basis s) (by omega) (fun _ h => by
      rw [Nat.two_mul_div_two_of_even hd]
      exact QG.Geometry.jetList_degree h)
  rw [bare,dite_eq_left he]
  exact he.choose_spec

theorem sees_wall (hd : Even d) (hi : b.degrees.J (counts s).index ≤ d)
    (hs : InBox (b.degrees.stage d+1) s) (w : Wall) :
    ((L.permanent c).ref s).Sees (b.jet s d +
      (w.val * b.series.wall d) • radialOp c.hbar (d/2+1)) (b.sealedAt s d w) := by
  have h := b.built.padded
  obtain ⟨_,_,_,_,ht⟩ := h.bare (counts s) hd hi
  exact QG.Approximation.sees_wall (b.visits.model s d hd w)
    (((ht s rfl hs).1.trial.wall b.series d (b.walls _ _ hd hi _ rfl hs) w).coreTrial)

theorem wall_charge (hd : Even d) (hi : b.degrees.J (counts s).index ≤ d)
    (hs : InBox (b.degrees.stage d+1) s) (w : Wall) :
    let X := outcome (b.sealedAt s d w)
    let Y := outcome (b.bare s d)
    let u := t (counts s)
    Charge c.quantum (coordinates (s.g+s.s)) u.toWordTest X Y (u.ε/8) ∧
      Charge c.quantum (coordinates (s.g+s.s)) (largeTest d) X Y (Cutoffs.dyadic d/2) := by
  obtain ⟨ha,hb⟩ := b.last _ _ hd hi w s rfl hs
  have hX := b.sees_wall hd hi hs w
  have hY := b.sees_bare hd hi hs
  exact ⟨ha _ _ hX hY,hb _ _ hX hY⟩

theorem step_charge (ha : (counts s).index ≤ i) (hs : InBox (i+1) s)
    (hl : b.degrees.J i < d) (hu : d ≤ b.degrees.J (i+1)) (hd : Even d) :
    let X := outcome (b.bare s d)
    let Y := outcome (b.bare s (b.degrees.J i))
    let u := t (counts s)
    Charge c.quantum (coordinates (s.g+s.s)) u.toWordTest X Y (u.spend i) ∧
      Charge c.quantum (coordinates (s.g+s.s)) (largeTest (i+1)) X Y
        (Cutoffs.dyadic (i+1)/2) := by
  obtain ⟨hx,hy⟩ := (b.built.tests i).2 s ha hs d (Finset.mem_Ioc.mpr ⟨hl,hu⟩) hd
  have hi := b.degrees.increasing.monotone ha
  have hX := b.sees_bare hd (hi.trans hl.le) (hs.mono
    (Nat.succ_le_succ (b.degrees.stage_ge hl.le)))
  have hY := b.sees_bare (b.degrees.even i) hi (hs.mono
    (Nat.succ_le_succ (b.degrees.stage_ge le_rfl)))
  exact ⟨hx _ _ hX hY,hy _ _ hX hY⟩

end TestedSeries

end QG.Approximation
