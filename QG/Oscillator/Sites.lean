import QG.Oscillator.Finite
import QG.Cutoffs.Boxes

/-! The common-carrier family, with one reference per site and the given infinite-degree law. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel Construction QG.Geometry

variable {c : Constants} (p : Plan c)

/-- The infinite-degree input is on the axes and coordinates already fixed by the plan. -/
structure InfiniteLaws where
  law : ∀ a : Site, ScalarModel.Oscillator (p.H a) c.hbar a.g a.s
  axes : ∀ a, (law a).B = p.basis a
  coord : ∀ a, (law a).coord = p.coordinates a

variable (r : ∀ a, (p.H a).E)

def atDegree (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    ScalarModel.Oscillator (p.H a) c.hbar a.g a.s :=
  (selected_model c.quantum (p.basis a) (p.coordinates a) (Nat.add_pos_left a.hg _)
    p.series hd w (jetList p.chart p.series (p.basis a) d) (fun _ h => jetList_degree h)
    (r a)).choose

theorem atDegree_model (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    FiniteModel c.quantum (p.basis a) (p.coordinates a) p.series d w
      (jetList p.chart p.series (p.basis a) d) (r a) (atDegree p r a d hd w) :=
  (selected_model c.quantum (p.basis a) (p.coordinates a) (Nat.add_pos_left a.hg _)
    p.series hd w (jetList p.chart p.series (p.basis a) d) (fun _ h => jetList_degree h)
    (r a)).choose_spec.1

theorem atDegree_chosen (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    ChosenGround c.quantum (p.coordinates a) (r a) (atDegree p r a d hd w) :=
  (selected_model c.quantum (p.basis a) (p.coordinates a) (Nat.add_pos_left a.hg _)
    p.series hd w (jetList p.chart p.series (p.basis a) d) (fun _ h => jetList_degree h)
    (r a)).choose_spec.2

theorem atDegree_law (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    FiniteLaw p.chart p.series d w (atDegree p r a d hd w) :=
  (atDegree_model p r a d hd w).law (jetList_spec (p.analytic a) d)

variable (L : InfiniteLaws p)

/-- Even degrees use the genuine finite wall, including the threshold.
The remaining slots take the supplied infinite oscillator. -/
def siteLaw (a : Site) : Level → ScalarModel.Oscillator (p.H a) c.hbar a.g a.s
  | none => L.law a
  | some (d,w) => if hd : Even d then atDegree p r a d hd w else L.law a

theorem siteLaw_even (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    siteLaw p r L a (some (d,w)) = atDegree p r a d hd w := by
  rw [siteLaw, dite_eq_left hd]

def siteOperators : SiteOperators p where
  law := siteLaw p r L
  axes a l := by
    rcases l with _ | ⟨d,w⟩
    · exact L.axes a
    · rw [siteLaw]
      split
      · exact (atDegree_model p r a d ‹_› w).axes
      · exact L.axes a
  sameSpace a l := by
    rcases l with _ | ⟨d,w⟩
    · exact L.coord a
    · rw [siteLaw]
      split
      · exact (atDegree_model p r a d ‹_› w).coord
      · exact L.coord a
  finite a d hd _ w := by
    rw [siteLaw_even p r L a d hd]
    exact atDegree_law p r a d hd w

theorem siteOperators_none (a : Site) :
    (siteOperators p r L).law a none = L.law a := rfl

theorem siteOperators_model (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    FiniteModel c.quantum (p.basis a) (p.coordinates a) p.series d w
      (jetList p.chart p.series (p.basis a) d) (r a)
      ((siteOperators p r L).law a (some (d,w))) := by
  rw [show (siteOperators p r L).law = siteLaw p r L from rfl, siteLaw_even p r L a d hd]
  exact atDegree_model p r a d hd w

theorem siteOperators_phase (hL : ∀ a, Cutoffs.Oriented (L.law a).dyn (r a))
    (a : Site) (l : Level) : Cutoffs.Oriented ((siteOperators p r L).law a l).dyn (r a) := by
  rcases l with _ | ⟨d,w⟩
  · exact hL a
  · by_cases hd : Even d
    · exact (siteOperators_model p r L a d hd w).phase
    · change Cutoffs.Oriented (siteLaw p r L a (some (d,w))).dyn (r a)
      rw [siteLaw, dite_eq_right hd]
      exact hL a

/-- Convert the Hermite inequalities at every enlarged box into the comparison inputs. -/
def trialFamily (r : ∀ a : Site, CorePoly (a.g + a.s)) (κ Δ : Site → ℝ)
    (S : Cutoffs.Schedule p.series)
    (hL : ∀ a, Cutoffs.Oriented (L.law a).dyn (core c.quantum (p.coordinates a) (r a)))
    (ht : ∀ (a : Site) (j : ℕ), 1 ≤ j → Cutoffs.InBox a j →
      ∀ d : ℕ, Even d → S.cut (max (S.index a.g a.s) j) ≤ d → ∀ w : Wall,
        CoreTrial c.quantum (p.coordinates a)
          (addWall p.series d w (jetList p.chart p.series (p.basis a) d)) (r a) (κ a) (Δ a)) :
    Cutoffs.TrialFamily
      (siteOperators p (fun a => core c.quantum (p.coordinates a) (r a)) L).regulator S where
  ref a := core c.quantum (p.coordinates a) (r a)
  kappa := κ
  delta := Δ
  band a := ⟨realize c.hbar (r a), hermite_iff.mpr ⟨r a,rfl⟩, core_rep _ _ _⟩
  finite a j hj ha d hd hn w := by
    have hm := siteOperators_model p (fun a => core c.quantum (p.coordinates a) (r a)) L a d hd w
    exact ⟨(ht a j hj ha d hd hn w).trial hm.wall, hm.phase⟩
  phase := hL

end QG.Oscillator
