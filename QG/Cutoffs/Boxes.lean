import QG.Cutoffs.Minima

/-! The two different uses of the enlarged boxes in the induction on rectangles. At a fixed
site the box can force a later block. For the two counts, every admitted degree works as
soon as the rectangle index covers the two shape bounds. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

/-- Assigned index and strictly increasing endpoint degrees in the construction.
Only cofinality in the smaller count is used from the total-count ordering. -/
structure Schedule (b : Series) where
  index : ℕ → ℕ → ℕ
  covers : ∀ g s, 0 < g → 0 < s → min g s ≤ index g s
  cut : ℕ → ℕ
  grows : StrictMono cut
  threshold : ∀ g s, 0 < g → 0 < s → cut (index g s) = b.threshold g s

def InBox (a : Site) (j : ℕ) : Prop :=
  (∀ i, |a.tensor i| ≤ j) ∧ ∀ i, |a.scalar i| ≤ j

theorem someBox (a : Site) : ∃ j : ℕ, 1 ≤ j ∧ InBox a j := by
  obtain ⟨g,hg⟩ := a.tensorBound
  obtain ⟨s,hs⟩ := a.scalarBound
  refine ⟨max 1 (max g s), le_max_left _ _,
    fun i => (hg i).trans ?_, fun i => (hs i).trans ?_⟩
  · exact_mod_cast (le_max_left g s).trans (le_max_right 1 _)
  · exact_mod_cast (le_max_right g s).trans (le_max_right 1 _)

theorem settingBox {bg bs : ℕ} {J : ℕ → ℕ → ℕ} (i : Setting bg bs J) :
    InBox (site i) (max 1 (max bg bs)) := by
  constructor
  · intro k
    apply (abs_le.mpr (i.shapeG k).property).trans
    exact_mod_cast (le_max_left bg bs).trans (le_max_right 1 _)
  · intro k
    apply (abs_le.mpr (i.shapeS k).property).trans
    exact_mod_cast (le_max_right bg bs).trans (le_max_right 1 _)

variable {c : Constants} {r : Regulator c}

/-- The second floor and trial cap on the selected family, with the orientation rule. The
same vector works on all boxes, including at infinity. Only its finite Hermite membership
is required of the reference. -/
structure TrialFamily (r : Regulator c) (S : Schedule r.series) where
  ref : ∀ a, (r.H a).E
  kappa : Site → ℝ
  delta : Site → ℝ
  band : ∀ a, ∃ f, Hermite c.hbar f ∧ Represents (r.coordinates a) (ref a) f
  finite : ∀ (a : Site) (j : ℕ), 1 ≤ j → InBox a j →
    ∀ d, Even d → S.cut (max (S.index a.g a.s) j) ≤ d → ∀ strength,
      Trial (r.law a (some (d,strength))) (ref a) (kappa a) (delta a) ∧
      Oriented (r.law a (some (d,strength))).dyn (ref a)
  phase : ∀ a, Oriented (r.law a none).dyn (ref a)

namespace TrialFamily
variable {S : Schedule r.series} (F : TrialFamily r S)

theorem tail (a : Site) :
    ∀ᶠ m in degreeTail a r.series,
      Trial (r.law a (some m)) (F.ref a) (F.kappa a) (F.delta a) ∧
      Oriented (r.law a (some m)).dyn (F.ref a) := by
  obtain ⟨j,hj,hbox⟩ := someBox a
  exact degreeEventually.mpr ⟨_, fun d hd he _ => F.finite a j hj hbox d he hd⟩

include F in
theorem finiteSimple (bg bs : ℕ) :
    ∃ N, ∀ i : Setting bg bs r.series.threshold, N ≤ i.g → N ≤ i.s →
      (r.law (site i) (actualLevel i)).dyn.simple := by
  refine ⟨max 1 (max bg bs), fun i hg hs => ?_⟩
  have h := (le_min hg hs).trans (S.covers i.g i.s i.g_pos i.s_pos)
  have hd : S.cut (max (S.index i.g i.s) (max 1 (max bg bs))) ≤ i.degree := by
    rw [max_eq_left h, S.threshold _ _ i.g_pos i.s_pos]
    exact i.later
  exact (F.finite (site i) _ (le_max_left _ _) (settingBox i) i.degree i.even hd i.wall).1.simple

theorem limits (a : Site)
    (hr : ∀ v, Tendsto (fun m => resolvent (r.law a (some m)) v)
      (degreeTail a r.series) (𝓝 (resolvent (r.law a none) v)))
    (hcore : ∀ f, Hermite c.hbar f → ∀ v, Represents (r.coordinates a) v f →
      ∃ y w, (∀ᶠ m in degreeTail a r.series, Graph (r.law a (some m)).raw v (y m)) ∧
        Tendsto y (degreeTail a r.series) (𝓝 w)) :
    Trial (r.law a none) (F.ref a) (F.kappa a) (F.delta a) ∧
    Tendsto (fun m => (r.law a (some m)).bottom) (degreeTail a r.series)
      (𝓝 (r.law a none).bottom) ∧ GroundAt r a := by
  let _ := degreeNonempty a r.series
  obtain ⟨f,hf,hv⟩ := F.band a
  obtain ⟨_,_,hy,hw⟩ := hcore f hf (F.ref a) hv
  have hi := trialLimit hr ((F.tail a).mono fun _ h => h.1) hy hw
  exact ⟨hi, minimaAt hr (F.tail a) hi (F.phase a)⟩

end TrialFamily
end QG.Cutoffs
