import QG.Cutoffs.Install

/-! Inputs of the single-switch construction on the plan, indexed
before the oscillator at infinity exists. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Geometry

variable {c : Constants} {p : Plan c}

/-- Finite arithmetic on a single site. The relative errors are tested
on Hermite sums. The expansion includes every integer degree. -/
structure Layers (p : Plan c) (a : Site) where
  series : Expansion (a.g+a.s)
  jets : ∀ d, Jet p.chart p.series (p.basis a) d (series.jet d)
  radial : RadialTests c.quantum (p.coordinates a) series

def Layers.ofPlanes {q : Approximation.Degrees} {a : Site}
    (hp : PlaneBounds p.chart (liftLinear (p.basis a)))
    (h : PriceTests q (restriction p.chart p.series (p.basis a)))
    (t : RadialTests c.quantum (p.coordinates a) (restricted h)) : Layers p a :=
  ⟨restricted h, restrictedSpec h hp (p.analytic a), t⟩

/-- The fixed band reference and the two finite inequalities with the enlarged-box
threshold. The reference is chosen once per site. -/
structure Visits (p : Plan c) where
  schedule : Schedule p.series
  band : ∀ a : Site, CorePoly (a.g+a.s)
  κ : Site → ℝ
  Δ : Site → ℝ
  trial : ∀ (a : Site) (j : ℕ), 1 ≤ j → InBox a j →
    ∀ d, Even d → schedule.cut (max (schedule.index a.g a.s) j) ≤ d → ∀ w,
      CoreTrial c.quantum (p.coordinates a)
        (addWall p.series d w (jetList p.chart p.series (p.basis a) d)) (band a) (κ a) (Δ a)

namespace Visits

variable (V : Visits p)

def ref (a : Site) := core c.quantum (p.coordinates a) (V.band a)

/-- Only the even slots are used, including all intermediate degrees. -/
def walled (a : Site) (m : ℕ × Wall) : ScalarModel.Oscillator (p.H a) c.hbar a.g a.s :=
  if h : Even m.1 then atDegree p V.ref a m.1 h m.2
  else atDegree p V.ref a 0 ⟨0,rfl⟩ m.2

theorem model (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    FiniteModel c.quantum (p.basis a) (p.coordinates a) p.series d w
      (jetList p.chart p.series (p.basis a) d) (V.ref a) (V.walled a (d,w)) := by
  rw [walled, dite_eq_left hd]
  exact atDegree_model _ _ _ _ _ _

theorem tail (a : Site) :
    ∀ᶠ m in degreeTail a p.series,
      Trial (V.walled a m) (V.ref a) (V.κ a) (V.Δ a) ∧ Oriented (V.walled a m).dyn (V.ref a) := by
  obtain ⟨j,hj,hbox⟩ := someBox a
  refine degreeEventually.mpr ⟨V.schedule.cut (max (V.schedule.index a.g a.s) j),
    fun d hd he _ w => ?_⟩
  have h := V.model a d he w
  exact ⟨(V.trial a j hj hbox d he hd w).trial h.wall,h.phase⟩

theorem onCore (a : Site) (L : Layers p a) :
    OnPolynomials (degreeTail a p.series) (V.walled a) c.quantum (p.coordinates a)
      (L.series.action c.quantum (p.coordinates a)) := by
  intro f
  have hd : Tendsto Prod.fst (degreeTail a p.series) atTop :=
    tendsto_comap.mono_left inf_le_left
  have h := ((L.series.jetLimit c.quantum (p.coordinates a) f).comp hd).add
    (wallImageZero c.quantum (p.coordinates a) p.series f a)
  rw [add_zero] at h
  refine ⟨_,degreeEventually.mpr ⟨0,fun d _ he _ w => ?_⟩,h⟩
  have hq := jet_unique (jetList_spec (p.analytic a) d) (L.jets d)
  have hg := (V.model a d he w).wall.graph f
  rw [wall_quant_core, polyQuant_eq_weyl,
    symbol_eq_of_real (fun x => congrFun hq (realPoint x)), ← polyQuant_eq_weyl] at hg
  exact hg

end Visits
end QG.Cutoffs
