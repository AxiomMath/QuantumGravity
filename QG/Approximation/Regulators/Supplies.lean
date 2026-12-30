import QG.Approximation.Regulators.Increments
import QG.Approximation.Regulators.BlockPrices
import QG.Approximation.Regulators.SiteBounds
import QG.Cutoffs.Adapters

/-! The selected construction as finite input to the cutoff comparison. All thresholds,
orientations, Taylor layers and wall strengths are those of the one plan. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Geometry

variable {c : Constants} {p : Plan c} {q : Degrees} {g : References p}
    {μ : ℕ → ℝ} {a : Site} {m : ℕ}

theorem jet_action (P : Cutoffs.Expansion (a.g+a.s))
    (he : ∀ d, Jet p.chart p.series (p.basis a) d (P.jet d)) (d : ℕ) :
    polyQuant c.hbar (P.jet d) = bareOp p a d := by
  have ht := jet_unique (he d) (jetList_spec (p.analytic a) d)
  rw [bareOp,polyQuant_eq_weyl,polyQuant_eq_weyl,
    symbol_eq_of_real fun x => congrFun ht (realPoint x)]

theorem Paired.bounds (h : Paired p q μ) (ha : (counts a).index ≤ m) (hb : InBox (m+1) a)
    (P : Cutoffs.Expansion (a.g+a.s))
    (he : ∀ d, Jet p.chart p.series (p.basis a) d (P.jet d)) :
    Cutoffs.PairBounds q m μ c.quantum (p.coordinates a) P := by
  refine ⟨fun i _ => h.pos i,fun i hi j hj v => ?_⟩
  obtain ⟨E,hE,hT⟩ := h.pair i a (ha.trans hi) (hb.mono (Nat.succ_le_succ hi)) j hj
  dsimp only
  rw [← P.pair c.quantum (p.coordinates a),Cutoffs.Expansion.evenSum,
    Cutoffs.Expansion.evenSum, jet_action P he, jet_action P he]
  exact hE.scaled hT v

/-- The same sequence of scales for all counts. Use the first box
large enough for this site as a finite prefix. -/
def Paired.radial (h : Paired p q μ) (a : Site) (P : Cutoffs.Expansion (a.g+a.s))
    (he : ∀ d, Jet p.chart p.series (p.basis a) d (P.jet d)) :
    Cutoffs.RadialTests c.quantum (p.coordinates a) P :=
  let b := (covered a).choose
  let m := max b (counts a).index
  Cutoffs.RadialTests.ofBlocks (h.bounds (le_max_right _ _ : (counts a).index ≤ m)
    ((covered a).choose_spec.2.mono ((le_max_left _ _).trans (Nat.le_succ _))) P he)

namespace PaddedStages
variable (h : PaddedStages p q g) (hw : WallFits q g p.series.wall)
include h

def visits : Cutoffs.Visits p where
  schedule := Cutoffs.ofDegrees q h.threshold
  band a := (g a).r
  κ a := (g a).κ
  Δ a := (g a).Δ
  trial a j _ ha d hd hi w := h.core_trial hw a j ha d hd hi w

theorem layers (H : ∀ a, PlaneBounds p.chart (liftLinear (p.basis a)))
    (b : BlockPrices p q) :
    ∃ L : ∀ a, Cutoffs.Layers p a, ∀ i d, q.J i < d →
      ∀ a, (counts a).index ≤ i → InBox (i+1) a →
        layerPrice c.quantum (p.coordinates a) d ((L a).series.layer d) ≤ Cutoffs.dyadic d := by
  obtain ⟨μ,hμ⟩ := h.paired
  obtain ⟨P,hP,hp⟩ := b.expansions H
  exact ⟨fun a => ⟨P a,hP a,hμ.radial a (P a) (hP a)⟩,hp⟩

variable (H : ∀ a, PlaneBounds p.chart (liftLinear (p.basis a))) (b : BlockPrices p q)
    (B : Cutoffs.FiniteBlocks (h.visits hw) (h.visits hw).values)

def finiteData : Cutoffs.FiniteData p := ⟨h.visits hw,(h.layers H b).choose,B⟩

theorem infinite_ground (a : Site) :
    let A := ((h.finiteData hw H b B).regulator.law a none)
    A.bottom ∈ Set.Icc (g a).κ (g a).limit ∧ A.dyn.simple ∧
    7 / 8 ≤ ‖Cutoffs.groundProjection A.dyn (refVector g a)‖ ^ 2 ∧
    0 < (⟪refVector g a,A.dyn.S.vacuum⟫_ℂ).re ∧
    ∀ v y, Graph A.dyn.energy.operator v y → ⟪v,A.dyn.S.vacuum⟫_ℂ = 0 →
      (7 * (g a).Δ / 8) * ‖v‖ ^ 2 ≤ (⟪v,y⟫_ℂ).re := by
  let I := h.finiteData hw H b B
  have ht := I.trial a
  refine ⟨⟨bottom_floor ht,ht.cap⟩,ht.simple,ht.projectionBound,?_,fun _ _ => ht.separated⟩
  have he := ht.phase (I.model a).phase
  exact lt_of_lt_of_eq (norm_pos_iff.mpr ht.projectionNe)
    ((congrArg Complex.re he).trans (Complex.ofReal_re _)).symm

end PaddedStages
end QG.Approximation
