import QG.Approximation.Regulators.UniformSeries
import QG.Approximation.Regulators.Supplies
import QG.Approximation.Symbols.Common

/-! One majorant on both independent shape boxes at each rectangle. The number graph estimates hold for every fixed order and each polynomial in the original carrier. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Geometry

def Counts.atParameters (A : Counts) (t : Parameter × Parameter) : Site :=
  ⟨A.g,A.s,A.hg,A.hs,t.1.val,t.2.val,t.1.property,t.2.property⟩

theorem counts_parameters (a : Site) : (counts a).atParameters (siteParameters a) = a := rfl

def Counts.box {bg bs : ℕ} (A : Counts) (t : Shape bg × Shape bs) : Site :=
  A.atParameters (boxParameters t)

theorem Counts.box_mem {bg bs : ℕ} (A : Counts) (t : Shape bg × Shape bs) :
    InBox (max bg bs) (A.box t) :=
  ⟨fun j => (abs_le.mpr (t.1 j).property).trans (Nat.cast_le.mpr (le_max_left _ _)),
    fun j => (abs_le.mpr (t.2 j).property).trans (Nat.cast_le.mpr (le_max_right _ _))⟩

def coordinates (n : ℕ) : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc n := LinearIsometryEquiv.refl ℂ _

theorem summable_dyadic : Summable Cutoffs.dyadic :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

namespace WeightedAxes
variable {c : Constants} {P : WeightedAxes} {C : Chart c} {b : Series}
  {H : ∀ a, PlaneBounds C (liftLinear (P.basis a))}
  {q : Degrees} {g : References (P.plan C b H)}
  (h : PaddedStages (P.plan C b H) q g) (hb : BlockPrices (P.plan C b H) q)

def onBox (A : Counts) (bg bs : ℕ) (t : Shape bg × Shape bs) :
    Cutoffs.Expansion (A.g+A.s) :=
  ((h.layers H hb).choose (A.box t)).series

theorem onBox_majorant (A : Counts) (bg bs : ℕ) :
    ∀ᶠ d in atTop, ∀ t ∈ (univ : Set (Shape bg × Shape bs)),
      layerPrice c.quantum (coordinates (A.g+A.s)) d
        ((onBox h hb A bg bs t).layer d) ≤ Cutoffs.dyadic d := by
  let i := max A.index (max bg bs)
  filter_upwards [eventually_gt_atTop (q.J i)] with d hd t _
  exact (h.layers H hb).choose_spec i d hd (A.box t) (le_max_left _ _)
    ((A.box_mem t).mono ((le_max_right _ _).trans (Nat.le_succ _)))

theorem onBox_uniform (A : Counts) (bg bs : ℕ) (R : ℝ) :
    let F := onBox h hb A bg bs
    TendstoUniformlyOn (fun d t => polynomialValue ((F t.1).jet d) t.2)
      (fun t => (F t.1).series.sum t.2) atTop (univ ×ˢ Metric.closedBall 0 R) :=
  uniform_entire c.quantum (coordinates _) _ summable_dyadic (onBox_majorant h hb A bg bs) R

theorem onBox_actions (A : Counts) (bg bs : ℕ) (u : CorePoly (A.g+A.s)) (k : ℕ) :
    let F := onBox h hb A bg bs
    let U := coordinates (A.g+A.s)
    TendstoUniformlyOn (fun d t =>
      core c.quantum U (weight c.quantum U (powerWeight k)
        (polyQuant c.hbar ((F t).jet d) u)))
      (fun t => graphSum c.quantum U k (F t) u) atTop univ ∧
    ∀ t, Graph (numberOp c.quantum U k) ((F t).action c.quantum U u)
      (graphSum c.quantum U k (F t) u) :=
  ⟨uniform_graph_sum c.quantum (coordinates _) _ summable_dyadic
    (onBox_majorant h hb A bg bs) u k,fun t =>
      graph_sum c.quantum (coordinates _) _ summable_dyadic
        (onBox_majorant h hb A bg bs) u k t (mem_univ _)⟩

end WeightedAxes
end QG.Approximation
