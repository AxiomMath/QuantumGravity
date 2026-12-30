import QG.Approximation.Symbols.Ports
import QG.Approximation.Symbols.Conservation
import QG.Geometry.Constraints.FlatIntegral

/-! Exact Fourier representation of a leading geometric integral. All finite sums run over actual inverse-metric pairings. -/

noncomputable section
open MeasureTheory Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {n d : ℕ} {F : Pattern n} {E : Type} [DecidableEq E]

theorem slot_product_integrable (f : Fin (d+1) → Test) :
    Integrable (fun x => ∏ i, f i x) := by
  simp_rw [Fin.prod_univ_succ]
  refine (f 0).integrable.mul_bdd (c := ∏ i : Fin d,
    SchwartzMap.seminorm ℝ 0 0 (f i.succ)) ?_ ?_
  · exact (continuous_finsetProd _ fun i _ => (f i.succ).continuous).aestronglyMeasurable
  filter_upwards with x
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i.succ).norm_le_seminorm ℝ x)

def derivativeFactor (k : Space3) (j : Axis) := Complex.I * (⟪k,axis j⟫_ℝ:ℂ)

theorem slot_prefix (c : Constants) (a : SourceTensor) (l t : List Axis) (v : Label) (k : Space3) :
    analyze (flatSlot c a l.length (l ++ t) v) k =
      (l.map (derivativeFactor k)).prod * analyze (baseSlot c a t v) k := by
  induction l with
  | nil => simp [flatSlot]
  | cons i l ih =>
    rw [List.length_cons,List.cons_append,flatSlot,ContinuousLinearMap.comp_apply,
      analyze_deriv,ih,List.map_cons,List.prod_cons,mul_assoc (derivativeFactor k i)]
    rfl

namespace Ports
variable (p : Ports F E)

def tests (c : Constants) (v : Fin n → Label) (a : E → Axis) (i : Fin n) : Test :=
  flatSlot c (F.field i) (p.deriv i).length ((p.indices i).map a) (v i)

theorem tests_fourier (c : Constants) (v : Fin n → Label) (a : E → Axis) (i) (k : Space3) :
    analyze (p.tests c v a i) k =
      ((p.deriv i).map (derivativeFactor k ∘ a)).prod *
        analyze (baseSlot c (F.field i) ((p.base i).map a) (v i)) k := by
  rw [tests,indices,List.map_append,← List.length_map a (as := p.deriv i),slot_prefix,
    List.map_map]

variable [Fintype E]

theorem tests_product (c : Constants) (v : Fin n → Label) (x : Space3) :
    flatDensity c p.contraction x v = ∑ a : E → Axis, ∏ i, p.tests c v a i x := by
  rw [flatDensity,flat_sum (b := p.ends) rfl]
  refine sum_congr rfl fun a _ => prod_congr rfl fun i _ => ?_
  rw [p.factors,tests,flatSlot_apply]
  rfl

def vertex (c : Constants) (v : Fin n → Label) (k : Momenta n) : ℂ :=
  ∑ a : E → Axis, ∏ i,
    ((p.deriv i).map (derivativeFactor (k i) ∘ a)).prod *
      analyze (baseSlot c (F.field i) ((p.base i).map a) (v i)) (k i)

variable {G : Pattern (d+1)} (q : Ports G E)

theorem vertex_polygon (c : Constants) (v : Fin (d+1) → Label) (k : Momenta d) :
    q.vertex c v (polygon k) = ∑ a : E → Axis, fourierTrace (q.tests c v a) k := by
  simp only [fourierTrace,q.tests_fourier,vertex]

theorem vertex_integrable (c : Constants) (v : Fin (d+1) → Label) :
    Integrable (fun k => q.vertex c v (polygon k)) := by
  simp_rw [vertex_polygon]
  exact integrable_finsetSum _ fun _ _ => trace_integrable _

theorem integral_vertex (c : Constants) (h : 2 ≤ d+1) (v : Fin (d+1) → Label) :
    (∫ k, q.vertex c v (polygon k)) =
      (angularVolume:ℂ)^d * ↑(flatIntegral c q.contraction h v) := by
  rw [← (flat_integral c q.contraction h v).2]
  simp_rw [vertex_polygon,tests_product]
  rw [integral_finsetSum _ (fun _ _ => trace_integrable _),
    integral_finsetSum _ (fun _ _ => slot_product_integrable _),Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun a _ => conservation_plane _

end Ports
end QG.Approximation
