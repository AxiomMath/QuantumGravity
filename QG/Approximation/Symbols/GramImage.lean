import QG.Approximation.Symbols.CompactIntegral
import QG.Approximation.Symbols.Scaled

/-! Gram multipliers on a bounded part of the conservation plane. Approximation is required only on the image of that part. -/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

abbrev Window (d : ℕ) (L : ℝ) := ↥(closedBall (0 : Momenta d) L)

variable {d : ℕ} {L : ℝ}

def windowMeasure (d : ℕ) (L : ℝ) : Measure (Window d L) :=
  Measure.comap Subtype.val volume

instance window_finite : IsFiniteMeasure (windowMeasure d L) where
  measure_univ_lt_top := by
    rw [windowMeasure,(MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply,
      Subtype.coe_image_univ]
    exact (isCompact_closedBall _ _).measure_lt_top

theorem window_integral {f : Momenta d → ℂ} (hs : ∀ k, L < ‖k‖ → f k = 0) :
    (∫ k : Window d L, f k ∂windowMeasure d L) = ∫ k, f k := by
  rw [windowMeasure, integral_subtype_comap measurableSet_closedBall f]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk =>
    hs k (by simpa [mem_closedBall] using hk)

theorem gram_continuous {n : ℕ} : Continuous (gram (n := n)) :=
  continuous_pi fun e => ((continuous_apply e.1).inner (continuous_apply e.2)).neg

def samples (d : ℕ) (L : ℝ) : C(Window d L,Edge (d+1) → ℝ) :=
  ⟨fun k => gram (polygon k.val),
    gram_continuous.comp (polygon_continuous.comp continuous_subtype_val)⟩

abbrev Image (d : ℕ) (L : ℝ) := ↥(range (samples d L))

instance image_compact : CompactSpace (Image d L) :=
  isCompact_iff_compactSpace.mp (isCompact_range (samples d L).continuous)

def sample (d : ℕ) (L : ℝ) : C(Window d L,Image d L) :=
  ⟨fun k => ⟨_,mem_range_self k⟩,(samples d L).continuous.subtype_mk _⟩

def gramWord (l : List (Edge (d+1))) : C(Image d L,ℝ) :=
  ⟨fun y => wordValue l y.val,by
    induction l with
    | nil => simpa [wordValue] using (continuous_const (y := (1:ℝ)) (X := Image d L))
    | cons e l ih =>
      simp only [wordValue,List.map_cons,List.prod_cons]
      exact ((continuous_apply e).comp continuous_subtype_val).mul ih⟩

theorem words_total {M : Submodule ℝ C(Image d L,ℝ)} (hc : IsClosed (M : Set C(Image d L,ℝ)))
    (hl : ∀ l, gramWord l ∈ M) (z : C(Image d L,ℝ)) : z ∈ M := by
  let f : Edge (d+1) → C(Image d L,ℝ) :=
    fun e => ⟨fun y => y.val e,(continuous_apply e).comp continuous_subtype_val⟩
  refine products_total f (fun x y hxy => ?_) hc (fun n t => ?_) z
  · by_contra! h
    exact hxy (Subtype.ext (funext h))
  · have he : (∏ i, f (t i)) = gramWord (L := L) (List.ofFn t) := by
      ext x
      rw [ContinuousMap.prod_apply]
      change (∏ i, x.val (t i)) = wordValue (List.ofFn t) x.val
      rw [wordValue,List.map_ofFn,List.prod_ofFn]
      rfl
    exact he.symm ▸ hl (List.ofFn t)

end QG.Approximation
