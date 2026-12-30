import QG.Recognition.Events

/-! Strong countable additivity and the scalar laws on the entire space. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open Finsupp

variable {X ι A β : Type} [MeasurableSpace X] {H : Hilbert} {x : ι → H.E}

theorem contractionsOnTotal (hx : Total x) {l : Filter β} (U : β → Op H) (V : Op H)
    (hu : ∀ i v, ‖U i v‖ ≤ ‖v‖) (hv : ∀ v, ‖V v‖ ≤ ‖v‖)
    (hl : ∀ j, Tendsto (fun i => U i (x j)) l (𝓝 (V (x j)))) (v : H.E) :
    Tendsto (fun i => U i v) l (𝓝 (V v)) := by
  have hs (f : ι →₀ ℂ) :
      Tendsto (fun i => U i (linearCombination ℂ x f)) l (𝓝 (V (linearCombination ℂ x f))) := by
    simp only [linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ => (hl j).const_smul (f j)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hx v (ε / 3) (by positivity)
  let w := linearCombination ℂ x f
  filter_upwards [Metric.tendsto_nhds.mp (hs f) (ε / 3) (by positivity)] with i hi
  apply lt_of_le_of_lt (dist_triangle4 _ (U i w) (V w) _)
  have hu' : dist (U i v) (U i w) ≤ dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact hu i _
  have hv' : dist (V w) (V v) ≤ dist v w := by
    rw [dist_comm (V w), dist_eq_norm, dist_eq_norm, ← map_sub]; exact hv _
  change dist v w < _ at hf
  change dist (U i w) (V w) < _ at hi
  linarith

theorem Events.nested (E : Events H X) {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (v : H.E) :
    dist (E.P s v) (E.P t v) = Real.sqrt (‖E.P t v‖ ^ 2 - ‖E.P s v‖ ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq (𝕜 := ℂ),
    E.pair hs ht, Set.inter_eq_left.mpr hst, E.expect hs, RCLike.re_to_complex, Complex.ofReal_re]
  congr 1
  ring

structure PVM (H : Hilbert) (X : Type) [MeasurableSpace X] extends Events H X where
  add : ∀ D : ℕ → Set X, (∀ n, MeasurableSet (D n)) → Pairwise (fun i j => Disjoint (D i) (D j)) →
    ∀ v, HasSum (fun n => P (D n) v) (P (⋃ n, D n) v)
  law : H.E → Measure X
  finite : ∀ v, IsFiniteMeasure (law v)
  mass : ∀ v s, MeasurableSet s → (law v).real s = ‖P s v‖ ^ 2

def fromSpectral (S : Spectral H X) : PVM H X where
  P := S.P
  unit := S.unit
  symm := S.symm
  inter := S.inter
  add := S.add
  law := S.law
  finite := S.finite
  mass := S.mass

theorem scalarLaw (E : Events H X) (he : E.P ∅ = 0)
    (ha : ∀ D : ℕ → Set X, (∀ n, MeasurableSet (D n)) →
      Pairwise (fun i j => Disjoint (D i) (D j)) →
      ∀ v, HasSum (fun n => E.P (D n) v) (E.P (⋃ n, D n) v)) (v : H.E) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ s, MeasurableSet s → μ.real s = ‖E.P s v‖ ^ 2 := by
  let m := fun s : Set X => ENNReal.ofReal (‖E.P s v‖ ^ 2)
  have h0 : m ∅ = 0 := by simp [m, he]
  have hu (D : ℕ → Set X) (hd : ∀ i, MeasurableSet (D i))
      (hp : Pairwise (fun i j => Disjoint (D i) (D j))) :
      m (⋃ i, D i) = ∑' i, m (D i) := by
    have hs : HasSum (fun n => ‖E.P (D n) v‖ ^ 2) (‖E.P (⋃ n, D n) v‖ ^ 2) := by
      have h := Complex.hasSum_re ((ha D hd hp v).mapL (innerSL ℂ v))
      simp only [innerSL_apply_apply, E.expect (hd _), E.expect (MeasurableSet.iUnion hd),
        Complex.ofReal_re] at h
      exact h
    exact (congrArg ENNReal.ofReal hs.tsum_eq.symm).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable)
  let μ := Measure.ofMeasurable (fun s _ => m s) h0 (fun {D} => hu D)
  have hm (s : Set X) (hs : MeasurableSet s) : μ s = m s :=
    Measure.ofMeasurable_apply _ hs
  refine ⟨μ, ⟨by rw [hm _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩, fun s hs => ?_⟩
  rw [measureReal_def, hm _ hs]
  exact ENNReal.toReal_ofReal (sq_nonneg _)

variable {F : TestsL2 X A} {R : Action F H} {μ : ι → Measure X}
    {E : Events H X} (h : ∀ i, Represents R (x i) (μ i))
    (hp : ∀ s, MeasurableSet s → ∀ i, E.P s (x i) = (h i).vec (ind s))

include hp in
theorem initialMass {s : Set X} (hs : MeasurableSet s) (i : ι) :
    ‖E.P s (x i)‖ ^ 2 = (μ i).real s := by
  let := (h i).finite
  apply Complex.ofReal_injective
  rw [← E.expect hs, hp _ hs, (h i).diagonal (bbLp _ (indBB hs)), indIntegral _ hs]

include hp in
theorem projectUnion (hx : Total x) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hd : Disjoint s t) : E.P (s ∪ t) = E.P s + E.P t := by
  apply onTotal hx
  intro i
  let := (h i).finite
  have hi : ind (s ∪ t) = ind s + ind t := Set.indicator_union_of_disjoint hd _
  rw [hp _ (hs.union ht), _root_.add_apply, hp _ hs, hp _ ht, hi,
    (h i).add (bbLp _ (indBB hs)) (bbLp _ (indBB ht))]

include hp in
theorem projectEmpty (hx : Total x) : E.P ∅ = 0 := by
  apply onTotal hx
  intro i
  simp [hp _ MeasurableSet.empty, Represents.vec]

include hp in
theorem projectHasSum (hx : Total x) (D : ℕ → Set X) (hd : ∀ n, MeasurableSet (D n))
    (hj : Pairwise (fun i j => Disjoint (D i) (D j))) (v : H.E) :
    HasSum (fun n => E.P (D n) v) (E.P (⋃ n, D n) v) := by
  let W := fun s : Finset ℕ => ⋃ n ∈ s, D n
  have hw (s : Finset ℕ) : MeasurableSet (W s) :=
    MeasurableSet.biUnion s.countable_toSet fun n _ => hd n
  have hf (s : Finset ℕ) : ∑ n ∈ s, E.P (D n) = E.P (W s) := by
    induction s using Finset.induction_on with
    | empty => simp [W, projectEmpty h hp hx]
    | @insert a s ha ih =>
      have du : Disjoint (D a) (W s) := by
        apply Set.disjoint_left.mpr
        intro p hpa hw'
        obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hw'
        exact Set.disjoint_left.mp (hj (show a ≠ i from by rintro rfl; contradiction)) hpa hpi
      have ew : W (insert a s) = D a ∪ W s := by simp [W]
      rw [ew, projectUnion h hp hx (hd a) (hw s) du, Finset.sum_insert ha, ih]
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, E.P (D n) v) atTop _
  simp_rw [← _root_.sum_apply, hf]
  have hm := MeasurableSet.iUnion hd
  apply contractionsOnTotal hx (fun s => E.P (W s)) _ (fun s => E.contract (hw s)) (E.contract hm)
  intro i
  let := (h i).finite
  have hs : HasSum (fun n => μ i (D n)) (μ i (⋃ n, D n)) := by
    rw [measure_iUnion hj hd]
    exact ENNReal.summable.hasSum
  have hl : Tendsto (fun s => (μ i).real (W s)) atTop (𝓝 ((μ i).real (⋃ n, D n))) := by
    apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hs).congr
    intro s
    rw [measureReal_def, show μ i (W s) = ∑ n ∈ s, μ i (D n) from
      measure_biUnion_finset (fun _ _ _ _ hij => hj hij) (fun n _ => hd n)]
    rfl
  rw [tendsto_iff_dist_tendsto_zero]
  have he (s : Finset ℕ) : W s ⊆ ⋃ n, D n :=
    Set.iUnion₂_subset fun n _ => Set.subset_iUnion D n
  simp only [E.nested (hw _) hm (he _), initialMass h hp hm, initialMass h hp (hw _)]
  simpa using ((tendsto_const_nhds (x := (μ i).real (⋃ n, D n))).sub hl).sqrt

theorem existsPVM (hx : Total x) (hh : ∀ i, Represents R (x i) (μ i)) :
    ∃ B : PVM H X, ∀ s, MeasurableSet s → ∀ i, B.P s (x i) = (hh i).vec (ind s) := by
  obtain ⟨E, hp⟩ := projectionEvents hx hh
  have ha := projectHasSum hh hp hx
  choose law hfin hm using scalarLaw E (projectEmpty hh hp hx) ha
  exact ⟨⟨E, ha, law, hfin, hm⟩, hp⟩

end QG.Recognition
