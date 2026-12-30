import QG.Cutoffs.ShapeStep
import QG.Cutoffs.TwoCutoffs

/-! On a fixed count rectangle, let the shape vary with both choices
of wall. At a common limiting shape every suffix has the same limit
on both sides. The projection phase only enters at the empty word. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs.PaddedData
open ScalarModel Construction Oscillator Spectral QG.Geometry QG.Approximation

variable {c : Constants} {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    (A : Counts) (j : ℕ)

variable {α Ω : Type} {n : ℕ} {K : Set (Sample n)} (hK : IsCompact K)
    {z : Ω → K}
    {X : (ℕ × Wall) × Shapes j → Ω → Values (axesSpace A)}
    {x : (ℕ × Wall) × Shapes j → Ω → (axesSpace A).E}
    {x₀ : Shapes j → Ω → (axesSpace A).E}
    (hr : ∀ᶠ i in onShapes A j b, ∀ t, Runs (D.law A j i.2 (some i.1)).dyn (X i t) (x i t))
    (hb : ∀ w : Mixed n, BoundedPowers (onShapes A j b)
      (fun _ => number c.quantum (axesMap A)) (fun i t => X i t n w (z t)))
    (hx : TendstoUniformly (fun m (a : Shapes j × Ω) => x (m,a.1) a.2)
      (fun a => x₀ a.1 a.2) (shapeTail A j b))

include hK hr hb hx in
theorem commonLimit (w : Mixed n) (u : Ultrafilter α) (m m' : α → ℕ × Wall)
    (θ : α → Shapes j) (t : α → Ω) (hm : Tendsto m u (shapeTail A j b))
    (hm' : Tendsto m' u (shapeTail A j b)) :
    ∃ v, Tendsto (fun i => X (m i,θ i) (t i) n w (z (t i))) u (𝓝 v) ∧
      Tendsto (fun i => X (m' i,θ i) (t i) n w (z (t i))) u (𝓝 v) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨θ₀,hθ⟩ := compactSample u θ
  obtain ⟨z₀,hz⟩ := compactSample u (fun i => z (t i))
  have ht := acrossPair hm θ
  have ht' := acrossPair hm' θ
  induction w with
  | nil =>
    obtain ⟨v,hv⟩ := (hb []).extract u ht t
    refine ⟨v,hv,?_⟩
    have hi : Tendsto (fun i => x (m i,θ i) (t i)) u (𝓝 v) :=
      hv.congr' ((ht.eventually hr).mono fun i h => (h (t i)).start _ _)
    have hi₀ : Tendsto (fun i => x₀ (θ i) (t i)) u (𝓝 v) := by
      apply hi.congr_dist
      simp_rw [dist_comm (x _ _)]
      exact alongUniform hx hm (fun i => (θ i,t i))
    have hi' : Tendsto (fun i => x (m' i,θ i) (t i)) u (𝓝 v) :=
      hi₀.congr_dist (alongUniform hx hm' (fun i => (θ i,t i)))
    exact hi'.congr' ((ht'.eventually hr).mono fun i h => ((h (t i)).start _ _).symm)
  | cons a w ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨M,_,hM⟩ := hb w 1
    simp only [Nat.cast_one] at hM
    obtain ⟨y,hy⟩ := (hb (a::w)).extract u ht t
    obtain ⟨y',hy'⟩ := (hb (a::w)).extract u ht' t
    have h := D.movingStep A j a hm hθ hK hz hv hy
      ((ht.eventually hM).mono fun i h => h (t i))
      ((ht.eventually hr).mono fun i h => (h (t i)).step n a w (z (t i)))
    have h' := D.movingStep A j a hm' hθ hK hz hv' hy'
      ((ht'.eventually hM).mono fun i h => h (t i))
      ((ht'.eventually hr).mono fun i h => (h (t i)).step n a w (z (t i)))
    rw [graphUnique h' h] at hy'
    exact ⟨y,hy,hy'⟩

include hK hr hb hx in
theorem uniformGraph (w : Mixed n) (k : ℕ)
    {Y : (ℕ × Wall) × Shapes j → Ω → (axesSpace A).E} {V : Shapes j → Ω → (axesSpace A).E}
    (hg : ∀ᶠ i in onShapes A j b, ∀ t, Graph (numberOp c.quantum (axesMap A) k)
      (X i t n w (z t)) (Y i t))
    (hl : ∀ θ t, Tendsto (fun m => Y (m,θ) t) (shapeTail A j b) (𝓝 (V θ t))) :
    TendstoUniformly (fun m (a : Shapes j × Ω) => Y (m,a.1) a.2)
      (fun a => V a.1 a.2) (shapeTail A j b) := by
  let _ := degreeNonempty (shapeSite A (center j)) b
  refine uniformOfPair (fun t : Shapes j × Ω => hl t.1 t.2) ?_
  intro α u m m' a hm hm'
  let θ := fun i => (a i).1
  let t := fun i => (a i).2
  obtain ⟨v,hv,hv'⟩ := D.commonLimit A j hK (z := z) hr hb hx w u m m' θ t hm hm'
  have ht := acrossPair hm θ
  have ht' := acrossPair hm' θ
  obtain ⟨y,hy,hy₀⟩ := (hb w).graphLimit ht t hv k (w := fun i => Y (m i,θ i) (t i))
    ((ht.eventually hg).mono fun i h => h (t i))
  obtain ⟨y',hy',hy₀'⟩ := (hb w).graphLimit ht' t hv' k (w := fun i => Y (m' i,θ i) (t i))
    ((ht'.eventually hg).mono fun i h => h (t i))
  have h := hy₀.dist hy₀'
  rwa [graphUnique hy' hy,dist_self] at h

end QG.Cutoffs.PaddedData
