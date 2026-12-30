import QG.Witness.DisplacedControl

/-! A countable family suffices once the compact bounds hold.
The labels need only be dense in the Schwartz topology. -/

noncomputable section
open Filter TopologicalSpace
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Cutoffs Recognition

theorem denseExtension {T V ι α : Type*} [TopologicalSpace T] [PseudoMetricSpace V]
    {f : α → T} {X : ι → T → V} {Y : T → V} {l : Filter ι}
    (hf : DenseRange f) (hy : Continuous Y)
    (h : ∀ j, Tendsto (fun i => X i (f j)) l (𝓝 (Y (f j))))
    (he : ∀ z ε, 0 < ε → ∀ᶠ p in l ×ˢ 𝓝 z, dist (X p.1 p.2) (X p.1 z) < ε)
    (z : T) : Tendsto (fun i => X i z) l (𝓝 (Y z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : 0 < ε/3 := by positivity
  obtain ⟨_,hi,_,hu,hb⟩ := eventually_prod_iff.mp (he z _ ht)
  obtain ⟨_,⟨hv,hv'⟩,j,rfl⟩ := mem_closure_iff_nhds.mp (hf z) _
    (hu.and (Metric.tendsto_nhds.mp (hy.tendsto z) _ ht))
  filter_upwards [hi,Metric.tendsto_nhds.mp (h j) _ ht] with i hi' hj
  have ha : dist (X i (f j)) (X i z) < ε/3 := hb hi' hv
  have hd : dist (Y (f j)) (Y z) < ε/3 := hv'
  refine lt_of_le_of_lt (dist_triangle4 _ (X i (f j)) (Y (f j)) _) ?_
  rw [dist_comm (X i z)]
  linarith

variable {hbar : ℝ} {C : Continuum hbar} {f : ℕ → Label}

theorem totalOfDense (C : Continuum hbar) (hf : DenseRange f) :
    Total (C.D.displaced ∘ f) := by
  apply (totalSpan _).mpr
  apply Dense.of_closure
  apply ((totalSpan _).mp (coreTotal C.core)).mono
  rw [← Submodule.topologicalClosure_coe]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  apply closure_mono (Submodule.subset_span (R := ℂ))
  rw [Set.range_comp]
  exact mem_closure_image (C.strong C.D.S.vacuum).continuousAt (hf z)

variable {A : Arrays hbar} {X : ∀ i, Values (A.H i)} {J : ∀ i, Unitary (A.H i) C.H}

def ProbeLimits (A : Arrays hbar) (C : Continuum hbar) (J : ∀ i, Unitary (A.H i) C.H)
    (f : ℕ → Label) : Prop := ∀ j, Tendsto (fun i => J i ((A.osc i).dyn.displaced (f j)))
      A.grid.tail (𝓝 (C.D.displaced (f j)))

theorem ProbeLimits.all (hv : ProbeLimits A C J f) (hf : DenseRange f)
    (hb : WordBounds A.grid.tail X) (hx : ∀ i, Runs (A.osc i).dyn (X i))
    (z : Label) :
    Tendsto (fun i => J i ((A.osc i).dyn.displaced z)) A.grid.tail (𝓝 (C.D.displaced z)) := by
  let _ := gridCountable A.grid
  refine denseExtension (X := fun i u => J i ((A.osc i).dyn.displaced u))
    hf (C.strong C.D.S.vacuum) hv ?_ z
  intro g ε hε
  simp only [LinearIsometryEquiv.dist_map]
  have h := hb.displacedNear hx (fun _ => oscillatorHalfStep _) 0 g hε
  simp only [displacedZero] at h
  exact h

end QG.Witness
