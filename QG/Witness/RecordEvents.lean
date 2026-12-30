import QG.Witness.Posterior

/-! An adaptive step reads its whole prior record. First handle
arbitrary Borel subsets of the product, then integrate the unnormalized
output on each such subset. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X Y S ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S]

theorem measurableSections {L : X → Set Y → ℂ}
    (ha : ∀ x, SigmaAdditive (L x)) (hm : ∀ D, MeasurableSet D → Measurable fun x => L x D)
    {D : Set (X × Y)} (hd : MeasurableSet D) :
    Measurable fun x => L x (Prod.mk x ⁻¹' D) := by
  classical
  induction D, hd using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => exact hm _ .empty
  | basic D h =>
    obtain ⟨A,hA,B,hB,rfl⟩ := h
    have he (x) : L x (Prod.mk x ⁻¹' (A ×ˢ B)) = A.indicator (fun t => L t B) x := by
      rw [Set.mk_preimage_prod_right_eq_if]
      split
      · rw [Set.indicator_of_mem ‹_›]
      rw [Set.indicator_of_notMem ‹_›, (ha x).empty]
    simpa only [he] using (hm B hB).indicator hA
  | compl D hd ih =>
    have he (x) : L x (Prod.mk x ⁻¹' Dᶜ) = L x Set.univ - L x (Prod.mk x ⁻¹' D) := by
      obtain ⟨ν,hν⟩ := (ha x).measure
      rw [Set.preimage_compl,← hν _ (measurable_prodMk_left hd).compl,
        VectorMeasure.of_compl (measurable_prodMk_left hd),hν _ .univ,hν _ (measurable_prodMk_left hd)]
    simp_rw [he]
    exact (hm _ .univ).sub ih
  | iUnion D hp hd ih =>
    have he (x) : L x (Prod.mk x ⁻¹' ⋃ i, D i) = ∑' i, L x (Prod.mk x ⁻¹' D i) := by
      rw [Set.preimage_iUnion]
      exact (ha x _ (fun i => measurable_prodMk_left (hd i))
        (hp.mono fun _ _ => .preimage _)).tsum_eq.symm
    simpa only [he] using Measurable.tsum ih

/-- Disjoint sums tested after integrating over the prefix. -/
theorem boundedIntegralSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι] {μ : Measure X} [IsFiniteMeasure μ] {c : ℝ} {F : ι → X → E} {f : X → E}
    (hm : ∀ i, Measurable (F i)) (hb : ∀ s : Finset ι, ∀ x, ‖∑ i ∈ s, F i x‖ ≤ c)
    (hs : ∀ x, HasSum (fun i => F i x) (f x)) :
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, f x ∂μ) := by
  have hi (i : ι) : Integrable (F i) μ :=
    .of_bound (hm i).aestronglyMeasurable c (ae_of_all _ fun x => by simpa using hb {i} x)
  have hl := tendsto_integral_filter_of_dominated_convergence
    (F := fun s : Finset ι => fun x => ∑ i ∈ s, F i x) (f := f) (μ := μ) (l := atTop)
    (fun _ => c) (.of_forall fun s => (integrable_finsetSum s (fun _ _ => hi _)).1)
    (.of_forall fun s => ae_of_all _ (hb s)) (integrable_const _) (ae_of_all _ hs)
  exact hl.congr fun s => integral_finsetSum s fun _ _ => hi _

variable [StandardBorelSpace X] [StandardBorelSpace Y]

/-- Precompose the given settings by a measurable policy on the full
history. Choice among instruments can be included in their settings. -/
def controlled [StandardBorelSpace S] (I : Instrument H K S Y)
    (u : X → S) (hu : Measurable u) : Instrument H K X Y where
  event x := I.event (u x)
  total x := I.total (u x)
  countable x := I.countable (u x)
  settings D hd ρ T := (I.settings D hd ρ T).comp hu

variable (W : Ensemble H X) (I : Instrument H K X Y)

def eventOn (D : Set (X × Y)) (x : X) := I.event x (Prod.mk x ⁻¹' D)

theorem eventOnMeas {D : Set (X × Y)} (hd : MeasurableSet D) (T : Op K) (u v : H.E) :
    Measurable fun x => ⟪u,(eventOn I D x).pull T v⟫_ℂ :=
  entryOfRead (fun ρ => measurableSections (L := fun x B => ρ.read ((I.event x B).pull T))
    (fun x D hm hp => I.countable x D hm hp ρ T) (fun B hB => I.settings B hB ρ T) hd) u v

def observed (D : Set (X × Y)) (T : Op K) (x : X) : ℂ :=
  (W.state x).read ((eventOn I D x).pull T)

theorem observedMeas {D : Set (X × Y)} (hd : MeasurableSet D) (T : Op K) :
    Measurable (observed W I D T) :=
  measurableRead W.readings (eventOnMeas I hd T)

theorem observedBound (D : Set (X × Y)) (T : Op K) (x : X) :
    ‖observed W I D T x‖ ≤ ‖T‖ :=
  (readBound _ _).trans (pullNorm _ _)

theorem observedInt {D : Set (X × Y)} (hd : MeasurableSet D) (T : Op K) :
    Integrable (observed W I D T) W.law :=
  .of_bound (observedMeas W I hd T).aestronglyMeasurable _ (ae_of_all _ (observedBound W I D T))

def observedSum (D : Set (X × Y)) (T : Op K) := ∫ x, observed W I D T x ∂W.law

theorem observedAdd (T : Op K) : SigmaAdditive (fun D => observedSum W I D T) := by
  intro D hd hp
  have hs (B : Op K) (x : X) :
      HasSum (fun i => observed W I (D i) B x) (observed W I (⋃ i, D i) B x) := by
    simp only [observed,eventOn,Set.preimage_iUnion]
    exact I.countable x _ (fun i => measurable_prodMk_left (hd i))
      (fun _ _ hij => (hp hij).preimage _) _ _
  apply boundedIntegralSum (c := ‖T‖) (fun i => observedMeas W I (hd i) T) _ (hs T)
  intro s x
  have h := Complex.hasSum_re (hs 1 x)
  apply (norm_sum_le s _).trans
  apply (Finset.sum_le_sum (fun i _ => readMassBound (eventOn I (D i) x) (W.state x) T)).trans
  rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact ((h.summable.sum_le_tsum s (fun i _ => (probabilityBounds _ _).1)).trans_eq
    h.tsum_eq).trans (probabilityBounds (eventOn I _ x) _).2

end QG.Witness
