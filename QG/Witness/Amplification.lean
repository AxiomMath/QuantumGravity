import QG.Witness.ReadMeasure

/-! Countable additivity and measurable settings for the whole amplified
instrument. Finite idle sections cost at most the uncompressed event mass
times the test norm, so the limit passes through every disjoint sum. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {R : Type}

theorem marginalExists (ρ : Density (Idle H R)) : ∃ τ, HasMarginal ρ τ := by
  let v := fun p : ℕ × R => ρ.vec p.1 p.2
  have hs : Summable (fun p => ‖v p‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun n => (idleSquare (ρ.vec n)).summable, ?_⟩
    simp only [v, (idleSquare _).tsum_eq]
    exact ρ.trace_one.summable
  obtain ⟨w,hw,he⟩ := countSquares hs
  rw [hs.tsum_prod, show (∑' n, ∑' i, ‖v (n,i)‖ ^ 2) = 1 by
    simp only [v, (idleSquare _).tsum_eq, ρ.trace_one.tsum_eq]] at hw
  refine ⟨⟨w,hw⟩,fun T => (he T).tsum_eq.trans ?_⟩
  exact (diagonalSeries ρ T).tsum_prod.trans (diagonalSeries ρ T).tsum_comm.symm

variable [Countable R] (M : Operation H K) (ρ : Density (Idle H R))

theorem extendedProbability {τ : Density H.E} (h : HasMarginal ρ τ) :
    (extendOp R M).probability ρ = M.probability τ := by
  rw [Operation.probability, extendedIdentity, Operation.probability, h, (sumBlocks _ _).tsum_eq]

variable (T : Op (joint K R))

def sliceRead (s : Finset R) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, block ρ i j (M.pull ((idleAxis K i).adjoint.comp (T.comp (idleAxis K j))))

private theorem sliceBound (σ : Density (Idle K R)) (s : Finset R) :
    ‖∑ i ∈ s, ∑ j ∈ s, block σ i j
      ((idleAxis K i).adjoint.comp (T.comp (idleAxis K j)))‖ ≤ ‖T‖ := by
  have hs := hasSum_sum (s := s) fun i _ => hasSum_sum (s := s) fun j _ =>
    blockSeries σ i j ((idleAxis K i).adjoint.comp (T.comp (idleAxis K j)))
  have he : HasSum (fun n => ⟪finitePart s (σ.vec n),T (finitePart s (σ.vec n))⟫_ℂ)
      (∑ i ∈ s, ∑ j ∈ s, block σ i j ((idleAxis K i).adjoint.comp (T.comp (idleAxis K j)))) := by
    simp only [finitePart, map_sum, sum_inner]
    simpa only [inner_sum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      using hs
  apply (he.norm_le_of_bounded (σ.trace_one.mul_left ‖T‖) _).trans_eq (mul_one _)
  intro n
  exact (diagonalBound le_rfl _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (finitePartBound _ _) 2) (norm_nonneg _))

theorem sliceLimit :
    Tendsto (sliceRead M ρ T) atTop (𝓝 (ρ.read ((extendOp R M).pull T))) ∧
      ∀ s, ‖sliceRead M ρ T s‖ ≤ ‖T‖ * (extendOp R M).probability ρ := by
  have he (i j : R) (B : Op K) :
      block ρ i j (M.pull B) = ρ.read ((extendOp R M).pull (unitBlock i j B)) := by
    rw [extendedBlock, ← readBlock]
    rfl
  unfold sliceRead
  rcases (probabilityBounds (extendOp R M) ρ).1.eq_or_lt with h | h
  · simp only [he, zeroProbability (extendOp R M) ρ h.symm, Finset.sum_const_zero, norm_zero,
      ← h, mul_zero]
    exact ⟨tendsto_const_nhds,fun _ => le_rfl⟩
  obtain ⟨σ,_,hs⟩ := conditionalOfPositive (extendOp R M) ρ h
  have hb (i j : R) (B : Op K) :
      block ρ i j (M.pull B) = (extendOp R M).probability ρ • block σ i j B := by
    rw [he,hs,← readBlock]
    rfl
  simp only [hb,← Finset.smul_sum,hs]
  refine ⟨(readSections σ T).const_smul _,fun s => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg h.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (sliceBound T σ s) h.le

variable {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y] (I : Instrument H K S Y)

theorem extendedMeasurable (D : Set Y) (hd : MeasurableSet D) :
    Measurable fun s => ρ.read ((extendOp R (I.event s D)).pull T) := by
  apply measurable_of_tendsto_metrizable' atTop _
    (tendsto_pi_nhds.mpr fun s => (sliceLimit (I.event s D) ρ T).1)
  intro t
  exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    Measurable.tsum fun _ => eventEntryMeasurable I D hd _ _ _

theorem extendedCountable (s : S) (D : ℕ → Set Y) (hd : ∀ i, MeasurableSet (D i))
    (h : Pairwise (fun i j => Disjoint (D i) (D j))) :
    HasSum (fun i => ρ.read ((extendOp R (I.event s (D i))).pull T))
      (ρ.read ((extendOp R (I.event s (⋃ i, D i))).pull T)) := by
  obtain ⟨τ,hτ⟩ := marginalExists ρ
  let M := fun i => extendOp R (I.event s (D i))
  have mass : Summable fun i => ‖T‖ * (M i).probability ρ := by
    simp only [M, extendedProbability _ _ hτ]
    exact (Complex.hasSum_re (I.countable s D hd h τ 1)).summable.mul_left _
  have ha := Summable.of_norm_bounded mass (fun i => readMassBound (M i) ρ T)
  have hl := tendsto_tsum_of_dominated_convergence mass
    (fun i => (sliceLimit (I.event s (D i)) ρ T).1)
    (Eventually.of_forall fun t i => (sliceLimit (I.event s (D i)) ρ T).2 t)
  have hs (j k : R) (B : Op K) :
      HasSum (fun i => block ρ j k ((I.event s (D i)).pull B))
        (block ρ j k ((I.event s (⋃ i, D i)).pull B)) := by
    simp only [← readBlock]
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      eventPairSum I s D hd h B (F := joint H R) ρ (idleAxis H j).adjoint (idleAxis H k).adjoint
  have he : (∑' i, ρ.read ((M i).pull T)) =
      ρ.read ((extendOp R (I.event s (⋃ i, D i))).pull T) := by
    apply tendsto_nhds_unique hl
    apply (sliceLimit (I.event s (⋃ i, D i)) ρ T).1.congr
    intro t
    exact (hasSum_sum (s := t) fun j _ => hasSum_sum (s := t) fun k _ =>
      hs j k ((idleAxis K j).adjoint.comp (T.comp (idleAxis K k)))).tsum_eq.symm
  exact he ▸ ha.hasSum

def extendInstrument (R : Type) [Countable R] (I : Instrument H K S Y) :
    Instrument (joint H R) (joint K R) S Y where
  event s D := extendOp R (I.event s D)
  total s := extendedTotal R _ (I.total s)
  countable s D hd h ρ T := extendedCountable ρ T I s D hd h
  settings D hd ρ T := extendedMeasurable ρ T I D hd

end QG.Witness
