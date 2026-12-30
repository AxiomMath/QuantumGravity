import QG.Witness.BorelInstallation
import QG.Canonical.MovingMasks
import QG.ScalarModel.RegisteredArray
import QG.Witness.Apparatus
import QG.Witness.Processing
import QG.Witness.Flags

/-! Volumes I and V · The fixed-entrance masks and integrated flags follow from the full
fit on each registered cut. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace QG.Scalar.Integration
open ScalarModel Recognition Witness

variable {H K L : Hilbert} {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}

private def followed (P : Channel H K) (D : Channel K L) : Channel H L :=
  ⟨feed P D.toOperation, by change P.pull (D.pull 1) = _; rw [D.total, P.total]⟩

private theorem inputEntry (f : Iso H K) (V : Iso K L) (T : Op L) :
    isometry f (isometry V T) = isometry (V.comp f) T := by
  change sandwich f.toContinuousLinearMap (sandwich V.toContinuousLinearMap T) =
    sandwich (V.comp f).toContinuousLinearMap T
  exact operatorDiag fun x => by rw [sandwichEntry, sandwichEntry, sandwichEntry]; rfl

private theorem atInput {F : Hilbert} (P : Channel H K) (u : Iso L H)
    (f : Iso F L) (v : Iso F H) {ε : ℝ}
    (h : 2 * ‖(u.comp f).toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ ε) :
    ErrorLE (isometry f ∘ (process P u).pull) (isometry v ∘ P.pull) ε :=
  ⟨process P (u.comp f), process P v, fun T => ⟨inputEntry f u (P.pull T), rfl⟩,
    (processedDistance P (u.comp f) v _).trans h⟩

private theorem afterDiscard {F M : Hilbert} (P : Channel H K) (D : Channel K M)
    (u : Iso L H) (f : Iso F L) (v : Iso F H) {ε : ℝ}
    (h : 2 * ‖(u.comp f).toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ ε) :
    ErrorLE (isometry f ∘ (process P u).pull ∘ D.pull) (isometry v ∘ P.pull ∘ D.pull) ε :=
  ⟨process (followed P D) (u.comp f), process (followed P D) v,
    fun T => ⟨inputEntry f u (P.pull (D.pull T)), rfl⟩,
    (processedDistance (followed P D) (u.comp f) v _).trans h⟩

private theorem entryNorm {ι : Type} {l : Filter ι} {F : Hilbert} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ F.E) (V : ι → Iso F H) (v : Iso F H)
    (hf : ∀ j, Tendsto (fun i => V i (b j)) l (𝓝 (v (b j)))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, 2 * ‖(V i).toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ ε := by
  let W (i) := (V i).toContinuousLinearMap - v.toContinuousLinearMap
  have hs : Tendsto (fun i => 2 * columnNorm b (W i)) l (𝓝 0) := by
    have hc := tendsto_finsetSum Finset.univ fun j _ =>
      (((hf j).sub (tendsto_const_nhds (x := v (b j)))).norm.pow 2)
    change Tendsto (fun i => 2 * Real.sqrt (∑ j : Fin m, ‖V i (b j) - v (b j)‖^2)) _ _
    simpa using hc.sqrt.const_mul 2
  filter_upwards [hs.eventually (gt_mem_nhds he)] with i hi
  exact (mul_le_mul_of_nonneg_left (norm_le_columns b (W i)) zero_le_two).trans (le_of_lt hi)

/-- The threshold here precedes even the choice of the output channel.
All the discards have the very same extension back to the array. -/
theorem everyChannel (U : ∀ i, Unitary (A.H i) C.H)
    {m : ℕ} {v : Iso (Dits m) C.H} {f : ∀ i, Iso (Dits m) (A.H i)}
    (hf : ∀ j : Fin m, Tendsto (fun i => U i (f i (ket j))) A.grid.tail (𝓝 (v (ket j))))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in A.grid.tail, ∀ (K : Hilbert) (P : Channel C.H K),
      ErrorLE (isometry (f i) ∘ (process P (U i).toLinearIsometry).pull)
        (isometry v ∘ P.pull) ε ∧
      ∀ (L : Hilbert) (D : Channel K L),
        ErrorLE (isometry (f i) ∘ (process P (U i).toLinearIsometry).pull ∘ D.pull)
          (isometry v ∘ P.pull ∘ D.pull) ε := by
  have h := entryNorm (F := Dits m) (H := C.H) (m := m) (l := A.grid.tail)
    (EuclideanSpace.basisFun (Fin m) ℂ) (fun i => (U i).toLinearIsometry.comp (f i))
    v (fun j => hf j) he
  filter_upwards [h] with i hi K P
  exact ⟨atInput P (U i).toLinearIsometry (f i) v hi,
    fun _ D => afterDiscard P D (U i).toLinearIsometry (f i) v hi⟩

theorem everyMask (U : ∀ i, Unitary (A.H i) C.H) :
    Transport.allMasks A C U := by
  intro m v f hf K P
  refine ⟨fun i => process P (U i).toLinearIsometry,fun _ _ => rfl,?_⟩
  intro n L D ε hε
  filter_upwards [everyChannel (A := A) (C := C) U (v := v) (f := f) hf hε] with i hi
  exact ⟨(hi K P).1,fun z => (hi K P).2 _ (D z)⟩

section Flags

variable {n : ℕ} {K₀ : Set (Fin n → ℝ)} {U : ∀ i, Unitary (A.H i) C.H}
    (h : Products A C (asIso U))
include h

private theorem integratedWord (w : List (BoundedLetter n)) (hK : IsCompact K₀)
    {Y R : Type} [MeasurableSpace Y] {μ : Measure Y}
    {v : Y → Idle C.H R} (hv : MemLp v 2 μ) :
    Tendsto (fun p : A.grid.Index × (Fin n → ℝ) =>
      ∫⁻ y, ∑' r, ENNReal.ofReal (‖wordError A C (asIso U) w p.1 p.2 (v y r)‖ ^ 2) ∂μ)
      (A.grid.tail ×ˢ 𝓟 K₀) (𝓝 0) := by
  let _ := gridCountable A.grid
  let δ (p : A.grid.Index × (Fin n → ℝ)) := amplify R (wordError A C (asIso U) w p.1 p.2)
  have eq (p) (y) :
      (∑' r, ENNReal.ofReal (‖wordError A C (asIso U) w p.1 p.2 (v y r)‖ ^ 2)) =
        ENNReal.ofReal (‖δ p (v y)‖ ^ 2) := by
    rw [← (idleSquare (δ p (v y))).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (idleSquare _).summable]
    rfl
  simp_rw [eq]
  obtain ⟨M,hM,hb⟩ := wordBound hbar w
  have hb' (p) : ‖δ p‖ ≤ M + M :=
    (amplifyBound R _).trans (norm_sub_le_of_le ((includeBound _ _).trans (hb _ _ _)) (hb _ _ _))
  have hi : Integrable (fun y => (M+M)^2 * ‖v y‖^2) μ :=
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul _
  rw [← lintegral_zero (μ := μ)]
  apply tendsto_lintegral_filter_of_dominated_convergence'
    (fun y => ENNReal.ofReal ((M+M)^2 * ‖v y‖^2))
  · exact .of_forall fun p => (((δ p).continuous.comp_aestronglyMeasurable
      hv.aestronglyMeasurable).norm.aemeasurable.pow_const 2).ennreal_ofReal
  · refine .of_forall fun p => .of_forall fun y => ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((δ p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb' p) (norm_nonneg _))) 2
  · exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr hi
  · refine .of_forall fun y => ?_
    have he := registeredWord h w hK (z := fun _ => v y) continuousOn_const
    have he' : Tendsto (fun p => δ p (v y)) (A.grid.tail ×ˢ 𝓟 K₀) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => eventually_prod_principal_iff.mpr ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with i hi t ht
      exact (dist_comm _ _).trans_lt (hi t ht)
    simpa using ENNReal.tendsto_ofReal (he'.norm.pow 2)

theorem wholeMask : Transport.onFlags A C U := by
  intro n w K hK Y R _ _ _ μ _ v hv ε hε
  have hs := tendsto_finsetSum Finset.univ fun j _ =>
    integratedWord h (w j) hK (hv j)
  rw [Finset.sum_const_zero] at hs
  have he : 0 < ENNReal.ofReal (ε^2) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [eventually_prod_principal_iff.mp (hs.eventually (gt_mem_nhds he))]
    with i hi t ht mask
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_univ mask)) (hi t ht)

omit h in
theorem fittedRegisters {c : Constants} {x : Realized c}
    (fit : FullFit x.Q.cutoff x.C x.Q.embed) : Transport.registers x := by
  intro bg bs d hd
  have l : CountLimits x.Q.cutoff x.C x.Q.embed bg bs d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact fit.finite _ _
    exact fit.iterated.2.2 _ _
  exact ⟨everyMask _,wholeMask l.2.1.products⟩

end Flags

open Boson QG.Approximation in
set_option maxHeartbeats 800000 in
theorem measuredCut {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    {M : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) M)
    (p : CutPlan h P m) (o : OperatingData completedHilbert) :
    Canonical.RecordMasks.Measured (h.registeredCut p o) := by
  intro Y R _ _ μ n g s K w i u _ hu
  let x := h.registeredCut p o
  let B : BorelPlacement (H := completedHilbert) x.Q.embed :=
    p.registered.registration.post M.field
  exact measuredIdleError p.blocks B i.choice w i.measured hu

end QG.Scalar.Integration
