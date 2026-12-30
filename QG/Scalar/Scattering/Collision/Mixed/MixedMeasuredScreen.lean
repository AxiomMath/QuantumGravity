import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredScreenColumns

/-! Both measured angular slots obey their tensor screens on the positive rest ray. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

set_option maxHeartbeats 1800000

namespace QG.Scalar.Scattering
open ScalarModel

open private coe_crossingKernelLp from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit
open private unweightedCrossing_measurable unweightedCrossing_bound
  from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredKernel
open private integrable_fixedTotalPhysicalMixedDuhamel_integrand
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

local notation "μ" => angularPhase.prod angularPhase
local notation "L²" => Lp ℂ 2 μ

private theorem ae_kernel_spins {p : AngularIndex × AngularIndex → Prop}
    (h : ∀ᵐ z ∂μ, p z) : ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, ∀ i j, p ((v,i),(u,j)) := by
  filter_upwards [ae_all_spin (Measure.ae_ae_of_ae_prod h)] with v hv
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_spin (hv i))] with u hu
  exact hu

private def KernelScreensAt (v u : Angle) (f : Hel → Hel → ℂ) : Prop :=
  ∀ i j, ColumnScreen v.val (fun a => f a j) ∧ ColumnScreen u.val (f i)

private theorem isClosed_kernelScreensAt (v u : Angle) :
    IsClosed {f : Hel → Hel → ℂ | KernelScreensAt v u f} := by
  simp only [KernelScreensAt, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · have h : Continuous (fun f : Hel → Hel → ℂ => fun a : Hel => f a j) :=
      continuous_pi fun a => (continuous_apply j).comp (continuous_apply a)
    exact (isClosed_columnScreen (E := ℂ) v.val).preimage h
  · exact (isClosed_columnScreen (E := ℂ) u.val).preimage
      (continuous_apply i : Continuous (fun f : Hel → Hel → ℂ => f i))

private def screenedKernels : Submodule ℂ L² where
  carrier := {f | ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, KernelScreensAt v u (fun i j => f ((v,i),(u,j)))}
  zero_mem' := by
    filter_upwards [ae_kernel_spins (Lp.coeFn_zero ℂ 2 μ)] with v hv
    filter_upwards [hv] with u hu
    intro i j
    simp only [hu, Pi.zero_apply]
    exact ⟨ColumnScreen.zero _, ColumnScreen.zero _⟩
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, ae_kernel_spins (Lp.coeFn_add f g)] with v hf hg he
    filter_upwards [hf, hg, he] with u hfu hgu hu
    intro i j
    simp only [hu, Pi.add_apply]
    exact ⟨(hfu i j).1.add (hgu i j).1, (hfu i j).2.add (hgu i j).2⟩
  smul_mem' := by
    intro a f hf
    filter_upwards [hf, ae_kernel_spins (Lp.coeFn_smul a f)] with v hv he
    filter_upwards [hv, he] with u hfu hu
    intro i j
    simp only [hu, Pi.smul_apply]
    exact ⟨(hfu i j).1.smul a, (hfu i j).2.smul a⟩

private theorem isClosed_screenedKernels : IsClosed (screenedKernels : Set L²) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have h (n : ℕ) : ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo,
      KernelScreensAt v u (fun i j => f (s n) ((v,i),(u,j))) := hf (s n)
  change ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, KernelScreensAt v u (fun i j => g ((v,i),(u,j)))
  filter_upwards [ae_kernel_spins hs, ae_all_iff.mpr h] with v hcv hv
  filter_upwards [hcv, ae_all_iff.mpr hv] with u hcu hu
  exact (isClosed_kernelScreensAt v u).mem_of_tendsto
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hcu i)) (Eventually.of_forall hu)

private theorem screened_crossingKernelLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : H →L[ℂ] H) {f g : Lp H 2 angularPhase}
    (hf : f ∈ screenedAngularColumns H) (hg : g ∈ screenedAngularColumns H) :
    crossingKernelLp K f g unweightedCrossing_measurable zero_le_one unweightedCrossing_bound ∈
      screenedKernels := by
  have he := ae_kernel_spins
    (coe_crossingKernelLp K f g unweightedCrossing_measurable zero_le_one unweightedCrossing_bound)
  change ∀ᵐ v ∂phaseTwo, ColumnScreen v.val (fun i => f (v,i)) at hf
  change ∀ᵐ u ∂phaseTwo, ColumnScreen u.val (fun j => g (u,j)) at hg
  change ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, KernelScreensAt v u _
  filter_upwards [hf, he] with v hfv hev
  filter_upwards [hg, hev] with u hgu heu
  intro i j
  simp only [heu, one_mul]
  constructor
  · have he (a : Hel) : star ⟪K (g (u,j)), f (v,a)⟫_ℂ = ⟪f (v,a), K (g (u,j))⟫_ℂ :=
      inner_conj_symm _ _
    simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, he] using
      (hfv.map (innerSL ℂ (K (g (u,j)))).toLinearMap).conj
  · exact hgu.map ((innerSL ℂ (f (v,i))).comp K).toLinearMap

theorem screen_fixedTotalUnweightedMixedDuhamel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) {m : ℝ} (hm : 0 < m)
    (G : BoundedInteraction.Group
      (fixedTotalOccupationSumHilbert (measuredRestTotal m hm) (measuredRestTotal m hm).property)) :
    ∀ i j, ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo,
      Screen v.val (Sum.elim (fun a => fixedTotalUnweightedMixedDuhamel A c β hβ
        (measuredRestTotal m hm) G ((v,a),(u,j))) 0) ∧
      Screen u.val (Sum.elim (fun b => fixedTotalUnweightedMixedDuhamel A c β hβ
        (measuredRestTotal m hm) G ((v,i),(u,b))) 0) := by
  let P := measuredRestTotal m hm
  let U := fixedTotalUnweightedMixedDuhamel A c β hβ P G
  have hU : U ∈ screenedKernels := by
    change fixedTotalUnweightedMixedDuhamel A c β hβ P G ∈ screenedKernels
    unfold fixedTotalUnweightedMixedDuhamel fixedTotalPhysicalMixedDuhamel mixedRestDuhamelKernel
    apply screenedKernels.neg_mem
    let F (s : ℝ × ℝ) := crossingKernelLp (fixedTotalCrossingMiddle P P.property G s)
      (fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1))
      (fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1)
      unweightedCrossing_measurable zero_le_one unweightedCrossing_bound
    change (∫ s, F s ∂mixedDuhamelMeasure) ∈ screenedKernels
    by_cases hμ : mixedDuhamelMeasure = 0
    · rw [hμ, integral_zero_measure]
      exact screenedKernels.zero_mem
    · let : NeZero mixedDuhamelMeasure := ⟨hμ⟩
      have hs : ∀ᵐ s ∂mixedDuhamelMeasure, F s ∈ screenedKernels :=
        ae_of_all _ fun s => screened_crossingKernelLp _
          (screen_fixedTotalDressedPhysicalMixedColumn A c β hβ hm (s.2-1))
          (screen_fixedTotalDressedPhysicalMixedColumn A c β hβ hm s.1)
      have hi : Integrable F mixedDuhamelMeasure :=
        integrable_fixedTotalPhysicalMixedDuhamel_integrand A c β hβ P G
          unweightedCrossing_measurable zero_le_one unweightedCrossing_bound
      have ha := (screenedKernels.restrictScalars ℝ).convex.average_mem
        isClosed_screenedKernels hs hi
      rw [← measure_smul_average]
      exact (screenedKernels.restrictScalars ℝ).smul_mem _ ha
  have hs : ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, KernelScreensAt v u (fun i j => U ((v,i),(u,j))) := hU
  intro i j
  filter_upwards [hs] with v hv
  filter_upwards [hv] with u hu
  exact ⟨columnScreen_complex.mp (hu i j).1, columnScreen_complex.mp (hu i j).2⟩

/-- The isolated angular series and both ends of the physical crossing
supply the two almost-everywhere screen clauses of `MeasuredSG`. -/
theorem screen_fixedTotalMeasuredKernel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) {m : ℝ} (hm : 0 < m)
    (G : BoundedInteraction.Group
      (fixedTotalOccupationSumHilbert (measuredRestTotal m hm) (measuredRestTotal m hm).property)) :
    let T := fixedTotalMeasuredKernel A c β hβ (measuredRestTotal m hm) G
    ∀ i j, ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo,
      Screen v.val (Sum.elim (fun a => T v u a j) 0) ∧
      Screen u.val (Sum.elim (T v u i) 0) := by
  intro T i j
  filter_upwards [screen_fixedTotalUnweightedMixedDuhamel A c β hβ hm G i j] with v hv
  filter_upwards [hv] with u hu
  have hs := angularScreens_trialMixedRestAngularSeries A c β hβ hm v u i j
  exact ⟨columnScreen_complex.mp ((columnScreen_complex.mpr hs.1).add
      (columnScreen_complex.mpr hu.1)),
    columnScreen_complex.mp ((columnScreen_complex.mpr hs.2).add
      (columnScreen_complex.mpr hu.2))⟩

/-- The screen clauses at the canonical positive-mass measurement centre. -/
theorem screen_fixedTotalMeasuredKernel_at_centre (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) {t : ℝ} (ht : 0 < t)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert
      (fixedTotalMixedRestCentre c t ht) (fixedTotalMixedRestCentre c t ht).property)) :
    let T := fixedTotalMeasuredKernel A c β hβ (fixedTotalMixedRestCentre c t ht) G
    ∀ i j, ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo,
      Screen v.val (Sum.elim (fun a => T v u a j) 0) ∧
      Screen u.val (Sum.elim (T v u i) 0) :=
  screen_fixedTotalMeasuredKernel A c β hβ (mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)) G

end QG.Scalar.Scattering
