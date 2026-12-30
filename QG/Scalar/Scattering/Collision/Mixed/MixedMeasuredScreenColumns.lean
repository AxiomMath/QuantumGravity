import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredScreenEntries
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredScreenSpace

/-! Screening passes from the ordinary and marked exits to both signed dressings. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped ENNReal Topology

set_option maxHeartbeats 1800000

namespace QG.Scalar.Scattering
open ScalarModel

open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

private theorem screenedAngularColumns_compLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {f : Lp E 2 angularPhase}
    (hf : f ∈ screenedAngularColumns E) : L.compLp f ∈ screenedAngularColumns F := by
  change ∀ᵐ u ∂phaseTwo, ColumnScreen u.val (fun i => (L.compLp f) (u,i))
  change ∀ᵐ u ∂phaseTwo, ColumnScreen u.val (fun i => f (u,i)) at hf
  filter_upwards [hf, ae_all_spin (L.coeFn_compLp f)] with u hu he
  simp only [he]
  exact hu.map L.toLinearMap

private theorem screenedAngularColumns_of_entries {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : Lp (Lp ℂ 2 μ) 2 angularPhase} {g : AngularIndex → Lp ℂ 2 μ}
    (he : ⇑f =ᵐ[angularPhase] g) (h : ∀ u : Angle, ∀ᵐ x ∂μ, ColumnScreen u.val (fun i => g (u,i) x)) :
    f ∈ screenedAngularColumns (Lp ℂ 2 μ) := by
  apply (mem_screenedAngularColumns (f := f)).mpr
  filter_upwards [ae_all_spin he] with u hu
  simp only [hu]
  exact columnScreen_lp_of_ae (h u)

private theorem screen_fixedTotalPhysicalOrdinaryColumnTerm (A : CollisionData) (c : Constants)
    {m : ℝ} (hm : 0 < m) (n : ℕ) :
    fixedTotalPhysicalOrdinaryColumnTerm A c (measuredRestTotal m hm) n ∈
      screenedAngularColumns RestHilbert.E := by
  let P := measuredRestTotal m hm
  apply screenedAngularColumns_compLp
  apply screenedAngularColumns_of_entries (coe_ordinaryMixedRestColumnLp A c n P.property)
  intro u
  have he (i : Hel) := ordinaryMixedRestColumn_ae_eq A c n P.property (u,i)
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [hx]
  exact columnScreen_complex.mpr (screen_ordinaryMixedRestEntry A c n hm u x)

private theorem screen_fixedTotalPhysicalAddedColumnTerm (A : CollisionData) (c : Constants)
    {m : ℝ} (hm : 0 < m) :
    fixedTotalPhysicalAddedColumnTerm A c (measuredRestTotal m hm) ∈
      screenedAngularColumns RestHilbert.E := by
  let P := measuredRestTotal m hm
  apply screenedAngularColumns_compLp
  by_cases h : A.Rs ≤ 1/2 ∧ P.val ∈ futureCone ∧ c.vertex * invariantMass P < 1
  · apply screenedAngularColumns_of_entries (coe_markedPhysicalRestColumnLp A c h.1 h.2.1 h.2.2)
    intro u
    have he (i : Hel) := markedPhysicalRestColumn_ae_eq A c h.1 h.2.1 h.2.2 (u,i)
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [hx]
    change ColumnScreen u.val (fun i => ((invariantMass P : ℝ) : ℂ) • markedRestKernel A c P (u,i) x)
    exact (columnScreen_complex.mpr (screen_markedRestKernel A c hm u x)).smul _
  · rw [markedPhysicalRestColumnLp, dite_eq_right h]
    exact (screenedAngularColumns _).zero_mem

theorem screen_fixedTotalPhysicalMixedColumnLp (A : CollisionData) (c : Constants)
    {m : ℝ} (hm : 0 < m) :
    fixedTotalPhysicalMixedColumnLp A c (measuredRestTotal m hm) ∈ screenedAngularColumns RestHilbert.E := by
  unfold fixedTotalPhysicalMixedColumnLp
  refine (screenedAngularColumns _).add_mem ?_ (screen_fixedTotalPhysicalAddedColumnTerm A c hm)
  let F := fixedTotalPhysicalOrdinaryColumnTerm A c (measuredRestTotal m hm)
  by_cases h : Summable F
  · exact isClosed_screenedAngularColumns.mem_of_tendsto h.hasSum
      (Eventually.of_forall fun s => (screenedAngularColumns _).sum_mem
        (fun n _ => screen_fixedTotalPhysicalOrdinaryColumnTerm A c hm n))
  · change (∑' n, F n) ∈ screenedAngularColumns RestHilbert.E
    rw [tsum_eq_zero_of_not_summable h]
    exact (screenedAngularColumns _).zero_mem

private theorem columnScreen_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : Space3}
    {f : X → Hel → E} (hi : ∀ i, Integrable (fun x => f x i) μ)
    (h : ∀ᵐ x ∂μ, ColumnScreen k (f x)) :
    ColumnScreen k (fun i => ∫ x, f x i ∂μ) := by
  refine ⟨fun i j => integral_congr_ae (h.mono fun _ hx => hx.1 i j), ?_, fun j => ?_⟩
  · change (∑ i : Axis, ∫ x, f x (i,i) ∂μ) = 0
    rw [← integral_finsetSum _ (fun i _ => hi (i,i)), ← integral_zero (G := E) (μ := μ)]
    exact integral_congr_ae (h.mono fun _ hx => hx.2.1)
  · change (∑ i : Axis, (k i : ℂ) • ∫ x, f x (i,j) ∂μ) = 0
    simp_rw [← integral_smul]
    have hint (i : Axis) : Integrable (fun x => (k i : ℂ) • f x (i,j)) μ :=
      (hi (i,j)).smul _
    rw [← integral_finsetSum _ (fun i _ => hint i), ← integral_zero (G := E) (μ := μ)]
    exact integral_congr_ae (h.mono fun _ hx => hx.2.2 j)

private theorem screen_columnOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : BoundedFibreKernel AngularIndex)
    (hK : ∀ (y : AngularIndex) (u : Angle), ColumnScreen u.val (fun i => K.value y (u,i)))
    (f : Lp E 2 angularPhase) :
    K.columnOperator angularPhase f ∈ screenedAngularColumns E := by
  apply (mem_screenedAngularColumns (f := K.columnOperator angularPhase f)).mpr
  filter_upwards [ae_all_spin (K.columnOperator_ae_eq angularPhase f)] with u hu
  simp only [hu, BoundedFibreKernel.actColumn]
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hi (i : Hel) : Integrable (fun y => K.value y (u,i) • f y) angularPhase := by
    have hk := K.measurable.comp
      (measurable_id.prodMk measurable_const : Measurable fun y => (y,(u,i)))
    refine (hf.norm.const_mul K.bound).mono'
      (hk.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (K.entry_le y (u,i)) (norm_nonneg _)
  apply columnScreen_integral hi
  apply ae_of_all
  intro y
  let L : ℂ →ₗ[ℂ] E :=
    { toFun := fun a => a • f y
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
  exact (hK y u).map L

theorem screen_fixedTotalDressedPhysicalMixedColumn (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) {m : ℝ} (hm : 0 < m) (s : ℝ) :
    fixedTotalDressedPhysicalMixedColumn A c β hβ (measuredRestTotal m hm) s ∈
      screenedAngularColumns RestHilbert.E := by
  let P := measuredRestTotal m hm
  let B := trialMixedRestFibreKernel A c β hβ P
  let K : ExitColumn →L[ℂ] ExitColumn := B.columnOperator angularPhase
  have hB (y : AngularIndex) (u : Angle) : ColumnScreen u.val (fun i => B.value y (u,i)) :=
    columnScreen_complex.mpr
      (angularScreens_trialMixedRestAngularKernel A c β hm y.1 u y.2 (0,0)).2
  let X : ExitColumn →L[ℂ] ExitColumn := s • (Complex.I • K)
  let f := fixedTotalPhysicalMixedColumnLp A c P
  let S := screenedAngularColumns RestHilbert.E
  have hX (g : ExitColumn) : X g ∈ S := by
    change (s : ℂ) • (Complex.I • K g) ∈ S
    exact S.smul_mem _ (S.smul_mem _ (screen_columnOperator B hB g))
  have hp (n : ℕ) : (X ^ n) f ∈ S := by
    cases n with
    | zero =>
      simpa only [pow_zero, one_apply_eq_self] using screen_fixedTotalPhysicalMixedColumnLp A c hm
    | succ n =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hX _
  change exp X f ∈ S
  rw [exp_eq_tsum ℂ]
  have hsum := expSeries_summable' (𝕂 := ℂ) X
  rw [show (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • X ^ n) f =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • X ^ n : ExitColumn →L[ℂ] ExitColumn) f from
    (ContinuousLinearMap.apply ℂ ExitColumn f).map_tsum hsum]
  apply isClosed_screenedAngularColumns.mem_of_tendsto
    ((ContinuousLinearMap.apply ℂ ExitColumn f).summable hsum).hasSum
  exact Eventually.of_forall fun t => S.sum_mem (fun n _ => S.smul_mem _ (hp n))

end QG.Scalar.Scattering
