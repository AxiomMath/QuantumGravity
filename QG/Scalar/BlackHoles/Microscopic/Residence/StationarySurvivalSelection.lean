import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalControl

/-! Conditional Haar selection at an arbitrary nonzero first-hit
visit on the original logical entrance and its original clock menu. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexOrder ENNReal Matrix Topology

namespace QG.Scalar.Microscopic.StationaryFirstZeroSelection

open StationaryFirstZeroTrace
open private extendLower_continuous from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroSelection
open private haarLogicalEffect_continuous from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {s : IdleLaw.Setting} {d : Mesh s} (A : Allocation d) {F : Barrier} {initial : ℕ}
  (root : UpperLevel (d := d) initial) (G : StationaryContactData d) (E : ExteriorFallbackMargins d)
  (N : ℕ)

private abbrev Logical := EuclideanSpace ℂ (Fin (dimension d root.val))
private abbrev Tuple := MixerTuple (LevelDimension (d := d) (initial := initial))
private abbrev Lower := MixerTuple (LowerDimension root)

private def lowerSurvivalEffect (w : Lower root) :=
  survivalEffect A root (F := F) G E (N + 1) (extendLower root w)

/-- The normalized survival trace with the lower mixers fixed and
the entrance mixer set to the identity. -/
def lowerSurvivalTrace (w : Lower root) : ℝ :=
  (lowerSurvivalEffect A root (F := F) G E N w).trace.re / (dimension d root.val : ℝ)

private theorem lowerSurvivalTrace_continuous :
    Continuous (lowerSurvivalTrace A root (F := F) G E N) :=
  (Complex.continuous_re.comp ((survivalEffect_continuous A root (F := F) G E (N + 1)).comp
    (extendLower_continuous root)).matrix_trace).div_const _

private theorem survivalEffect_conjugate (z : Tuple (d := d) (initial := initial)) :
    survivalEffect A root (F := F) G E (N + 1) z =
      (z root).valᴴ * lowerSurvivalEffect A root (F := F) G E N (fun m => z m.val) * (z root).val := by
  have hupdate : Function.update z root 1 = extendLower root (fun m => z m.val) := by
    funext m
    by_cases h : m = root
    · subst m
      simp [extendLower]
    · rw [Function.update_of_ne h]
      simp only [extendLower, dite_eq_left h]
  have hself : Function.update z root (z root) = z := by simp
  calc
    _ = survivalEffect A root (F := F) G E (N + 1) (Function.update z root (z root)) :=
      congrArg _ hself.symm
    _ = _ := by rw [survivalEffect_update_root A root G E, hupdate]; rfl

/-- Haar averaging the normalized survival trace only in the lower
tuple gives the same mean as averaging all of the physical mixers. -/
theorem lowerSurvivalTrace_mean_eq :
    (∫ w, lowerSurvivalTrace A root (F := F) G E N w ∂mixerTupleHaar (LowerDimension root)) =
      ∫ z, (survivalEffect A root (F := F) G E (N + 1) z).trace.re / (dimension d root.val : ℝ)
        ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial)) := by
  let μ := mixerTupleHaar (LevelDimension (d := d) (initial := initial))
  let ν := mixerTupleHaar (LowerDimension root)
  let η := mixerTupleHaar (fun m : {m : UpperLevel (d := d) initial // ¬ m ≠ root} => dimension d m.val.val)
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun m : UpperLevel (d := d) initial => LevelMixer (LevelDimension m)) (· ≠ root)
  let f := lowerSurvivalTrace A root (F := F) G E N
  have hm : MeasurePreserving e μ (ν.prod η) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun m : UpperLevel (d := d) initial => levelMixerHaar (LevelDimension m)) (· ≠ root)
  have hf (z : Tuple (d := d) (initial := initial)) :
      f (e z).1 = (survivalEffect A root (F := F) G E (N + 1) z).trace.re /
        (dimension d root.val : ℝ) := by
    rw [survivalEffect_conjugate A root G E N z, Matrix.trace_mul_cycle,
      show (z root).val * (z root).valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp (z root).property,
      Matrix.one_mul]
    rfl
  calc
    _ = ∫ w, f w.1 ∂ν.prod η := by rw [integral_fun_fst, probReal_univ, one_smul]
    _ = ∫ z, f (e z).1 ∂μ := (hm.integral_comp' (fun w => f w.1)).symm
    _ = _ := by
      simp_rw [hf]
      rfl

/-- A numerical survivor mean pays the lower-mixer failure event in
the conditional entrance selection. -/
theorem lowerSurvivalTrace_bad_le {t bound : ℝ} (ht : 0 < t)
    (hmean : (∫ z, (survivalEffect A root (F := F) G E (N + 1) z).trace.re / (dimension d root.val : ℝ)
        ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ bound) :
    mixerTupleHaar (LowerDimension root) {w | t < lowerSurvivalTrace A root (F := F) G E N w} ≤
      ENNReal.ofReal (bound / t) := by
  let S : Set (Lower root) := {w | t < lowerSurvivalTrace A root (F := F) G E N w}
  let T : Set (Lower root) := {w | t ≤ lowerSurvivalTrace A root (F := F) G E N w}
  have hsub : S ⊆ T := fun z hz => show t ≤ lowerSurvivalTrace A root (F := F) G E N z from
    le_of_lt (show t < lowerSurvivalTrace A root (F := F) G E N z from hz)
  refine (measure_mono hsub).trans ?_
  let test := lowerSurvivalTrace A root (F := F) G E N
  let μ := mixerTupleHaar (LowerDimension root)
  have hnonneg : 0 ≤ᵐ[μ] test := Eventually.of_forall fun w => div_nonneg
    ((Complex.nonneg_iff.mp (survivalEffect_pos A root (F := F) G E (N + 1)
      (extendLower root w)).trace_nonneg).1) (Nat.cast_nonneg (dimension d root.val))
  have hint : Integrable test μ :=
    (lowerSurvivalTrace_continuous A root (F := F) G E N).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hbound : (∫ w, test w ∂μ) ≤ bound := by
    change (∫ w, lowerSurvivalTrace A root (F := F) G E N w ∂mixerTupleHaar (LowerDimension root)) ≤ bound
    rwa [lowerSurvivalTrace_mean_eq]
  exact mixerTestFailure_le_of_integral hnonneg hint ht hbound

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The maximum strict survivor of the prescribed entrance directions
on this one tuple of physical mixers. -/
def logicalSurvivalError (v : ι → Logical root) (z : Tuple (d := d) (initial := initial)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j =>
    let u := WithLp.ofLp (v j)
    (dotProduct (star u) (survivalEffect A root (F := F) G E (N + 1) z *ᵥ u)).re

theorem logicalSurvivalError_continuous (v : ι → Logical root) :
    Continuous (logicalSurvivalError A root (F := F) G E N v) := by
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro j _
  let u := WithLp.ofLp (v j)
  change Continuous (fun z => (dotProduct (star u)
    (survivalEffect A root (F := F) G E (N + 1) z *ᵥ u)).re)
  have h := survivalEffect_continuous A root (F := F) G E (N + 1)
  fun_prop

/-- The logical failure budget uses the normalized trace of the survivor. Conditional on those lower
mixers, the prefactor counts only the prescribed input directions. -/
theorem logicalSurvivalError_bad_le
    (v : ι → Logical root) (hv : ∀ j, ‖v j‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) {traceBudget : ℝ≥0∞}
    (htrace : mixerTupleHaar (LowerDimension root)
      {w | t / 8 < lowerSurvivalTrace A root (F := F) G E N w} ≤ traceBudget) :
    mixerTupleHaar (LevelDimension (d := d) (initial := initial))
      {z | t < logicalSurvivalError A root (F := F) G E N v z} ≤
        traceBudget + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) := by
  let μ := mixerTupleHaar (LevelDimension (d := d) (initial := initial))
  let ν := mixerTupleHaar (LowerDimension root)
  let RootOnly := {m : UpperLevel (d := d) initial // ¬ m ≠ root}
  let Tail := MixerTuple (fun m : RootOnly => LevelDimension m.val)
  let η := mixerTupleHaar (fun m : RootOnly => LevelDimension m.val)
  let p : RootOnly := ⟨root, not_not_intro rfl⟩
  let C := (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8))
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun m : UpperLevel (d := d) initial => LevelMixer (LevelDimension m)) (· ≠ root)
  have he : MeasurePreserving e μ (ν.prod η) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun m : UpperLevel (d := d) initial => levelMixerHaar (LevelDimension m)) (· ≠ root)
  have hp : MeasurePreserving (Function.eval p) η (levelMixerHaar (dimension d root.val)) :=
    measurePreserving_eval (fun m : RootOnly => levelMixerHaar (LevelDimension m.val)) p
  let S : Set (Tuple (d := d) (initial := initial)) :=
    {z | t < logicalSurvivalError A root (F := F) G E N v z}
  let D : Set (MixerTuple (LowerDimension root) × Tail) := e.symm ⁻¹' S
  let T : Set (MixerTuple (LowerDimension root)) :=
    {w | t / 8 < lowerSurvivalTrace A root (F := F) G E N w}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (lowerSurvivalTrace_continuous A root G E N).measurable
  have hD : MeasurableSet D := (measurableSet_lt measurable_const
    (logicalSurvivalError_continuous A root G E N v).measurable).preimage e.symm.measurable
  have hpre : e ⁻¹' D = S := by
    ext z
    change e.symm (e z) ∈ S ↔ z ∈ S
    rw [e.symm_apply_apply]
  have hgood (w : MixerTuple (LowerDimension root)) (hw : w ∉ T) : η (Prod.mk w ⁻¹' D) ≤ C := by
    let M := lowerSurvivalEffect A root (F := F) G E N w
    let P : Set (LevelMixer (dimension d root.val)) := {u | ∃ j, t < haarLogicalEffect M u (v j)}
    have hP : MeasurableSet P := by
      have hset : P = ⋃ j : ι, {u | t < haarLogicalEffect M u (v j)} := by ext u; simp [P]
      rw [hset]
      exact MeasurableSet.iUnion fun j =>
        measurableSet_lt measurable_const (haarLogicalEffect_continuous M (v j)).measurable
    have hsub : Prod.mk w ⁻¹' D ⊆ (Function.eval p) ⁻¹' P := by
      intro u hu
      let z := e.symm (w, u)
      have hfull : t < logicalSurvivalError A root (F := F) G E N v z := hu
      unfold logicalSurvivalError at hfull
      rw [Finset.lt_sup'_iff] at hfull
      obtain ⟨j, _, hj⟩ := hfull
      have hsplit := e.apply_symm_apply (w, u)
      have hlo : (fun m : LowerLevel root => z m.val) = w := congrArg Prod.fst hsplit
      have hroot : z root = u p := congrArg (fun y : MixerTuple (LowerDimension root) × Tail => y.2 p) hsplit
      rw [survivalEffect_conjugate A root G E N z, hlo, hroot] at hj
      exact ⟨j, hj⟩
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hp.measurable hP, hp.map_eq]
    exact haarLogicalEffect_all_tail_of_normalizedTrace (dimension_pos d root.val) M
      (survivalEffect_pos A root (F := F) G E (N + 1) (extendLower root w))
      (survivalEffect_le_one A root (F := F) G E (N + 1) (extendLower root w)) v hv ht (le_of_not_gt hw)
  change μ S ≤ _
  rw [← hpre, ← Measure.map_apply he.measurable hD, he.map_eq, Measure.prod_apply hD]
  calc
    _ ≤ ∫⁻ w, T.indicator (1 : MixerTuple (LowerDimension root) → ℝ≥0∞) w + C ∂ν := by
      apply lintegral_mono
      intro w
      change η (Prod.mk w ⁻¹' D) ≤ T.indicator (1 : MixerTuple (LowerDimension root) → ℝ≥0∞) w + C
      by_cases hw : w ∈ T
      · rw [Set.indicator_of_mem hw]
        have hη : η (Prod.mk w ⁻¹' D) ≤ 1 := by
          simpa only [measure_univ] using (measure_mono (μ := η) (Set.subset_univ (Prod.mk w ⁻¹' D)))
        exact hη.trans le_self_add
      · rw [Set.indicator_of_notMem hw, zero_add]
        exact hgood w hw
    _ = ν T + C := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hT, lintegral_const,
        measure_univ, mul_one]
    _ ≤ _ := add_le_add htrace le_rfl


section Menu

variable (J : Finset ℕ) (hJ : ∀ m : UpperLevel (d := d) initial, m.val ∈ J)

private abbrev MenuDim (j : J) := dimension d j.val

/-- The coherent entrance test on the same tuples as the clock menu. -/
def survivalMenuError (v : ι → Logical root) (z : MixerTuple (MenuDim (d := d) J)) : ℝ :=
  logicalSurvivalError A root (F := F) G E N v (restrictMenuTuple J hJ z)

theorem survivalMenuError_continuous
    (v : ι → Logical root) :
    Continuous (survivalMenuError A root (F := F) G E N J hJ v) :=
  (logicalSurvivalError_continuous A root G E N v).comp
    (restrictMenuTuple_continuous J hJ)

/-- The same lower trace budget and coherent row count pay for the
first-hit test on the full clock menu. -/
theorem survivalMenuError_bad_le
    (v : ι → Logical root) (hv : ∀ j, ‖v j‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) {traceBudget rowBudget : ℝ≥0∞}
    (htrace : mixerTupleHaar (LowerDimension root)
      {w | t / 8 < lowerSurvivalTrace A root (F := F) G E N w} ≤ traceBudget)
    (hsize : (Fintype.card ι : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(dimension d root.val : ℝ) * t / 8)) ≤ rowBudget) :
    mixerTupleHaar (MenuDim (d := d) J)
      {z | t < survivalMenuError A root (F := F) G E N J hJ v z} ≤ traceBudget + rowBudget := by
  let P := {z | t < logicalSurvivalError A root (F := F) G E N v z}
  have hp : MeasurableSet P :=
    measurableSet_lt measurable_const
      (logicalSurvivalError_continuous A root G E N v).measurable
  have hm := restrictMenuTuple_measurePreserving J hJ
  change mixerTupleHaar (MenuDim (d := d) J) ((restrictMenuTuple J hJ) ⁻¹' P) ≤ _
  rw [← Measure.map_apply hm.measurable hp, hm.map_eq]
  exact (logicalSurvivalError_bad_le A root G E N v hv ht htrace).trans
    (add_le_add_right hsize _)

/-- A passing survivor test bounds each direction on the restricted
tuple of the original full clock menu. -/
theorem survivalEffect_le_of_menuError
    (v : ι → Logical root) (z : MixerTuple (MenuDim (d := d) J)) {t : ℝ}
    (hpass : survivalMenuError A root (F := F) G E N J hJ v z ≤ t) (j : ι) :
    let u := WithLp.ofLp (v j)
    (dotProduct (star u)
      (survivalEffect A root (F := F) G E (N + 1) (restrictMenuTuple J hJ z) *ᵥ u)).re ≤ t := by
  let f (i : ι) :=
    let u := WithLp.ofLp (v i)
    (dotProduct (star u)
      (survivalEffect A root (F := F) G E (N + 1) (restrictMenuTuple J hJ z) *ᵥ u)).re
  change f j ≤ t
  change Finset.univ.sup' Finset.univ_nonempty f ≤ t at hpass
  exact (Finset.le_sup' f (Finset.mem_univ j)).trans hpass

end Menu

end QG.Scalar.Microscopic.StationaryFirstZeroSelection
