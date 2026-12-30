import QG.Scalar.Fields.Occupation.OccupiedCreationShell
import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockColumn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

/-! Spin slices of physical Fock columns with the original spectators. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal
open private SplitPlane splitMeasure incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

section Pullback

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {e : X → Y} (he : Measurable e) (hμ : μ.map e ≤ ν)

include he hμ

private theorem mixedPullback_memLp (u : Lp ℂ 2 ν) : MemLp (u ∘ e) 2 μ :=
  ((Lp.memLp u).mono_measure hμ).comp_of_map he.aemeasurable

private theorem mixedPullback_qmp : QuasiMeasurePreserving e μ ν :=
  ⟨he, Measure.absolutelyContinuous_of_le hμ⟩

private def mixedPullbackLinear : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (mixedPullback_memLp he hμ u).toLp (u ∘ e)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(mixedPullback_memLp he hμ (u + v)).coeFn_toLp,
      (mixedPullback_memLp he hμ u).coeFn_toLp, (mixedPullback_memLp he hμ v).coeFn_toLp,
      Lp.coeFn_add ((mixedPullback_memLp he hμ u).toLp (u ∘ e))
        ((mixedPullback_memLp he hμ v).toLp (v ∘ e)),
      (mixedPullback_qmp he hμ).ae_eq_comp (Lp.coeFn_add u v)] with x h huv hv hr hs
    rw [h, hr, Pi.add_apply, huv, hv]
    exact hs
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [(mixedPullback_memLp he hμ (z • u)).coeFn_toLp,
      (mixedPullback_memLp he hμ u).coeFn_toLp,
      Lp.coeFn_smul z ((mixedPullback_memLp he hμ u).toLp (u ∘ e)),
      (mixedPullback_qmp he hμ).ae_eq_comp (Lp.coeFn_smul z u)] with x h hu hr hs
    rw [RingHom.id_apply, h, hr, Pi.smul_apply, hu]
    exact hs

private theorem mixedPullbackLinear_bound (u : Lp ℂ 2 ν) :
    ‖mixedPullbackLinear he hμ u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  change ‖(mixedPullback_memLp he hμ u).toLp (u ∘ e)‖ ≤ ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def]
  let hm : MeasurePreserving e μ (μ.map e) := ⟨he, rfl⟩
  rw [eLpNorm_comp_measurePreserving ((Lp.memLp u).mono_measure hμ).aestronglyMeasurable hm]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u hμ)

private def mixedPullback : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  (mixedPullbackLinear he hμ).mkContinuous 1 (mixedPullbackLinear_bound he hμ)

private theorem mixedPullback_ae (u : Lp ℂ 2 ν) :
    ⇑(mixedPullback he hμ u) =ᵐ[μ] u ∘ e :=
  (mixedPullback_memLp he hμ u).coeFn_toLp

private theorem mixedPullback_norm : ‖mixedPullback he hμ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Pullback

private theorem mixedDirac_le_count {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (s : S) : Measure.dirac s ≤ Measure.count := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.dirac_apply' _ hA]
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs]
    simpa using (measure_mono (singleton_subset_iff.mpr hs) :
      (Measure.count : Measure S) {s} ≤ Measure.count A)
  · rw [indicator_of_notMem hs]
    exact zero_le

private def mixedJoinSpin {d m : ℕ} (s : Spins d) (p : Shell d × Modes m) : Modes (d + m) :=
  join (p.1, s) p.2

private theorem mixedJoinSpin_measurable {d m : ℕ} (s : Spins d) :
    Measurable (mixedJoinSpin (m := m) s) := by
  have h := (joinEquiv d m).measurable.comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd :
      Measurable (fun p : Shell d × Modes m => ((p.1, s), p.2)))
  convert h using 1
  funext p
  exact (joinEquiv_apply ((p.1, s), p.2)).symm

private theorem mixedJoinSpin_map_le {d m : ℕ} (s : Spins d) :
    ((volume : Measure (Shell d)).prod (dm m)).map (mixedJoinSpin s) ≤ dm (d + m) := by
  let A : Shell d → Modes d := fun k => (k, s)
  have hA : Measurable A := measurable_id.prodMk measurable_const
  let ν := (volume : Measure (Shell d)).prod (Measure.dirac s)
  have hν : ν ≤ dm d := Measure.prod_mono le_rfl (mixedDirac_le_count s)
  have hI : MeasurePreserving (Prod.map A id) ((volume : Measure (Shell d)).prod (dm m))
      (ν.prod (dm m)) := by
    have hp : MeasurePreserving A volume ν :=
      ⟨hA, (Measure.prod_dirac s).symm⟩
    exact hp.prod (MeasurePreserving.id _)
  have hJ := join_preserving d m
  have he : mixedJoinSpin (m := m) s = (Function.uncurry (@join d m)) ∘ Prod.map A id := rfl
  rw [he, ← Measure.map_map hJ.measurable hI.measurable, hI.map_eq, ← hJ.map_eq]
  exact Measure.map_mono (Measure.prod_mono hν le_rfl) hJ.measurable

private def cubicMixedInJoin {m : ℕ} (a : Component) (p : Space3 × Modes m) : Modes (1 + m) :=
  mixedJoinSpin (fun _ => a) (fun _ => p.1, p.2)

private def cubicMixedOutJoin {m : ℕ} (a : Spins 2) (p : SplitPlane × Modes m) : Modes (2 + m) :=
  mixedJoinSpin a (![p.1.1, p.1.2], p.2)

private theorem cubicMixedInChart (m : ℕ) :
    MeasurePreserving (fun p : Space3 × Modes m => ((fun _ : Fin 1 => p.1), p.2))
      (incidentMeasure (dm m)) ((volume : Measure (Shell 1)).prod (dm m)) :=
  ((volume_preserving_funUnique (Fin 1) Space3).symm
    (MeasurableEquiv.funUnique (Fin 1) Space3)).prod (MeasurePreserving.id _)

private theorem cubicMixedOutChart (m : ℕ) :
    MeasurePreserving (fun p : SplitPlane × Modes m => (![p.1.1, p.1.2], p.2))
      (splitMeasure (dm m)) ((volume : Measure (Shell 2)).prod (dm m)) := by
  rw [show splitMeasure (dm m) = ((volume : Measure Space3).prod volume).prod (dm m) from
    congrArg (fun ν : Measure SplitPlane => ν.prod (dm m)) (Measure.volume_eq_prod Space3 Space3)]
  exact ((volume_preserving_finTwoArrow Space3).symm
    (MeasurableEquiv.finTwoArrow : Shell 2 ≃ᵐ SplitPlane)).prod (MeasurePreserving.id _)

private theorem cubicMixedInJoin_measurable {m : ℕ} (a : Component) :
    Measurable (cubicMixedInJoin (m := m) a) :=
  (mixedJoinSpin_measurable _).comp (cubicMixedInChart m).measurable

private theorem cubicMixedInJoin_map_le {m : ℕ} (a : Component) :
    (incidentMeasure (dm m)).map (cubicMixedInJoin a) ≤ dm (1 + m) := by
  let T : Space3 × Modes m → Shell 1 × Modes m := fun p => (fun _ => p.1, p.2)
  change (incidentMeasure (dm m)).map ((mixedJoinSpin (fun _ => a)) ∘ T) ≤ _
  rw [← Measure.map_map (mixedJoinSpin_measurable _) (cubicMixedInChart m).measurable,
    (cubicMixedInChart m).map_eq]
  exact mixedJoinSpin_map_le _

private theorem cubicMixedOutJoin_measurable {m : ℕ} (a : Spins 2) :
    Measurable (cubicMixedOutJoin (m := m) a) :=
  (mixedJoinSpin_measurable _).comp (cubicMixedOutChart m).measurable

private theorem cubicMixedOutJoin_map_le {m : ℕ} (a : Spins 2) :
    (splitMeasure (dm m)).map (cubicMixedOutJoin a) ≤ dm (2 + m) := by
  let T : SplitPlane × Modes m → Shell 2 × Modes m := fun p => (![p.1.1, p.1.2], p.2)
  change (splitMeasure (dm m)).map ((mixedJoinSpin a) ∘ T) ≤ _
  rw [← Measure.map_map (mixedJoinSpin_measurable _) (cubicMixedOutChart m).measurable,
    (cubicMixedOutChart m).map_eq]
  exact mixedJoinSpin_map_le _

/-- A spin slice after exactly `d` removals from a symmetric sector. -/
def mixedRemovalFactor (d m : ℕ) : ℝ := Real.sqrt (((d + m).factorial : ℝ) / m.factorial)

variable {H : Hilbert} {h : ℝ} (F : Fock H h) (m : ℕ)

def cubicMixedInColumn (a : Component) : H.E →L[ℂ] Lp ℂ 2 (incidentMeasure (dm m)) :=
  (mixedRemovalFactor 1 m : ℂ) •
    (mixedPullback (cubicMixedInJoin_measurable a) (cubicMixedInJoin_map_le a)).comp
      (hardFockColumn F (1 + m))

def cubicMixedOutColumn (a : Spins 2) : H.E →L[ℂ] Lp ℂ 2 (splitMeasure (dm m)) :=
  (mixedRemovalFactor 2 m : ℂ) •
    (mixedPullback (cubicMixedOutJoin_measurable a) (cubicMixedOutJoin_map_le a)).comp
      (hardFockColumn F (2 + m))

theorem cubicMixedInColumn_ae (a : Component) (v : H.E) :
    ⇑(cubicMixedInColumn F m a v) =ᵐ[incidentMeasure (dm m)]
      fun p => raw (F.wave (1 + m) v) (fun _ => p.1, fun _ => a) p.2 := by
  let L := mixedPullback (cubicMixedInJoin_measurable (m := m) a) (cubicMixedInJoin_map_le a)
  let V := hardFockColumn F (1 + m) v
  change ⇑((mixedRemovalFactor 1 m : ℂ) • L V) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (mixedRemovalFactor 1 m : ℂ) (L V),
    mixedPullback_ae _ _ V, (mixedPullback_qmp (cubicMixedInJoin_measurable a)
      (cubicMixedInJoin_map_le a)).ae (hardFockColumn_ae F (1 + m) v)] with p hL hV hp
  rw [hL, Pi.smul_apply, hV]
  change (mixedRemovalFactor 1 m : ℂ) * V (cubicMixedInJoin a p) = _
  rw [hp]
  rfl

theorem cubicMixedOutColumn_ae (a : Spins 2) (v : H.E) :
    ⇑(cubicMixedOutColumn F m a v) =ᵐ[splitMeasure (dm m)]
      fun p => raw (F.wave (2 + m) v) (![p.1.1, p.1.2], a) p.2 := by
  let L := mixedPullback (cubicMixedOutJoin_measurable (m := m) a) (cubicMixedOutJoin_map_le a)
  let V := hardFockColumn F (2 + m) v
  change ⇑((mixedRemovalFactor 2 m : ℂ) • L V) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (mixedRemovalFactor 2 m : ℂ) (L V),
    mixedPullback_ae _ _ V, (mixedPullback_qmp (cubicMixedOutJoin_measurable a)
      (cubicMixedOutJoin_map_le a)).ae (hardFockColumn_ae F (2 + m) v)] with p hL hV hp
  rw [hL, Pi.smul_apply, hV]
  change (mixedRemovalFactor 2 m : ℂ) * V (cubicMixedOutJoin a p) = _
  rw [hp]
  rfl

theorem cubicMixedInColumn_norm (a : Component) :
    ‖cubicMixedInColumn F m a‖ ≤ mixedRemovalFactor 1 m := by
  have hf : 0 ≤ mixedRemovalFactor 1 m := Real.sqrt_nonneg _
  rw [cubicMixedInColumn, norm_smul, Complex.norm_real, Real.norm_of_nonneg hf]
  refine mul_le_of_le_one_right hf ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  simpa using mul_le_mul (mixedPullback_norm _ _) (hardFockColumn_norm F (1 + m)) (norm_nonneg _) zero_le_one

theorem cubicMixedOutColumn_norm (a : Spins 2) :
    ‖cubicMixedOutColumn F m a‖ ≤ mixedRemovalFactor 2 m := by
  have hf : 0 ≤ mixedRemovalFactor 2 m := Real.sqrt_nonneg _
  rw [cubicMixedOutColumn, norm_smul, Complex.norm_real, Real.norm_of_nonneg hf]
  refine mul_le_of_le_one_right hf ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  simpa using mul_le_mul (mixedPullback_norm _ _) (hardFockColumn_norm F (2 + m)) (norm_nonneg _) zero_le_one

end QG.Scalar.Fields.OccupiedSandwich
