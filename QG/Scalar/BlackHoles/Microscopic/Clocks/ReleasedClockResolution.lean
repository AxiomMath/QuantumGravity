import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions

/-! The native complete released positive clock and its key-age resolution. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal Classical InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.ReleasedColumn (ReleaseIndex atAge completedMomentum)
open QG.Canonical.IncidentCalibration (aboveDelay)
open QG.Canonical.IncidentCalibration.TerminalDecoder (labelAt sectionMeasure)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel coefficientMeasure positiveAges positiveAges_measurable)
open private mask maskValue_ae recorded recorded_measurable ageBranch ageBranch_measurable
  maskValue ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

def nativeLabel (p : ReleaseIndex) : ClockLabel :=
  (ScalarModel.BH.IdleLaw.key (labelAt 0 p), p.2.1)

theorem nativeLabel_eq (t : ℝ) (p : ReleaseIndex) :
    nativeLabel p = (ScalarModel.BH.IdleLaw.key (labelAt t p), t - shift (labelAt t p)) := by
  unfold nativeLabel labelAt atAge ScalarModel.BH.IdleLaw.key BH.total shift
  exact Prod.ext rfl (by simp)

theorem nativeLabel_measurable : Measurable nativeLabel := by
  unfold nativeLabel labelAt atAge ScalarModel.BH.IdleLaw.key BH.total
  fun_prop

def delayEvent (B : QG.Canonical.BH.System w f J F) (j : ℕ) : Set ClockLabel :=
  Prod.snd ⁻¹' positiveAges B j

theorem delayEvent_measurable (j : ℕ) : MeasurableSet (delayEvent B j) :=
  measurable_snd (positiveAges_measurable B j)

theorem nativeLabel_delay (j : ℕ) :
    nativeLabel ⁻¹' delayEvent B j = {p | p.2.1 ∈ aboveDelay B.clock.s j} := rfl

abbrev Native (a : QG.Canonical.BH.Inputs B) (j : ℕ) :=
  Lp x.H.E 2 (sectionMeasure a (r j))

def nativeMask (a : QG.Canonical.BH.Inputs B) (j : ℕ) {U : Set ClockLabel}
    (hU : MeasurableSet U) : Native a j →L[ℂ] Native a j :=
  mask (nativeLabel_measurable hU)

theorem nativeMask_ae (a : QG.Canonical.BH.Inputs B) (j : ℕ) {U : Set ClockLabel}
    (hU : MeasurableSet U) (g : Native a j) :
    nativeMask a j hU g =ᵐ[sectionMeasure a (r j)] (nativeLabel ⁻¹' U).indicator g :=
  maskValue_ae g (nativeLabel_measurable hU)

def nativeRead (a : QG.Canonical.BH.Inputs B) (j : ℕ) (hj : B.clock.s.floor ≤ j) :
    (B.clock.H j).E →L[ℂ] Native a j :=
  (a.released.completed j hj).coefficient

theorem nativeRead_cut (a : QG.Canonical.BH.Inputs B) (j : ℕ) (hj : B.clock.s.floor ≤ j)
    (v : (B.clock.H j).E) :
    nativeRead a j hj (cut (B := B) j v) =
      nativeMask a j (delayEvent_measurable (B := B) j) (nativeRead a j hj v) := by
  apply Lp.ext
  refine (QG.Scalar.Binding.ReachedPositiveAnalysis.positive_cut a j hj v).trans ?_
  filter_upwards [nativeMask_ae a j (delayEvent_measurable (B := B) j) (nativeRead a j hj v)] with p hp
  rw [hp]
  rfl

def nativeLaw {a : QG.Canonical.BH.Inputs B} {j : ℕ} (g : Native a j) : Measure ClockLabel :=
  ((sectionMeasure a (r j)).withDensity (fun p => ‖g p‖ₑ ^ (2 : ℝ))).map nativeLabel

theorem nativeLaw_apply {a : QG.Canonical.BH.Inputs B} {j : ℕ} (g : Native a j)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    nativeLaw g U = ∫⁻ p in nativeLabel ⁻¹' U, ‖g p‖ₑ ^ (2 : ℝ) ∂sectionMeasure a (r j) := by
  rw [nativeLaw, Measure.map_apply nativeLabel_measurable hU, withDensity_apply _ (nativeLabel_measurable hU)]

theorem nativeLaw_mask {a : QG.Canonical.BH.Inputs B} {j : ℕ}
    (g : Native a j) {U : Set ClockLabel} (hU : MeasurableSet U) :
    nativeLaw (nativeMask a j hU g) = (nativeLaw g).restrict U := by
  rw [nativeLaw, nativeLaw, Measure.restrict_map nativeLabel_measurable hU,
    restrict_withDensity (nativeLabel_measurable hU)]
  congr 1
  rw [← withDensity_indicator (nativeLabel_measurable hU)]
  apply withDensity_congr_ae
  filter_upwards [nativeMask_ae a j hU g] with p hp
  rw [hp]
  by_cases h : p ∈ nativeLabel ⁻¹' U
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem nativeLaw_mask_norm {a : QG.Canonical.BH.Inputs B} {j : ℕ} (g : Native a j)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    nativeLaw g U = ENNReal.ofReal (‖nativeMask a j hU g‖ ^ 2) := by
  rw [ofReal_norm_sq_L2, ← Measure.restrict_apply_univ, ← nativeLaw_mask g hU,
    nativeLaw_apply _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ]

theorem nativeLaw_delay (a : QG.Canonical.BH.Inputs B) (j : ℕ) (hj : B.clock.s.floor ≤ j)
    (v : (B.clock.H j).E) :
    nativeLaw (nativeRead a j hj (cut (B := B) j v)) =
      (nativeLaw (nativeRead a j hj v)).restrict (delayEvent B j) := by
  rw [nativeRead_cut, nativeLaw_mask]

def installedMask (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    PhysicalClockMateCuts.Coefficients B j →L[ℂ] PhysicalClockMateCuts.Coefficients B j :=
  mask (recorded_measurable B j (measurable_snd hU))

theorem installed_delay_support (B : QG.Canonical.BH.System w f J F) (j : ℕ) :
    ∀ᵐ p ∂coefficientMeasure B j, (recorded B j p).2 ∈ delayEvent B j := by
  apply Measure.ae_sum_iff.mpr
  intro k
  change ∀ᵐ p ∂(volume.restrict (positiveAges B j)).map (ageBranch B j k),
    recorded B j p ∈ Prod.snd ⁻¹' delayEvent B j
  rw [ae_map_iff (ageBranch_measurable B j k).aemeasurable
    (recorded_measurable B j (measurable_snd (delayEvent_measurable (B := B) j)))]
  exact ae_restrict_mem (positiveAges_measurable B j)

theorem installedMask_delay (B : QG.Canonical.BH.System w f J F) (j : ℕ) :
    installedMask B j (delayEvent_measurable (B := B) j) = 1 := by
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  filter_upwards [maskValue_ae g (recorded_measurable B j
    (measurable_snd (delayEvent_measurable (B := B) j))), installed_delay_support B j]
    with p hp hdelay
  change maskValue g (recorded_measurable B j
    (measurable_snd (delayEvent_measurable (B := B) j))) p = g p
  rw [hp, indicator_of_mem (show p ∈ recorded B j ⁻¹' (Prod.snd ⁻¹' delayEvent B j) from hdelay)]


open QG.Canonical.ReleasedColumn (momentumFourier)

private def croppedFourier {a : QG.Canonical.BH.Inputs B} {j : ℕ}
    (g : Native a j) (n : ℕ) (p : ReleaseIndex) : x.H.E :=
  momentumFourier (H := x.H) (fun X => if ‖X‖ ≤ n then g (p.1,p.2.1,X) else 0) p.2.2

private theorem nativeMask_croppedFourier {a : QG.Canonical.BH.Inputs B} {j : ℕ}
    (g : Native a j) {U : Set ClockLabel} (hU : MeasurableSet U) (n : ℕ) :
    croppedFourier (nativeMask a j hU g) n =ᵐ[sectionMeasure a (r j)]
      (nativeLabel ⁻¹' U).indicator (croppedFourier g n) := by
  let μ := (a.released.placement (r j)).labelMeasure
  let ν : Measure (QG.ScalarModel.BH.Front.Fine × ℝ) := μ.prod volume
  let E : (QG.ScalarModel.BH.Front.Fine × ℝ) × Space3 ≃ᵐ ReleaseIndex := MeasurableEquiv.prodAssoc
  have hE : (ν.prod (volume : Measure Space3)).map E = sectionMeasure a (r j) :=
    (measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure Space3)).map_eq
  let Read : ReleaseIndex → Prop := fun p =>
    nativeMask a j hU g p = (nativeLabel ⁻¹' U).indicator g p
  have heq : ∀ᵐ p ∂ν.prod (volume : Measure Space3), Read (E p) := by
    apply (E.measurableEmbedding.ae_map_iff (p := Read)).mp
    rw [hE]
    exact nativeMask_ae a j hU g
  obtain ⟨N, hN, hmN, hnN⟩ := exists_measurable_superset_of_null (ae_iff.mp heq)
  let T : Set (QG.ScalarModel.BH.Front.Fine × ℝ) :=
    {p | (volume : Measure Space3) (Prod.mk p ⁻¹' N) = 0}
  have hT : MeasurableSet T :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hmN) measurable_const
  have hνT : ∀ᵐ p ∂ν, p ∈ T := (Measure.measure_prod_null hmN).mp hnN
  let FourierRead : ReleaseIndex → Prop := fun p =>
    croppedFourier (nativeMask a j hU g) n p = (nativeLabel ⁻¹' U).indicator (croppedFourier g n) p
  change ∀ᵐ p ∂sectionMeasure a (r j), FourierRead p
  rw [← hE]
  apply (E.measurableEmbedding.ae_map_iff (p := FourierRead)).mpr
  have hLift : ∀ᵐ p ∂ν.prod (volume : Measure Space3), p.1 ∈ T :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurable_fst hT)).mpr
      (hνT.mono fun _ hp => ae_of_all _ fun _ => hp)
  filter_upwards [hLift] with z hz
  rcases z with ⟨⟨q,u⟩, X⟩
  change croppedFourier (nativeMask a j hU g) n (q,u,X) =
    (nativeLabel ⁻¹' U).indicator (croppedFourier g n) (q,u,X)
  have hu : ∀ᵐ Y : Space3 ∂volume, nativeMask a j hU g (q,u,Y) =
      (nativeLabel ⁻¹' U).indicator g (q,u,Y) := by
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro Y hY
    exact hN (show ¬ (nativeMask a j hU g (E ((q,u),Y)) =
      (nativeLabel ⁻¹' U).indicator g (E ((q,u),Y))) from hY)
  by_cases hm : (q,u,X) ∈ nativeLabel ⁻¹' U
  · rw [indicator_of_mem hm]
    unfold croppedFourier momentumFourier
    congr 1
    apply integral_congr_ae
    filter_upwards [hu] with Y hY
    have hYmem : (q,u,Y) ∈ nativeLabel ⁻¹' U := hm
    rw [indicator_of_mem hYmem] at hY
    simp only [hY]
  · rw [indicator_of_notMem hm]
    have hzero : (fun Y : Space3 => if ‖Y‖ ≤ n then nativeMask a j hU g (q,u,Y) else 0)
        =ᵐ[volume] 0 := by
      filter_upwards [hu] with Y hY
      have hYnot : (q,u,Y) ∉ nativeLabel ⁻¹' U := hm
      rw [indicator_of_notMem hYnot] at hY
      simp [hY]
    unfold croppedFourier momentumFourier
    rw [show (∫ Y : Space3, cis (-⟪Y, X⟫_ℝ) •
        (if ‖Y‖ ≤ n then nativeMask a j hU g (q,u,Y) else 0)) = 0 by
      apply integral_eq_zero_of_ae
      filter_upwards [hzero] with Y hY
      change (if ‖Y‖ ≤ n then nativeMask a j hU g (q,u,Y) else 0) = 0 at hY
      rw [hY, smul_zero]
      rfl, smul_zero]

/-- The native centre momentum restriction is preserved by every
measurable setting and age mask. -/
theorem nativeMask_preserves_completedMomentum {a : QG.Canonical.BH.Inputs B} {j : ℕ}
    (g : Native a j) (hg : completedMomentum (a.released.placement (r j)).labelMeasure j g)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    completedMomentum (a.released.placement (r j)).labelMeasure j (nativeMask a j hU g) := by
  obtain ⟨h, hLp, hsupport, hlim⟩ := hg
  let S := nativeLabel ⁻¹' U
  have hS : MeasurableSet S := nativeLabel_measurable hU
  refine ⟨S.indicator h, hLp.indicator hS.nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [hsupport] with p hp
    by_cases hm : p ∈ S
    · simpa only [indicator_of_mem hm] using hp
    · simp only [indicator_of_notMem hm, ne_eq, not_true_eq_false, false_implies]
  · change Tendsto (fun n => eLpNorm (croppedFourier (nativeMask a j hU g) n - S.indicator h)
      2 (sectionMeasure a (r j))) atTop (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro n
      exact zero_le
    · intro n
      change eLpNorm (croppedFourier (nativeMask a j hU g) n - S.indicator h)
        2 (sectionMeasure a (r j)) ≤ eLpNorm (croppedFourier g n - h) 2 (sectionMeasure a (r j))
      rw [eLpNorm_congr_ae (show croppedFourier (nativeMask a j hU g) n - S.indicator h
          =ᵐ[sectionMeasure a (r j)] S.indicator (croppedFourier g n - h) by
        filter_upwards [nativeMask_croppedFourier g hU n] with p hp
        rw [Pi.sub_apply, hp]
        by_cases hm : p ∈ S <;> simp [hm, S])]
      exact eLpNorm_indicator_le _ hS.nullMeasurableSet


theorem nativeMask_commute {a : QG.Canonical.BH.Inputs B} {j : ℕ} {U V : Set ClockLabel}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Commute (nativeMask a j hU) (nativeMask a j hV) := by
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  filter_upwards [nativeMask_ae a j hU (nativeMask a j hV g),
    nativeMask_ae a j hV (nativeMask a j hU g), nativeMask_ae a j hU g, nativeMask_ae a j hV g]
    with p h₁ h₂ h₃ h₄
  change nativeMask a j hU (nativeMask a j hV g) p = nativeMask a j hV (nativeMask a j hU g) p
  by_cases hu : nativeLabel p ∈ U <;> by_cases hv : nativeLabel p ∈ V <;>
    simp [h₁, h₂, h₃, h₄, hu, hv]

theorem nativeMask_add_compl {a : QG.Canonical.BH.Inputs B} {j : ℕ} {U : Set ClockLabel}
    (hU : MeasurableSet U) (g : Native a j) :
    nativeMask a j hU g + nativeMask a j hU.compl g = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (nativeMask a j hU g) (nativeMask a j hU.compl g),
    nativeMask_ae a j hU g, nativeMask_ae a j hU.compl g] with p h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃]
  by_cases hu : nativeLabel p ∈ U <;> simp [hu]

/-- The late range uses the whole completed binding read after the original clock-line
cutoff, including both summands in that read. -/
def lateRead (a : QG.Canonical.BH.Inputs B) {j : ℕ} (hj : B.clock.s.floor ≤ j) :
    (B.clock.H j).E →L[ℂ] Native a j :=
  (nativeRead a j hj).comp (cut (B := B) j)

abbrev LateRange (a : QG.Canonical.BH.Inputs B) {j : ℕ} (hj : B.clock.s.floor ≤ j) :=
  (lateRead a hj).toLinearMap.range

/-- Applying any key–age event on the entire native late range stays
in that range. -/
def lateMask {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}
    {U : Set ClockLabel} (hU : MeasurableSet U) (g : LateRange a hj) : LateRange a hj := by
  refine ⟨nativeMask a j hU g.val, ?_⟩
  obtain ⟨v, hv⟩ := g.property
  change lateRead a hj v = g.val at hv
  rw [← hv]
  let hD := delayEvent_measurable (B := B) j
  have hr : nativeMask a j hU (nativeRead a j hj v) ∈ Set.range (nativeRead a j hj) := by
    change _ ∈ Set.range (a.released.completed j hj).coefficient
    rw [(a.released.completed j hj).full]
    apply nativeMask_preserves_completedMomentum _ _ hU
    have hm := Set.mem_range_self (f := (a.released.completed j hj).coefficient) v
    rw [(a.released.completed j hj).full] at hm
    exact hm
  obtain ⟨z, hz⟩ := hr
  refine ⟨z, ?_⟩
  change nativeRead a j hj (cut (B := B) j z) = nativeMask a j hU
    (nativeRead a j hj (cut (B := B) j v))
  rw [nativeRead_cut, nativeRead_cut, hz]
  exact
    DFunLike.congr_fun (nativeMask_commute (a := a) (j := j) hD hU).eq (nativeRead a j hj v)

end QG.Scalar.Microscopic.ReleasedClockResolution
