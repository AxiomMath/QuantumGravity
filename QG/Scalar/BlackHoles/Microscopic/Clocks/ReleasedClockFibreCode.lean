import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockFibreL2
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalLaw
import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanCalibration
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Boson.RealFrame

/-! Measurable age sections on the original key fibres, and their literal occupation-space
multiplicity codes in the coefficient Hilbert space. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open QG.Canonical.ReleasedColumn (ReleaseIndex)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Keys label positiveAges positiveAges_measurable)
open ClockFibreL2 (productCurryₗᵢ ae_productCurry_coe)
open private exists_separable_isometry from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanCalibration

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ}

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
local instance fieldMeasurableSpace : MeasurableSpace x.H.E := borel _
local instance fieldBorelSpace : BorelSpace x.H.E := ⟨rfl⟩

/-- The native fine labels having the specified actual dyad, mass, and prompt fraction. -/
def nativeFineCell (k : Keys B j) : Set Front.Fine :=
  {q | (nativeLabel (q,0,0)).1 = (j,k.val.1,k.val.2)}

theorem nativeFineCell_measurable (k : Keys B j) : MeasurableSet (nativeFineCell k) :=
  (measurable_fst.comp (nativeLabel_measurable.comp
    (measurable_id.prodMk measurable_const))) (measurableSet_singleton _)

abbrev lateAgeMeasure (B : QG.Canonical.BH.System w f J F) (j : ℕ) :=
  (volume : Measure ℝ).restrict (positiveAges B j)

abbrev NativeFibre (a : QG.Canonical.BH.Inputs B) (k : Keys B j) :=
  Lp x.H.E 2 (nativeFibreMeasure a k)

abbrev NativeCode (a : QG.Canonical.BH.Inputs B) (j : ℕ) :=
  ∀ k : Keys B j, NativeFibre a k →ₗᵢ[ℂ] x.H.E

local instance : MeasurableSpace.CountablyGenerated Front.Fine := by
  let _ : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
  let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
    MeasurableSpace.instCountablyGeneratedProd
  exact MeasurableSpace.instCountablyGeneratedProd

private def occupationMode : Unit → Amp := fun _ => QG.Boson.frame QG.Boson.whiteBasis 0

private theorem occupationMode_valid (i : Unit) : Amplitude (occupationMode i) :=
  (QG.Boson.frame_real QG.Boson.whiteBasis).1 0 |>.1

private theorem occupationMode_pair (i k : Unit) :
    pairAmp (occupationMode i) (occupationMode k) = if i = k then 1 else 0 := by
  have hi : i = k := Subsingleton.elim _ _
  simpa [occupationMode, hi] using (QG.Boson.frame_real QG.Boson.whiteBasis).2.1 0 0

/-- Use the literal occupation numbers of one normalized mode, with the empty spectator. -/
def nativeOccupation (x : Realized c) (n : ℕ) : x.H.E :=
  visitOccupationVector (visitSectors x) occupationMode occupationMode_valid occupationMode_pair
    (Finsupp.single () n)

theorem nativeOccupation_orthonormal (x : Realized c) :
    Orthonormal ℂ (nativeOccupation x) := by
  apply orthonormal_iff_ite.mpr
  intro n m
  rw [nativeOccupation, nativeOccupation, visitOccupationVector_inner]
  have he : Finsupp.single () n = Finsupp.single () m ↔ n = m := by
    constructor
    · intro h
      simpa using DFunLike.congr_fun h ()
    · rintro rfl
      rfl
  rw [if_congr he rfl rfl]

variable [SFinite (a.released.placement (r j)).labelMeasure]

instance nativeFibreSFinite (k : Keys B j) : SFinite (nativeFibreMeasure a k) := by
  unfold nativeFibreMeasure
  infer_instance

private theorem nativeFibreSeparable (k : Keys B j) :
    TopologicalSpace.SeparableSpace (NativeFibre a k) := by
  let _ : MeasurableSpace.CountablyGenerated (Front.Fine × Space3) :=
    MeasurableSpace.instCountablyGeneratedProd
  infer_instance

/-- A code for each separate native fibre, without any dependence on age. -/
def nativeMultiplicityCode : NativeCode a j := by
  intro k
  let _ := nativeFibreSeparable (a := a) k
  let H : Hilbert := { E := NativeFibre a k }
  exact (exists_separable_isometry (Y := H) (Z := x.H)
    (nativeOccupation x) (nativeOccupation_orthonormal x)).some

private abbrev ageFirst :
    ℝ × (Front.Fine × Space3) ≃ᵐ ReleaseIndex :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Space3)).trans
      MeasurableEquiv.prodAssoc)

private abbrev nativeLateCell (k : Keys B j) : Set ReleaseIndex :=
  nativeFineCell k ×ˢ (positiveAges B j ×ˢ univ)

private theorem ageFirst_measurePreserving (k : Keys B j) :
    MeasurePreserving ageFirst ((lateAgeMeasure B j).prod (nativeFibreMeasure a k))
      ((sectionMeasure a (r j)).restrict (nativeLateCell k)) := by
  let μ := (a.released.placement (r j)).labelMeasure.restrict (nativeFineCell k)
  let ν := lateAgeMeasure B j
  let ρ : Measure Space3 := volume
  have hm : μ.prod (ν.prod ρ) = (sectionMeasure a (r j)).restrict (nativeLateCell k) := by
    have hρ : ν.prod ρ = (volume : Measure (ℝ × Space3)).restrict (positiveAges B j ×ˢ univ) := by
      change ((volume : Measure ℝ).restrict (positiveAges B j)).prod volume = _
      nth_rewrite 1 [← Measure.restrict_univ (μ := (volume : Measure Space3))]
      exact Measure.prod_restrict _ _
    change ((a.released.placement (r j)).labelMeasure.restrict (nativeFineCell k)).prod
      (ν.prod ρ) = _
    rw [hρ, Measure.prod_restrict]
  rw [← hm]
  exact (measurePreserving_prodAssoc μ ν ρ).comp
    ((MeasurePreserving.prod (Measure.measurePreserving_swap (μ := ν) (ν := μ))
      (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc ν μ ρ).symm MeasurableEquiv.prodAssoc))

private theorem memLp_ageFirst (k : Keys B j) (g : Native a j) :
    MemLp (g ∘ ageFirst) 2 ((lateAgeMeasure B j).prod (nativeFibreMeasure a k)) :=
  ((Lp.memLp g).mono_measure Measure.restrict_le_self).comp_measurePreserving
    (ageFirst_measurePreserving k)

private def nativeProduct (k : Keys B j) : Native a j →ₗ[ℂ]
    Lp x.H.E 2 ((lateAgeMeasure B j).prod (nativeFibreMeasure a k)) where
  toFun g := (memLp_ageFirst k g).toLp _
  map_add' g h := by
    apply Lp.ext
    have hg := (ageFirst_measurePreserving (a := a) k).quasiMeasurePreserving.ae
      ((Lp.coeFn_add g h).filter_mono ae_restrict_le)
    filter_upwards [(memLp_ageFirst k (g + h)).coeFn_toLp,
      (memLp_ageFirst k g).coeFn_toLp, (memLp_ageFirst k h).coeFn_toLp,
      Lp.coeFn_add ((memLp_ageFirst k g).toLp _) ((memLp_ageFirst k h).toLp _), hg] with
      p h₁ h₂ h₃ h₄ h₅
    change ((memLp_ageFirst k (g + h)).toLp _) p =
      (((memLp_ageFirst k g).toLp _) + ((memLp_ageFirst k h).toLp _)) p
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    exact h₅
  map_smul' z g := by
    apply Lp.ext
    have hg := (ageFirst_measurePreserving (a := a) k).quasiMeasurePreserving.ae
      ((Lp.coeFn_smul z g).filter_mono ae_restrict_le)
    filter_upwards [(memLp_ageFirst k (z • g)).coeFn_toLp, (memLp_ageFirst k g).coeFn_toLp,
      Lp.coeFn_smul z ((memLp_ageFirst k g).toLp _), hg] with p h₁ h₂ h₃ h₄
    change ((memLp_ageFirst k (z • g)).toLp _) p = (z • ((memLp_ageFirst k g).toLp _)) p
    rw [h₁, h₃, Pi.smul_apply, h₂]
    exact h₄

/-- The (L²) family on a whole native key fibre, read at late age. -/
def nativeSection (k : Keys B j) : Native a j →ₗ[ℂ]
    Lp (NativeFibre a k) 2 (lateAgeMeasure B j) :=
  productCurryₗᵢ.toLinearMap.comp (nativeProduct k)

set_option maxHeartbeats 800000 in
/-- The family reads the unreplaced native coefficient on the original measures. -/
theorem nativeSection_ae (k : Keys B j) (g : Native a j) :
    ∀ᵐ u ∂lateAgeMeasure B j, nativeSection k g u =ᵐ[nativeFibreMeasure a k]
      fun p => g (p.1,u,p.2) := by
  filter_upwards [ae_productCurry_coe (nativeProduct k g),
    Measure.ae_ae_eq_curry_of_prod (memLp_ageFirst k g).coeFn_toLp] with u h₁ h₂
  exact h₁.trans h₂

omit [SFinite (a.released.placement (r j)).labelMeasure] in
private theorem nativeFibre_label_ae (k : Keys B j) (u : ℝ) :
    ∀ᵐ p ∂nativeFibreMeasure a k, nativeLabel (p.1,u,p.2) = label B j k u := by
  have h := (Measure.quasiMeasurePreserving_fst
    (μ := (a.released.placement (r j)).labelMeasure.restrict (nativeFineCell k))
    (ν := (volume : Measure Space3))).ae (ae_restrict_mem (nativeFineCell_measurable k))
  filter_upwards [h] with p hp
  exact Prod.ext hp rfl

/-- A measurable key–age cut acts by the same scalar indicator on the
whole original fine-label and centre fibre. -/
theorem nativeSection_mask (k : Keys B j) (g : Native a j) {U : Set ClockLabel}
    (hU : MeasurableSet U) :
    ∀ᵐ u ∂lateAgeMeasure B j, nativeSection k (nativeMask a j hU g) u =
      if label B j k u ∈ U then nativeSection k g u else 0 := by
  have hread := (ageFirst_measurePreserving (a := a) k).quasiMeasurePreserving.ae
    ((nativeMask_ae a j hU g).filter_mono ae_restrict_le)
  filter_upwards [nativeSection_ae k (nativeMask a j hU g), nativeSection_ae k g,
    Measure.ae_ae_of_ae_prod hread] with u hm hg he
  apply Lp.ext
  by_cases hu : label B j k u ∈ U
  · rw [ite_eq_left hu]
    filter_upwards [hm, hg, he, nativeFibre_label_ae (a := a) k u] with p h₁ h₂ h₃ h₄
    have hp : (p.1,u,p.2) ∈ nativeLabel ⁻¹' U := by
      change nativeLabel (p.1,u,p.2) ∈ U
      rwa [h₄]
    rw [h₁, h₂]
    exact h₃.trans (indicator_of_mem hp _)
  · rw [ite_eq_right hu]
    filter_upwards [hm, he, nativeFibre_label_ae (a := a) k u,
      Lp.coeFn_zero (E := x.H.E) (p := 2) (μ := nativeFibreMeasure a k)] with p h₁ h₂ h₃ h₄
    have hp : (p.1,u,p.2) ∉ nativeLabel ⁻¹' U := by
      change nativeLabel (p.1,u,p.2) ∉ U
      rwa [h₃]
    rw [h₁, h₄]
    exact h₂.trans (indicator_of_notMem hp _)

/-- A constant code on the native fibre produces a measurable (L²) read in age. -/
def codedSection (code : NativeCode a j) (k : Keys B j) :
    Native a j →ₗ[ℂ] Lp x.H.E 2 (lateAgeMeasure B j) :=
  ((code k).toContinuousLinearMap.compLpₗ 2 _).comp (nativeSection k)

/-- This representative is the literal code of the fine-label and centre slice. -/
theorem codedSection_ae (code : NativeCode a j) (k : Keys B j) (g : Native a j) :
    ∀ᵐ u ∂lateAgeMeasure B j, codedSection code k g u = code k (nativeSection k g u) :=
  (code k).toContinuousLinearMap.coeFn_compLp' (nativeSection k g)

end QG.Scalar.Microscopic.ReleasedClockResolution
