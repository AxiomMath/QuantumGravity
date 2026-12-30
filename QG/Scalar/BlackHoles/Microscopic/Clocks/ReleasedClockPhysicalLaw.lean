import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalEmbedding

/-! Recover the real joint law on the physical embedding from the
individual installed key and age measures. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open QG.Canonical.ReleasedColumn (ReleaseIndex)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation
  (ClockLabel PhysicalCoordinates coefficientMeasure Keys positiveAges positiveAges_measurable label label_measurable
    coefficientSpectral extendedSpectral_law)
open PhysicalClockMateCuts (Coefficients)
open PhysicalClockAngularActions (positivePlace)
open private coefficientResolution recorded recorded_measurable incl
  dormantMark ageBranch ageBranch_measurable mask maskValue_ae
  positiveEvent positiveEvent_measurable ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}
  (C : PhysicalCoordinates B j)

def keyCell (B : QG.Canonical.BH.System w f J F) (j : ℕ) (k : Keys B j) : Set ClockLabel :=
  Prod.fst ⁻¹' {((j,k.val.1,k.val.2) : ScalarModel.BH.IdleLaw.Setting)}

theorem keyCell_measurable (k : Keys B j) : MeasurableSet (keyCell B j k) :=
  measurable_fst (measurableSet_singleton _)

def nativeKeyAge (g : LateRange a hj) (k : Keys B j) : Measure ℝ :=
  ((nativeLaw g.val).restrict (keyCell B j k)).map Prod.snd

def installedKeyAge (g : LateRange a hj) (k : Keys B j) : Measure ℝ :=
  (volume.restrict (positiveAges B j)).withDensity fun u =>
    ‖physicalCoefficients C g (ageBranch B j (true,k) u)‖ₑ ^ (2 : ℝ)

/-- Compare the native age measure on each actual installed key to the squared norm of that
positive coefficient in the chart. The common total norm will handle support on the union
of the keys. -/
def PhysicalKeyAgeAgreement : Prop :=
  ∀ (g : LateRange a hj) (k : Keys B j), nativeKeyAge g k = installedKeyAge C g k

private theorem coeff_positive_ae (g : LateRange a hj) :
    ∀ᵐ p ∂coefficientMeasure B j, p.1 = false → physicalCoefficients C g p = 0 := by
  let b := physicalCoefficients C g
  let h := recorded_measurable B j positiveEvent_measurable
  have hp : mask h b = b := by
    have he := congrArg (fun v => C.coordinates ((incl C.place).adjoint v))
      (positivePlace_physicalCoefficients C g)
    change C.coordinates ((incl C.place).adjoint (C.place (C.coordinates.symm (mask h b)))) = b at he
    rwa [adjointIso, C.coordinates.apply_symm_apply] at he
  filter_upwards [maskValue_ae b h] with p hb hp'
  change b p = 0
  have hnot : p ∉ recorded B j ⁻¹' positiveEvent := by
    change p.1 ∉ ({true} : Set Bool)
    simp [hp']
  rw [indicator_of_notMem hnot] at hb
  change mask h b p = 0 at hb
  rwa [hp] at hb

theorem physical_law_coefficients (g : LateRange a hj) {U : Set ClockLabel} (hU : MeasurableSet U) :
    (ClockAnalysisDilation.resolution B j C).law (physicalReleased g) U =
      ∑' k : Keys B j, installedKeyAge C g k (label B j k ⁻¹' U) := by
  let σ := coefficientResolution B j C
  let τ := ClockAnalysisDilation.extendedSpectral C.place σ (dormantMark j)
  let b := physicalCoefficients C g
  let K := C.coordinates.symm b
  change ((τ.law (physicalReleased g)).map Prod.snd) U = _
  rw [Measure.map_apply measurable_snd hU, ← physicalCoefficients_decode C g]
  have hm : τ.law (C.place K) (Prod.snd ⁻¹' U) = σ.law K (Prod.snd ⁻¹' U) := by
    let _ := τ.finite (C.place K)
    let _ := σ.finite K
    rw [← ENNReal.ofReal_toReal (measure_ne_top (τ.law (C.place K)) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (σ.law K) _)]
    exact congrArg ENNReal.ofReal (extendedSpectral_law C.place σ _ _ (measurable_snd hU) K)
  change τ.law (C.place K) (Prod.snd ⁻¹' U) = _
  rw [hm]
  have hσ := (coefficientSpectral C.coordinates (recorded B j) (recorded_measurable B j)).choose_spec.2
    (Prod.snd ⁻¹' U) (measurable_snd hU) K
  change σ.law K (Prod.snd ⁻¹' U) = _ at hσ
  rw [hσ, C.coordinates.apply_symm_apply]
  let S : Set (ClockAnalysisDilation.Coordinates B j) := recorded B j ⁻¹' (Prod.snd ⁻¹' U)
  have hS : MeasurableSet S := recorded_measurable B j (measurable_snd hU)
  rw [← lintegral_indicator hS]
  let D := volume.restrict (positiveAges B j)
  change (∫⁻ p, S.indicator (fun p => ‖b p‖ₑ ^ (2 : ℝ)) p
      ∂Measure.sum (fun k : Bool × Keys B j => D.map (ageBranch B j k))) = _
  rw [lintegral_sum_measure, ENNReal.tsum_prod', tsum_fintype, Fintype.sum_bool]
  have hRow (side : Bool) (k : Keys B j) :
      ∫⁻ p, S.indicator (fun p => ‖b p‖ₑ ^ (2 : ℝ)) p ∂D.map (ageBranch B j (side,k)) =
        ∫⁻ u in label B j k ⁻¹' U, ‖b (ageBranch B j (side,k) u)‖ₑ ^ (2 : ℝ) ∂D := by
    have hle : D.map (ageBranch B j (side,k)) ≤ coefficientMeasure B j :=
      Measure.le_sum (fun l : Bool × Keys B j => D.map (ageBranch B j l)) (side,k)
    have hb := (Lp.aestronglyMeasurable b).mono_measure hle
    have hm := (hb.enorm.pow_const (2 : ℝ)).indicator hS
    rw [lintegral_map' hm (ageBranch_measurable B j (side,k)).aemeasurable,
      ← lintegral_indicator (label_measurable B j k hU)]
    apply lintegral_congr
    intro u
    have hmem : ageBranch B j (side,k) u ∈ S ↔ label B j k u ∈ U := Iff.rfl
    by_cases hu : label B j k u ∈ U <;> simp [Set.indicator, hu, hmem]
  simp_rw [hRow]
  have hf (k : Keys B j) :
      ∫⁻ u in label B j k ⁻¹' U, ‖b (ageBranch B j (false,k) u)‖ₑ ^ (2 : ℝ) ∂D = 0 := by
    have hle : D.map (ageBranch B j (false,k)) ≤ coefficientMeasure B j :=
      Measure.le_sum (fun l : Bool × Keys B j => D.map (ageBranch B j l)) (false,k)
    have hp := (coeff_positive_ae C g).filter_mono (ae_mono hle)
    have hab : ∀ᵐ p ∂D.map (ageBranch B j (false,k)), b p = (0 : x.H.E) := by
      have hside : ∀ᵐ p ∂D.map (ageBranch B j (false,k)), p.1 = false := by
        apply (ae_map_iff (ageBranch_measurable B j (false,k)).aemeasurable
          (measurable_fst (measurableSet_singleton false))).mpr
        exact ae_of_all _ fun _ => rfl
      filter_upwards [hp, hside] with p h₁ h₂ using h₁ h₂
    have he := ae_eq_comp (ageBranch_measurable B j (false,k)).aemeasurable hab
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [he.filter_mono ae_restrict_le] with u hu
    change b (ageBranch B j (false,k) u) = 0 at hu
    rw [hu, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [hf, tsum_zero, add_zero]
  apply tsum_congr
  intro k
  exact (withDensity_apply _ (label_measurable B j k hU)).symm

private theorem keyCells_disjoint :
    Pairwise fun k l : Keys B j => Disjoint (keyCell B j k) (keyCell B j l) := by
  intro k l h
  apply Set.disjoint_left.mpr
  intro z hz hs
  change z.1 = (j,k.val.1,k.val.2) at hz
  change z.1 = (j,l.val.1,l.val.2) at hs
  exact h (Subtype.ext (congrArg Prod.snd (hz.symm.trans hs)))

theorem nativeKeyAge_apply (g : LateRange a hj) (k : Keys B j)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    nativeKeyAge g k (label B j k ⁻¹' U) = nativeLaw g.val (U ∩ keyCell B j k) := by
  rw [nativeKeyAge, Measure.map_apply measurable_snd (label_measurable B j k hU),
    Measure.restrict_apply (measurable_snd (label_measurable B j k hU))]
  congr 1
  ext z
  constructor
  · rintro ⟨hz, hk⟩
    exact ⟨(show label B j k z.2 = z from Prod.ext hk.symm rfl) ▸ hz, hk⟩
  · rintro ⟨hz, hk⟩
    exact ⟨(show z = label B j k z.2 from Prod.ext hk rfl) ▸ hz, hk⟩

/-- The native key fibre integrates the original squared coefficient over
the fine labels and centres which carry this key and age event. -/
theorem nativeKeyAge_apply_native (g : LateRange a hj) (k : Keys B j)
    {E : Set ℝ} (hE : MeasurableSet E) :
    nativeKeyAge g k E =
      ∫⁻ p in {p | (nativeLabel p).1 = (j,k.val.1,k.val.2) ∧ p.2.1 ∈ E},
        ‖g.val p‖ₑ ^ (2 : ℝ) ∂sectionMeasure a (r j) := by
  rw [nativeKeyAge, Measure.map_apply measurable_snd hE,
    Measure.restrict_apply (measurable_snd hE),
    nativeLaw_apply _ ((measurable_snd hE).inter (keyCell_measurable k))]
  have he : nativeLabel ⁻¹' (Prod.snd ⁻¹' E ∩ keyCell B j k) =
      {p | (nativeLabel p).1 = (j,k.val.1,k.val.2) ∧ p.2.1 ∈ E} := by
    ext p
    exact and_comm
  rw [he]

theorem physical_law_keyAge (g : LateRange a hj) (k : Keys B j) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (ClockAnalysisDilation.resolution B j C).law (physicalReleased g)
        (Prod.snd ⁻¹' E ∩ keyCell B j k) = installedKeyAge C g k E := by
  let U := Prod.snd ⁻¹' E ∩ keyCell B j k
  have hU : MeasurableSet U := (measurable_snd hE).inter (keyCell_measurable k)
  change (ClockAnalysisDilation.resolution B j C).law (physicalReleased g) U = _
  rw [physical_law_coefficients C g hU, tsum_eq_single k]
  · have he : label B j k ⁻¹' U = E := by
      ext u
      simp [U, label, keyCell]
    rw [he]
  · intro l hl
    have he : label B j l ⁻¹' U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hp : label B j l u ∈ keyCell B j l := rfl
      exact (Set.disjoint_left.mp (keyCells_disjoint (B := B) (j := j) hl)) hp hu.2
    rw [he, measure_empty]

theorem physicalPlacement_law_of_keyAge (h : PhysicalKeyAgeAgreement (a := a) (hj := hj) C) :
    (physicalPlacement (a := a) (hj := hj) C).LawAgreement := by
  intro g U hU
  let σ := ClockAnalysisDilation.resolution B j C
  let K : Set ClockLabel := ⋃ k : Keys B j, keyCell B j k
  have hK : MeasurableSet K := MeasurableSet.iUnion fun k => keyCell_measurable k
  have hRestrict (V : Set ClockLabel) (hV : MeasurableSet V) :
      σ.law (physicalReleased g) V = nativeLaw g.val (V ∩ K) := by
    rw [physical_law_coefficients C g hV]
    simp_rw [← h g, nativeKeyAge_apply _ _ hV]
    rw [inter_iUnion, measure_iUnion]
    · intro k l hne
      exact (keyCells_disjoint (B := B) (j := j) hne).mono inter_subset_right inter_subset_right
    · intro k
      exact hV.inter (keyCell_measurable k)
  have hNative : nativeLaw g.val univ = ENNReal.ofReal (‖g.val‖ ^ 2) := by
    rw [nativeLaw_apply _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ, ← ofReal_norm_sq_L2]
  have hσ : σ.law (physicalReleased g) univ = nativeLaw g.val univ := by
    let _ := σ.finite (physicalReleased g)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, σ.mass _ _ MeasurableSet.univ,
      σ.unit, one_apply_eq_self, physicalReleased, LinearIsometry.norm_map, lateRead_adjoint_norm_on_range, hNative]
  have htotal : nativeLaw g.val K = nativeLaw g.val univ := by
    rw [← univ_inter K, ← hRestrict univ MeasurableSet.univ, hσ]
  have hnull : nativeLaw g.val Kᶜ = 0 := by
    have htop : nativeLaw g.val K ≠ ∞ := by
      rw [htotal, hNative]
      exact ENNReal.ofReal_ne_top
    have he := measure_add_measure_compl (μ := nativeLaw g.val) hK
    rw [← htotal] at he
    have hh := congrArg (fun x => x - nativeLaw g.val K) he
    change nativeLaw g.val K + nativeLaw g.val Kᶜ - nativeLaw g.val K =
      nativeLaw g.val K - nativeLaw g.val K at hh
    rwa [ENNReal.add_sub_cancel_left htop, tsub_self] at hh
  change σ.law (positivePlace B C (physicalCoefficients C g)) U = _
  rw [positivePlace_physicalCoefficients, hRestrict U hU,
    ← Measure.restrict_apply hU, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)]

/-- The per-key age comparison is equivalent to agreement of all
joint events for this physical placement. -/
theorem physicalPlacement_law_iff_keyAge :
    (physicalPlacement (a := a) (hj := hj) C).LawAgreement ↔
      PhysicalKeyAgeAgreement (a := a) (hj := hj) C := by
  refine ⟨?_, physicalPlacement_law_of_keyAge C⟩
  intro h g k
  apply Measure.ext
  intro E hE
  let U := Prod.snd ⁻¹' E ∩ keyCell B j k
  have hU : MeasurableSet U := (measurable_snd hE).inter (keyCell_measurable k)
  have he := h g U hU
  change (ClockAnalysisDilation.resolution B j C).law
    (positivePlace B C (physicalCoefficients C g)) U = nativeLaw g.val U at he
  rw [positivePlace_physicalCoefficients] at he
  rw [nativeKeyAge, Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE)]
  exact he.symm.trans (physical_law_keyAge C g k hE)

/-- This is the squared norm of the native fine-label and centre section
at one actual key and age. -/
def nativeAgeDensity (g : LateRange a hj) (k : Keys B j) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ q in {q : QG.ScalarModel.BH.Front.Fine | (nativeLabel (q,0,0)).1 = (j,k.val.1,k.val.2)},
    ∫⁻ X : Space3, ‖g.val (q,u,X)‖ₑ ^ (2 : ℝ) ∂volume
    ∂(a.released.placement (r j)).labelMeasure

open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

private theorem native_law_late (g : LateRange a hj) :
    nativeLaw g.val = (nativeLaw g.val).restrict (delayEvent B j) := by
  obtain ⟨v, hv⟩ := g.property
  change nativeRead a j hj (cut (B := B) j v) = g.val at hv
  have h := nativeLaw_delay a j hj v
  rw [hv] at h
  conv_rhs => rw [h, Measure.restrict_restrict (delayEvent_measurable j), inter_self]
  exact h

private theorem nativeKeyAge_late (g : LateRange a hj) (k : Keys B j)
    {E : Set ℝ} (hE : MeasurableSet E) :
    nativeKeyAge g k E = nativeKeyAge g k (E ∩ positiveAges B j) := by
  rw [nativeKeyAge, Measure.map_apply measurable_snd hE,
    Measure.map_apply measurable_snd (hE.inter (positiveAges_measurable B j)),
    Measure.restrict_apply (measurable_snd hE),
    Measure.restrict_apply (measurable_snd (hE.inter (positiveAges_measurable B j)))]
  nth_rewrite 1 [native_law_late g]
  rw [Measure.restrict_apply ((measurable_snd hE).inter (keyCell_measurable k))]
  congr 1
  ext p
  change (p.2 ∈ E ∧ p ∈ keyCell B j k) ∧ p.2 ∈ positiveAges B j ↔
    (p.2 ∈ E ∧ p.2 ∈ positiveAges B j) ∧ p ∈ keyCell B j k
  tauto

/-- For the original s-finite release measure, the native key age law
has exactly the fine-label/centre density with respect to the same
late Lebesgue measure as the installed chart. -/
theorem nativeKeyAge_density [SFinite (a.released.placement (r j)).labelMeasure]
    (g : LateRange a hj) (k : Keys B j) :
    nativeKeyAge g k =
      (volume.restrict (positiveAges B j)).withDensity (nativeAgeDensity g k) := by
  apply Measure.ext
  intro E hE
  rw [withDensity_apply _ hE, Measure.restrict_restrict hE,
    nativeKeyAge_late g k hE, nativeKeyAge_apply_native g k
      (hE.inter (positiveAges_measurable B j))]
  let D := E ∩ positiveAges B j
  let S : Set QG.ScalarModel.BH.Front.Fine :=
    {q | (nativeLabel (q,0,0)).1 = (j,k.val.1,k.val.2)}
  let μ := (a.released.placement (r j)).labelMeasure.restrict S
  let ν := (volume : Measure ℝ).restrict D
  let ρ := (volume : Measure Space3)
  let F : ReleaseIndex → ℝ≥0∞ := fun p => ‖g.val p‖ₑ ^ (2 : ℝ)
  have hSet : {p : ReleaseIndex | (nativeLabel p).1 = (j,k.val.1,k.val.2) ∧ p.2.1 ∈ D}
      = S ×ˢ (D ×ˢ (univ : Set Space3)) := by
    ext p
    change p.1 ∈ S ∧ p.2.1 ∈ D ↔ p.1 ∈ S ∧ p.2.1 ∈ D ∧ p.2.2 ∈ (univ : Set Space3)
    simp
  change ∫⁻ p in {p : ReleaseIndex | (nativeLabel p).1 = (j,k.val.1,k.val.2) ∧ p.2.1 ∈ D},
    F p ∂sectionMeasure a (r j) = ∫⁻ u, nativeAgeDensity g k u ∂ν
  have hμν : μ.prod (ν.prod ρ) =
      (sectionMeasure a (r j)).restrict (S ×ˢ (D ×ˢ (univ : Set Space3))) := by
    have hρ : ν.prod ρ =
        (volume : Measure (ℝ × Space3)).restrict (D ×ˢ (univ : Set Space3)) := by
      change ((volume : Measure ℝ).restrict D).prod volume = _
      nth_rewrite 1 [← Measure.restrict_univ (μ := (volume : Measure Space3))]
      exact Measure.prod_restrict D univ
    rw [hρ, Measure.prod_restrict]
  rw [hSet, ← hμν]
  have hf : AEMeasurable F (μ.prod (ν.prod ρ)) :=
    ((Lp.aestronglyMeasurable g.val).enorm.pow_const (2 : ℝ)).mono_measure
      (hμν ▸ Measure.restrict_le_self)
  let A : (QG.ScalarModel.BH.Front.Fine × ℝ) × Space3 ≃ᵐ ReleaseIndex := MeasurableEquiv.prodAssoc
  have ha : MeasurePreserving A ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) :=
    measurePreserving_prodAssoc μ ν ρ
  have hf' := hf.comp_quasiMeasurePreserving ha.quasiMeasurePreserving
  rw [ha.lintegral_map_equiv F A]
  change (∫⁻ p, (F ∘ A) p ∂(μ.prod ν).prod ρ) = _
  rw [lintegral_prod _ hf']
  exact lintegral_prod_symm _ hf'.lintegral_prod_right'

/-- The supplier may give the pointwise comparison of the two squared
fibre norms at almost every late age on each actual key. -/
theorem physicalKeyAgeAgreement_of_density
    [SFinite (a.released.placement (r j)).labelMeasure]
    (h : ∀ (g : LateRange a hj) (k : Keys B j),
      nativeAgeDensity g k =ᵐ[volume.restrict (positiveAges B j)]
        fun u => ‖physicalCoefficients C g (ageBranch B j (true,k) u)‖ₑ ^ (2 : ℝ)) :
    PhysicalKeyAgeAgreement (a := a) (hj := hj) C := by
  intro g k
  rw [nativeKeyAge_density]
  exact withDensity_congr_ae (h g k)

/-- The fibre measure keeps the fine labels with the specified key and all centres on their
original measures. -/
def nativeFibreMeasure (a : QG.Canonical.BH.Inputs B) (k : Keys B j) :
    Measure (QG.ScalarModel.BH.Front.Fine × Space3) :=
  ((a.released.placement (r j)).labelMeasure.restrict
    {q | (nativeLabel (q,0,0)).1 = (j,k.val.1,k.val.2)}).prod volume

/-- An isometric multiplicity code suffices when its read is the
literal installed coefficient on each native fine-label/centre fibre. -/
theorem physicalKeyAgeAgreement_of_fibreCode
    [SFinite (a.released.placement (r j)).labelMeasure]
    (code : ∀ k : Keys B j, (Lp x.H.E 2 (nativeFibreMeasure a k)) →ₗᵢ[ℂ] x.H.E)
    (read : ∀ (g : LateRange a hj) (k : Keys B j),
      ∀ᵐ u ∂volume.restrict (positiveAges B j), ∃ s : Lp x.H.E 2 (nativeFibreMeasure a k),
        (s =ᵐ[nativeFibreMeasure a k] fun p => g.val (p.1,u,p.2)) ∧
          physicalCoefficients C g (ageBranch B j (true,k) u) = code k s) :
    PhysicalKeyAgeAgreement (a := a) (hj := hj) C := by
  apply physicalKeyAgeAgreement_of_density
  intro g k
  filter_upwards [read g k] with u hu
  obtain ⟨s, hs, hread⟩ := hu
  have he : (fun p => ‖s p‖ₑ ^ (2 : ℝ)) =ᵐ[nativeFibreMeasure a k]
      fun p => ‖g.val (p.1,u,p.2)‖ₑ ^ (2 : ℝ) :=
    hs.mono fun p hp => by
      change ‖s p‖ₑ ^ (2 : ℝ) = ‖g.val (p.1,u,p.2)‖ₑ ^ (2 : ℝ)
      rw [hp]
  have hm : AEMeasurable (fun p => ‖g.val (p.1,u,p.2)‖ₑ ^ (2 : ℝ)) (nativeFibreMeasure a k) :=
    ((Lp.aestronglyMeasurable s).enorm.pow_const (2 : ℝ)).congr he
  have hnorm : ENNReal.ofReal (‖s‖ ^ 2) = nativeAgeDensity g k u := by
    rw [ofReal_norm_sq_L2, lintegral_congr_ae he]
    exact lintegral_prod _ hm
  rw [hread, (code k).enorm_map,
    show ‖s‖ₑ ^ (2 : ℝ) = ‖s‖ₑ ^ (2 : ℕ) from ENNReal.rpow_natCast _ 2,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]

end QG.Scalar.Microscopic.ReleasedClockResolution
