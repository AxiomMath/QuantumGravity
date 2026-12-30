import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockStoreAge
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockStoreKeys

/-! The actual cutoff store over the added transverse keys and the literal late-age
measure. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding HighClock

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel Keys label label_measurable)
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private assemble assemble_ae from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

abbrev StoreKeyAgeBundle (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) :=
  lp (fun k : Keys B j => Lp (addedKeyFibre a hj k) 2 (lateAgeMeasure B j)) 2

private abbrev LeftAge (B : QG.Canonical.BH.System w f J F) (hj : B.clock.s.floor ≤ j) :=
  Lp (unusedLeftFibre B hj) 2 (lateAgeMeasure B j)

private abbrev KeyConjugations (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) :=
  ∀ k : Keys B j, addedKeyFibre a hj k ≃ₛₗᵢ[starRingEnd ℂ] addedKeyFibre a hj k

section Rearrange

variable {L I : Type*} {D : I → Type*} [Countable I]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  [∀ k, NormedAddCommGroup (D k)] [∀ k, NormedSpace ℂ (D k)] [∀ k, CompleteSpace (D k)]
  {μ : Measure ℝ}

private def rearrangeAgeKeys (V : L ≃ₗᵢ[ℂ] lp D 2) :
    Lp L 2 μ ≃ₗᵢ[ℂ] lp (fun k => Lp (D k) 2 μ) 2 :=
  (ageLpCongr V).trans (assemble (E := D) (μ := μ)).symm

private theorem rearrangeAgeKeys_ae (V : L ≃ₗᵢ[ℂ] lp D 2) (g : Lp L 2 μ) (k : I) :
    rearrangeAgeKeys V g k =ᵐ[μ] fun u => V (g u) k := by
  let S := assemble (E := D) (μ := μ)
  let q := ageLpCongr V g
  change S.symm q k =ᵐ[μ] fun u => V (g u) k
  have hr := assemble_ae (E := D) (S.symm q) k
  change (∀ᵐ u ∂μ, S (S.symm q) u k = S.symm q k u) at hr
  rw [LinearIsometryEquiv.apply_symm_apply] at hr
  filter_upwards [hr, ageLpCongr_ae V g] with u hS hV
  exact hS.symm.trans (congrArg (fun z : lp D 2 => z k) hV)

private def ageKeyPiece (P : I → L →L[ℂ] L) (k : I)
    {E : Set ℝ} (hE : MeasurableSet E) (g : Lp L 2 μ) : Lp L 2 μ :=
  indicatorL2 hE ((P k).compLp g)

private theorem ageKeyPiece_ae (V : L ≃ₗᵢ[ℂ] lp D 2) (P : I → L →L[ℂ] L)
    (hP : ∀ v k l, V (P l v) k = if k = l then V v k else 0)
    (k l : I) {E : Set ℝ} (hE : MeasurableSet E) (g : Lp L 2 μ) :
    rearrangeAgeKeys V (ageKeyPiece P l hE g) k =ᵐ[μ]
      fun u => if k = l ∧ u ∈ E then rearrangeAgeKeys V g k u else 0 := by
  filter_upwards [rearrangeAgeKeys_ae V (ageKeyPiece P l hE g) k, rearrangeAgeKeys_ae V g k,
    indicatorL2_ae hE ((P l).compLp g), (P l).coeFn_compLp' g] with u hp hg hm hl
  change ageKeyPiece P l hE g u = _ at hm
  rw [hp, hm, hg]
  by_cases hu : u ∈ E
  · rw [indicator_of_mem hu, hl, hP]
    simp only [hu, and_true]
  · simp [hu]

omit [Countable I] [∀ k, NormedSpace ℂ (D k)] [∀ k, CompleteSpace (D k)] in
private theorem keyAgeMask_norm_le (k : I) {E : Set ℝ} (hE : MeasurableSet E)
    (v : Lp (D k) 2 μ) : ‖indicatorL2 hE v‖ ≤ ‖v‖ := by
  rw [indicatorL2, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_indicator_le v hE.nullMeasurableSet)

private theorem ageKeyPiece_coordinates (V : L ≃ₗᵢ[ℂ] lp D 2) (P : I → L →L[ℂ] L)
    (hP : ∀ v k l, V (P l v) k = if k = l then V v k else 0)
    (k : I) {E : Set ℝ} (hE : MeasurableSet E) (g : Lp L 2 μ) :
    rearrangeAgeKeys V (ageKeyPiece P k hE g) =
      lp.single 2 k (indicatorL2 hE (rearrangeAgeKeys V g k)) := by
  apply lp.ext
  funext l
  by_cases hl : l = k
  · subst l
    rw [lp.single_apply_self]
    apply Lp.ext
    filter_upwards [ageKeyPiece_ae V P hP k k hE g,
      indicatorL2_ae hE (rearrangeAgeKeys V g k)] with u hp hm
    rw [hp, hm]
    simp only [eq_self, true_and, Set.indicator_apply]
  · rw [lp.single_apply_ne 2 k _ hl]
    apply Lp.ext
    filter_upwards [ageKeyPiece_ae V P hP l k hE g,
      Lp.coeFn_zero (E := D l) (p := 2) (μ := μ)] with u hp hz
    exact hp.trans ((ite_eq_right (fun hh => hl hh.1)).trans hz.symm)

private def cutBundle {U : I → Set ℝ} (hU : ∀ k, MeasurableSet (U k))
    (v : lp (fun k => Lp (D k) 2 μ) 2) : lp (fun k => Lp (D k) 2 μ) 2 :=
  ⟨fun k => indicatorL2 (hU k) (v k),
    (lp.memℓp v).mono' (fun k => keyAgeMask_norm_le k (hU k) (v k))⟩

private theorem ageKeyPiece_hasSum (V : L ≃ₗᵢ[ℂ] lp D 2)
    (P : I → L →L[ℂ] L) (hP : ∀ v k l, V (P l v) k = if k = l then V v k else 0)
    {U : I → Set ℝ} (hU : ∀ k, MeasurableSet (U k)) (g : Lp L 2 μ) :
    HasSum (fun k => ageKeyPiece P k (hU k) g)
      ((rearrangeAgeKeys V).symm (cutBundle hU (rearrangeAgeKeys V g))) := by
  let W := rearrangeAgeKeys (μ := μ) V
  have hc := (lp.hasSum_single ENNReal.ofNat_ne_top (cutBundle hU (W g))).mapL
    W.symm.toLinearIsometry.toContinuousLinearMap
  convert hc using 1
  · funext k
    apply W.injective
    change W (ageKeyPiece P k (hU k) g) = W (W.symm (lp.single 2 k _))
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact ageKeyPiece_coordinates V P hP k (hU k) g
  · rfl

private def sumAgeKeyPieces (P : I → L →L[ℂ] L)
    {U : I → Set ℝ} (hU : ∀ k, MeasurableSet (U k)) (g : Lp L 2 μ) : Lp L 2 μ :=
  ∑' k, ageKeyPiece P k (hU k) g

private theorem rearrangeAgeKeys_cut_ae (V : L ≃ₗᵢ[ℂ] lp D 2)
    (P : I → L →L[ℂ] L) (hP : ∀ v k l, V (P l v) k = if k = l then V v k else 0)
    {U : I → Set ℝ} (hU : ∀ k, MeasurableSet (U k)) (g : Lp L 2 μ) (k : I) :
    rearrangeAgeKeys V (sumAgeKeyPieces P hU g) k =ᵐ[μ]
      fun u => if u ∈ U k then rearrangeAgeKeys V g k u else 0 := by
  rw [sumAgeKeyPieces, (ageKeyPiece_hasSum V P hP hU g).tsum_eq, LinearIsometryEquiv.apply_symm_apply]
  exact indicatorL2_ae (hU k) (rearrangeAgeKeys V g k)

private theorem rearrangeAgeKeys_ageIndicator_ae (V : L ≃ₗᵢ[ℂ] lp D 2)
    {E : Set ℝ} (g q : Lp L 2 μ) (hq : q =ᵐ[μ] E.indicator g) (k : I) :
    rearrangeAgeKeys V q k =ᵐ[μ] fun u =>
      if u ∈ E then rearrangeAgeKeys V g k u else 0 := by
  filter_upwards [rearrangeAgeKeys_ae V q k, rearrangeAgeKeys_ae V g k, hq] with u h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases hu : u ∈ E
  · rw [ite_eq_left hu, indicator_of_mem hu]
  · rw [ite_eq_right hu, indicator_of_notMem hu, map_zero]
    rfl

private theorem sumAgeKeyPieces_ageOnly (V : L ≃ₗᵢ[ℂ] lp D 2)
    (P : I → L →L[ℂ] L) (hP : ∀ v k l, V (P l v) k = if k = l then V v k else 0)
    {E : Set ℝ} (hE : MeasurableSet E) (g q : Lp L 2 μ)
    (hq : q =ᵐ[μ] E.indicator g) :
    sumAgeKeyPieces (U := fun _ => E) P (fun _ => hE) g = q := by
  apply (rearrangeAgeKeys V).injective
  apply lp.ext
  funext k
  apply Lp.ext
  filter_upwards [rearrangeAgeKeys_cut_ae V P hP (U := fun _ => E) (fun _ => hE) g k,
    rearrangeAgeKeys_ageIndicator_ae V g q hq k] with u hleft hright
  exact hleft.trans hright.symm

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]

private def transportKeyAgeCut (S : T ≃ₗᵢ[ℂ] Lp L 2 μ) (P : I → L →L[ℂ] L)
    {U : I → Set ℝ} (hU : ∀ k, MeasurableSet (U k)) (v : T) : T :=
  S.symm (sumAgeKeyPieces P hU (S v))

private theorem transportKeyAgeCut_ae (S : T ≃ₗᵢ[ℂ] Lp L 2 μ)
    (V : L ≃ₗᵢ[ℂ] lp D 2) (P : I → L →L[ℂ] L)
    (hP : ∀ v k l, V (P l v) k = if k = l then V v k else 0)
    {U : I → Set ℝ} (hU : ∀ k, MeasurableSet (U k)) (v : T) (k : I) :
    S.trans (rearrangeAgeKeys V) (transportKeyAgeCut S P hU v) k =ᵐ[μ] fun u =>
      if u ∈ U k then S.trans (rearrangeAgeKeys V) v k u else 0 := by
  simp only [transportKeyAgeCut, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  exact rearrangeAgeKeys_cut_ae V P hP hU (S v) k

private theorem transportKeyAgeCut_ageOnly (S : T ≃ₗᵢ[ℂ] Lp L 2 μ)
    (V : L ≃ₗᵢ[ℂ] lp D 2) (P : I → L →L[ℂ] L)
    (hP : ∀ v k l, V (P l v) k = if k = l then V v k else 0)
    {E : Set ℝ} (hE : MeasurableSet E) (v q : T) (hq : S q =ᵐ[μ] E.indicator (S v)) :
    transportKeyAgeCut S P (U := fun _ => E) (fun _ => hE) v = q := by
  apply S.injective
  rw [transportKeyAgeCut, LinearIsometryEquiv.apply_symm_apply]
  exact sumAgeKeyPieces_ageOnly V P hP hE (S v) (S q) hq

end Rearrange

private def ageKeyCoordinates (h : AddedTransverseKeySupport a hj) (C : KeyConjugations a hj) :
    LeftAge B hj ≃ₗᵢ[ℂ] StoreKeyAgeBundle a hj :=
  rearrangeAgeKeys (μ := lateAgeMeasure B j) (unusedLeftKeyCoordinates h C)

private theorem ageKeyCoordinates_raw_ae (h : AddedTransverseKeySupport a hj)
    (C : KeyConjugations a hj) (g : LeftAge B hj) (k : Keys B j) :
    ageKeyCoordinates h C g k =ᵐ[lateAgeMeasure B j]
      fun u => unusedLeftKeyCoordinates h C (g u) k :=
  rearrangeAgeKeys_ae (unusedLeftKeyCoordinates h C) g k

/-- The actual store chart with the original keys, added transverse key
fibres and late-age measure. The second conjugation is chosen within
each fibre and retains both key and age. -/
def cutoffStoreKeyAgeCoordinates (h : AddedTransverseKeySupport a hj)
    (C : KeyConjugations a hj) :
    cutoffUnusedStore a hj ≃ₗᵢ[ℂ] StoreKeyAgeBundle a hj :=
  (cutoffStoreAgeCoordinates (a := a) (hj := hj)).trans (ageKeyCoordinates h C)

theorem cutoffStoreKeyAgeCoordinates_ae (h : AddedTransverseKeySupport a hj)
    (C : KeyConjugations a hj) (v : cutoffUnusedStore a hj) (k : Keys B j) :
    cutoffStoreKeyAgeCoordinates h C v k =ᵐ[lateAgeMeasure B j] fun u =>
      C k (addedKeyCut h k (unusedLeftToAdded (cutoffStoreAgeCoordinates v u))) :=
  by
    let q : LeftAge B hj := cutoffStoreAgeCoordinates (a := a) (hj := hj) v
    change ageKeyCoordinates h C q k =ᵐ[lateAgeMeasure B j] fun u =>
      C k (addedKeyCut h k (unusedLeftToAdded (a := a) (q u)))
    filter_upwards [ageKeyCoordinates_raw_ae h C q k] with u hu
    exact hu.trans (unusedLeftKeyCoordinates_apply h C (q u) k)

/-- Sum the literal transverse projections followed by their own age
indicators in the position-to-age chart of the actual cutoff store. -/
def cutoffStoreKeyAgeCut (h : AddedTransverseKeySupport a hj) {U : Set ClockLabel}
    (hU : MeasurableSet U) (v : cutoffUnusedStore a hj) : cutoffUnusedStore a hj :=
  transportKeyAgeCut (cutoffStoreAgeCoordinates (a := a) (hj := hj)) (unusedLeftKeyMask h)
    (U := fun k : Keys B j => label B j k ⁻¹' U) (fun k => label_measurable B j k hU) v

private theorem unusedLeftKeyCoordinates_classicalMask (h : AddedTransverseKeySupport a hj)
    (C : KeyConjugations a hj) (z : unusedLeftFibre B hj) (i l : Keys B j) :
    unusedLeftKeyCoordinates h C (unusedLeftKeyMask h l z) i =
      @ite _ (i = l) (Classical.propDecidable _) (unusedLeftKeyCoordinates h C z i) 0 := by
  have hd : Subtype.instDecidableEq i l = Classical.propDecidable (i = l) := Subsingleton.elim _ _
  exact (unusedLeftKeyCoordinates_mask h C z i l).trans
    (congrArg (fun d : Decidable (i = l) =>
      @ite (addedKeyFibre a hj i) (i = l) d (unusedLeftKeyCoordinates h C z i) 0) hd)

/-- Read the physical store mask as the literal same event on each
original key and the same late-age measure. -/
theorem cutoffStoreKeyAgeCut_ae (h : AddedTransverseKeySupport a hj)
    (C : KeyConjugations a hj) {U : Set ClockLabel} (hU : MeasurableSet U)
    (v : cutoffUnusedStore a hj) (k : Keys B j) :
    cutoffStoreKeyAgeCoordinates h C (cutoffStoreKeyAgeCut h hU v) k =ᵐ[lateAgeMeasure B j]
      fun u => if label B j k u ∈ U then cutoffStoreKeyAgeCoordinates h C v k u else 0 := by
  exact transportKeyAgeCut_ae (cutoffStoreAgeCoordinates (a := a) (hj := hj))
    (unusedLeftKeyCoordinates h C) (unusedLeftKeyMask h) (unusedLeftKeyCoordinates_classicalMask h C)
    (U := fun l : Keys B j => label B j l ⁻¹' U) (fun l => label_measurable B j l hU) v k

/-- For a cut depending only on age, the store mask agrees with the entered line spectral
projection on the actual unused block. -/
theorem cutoffStoreKeyAgeCut_ageOnly (h : AddedTransverseKeySupport a hj)
    (C : KeyConjugations a hj) {E : Set ℝ} (hE : MeasurableSet E)
    (v : cutoffUnusedBlock B hj) :
    cutoffStoreKeyAgeCut h (measurable_snd hE) (cutoffBlockToStore (a := a) v) =
      cutoffBlockToStore (cutoffBlockAgeCut hE v) := by
  let S := cutoffStoreAgeCoordinates (a := a) (hj := hj)
  let g := cutoffBlockToStore (a := a) v
  let q := cutoffBlockToStore (a := a) (cutoffBlockAgeCut hE v)
  have hq : S q =ᵐ[lateAgeMeasure B j] E.indicator (S g) :=
    cutoffStoreAgeCoordinates_blockAgeCut_ae (a := a) hE v
  exact transportKeyAgeCut_ageOnly S (unusedLeftKeyCoordinates h C) (unusedLeftKeyMask h)
    (unusedLeftKeyCoordinates_classicalMask h C) hE g q hq

end QG.Scalar.Microscopic.ReleasedClockResolution
