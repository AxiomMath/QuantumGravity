import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveTransverse

/-! Orthogonal decomposition of the actual added range on its original keys. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding HighClock

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (Keys)
open private mask maskValue_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev Added := addedTransverseFibre a hj
private abbrev KeyMask (k : Keys B j) :=
  mask (H := x.H) (μ := (a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3))
    (transverseCell_measurable k)

/-- The original added range over one literal fine-label key cell. -/
def addedKeyFibre (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j)
    (k : Keys B j) : Submodule ℂ (addedTransverseFibre a hj) :=
  ((1 - KeyMask (a := a) k).comp (addedTransverseFibre a hj).subtypeL).ker

theorem mem_addedKeyFibre (k : Keys B j) (g : Added (a := a) (hj := hj)) :
    g ∈ addedKeyFibre a hj k ↔ KeyMask (a := a) k g.val = g.val := by
  change (1 - KeyMask (a := a) k) g.val = 0 ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

private theorem keyFibre_closed (k : Keys B j) :
    IsClosed (↑(addedKeyFibre a hj k) : Set (addedTransverseFibre a hj)) :=
  ((1 - KeyMask (a := a) k).comp (addedTransverseFibre a hj).subtypeL).isClosed_ker

private instance completeUnusedLeft : CompleteSpace (unusedLeftFibre B hj) :=
  ((1 - (B.clockEntry.reversal j hj).negative).isClosed_ker).completeSpace_coe

private instance completeAdded : CompleteSpace (Added (a := a) (hj := hj)) := by
  let U := unusedLeftToAdded (a := a) (hj := hj)
  have h := U.symm.isometry.isUniformInducing
  apply h.completeSpace
  rw [U.symm.surjective.range_eq]
  exact isComplete_univ

instance completeAddedKey (k : Keys B j) : CompleteSpace (addedKeyFibre a hj k) :=
  (keyFibre_closed k).completeSpace_coe

/-- The entered transverse key slice is a Hilbert space on the unmodified carrier. -/
def addedKeyHilbert (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j)
    (k : Keys B j) : Hilbert := by
  let U := unusedLeftToAdded (a := a) (hj := hj)
  letI : SecondCountableTopology (addedTransverseFibre a hj) :=
    U.symm.toHomeomorph.secondCountableTopology
  exact { E := addedKeyFibre a hj k }

private theorem keyMask_apply_twice (k : Keys B j) (g : Added (a := a) (hj := hj)) :
    KeyMask (a := a) k (KeyMask (a := a) k g.val) = KeyMask (a := a) k g.val := by
  apply Lp.ext
  filter_upwards [maskValue_ae (KeyMask (a := a) k g.val) (transverseCell_measurable k),
    maskValue_ae g.val (transverseCell_measurable k)] with p hp hg
  change KeyMask (a := a) k (KeyMask (a := a) k g.val) p = _ at hp
  change KeyMask (a := a) k g.val p = _ at hg
  rw [hp]
  by_cases hm : p ∈ transverseCell k
  · rw [indicator_of_mem hm]
  · rw [hg, indicator_of_notMem hm, indicator_of_notMem hm]

/-- The literal transverse mask, with its value in the corresponding key slice. -/
def addedKeyCut (h : AddedTransverseKeySupport a hj) (k : Keys B j)
    (g : addedTransverseFibre a hj) : addedKeyFibre a hj k :=
  ⟨⟨KeyMask (a := a) k g.val, h.reduces k g.val g.property⟩,
    (mem_addedKeyFibre k _).mpr (keyMask_apply_twice k g)⟩

theorem addedKeyCut_apply (h : AddedTransverseKeySupport a hj) (k : Keys B j)
    (g : addedTransverseFibre a hj) :
    (addedKeyCut h k g).val.val = KeyMask (a := a) k g.val := rfl

theorem addedKeyCut_zero (h : AddedTransverseKeySupport a hj) (k : Keys B j) :
    addedKeyCut h k 0 = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact (KeyMask (a := a) k).map_zero

/-- Each key slice has the original fine-label and centre read. -/
theorem addedKeyCut_ae (h : AddedTransverseKeySupport a hj) (k : Keys B j)
    (g : addedTransverseFibre a hj) :
    (addedKeyCut h k g).val.val =ᵐ[(a.released.placement (r j)).labelMeasure.prod
      (volume : Measure Space3)] (transverseCell k).indicator g.val :=
  maskValue_ae g.val (transverseCell_measurable k)

/-- Under weighted native support, the exact additional supplier is
recovery of each transverse indicator in the original added read. -/
theorem addedTransverseKeySupport_iff_ae_recovery
    [SFinite (a.released.placement (r j)).labelMeasure] (hKeys : NativeKeySupport a hj) :
    AddedTransverseKeySupport a hj ↔ ∀ (k : Keys B j) (v : x.H.E),
      ∃ q : x.H.E, (a.released.completed j hj).added q =ᵐ[
        (a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3)]
        (transverseCell k).indicator ((a.released.completed j hj).added v) := by
  constructor
  · intro h k v
    let g : addedTransverseFibre a hj := ⟨(a.released.completed j hj).added v, ⟨v,rfl⟩⟩
    obtain ⟨q,hq⟩ := (addedKeyCut h k g).val.property
    refine ⟨q, ?_⟩
    have he := addedKeyCut_ae h k g
    change (a.released.completed j hj).added q = (addedKeyCut h k g).val.val at hq
    exact hq.symm ▸ he
  · intro h
    apply addedTransverseKeySupport_of_reduces hKeys
    rintro k _ ⟨v,rfl⟩
    obtain ⟨q,hq⟩ := h k v
    exact ⟨q, Lp.ext (hq.trans (maskValue_ae ((a.released.completed j hj).added v)
      (transverseCell_measurable k)).symm)⟩

private theorem outside_key_zero {k : Keys B j} (g : addedKeyFibre a hj k) :
    ∀ᵐ p ∂(a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3),
      p ∉ transverseCell k → g.val.val p = 0 := by
  have hf := (mem_addedKeyFibre k g.val).mp g.property
  filter_upwards [maskValue_ae g.val.val (transverseCell_measurable k)] with p hp h
  change KeyMask (a := a) k g.val.val p = _ at hp
  rw [hf, indicator_of_notMem h] at hp
  exact hp

private theorem key_disjoint {k l : Keys B j} (h : k ≠ l)
    {p : Front.Fine × Space3} (hk : p ∈ transverseCell k) : p ∉ transverseCell l := by
  intro hl
  change (nativeLabel (p.1,0,0)).1 = (j,k.val.1,k.val.2) at hk
  change (nativeLabel (p.1,0,0)).1 = (j,l.val.1,l.val.2) at hl
  exact h (Subtype.ext (congrArg Prod.snd (hk.symm.trans hl)))

private def addedKeyMask (h : AddedTransverseKeySupport a hj) (k : Keys B j) :
    addedTransverseFibre a hj →L[ℂ] addedTransverseFibre a hj :=
  ((KeyMask (a := a) k).comp (addedTransverseFibre a hj).subtypeL).codRestrict _
    (fun g => h.reduces k g.val g.property)

private theorem addedKeyMask_fixed (h : AddedTransverseKeySupport a hj) (k : Keys B j)
    (g : addedKeyFibre a hj k) : addedKeyMask h k g.val = g.val :=
  Subtype.ext ((mem_addedKeyFibre k g.val).mp g.property)

private theorem addedKeyMask_other (h : AddedTransverseKeySupport a hj) {k l : Keys B j}
    (hne : k ≠ l) (g : addedKeyFibre a hj l) : addedKeyMask h k g.val = 0 := by
  apply Subtype.ext
  change KeyMask (a := a) k g.val.val = 0
  apply Lp.ext
  filter_upwards [maskValue_ae g.val.val (transverseCell_measurable k), outside_key_zero g,
    Lp.coeFn_zero (E := x.H.E) (p := 2)
      (μ := (a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3))] with p hk hg hz
  change KeyMask (a := a) k g.val.val p = _ at hk
  change _ = (0 : x.H.E) at hz
  rw [hk, hz]
  by_cases hm : p ∈ transverseCell k
  · rw [indicator_of_mem hm, hg (key_disjoint hne hm)]
  · rw [indicator_of_notMem hm]

private theorem key_inner_cut (h : AddedTransverseKeySupport a hj) (k : Keys B j)
    (u : addedKeyFibre a hj k) (g : addedTransverseFibre a hj) :
    ⟪u.val, (addedKeyCut h k g).val⟫_ℂ = ⟪u.val, g⟫_ℂ := by
  change ⟪u.val.val, KeyMask (a := a) k g.val⟫_ℂ = ⟪u.val.val, g.val⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [outside_key_zero u, maskValue_ae g.val (transverseCell_measurable k)]
    with p hp hm
  change KeyMask (a := a) k g.val p = _ at hm
  rw [hm]
  by_cases hk : p ∈ transverseCell k
  · rw [indicator_of_mem hk]
  · rw [indicator_of_notMem hk, hp hk, inner_zero_left, inner_zero_left]

private theorem key_orthogonal :
    OrthogonalFamily ℂ (fun k : Keys B j => addedKeyFibre a hj k)
      (fun k => (addedKeyFibre a hj k).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro k l hkl
  apply Submodule.isOrtho_iff_inner_eq.mpr
  intro u hu v hv
  change ⟪u.val, v.val⟫_ℂ = 0
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [outside_key_zero (⟨u,hu⟩ : addedKeyFibre a hj k),
    outside_key_zero (⟨v,hv⟩ : addedKeyFibre a hj l)] with p hz hw
  change ⟪u.val p, v.val p⟫_ℂ = 0
  by_cases hk : p ∈ transverseCell k
  · rw [show v.val p = 0 from hw (key_disjoint hkl hk), inner_zero_right]
  · rw [show u.val p = 0 from hz hk, inner_zero_left]

private theorem key_total (h : AddedTransverseKeySupport a hj) :
    IsHilbertSum ℂ (fun k : Keys B j => addedKeyFibre a hj k)
      (fun k => (addedKeyFibre a hj k).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal _ key_orthogonal ?_
  let T := ⨆ k : Keys B j, addedKeyFibre a hj k
  have hTop : Tᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff Tᗮ).mpr
    intro g hg
    have hz (k : Keys B j) : KeyMask (a := a) k g.val = 0 := by
      let t := addedKeyCut h k g
      have hc : t.val ∈ T := (le_iSup (fun l => addedKeyFibre a hj l) k) t.property
      have hi := (Submodule.mem_orthogonal T g).mp hg t.val hc
      rw [← key_inner_cut h k t g] at hi
      change ⟪t.val.val,t.val.val⟫_ℂ = 0 at hi
      exact (inner_self_eq_zero (𝕜 := ℂ) (x := t.val.val)).mp hi
    apply Subtype.ext
    apply Lp.ext
    have hm (k : Keys B j) :
        (transverseCell k).indicator g.val =ᵐ[(a.released.placement (r j)).labelMeasure.prod
          (volume : Measure Space3)] (0 : Lp x.H.E 2
            ((a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3))) := by
      have he := (maskValue_ae g.val (transverseCell_measurable k)).symm
      change _ =ᵐ[_] KeyMask (a := a) k g.val at he
      rwa [hz] at he
    filter_upwards [ae_all_iff.mpr hm, h.covered g.val g.property,
      Lp.coeFn_zero (E := x.H.E) (p := 2)
        (μ := (a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3))]
      with p hp hc hzero
    by_cases he : p ∈ ⋃ k : Keys B j, transverseCell k
    · obtain ⟨k,hk⟩ := mem_iUnion.mp he
      exact (indicator_of_mem hk _).symm.trans (hp k)
    · change _ = (0 : x.H.E) at hzero
      exact (hc he).trans hzero.symm
  exact le_of_eq (Submodule.orthogonal_eq_bot_iff.mp ((Submodule.orthogonal_closure T).trans hTop)).symm

/-- The original transverse keys give the orthogonal Hilbert sum of the added range. -/
def addedKeyCoordinates (h : AddedTransverseKeySupport a hj) :
    addedTransverseFibre a hj ≃ₗᵢ[ℂ] lp (fun k : Keys B j => addedKeyFibre a hj k) 2 :=
  (key_total h).linearIsometryEquiv

theorem addedKeyCoordinates_apply (h : AddedTransverseKeySupport a hj)
    (g : addedTransverseFibre a hj) (k : Keys B j) :
    addedKeyCoordinates h g k = addedKeyCut h k g := by
  let W := addedKeyCoordinates h
  have hsum : HasSum (fun l => (W g l).val) g := by
    have hs := (key_total h).hasSum_linearIsometryEquiv_symm (W g)
    change HasSum (fun l => (W g l).val) (W.symm (W g)) at hs
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hs
  have hsingle : HasSum (fun l => addedKeyMask h k (W g l).val) (W g k).val := by
    have hs : HasSum (fun l => addedKeyMask h k (W g l).val) (addedKeyMask h k (W g k).val) :=
      hasSum_single k fun l hl => addedKeyMask_other h hl.symm (W g l)
    simpa only [addedKeyMask_fixed] using hs
  apply Subtype.ext
  change (W g k).val = addedKeyMask h k g
  exact hsingle.unique (hsum.mapL (addedKeyMask h k))

section Conjugation

private def coordinateConj {I : Type*} : lp (fun _ : I => ℂ) 2 ≃ₛₗᵢ[starRingEnd ℂ]
    lp (fun _ : I => ℂ) 2 where
  toFun v := ⟨fun i => conj (v i), (lp.memℓp v).mono' fun i => (Complex.norm_conj (v i)).le⟩
  invFun v := ⟨fun i => conj (v i), (lp.memℓp v).mono' fun i => (Complex.norm_conj (v i)).le⟩
  left_inv v := lp.ext (funext fun i => Complex.conj_conj (v i))
  right_inv v := lp.ext (funext fun i => Complex.conj_conj (v i))
  map_add' u v := lp.ext (funext fun i => map_add (starRingEnd ℂ) (u i) (v i))
  map_smul' z v := lp.ext (funext fun i => map_mul (starRingEnd ℂ) z (v i))
  norm_map' v := le_antisymm
    (lp.norm_mono (by norm_num) fun i => (Complex.norm_conj (v i)).le)
    (lp.norm_mono (by norm_num) fun i => (Complex.norm_conj (v i)).ge)

/-- Every complex Hilbert multiplicity admits a conjugation, with the
coordinate choice explicitly supplied by an orthonormal basis. -/
def hilbertConjugation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {I : Type*} (b : HilbertBasis I ℂ E) : E ≃ₛₗᵢ[starRingEnd ℂ] E :=
  (b.repr.trans coordinateConj).trans b.repr.symm

/-- A pointwise conjugation on each original added transverse key fibre. -/
def addedKeyConjugation (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j)
    (k : Keys B j) : addedKeyFibre a hj k ≃ₛₗᵢ[starRingEnd ℂ] addedKeyFibre a hj k :=
  hilbertConjugation ((exists_hilbertBasis (𝕜 := ℂ) (E := addedKeyFibre a hj k)).choose_spec.choose)

/-- A family of fibre conjugations acts without changing the recorded key. -/
def keyConjugations
    (C : ∀ k : Keys B j, addedKeyFibre a hj k ≃ₛₗᵢ[starRingEnd ℂ] addedKeyFibre a hj k) :
    lp (fun k : Keys B j => addedKeyFibre a hj k) 2 ≃ₛₗᵢ[starRingEnd ℂ]
      lp (fun k : Keys B j => addedKeyFibre a hj k) 2 where
  toFun v := ⟨fun k => C k (v k), (lp.memℓp v).mono' fun k => ((C k).norm_map (v k)).le⟩
  invFun v := ⟨fun k => (C k).symm (v k), (lp.memℓp v).mono' fun k => ((C k).symm.norm_map (v k)).le⟩
  left_inv v := lp.ext (funext fun k => (C k).symm_apply_apply (v k))
  right_inv v := lp.ext (funext fun k => (C k).apply_symm_apply (v k))
  map_add' u v := lp.ext (funext fun k => (C k).map_add (u k) (v k))
  map_smul' z v := lp.ext (funext fun k => (C k).map_smulₛₗ z (v k))
  norm_map' v := le_antisymm
    (lp.norm_mono (by norm_num) fun k => ((C k).norm_map (v k)).le)
    (lp.norm_mono (by norm_num) fun k => ((C k).norm_map (v k)).ge)

/-- The prescribed mate and the fibre conjugation cancel their scalar conjugations. The key
slice between them is the literal added read. -/
def unusedLeftKeyCoordinates (h : AddedTransverseKeySupport a hj)
    (C : ∀ k : Keys B j, addedKeyFibre a hj k ≃ₛₗᵢ[starRingEnd ℂ] addedKeyFibre a hj k) :
    unusedLeftFibre B hj ≃ₗᵢ[ℂ] lp (fun k : Keys B j => addedKeyFibre a hj k) 2 :=
  (unusedLeftToAdded.trans (addedKeyCoordinates h)).trans (keyConjugations C)

theorem unusedLeftKeyCoordinates_apply (h : AddedTransverseKeySupport a hj)
    (C : ∀ k : Keys B j, addedKeyFibre a hj k ≃ₛₗᵢ[starRingEnd ℂ] addedKeyFibre a hj k)
    (u : unusedLeftFibre B hj) (k : Keys B j) :
    unusedLeftKeyCoordinates h C u k = C k (addedKeyCut h k (unusedLeftToAdded u)) :=
  calc
    _ = C k (addedKeyCoordinates h (unusedLeftToAdded u) k) := rfl
    _ = _ := congrArg (C k) (addedKeyCoordinates_apply h (unusedLeftToAdded u) k)

/-- Pull a literal added transverse mask to the negative left leg
through the prescribed mate. Both semilinear maps are used. -/
def unusedLeftKeyMask (h : AddedTransverseKeySupport a hj) (k : Keys B j) :
    unusedLeftFibre B hj →L[ℂ] unusedLeftFibre B hj :=
  let U := unusedLeftToAdded (a := a) (hj := hj)
  U.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((addedKeyMask h k).comp U.toLinearIsometry.toContinuousLinearMap)

theorem unusedLeftKeyMask_read (h : AddedTransverseKeySupport a hj) (k : Keys B j)
    (v : unusedLeftFibre B hj) :
    (unusedLeftToAdded (unusedLeftKeyMask h k v)).val =
      KeyMask (a := a) k (unusedLeftToAdded v).val := by
  change (unusedLeftToAdded (unusedLeftToAdded.symm (addedKeyMask h k (unusedLeftToAdded v)))).val = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem addedKeyCut_cross (h : AddedTransverseKeySupport a hj) {k l : Keys B j}
    (hne : k ≠ l) (v : addedTransverseFibre a hj) : addedKeyCut h k (addedKeyMask h l v) = 0 :=
  Subtype.ext (addedKeyMask_other h hne (addedKeyCut h l v))

theorem unusedLeftKeyCoordinates_mask (h : AddedTransverseKeySupport a hj)
    (C : ∀ k : Keys B j, addedKeyFibre a hj k ≃ₛₗᵢ[starRingEnd ℂ] addedKeyFibre a hj k)
    (v : unusedLeftFibre B hj) (k l : Keys B j) :
    unusedLeftKeyCoordinates h C (unusedLeftKeyMask h l v) k =
      if k = l then unusedLeftKeyCoordinates h C v k else 0 := by
  let w := unusedLeftToAdded (a := a) v
  have hread : unusedLeftToAdded (unusedLeftKeyMask h l v) = addedKeyMask h l w :=
    Subtype.ext (unusedLeftKeyMask_read h l v)
  have hcut (q : unusedLeftFibre B hj) :
      unusedLeftKeyCoordinates h C q k = C k (addedKeyCut h k (unusedLeftToAdded q)) :=
    unusedLeftKeyCoordinates_apply h C q k
  have hfirst := (hcut (unusedLeftKeyMask h l v)).trans
    (congrArg (fun y => C k (addedKeyCut h k y)) hread)
  refine hfirst.trans ?_
  by_cases he : k = l
  · subst l
    have hf : addedKeyCut h k (addedKeyMask h k w) = addedKeyCut h k w :=
      Subtype.ext (Subtype.ext (keyMask_apply_twice k w))
    exact (congrArg (C k) hf).trans ((hcut v).symm.trans (ite_eq_left rfl).symm)
  · exact (congrArg (C k) (addedKeyCut_cross h he w)).trans
      ((C k).map_zero.trans (ite_eq_right he).symm)

end Conjugation

end QG.Scalar.Microscopic.ReleasedClockResolution
