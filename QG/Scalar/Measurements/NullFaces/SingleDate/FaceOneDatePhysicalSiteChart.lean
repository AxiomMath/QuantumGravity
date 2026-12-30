import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationSplit
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedFiniteCuts
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedSupport

/-! Assemble the literal site chart when the ordinary carrier realizes the
same site waves and both cube step prices. -/

noncomputable section

open Filter Set MeasureTheory Finsupp
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open private pairAmp_portSum_left from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private selected_sum_coe from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationChart
open private tag momentumMode from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedFiniteChart

variable {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (B : OneDateCubeGeometry C side)
  {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
  (U : OneDateSiteLabel ι → Amp) (hU : ∀ i, Amplitude (U i))
  (hGram : ∀ i j, pairAmp (U i) (U j) = if i = j then 1 else 0)

private def taggedFinite (z : OneDateSiteLabel ι →₀ ℂ) : C.fock.E :=
  TaggedFock.coherentOfLp C.momentumMeasure
    (Finsupp.linearCombination ℂ (⇑(oneDateTaggedLatticeBasis B)) z)

private def ordinaryFinite (z : OneDateSiteLabel ι →₀ ℂ) : H.E :=
  F.expVec (Finsupp.linearCombination ℂ U z)

private theorem taggedFinite_total :
    Total (taggedFinite B) :=
  TaggedFock.coherent_finite_total C.momentumMeasure (oneDateTaggedLatticeBasis B)

include hU hGram in
private theorem ordinaryFinite_gram :
    Matrix.gram ℂ (taggedFinite B) = Matrix.gram ℂ (ordinaryFinite F U) := by
  ext z w
  change ⟪taggedFinite B z, taggedFinite B w⟫_ℂ = ⟪ordinaryFinite F U z, ordinaryFinite F U w⟫_ℂ
  have h := TaggedFock.coherentOfLp_inner C.momentumMeasure
    (Finsupp.linearCombination ℂ (⇑(oneDateTaggedLatticeBasis B)) z)
    (Finsupp.linearCombination ℂ (⇑(oneDateTaggedLatticeBasis B)) w)
  change ⟪taggedFinite B z, taggedFinite B w⟫_ℂ = _ at h
  unfold ordinaryFinite
  rw [h, TaggedFock.linearCombination_inner,
    faceFock_exp_pair F (QG.Scalar.Microscopic.portSum_valid U hU z) (QG.Scalar.Microscopic.portSum_valid U hU w),
    pairAmp_portSum_left U hU z (QG.Scalar.Microscopic.portSum_valid U hU w)]
  simp only [Finset.sum_coe_sort z.support (fun i : OneDateSiteLabel ι => conj (z i) * w i),
    QG.Scalar.Microscopic.pairAmp_portSum_right U hU hGram]

/-- Extend the literal site dictionary to an isometry from the entire tagged
Fock space into the supplied ordinary realization. -/
def oneDateOrdinarySiteCarrier : Iso C.fock H :=
  (Finsupp.linearCombination ℂ (ordinaryFinite F U)).extendOfIsometry (taggedFinite_total B)
    fun a => (QG.Registration.combination_norm (ordinaryFinite_gram B F U hU hGram) a).symm

theorem oneDateOrdinarySiteCarrier_finite (z : OneDateSiteLabel ι →₀ ℂ) :
    oneDateOrdinarySiteCarrier B F U hU hGram (taggedFinite B z) = ordinaryFinite F U z := by
  have h := LinearMap.extendOfIsometry_eq (e := Finsupp.linearCombination ℂ (taggedFinite B))
    (Finsupp.linearCombination ℂ (ordinaryFinite F U)) (taggedFinite_total B)
    (fun a => (QG.Registration.combination_norm (ordinaryFinite_gram B F U hU hGram) a).symm)
    (Finsupp.single z (1 : ℂ))
  simpa only [Finsupp.linearCombination_single, one_smul, oneDateOrdinarySiteCarrier] using h

private theorem fromCoefficients_support {I : Type} (z : I →₀ ℂ) :
    (Finsupp.equivFunOnFinite.symm (fun i : z.support => z i)).embDomain
      (Function.Embedding.subtype (· ∈ z.support)) = z := by
  ext i
  by_cases hi : i ∈ z.support
  · exact Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ z.support))
      (Finsupp.equivFunOnFinite.symm (fun j : z.support => z j)) ⟨i, hi⟩
  · rw [Finsupp.embDomain_of_notMem_range, Finsupp.notMem_support_iff.mp hi]
    rintro ⟨j, rfl⟩
    exact hi j.property

variable {α : Type} {s : Finset α} (labels : s ↪ OneDateSiteLabel ι)

private theorem taggedFinite_selected (c : s → ℂ) :
    taggedFinite B ((Finsupp.equivFunOnFinite.symm c).embDomain labels) =
      OneDateTaggedSelection.coherent B labels c := by
  unfold taggedFinite TaggedFock.coherentOfLp OneDateTaggedSelection.coherent
  exact TaggedFock.coherent_congr C.momentumMeasure _ _ (selected_sum_coe B labels c)

theorem oneDateOrdinarySiteCarrier_selected (c : s → ℂ) :
    oneDateOrdinarySiteCarrier B F U hU hGram (OneDateTaggedSelection.coherent B labels c) =
      F.expVec (∑ i : s, c i • U (labels i)) := by
  rw [← taggedFinite_selected B labels, oneDateOrdinarySiteCarrier_finite, ordinaryFinite,
    Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · rfl
  · intro i
    exact zero_smul _ _

/-- The full carrier intertwines a cube price with the ordinary symbol when
each supplied site wave occupies its stated price level. -/
theorem oneDateOrdinarySiteCarrier_phase (q : ι → ℝ) {a : Space3 → ℝ} (ha : Measurable a)
    (hs : ∀ l : OneDateSiteLabel ι, ∀ᵐ k ∂volume, a k ≠ q l.1.1 → U l k = 0)
    (t : ℝ) (v : C.fock.E) :
    (faceStepEnergy F ha).bounded (wave t) (oneDateOrdinarySiteCarrier B F U hU hGram v) =
      oneDateOrdinarySiteCarrier B F U hU hGram ((C.cubeSpectrum q).bounded (wave t) v) := by
  let A := (faceStepEnergy F ha).bounded (wave t)
  let R := (C.cubeSpectrum q).bounded (wave t)
  let J := (oneDateOrdinarySiteCarrier B F U hU hGram).toContinuousLinearMap
  have h : A.comp J = J.comp R := by
    apply onTotal (taggedFinite_total B)
    intro z
    let L : z.support ↪ OneDateSiteLabel ι := Function.Embedding.subtype (· ∈ z.support)
    let c : z.support → ℂ := fun i => z i
    have hz := taggedFinite_selected B L c
    rw [fromCoefficients_support z] at hz
    change (faceStepEnergy F ha).bounded (wave t)
        (oneDateOrdinarySiteCarrier B F U hU hGram (taggedFinite B z)) =
      oneDateOrdinarySiteCarrier B F U hU hGram
        ((C.cubeSpectrum q).bounded (wave t) (taggedFinite B z))
    rw [hz, OneDateTaggedSelection.coherent_phase B L q t,
      oneDateOrdinarySiteCarrier_selected, oneDateOrdinarySiteCarrier_selected]
    exact faceStepEnergy_exp_mode F ha t hU c (fun i => hs i)
  exact DFunLike.congr_fun h v

/-- Preserve every sharp cube-price projection on the realized ordinary carrier. -/
theorem oneDateOrdinarySiteCarrier_projection (q : ι → ℝ) {a : Space3 → ℝ} (ha : Measurable a)
    (hs : ∀ l : OneDateSiteLabel ι, ∀ᵐ k ∂volume, a k ≠ q l.1.1 → U l k = 0)
    {E : Set ℝ} (hE : MeasurableSet E) (v : C.fock.E) :
    (faceStepEnergy F ha).P E (oneDateOrdinarySiteCarrier B F U hU hGram v) =
      oneDateOrdinarySiteCarrier B F U hU hGram ((C.cubeSpectrum q).P E v) :=
  oneDateSpectralProjection_lift (oneDateOrdinarySiteCarrier B F U hU hGram)
    (C.cubeSpectrum q) (faceStepEnergy F ha) (oneDateOrdinarySiteCarrier_phase B F U hU hGram q ha hs) hE v

private theorem oneDateTaggedSiteExp_eq_selected (i : s) (z : ℂ) :
    oneDateTaggedSiteExp C side (oneDateLatticeSite side (labels i).1 (labels i).2)
        (B.finite_cube (labels i).1.1) z =
      OneDateTaggedSelection.coherent B labels (fun j => if j = i then z else 0) := by
  unfold oneDateTaggedSiteExp OneDateTaggedSelection.coherent
  apply TaggedFock.coherent_congr
  refine ae_of_all _ fun x => ?_
  change TaggedCubes.modeWave _ _ (fun _ : Unit => z) x =
    OneDateTaggedSelection.modeWave side labels (fun j => if j = i then z else 0) x
  unfold OneDateTaggedSelection.modeWave TaggedCubes.modeWave
  rw [Finset.sum_eq_single i]
  · simp [tag, momentumMode, oneDateLatticeSite]
  · intro j _ hj
    simp [hj]
  · simp

variable {u : α → Amp}

theorem oneDateOrdinarySiteCarrier_reads (hmatch : ∀ i : s, U (labels i) = u i) (i : s) (z : ℂ) :
    oneDateOrdinarySiteCarrier B F U hU hGram
      (oneDateTaggedSiteExp C side (oneDateLatticeSite side (labels i).1 (labels i).2)
        (B.finite_cube (labels i).1.1) z) = F.expVec (z • u i) := by
  rw [oneDateTaggedSiteExp_eq_selected B labels, oneDateOrdinarySiteCarrier_selected,
    Finset.sum_eq_single i]
  · simp [hmatch i]
  · intro j _ hj
    simp [hj]
  · simp

/-- The constructed carrier also agrees with the previously checked selected-mode chart. -/
theorem oneDateOrdinarySiteCarrier_selectedInclusion
    (hmatch : ∀ i : s, U (labels i) = u i) (hu : ∀ i, Amplitude (u i))
    (ho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (v : (faceSelectedFock F u s).E) :
    oneDateOrdinarySiteCarrier B F U hU hGram (OneDateTaggedSelection.taggedInclusion B labels F hu ho v) =
      OneDateTaggedSelection.ordinaryInclusion F v := by
  let J := (oneDateOrdinarySiteCarrier B F U hU hGram).toContinuousLinearMap
  let I := (OneDateTaggedSelection.taggedInclusion B labels F hu ho).toContinuousLinearMap
  let O := (OneDateTaggedSelection.ordinaryInclusion (u := u) (s := s) F).toContinuousLinearMap
  have h : J.comp I = O := by
    apply onTotal (faceSelectedExp_total F u s)
    intro c
    change oneDateOrdinarySiteCarrier B F U hU hGram
      (OneDateTaggedSelection.taggedInclusion B labels F hu ho (faceSelectedExp F u s c)) =
      OneDateTaggedSelection.ordinaryInclusion F (faceSelectedExp F u s c)
    rw [OneDateTaggedSelection.taggedInclusion_exp, oneDateOrdinarySiteCarrier_selected,
      OneDateTaggedSelection.ordinaryInclusion_exp, faceModeWave]
    simp only [hmatch]
  exact DFunLike.congr_fun h v

section Dyad

variable {G : OneDateOrdinaryGuard} {W : OneDateDyadWindow G}
  (P : OneDateCubeFloor C W.price) (Xplus : Set (OneDateFourierSite ι))
  {a e : Space3 → ℝ} (ha : Measurable a) (he : Measurable e)
  (hp : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 ≤ e k)
  (hPrice : ∀ l : OneDateSiteLabel ι, ∀ᵐ k ∂volume, a k ≠ P.price l.1.1 → U l k = 0)
  (hException : ∀ l : OneDateSiteLabel ι, ∀ᵐ k ∂volume,
    e k ≠ P.exception W.cheapCutoff l.1.1 → U l k = 0)
  (hmatch : ∀ i : s, U (labels i) = u i)
  (hSites : ∀ i : s, oneDateLatticeSite side (labels i).1 (labels i).2 ∈ Xplus)

/-- The geometric and spectral parts of the site chart are fixed by the
literal selected labels and their ordinary realization. -/
def oneDateTaggedSiteChartOfModes : OneDateTaggedSiteChart W P F u s side Xplus where
  carrier := oneDateOrdinarySiteCarrier B F U hU hGram
  sites i := oneDateLatticeSite side (labels i).1 (labels i).2
  sites_mem := hSites
  siteVolume i := B.finite_cube (labels i).1.1
  readsSite := oneDateOrdinarySiteCarrier_reads B F U hU hGram labels hmatch
  priceSymbol := a
  exceptionSymbol := e
  measurablePrice := ha
  measurableException := he
  nonnegativePrice := hp
  nonnegativeException := hx
  pricePhase := oneDateOrdinarySiteCarrier_phase B F U hU hGram P.price ha hPrice
  exceptionPhase := oneDateOrdinarySiteCarrier_phase B F U hU hGram
    (P.exception W.cheapCutoff) he hException

/-- Both sharp projections fix the image of the original dyad, with the
exception projection used on exactly the upper-good branch. -/
theorem oneDateTaggedSiteChartOfModes_dyad
    {F₀ : Hilbert} {hbar₀ : ℝ} (F₀₀ : Fock F₀ hbar₀) (v : F₀.E) :
    let J := oneDateTaggedSiteChartOfModes B F U hU hGram labels P Xplus
      ha he hp hx hPrice hException hmatch hSites
    let y := J.embed F₀₀ (W.dyad F₀₀ v)
    (faceStepEnergy F ha).P (Iic W.ceiling) y = y ∧
      (W.upperGood → (faceStepEnergy F he).P (Iic 32) y = y) := by
  intro J y
  exact ⟨J.price_cut F₀₀ v, fun h => J.exception_cut F₀₀ h v⟩

end Dyad
end QG.Scalar.Laboratory
