import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedFiniteChart
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryOccupation

/-! Sharp ambient spectral cuts on the same selected tagged and ordinary
coherent spans. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

open private faceProjection_sub_supported from QG.Scalar.Measurements.NullFaces.Operators.FaceTensorCut

/-- The phase intertwiner of an isometric inclusion intertwines the entire
sharp projection, even for a proper closed subspace. -/
theorem oneDateSpectralProjection_lift {H K : Hilbert}
    (I : Iso H K) (A : Spectrum H) (D : Spectrum K)
    (hphase : ∀ t v, D.bounded (wave t) (I v) = I (A.bounded (wave t) v))
    {E : Set ℝ} (hE : MeasurableSet E) (v : H.E) :
    D.P E (I v) = I (A.P E v) := by
  have hidem : A.P E * A.P E = A.P E := by simpa using (A.inter E E hE hE).symm
  have hcut := oneDateSpectralCut_lift_fixed I A D hphase hE (A.P E v)
    (DFunLike.congr_fun hidem v)
  have hrest := oneDateSpectralCut_lift_fixed I A D hphase hE.compl (v - A.P E v)
    (projectionFixed A hE.compl (faceProjection_sub_supported A hE v))
  have hzero : D.P E (I (v - A.P E v)) = 0 := by
    have h := (faceProjection_fixed_ae D hE.compl (I (v - A.P E v))).mp hrest
    rw [ae_iff] at h
    change (D.law (I (v - A.P E v))) Eᶜᶜ = 0 at h
    rw [compl_compl] at h
    exact (lawZero D hE _).mp h
  rw [map_sub, map_sub, hcut, sub_eq_zero] at hzero
  exact hzero

namespace OneDateTaggedSelection

variable {ι α : Type} {C : TaggedCubes ι} {side : ι → ℝ} {s : Finset α}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (B : OneDateCubeGeometry C side) (labels : s ↪ (ι × Fin 3) × (Fin 3 → ℤ))
  {H : Hilbert} {hbar : ℝ} {u : α → Amp} (F : Fock H hbar)
  (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

/-- The tagged inclusion, using the ordinary selected Fock factor as the
common domain for the two ambient projections. -/
def taggedInclusion : Iso (faceSelectedFock F u s) C.fock :=
  (inclusion B labels).comp (chart B labels F hu hOrtho).symm.toLinearIsometry

theorem taggedInclusion_exp (c : s → ℂ) :
    taggedInclusion B labels F hu hOrtho (faceSelectedExp F u s c) =
      coherent B labels c := by
  change inclusion B labels ((chart B labels F hu hOrtho).symm (faceSelectedExp F u s c)) = _
  rw [← chart_exp B labels F hu hOrtho, LinearIsometryEquiv.symm_apply_apply, inclusion_exp]

variable (q : ι → ℝ) {a : Space3 → ℝ} (ha : Measurable a)
  (hs : ∀ i : s, ∀ᵐ k ∂volume, a k ≠ levels labels q i → u i k = 0)

/-- The selected spectrum of the literal cube levels read on the ordinary
selected Fock factor. -/
def selectedSpectrum : Spectrum (faceSelectedFock F u s) :=
  (faceSelectedStepSpectrum_exists F hu hOrtho ha hs).choose

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem selectedSpectrum_phase (t : ℝ) (v : (faceSelectedFock F u s).E) :
    (selectedSpectrum labels F hu hOrtho q ha hs).bounded (wave t) v =
      faceSelectedStepUnitary F hu hOrtho (levels labels q) t v :=
  ((faceSelectedStepSpectrum_exists F hu hOrtho ha hs).choose_spec.2 t v).symm

theorem taggedProjection (E : Set ℝ) (hE : MeasurableSet E) (v : (faceSelectedFock F u s).E) :
    (C.cubeSpectrum q).P E (taggedInclusion B labels F hu hOrtho v) =
      taggedInclusion B labels F hu hOrtho ((selectedSpectrum labels F hu hOrtho q ha hs).P E v) := by
  refine oneDateSpectralProjection_lift (taggedInclusion B labels F hu hOrtho)
    (selectedSpectrum labels F hu hOrtho q ha hs) (C.cubeSpectrum q) (fun t x => ?_) hE v
  let J := chart B labels F hu hOrtho
  change (C.cubeSpectrum q).bounded (wave t) (inclusion B labels (J.symm x)) =
    inclusion B labels (J.symm ((selectedSpectrum labels F hu hOrtho q ha hs).bounded (wave t) x))
  rw [taggedPhase_inclusion B labels F hu hOrtho]
  congr 1
  apply J.injective
  rw [chart_taggedPhase B labels F hu hOrtho, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, selectedSpectrum_phase]

include B in
theorem ordinaryProjection (E : Set ℝ) (hE : MeasurableSet E) (v : (faceSelectedFock F u s).E) :
    (faceStepEnergy F ha).P E (ordinaryInclusion F v) =
      ordinaryInclusion F ((selectedSpectrum labels F hu hOrtho q ha hs).P E v) := by
  refine oneDateSpectralProjection_lift (ordinaryInclusion F)
    (selectedSpectrum labels F hu hOrtho q ha hs) (faceStepEnergy F ha) (fun t x => ?_) hE v
  have h := ordinaryPhase_inclusion B labels F hu hOrtho q ha hs t
    ((chart B labels F hu hOrtho).symm x)
  rw [chart_taggedPhase, LinearIsometryEquiv.apply_symm_apply] at h
  rw [selectedSpectrum_phase]
  exact h

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The shared sharp projection in the original occupation coordinates. -/
theorem selectedProjection_coeff {E : Set ℝ} (hE : MeasurableSet E)
    (v : (faceSelectedFock F u s).E) (n : s → ℕ) :
    (faceAuxiliaryOccupationBasis F hu hOrtho).repr
        ((selectedSpectrum labels F hu hOrtho q ha hs).P E v) n =
      if faceAuxiliaryOccupationEnergy (levels labels q) n ∈ E then
        (faceAuxiliaryOccupationBasis F hu hOrtho).repr v n else 0 :=
  faceAuxiliaryOccupation_cut F hu hOrtho (selectedSpectrum labels F hu hOrtho q ha hs)
    (fun t c => (selectedSpectrum_phase labels F hu hOrtho q ha hs t _).trans
      (faceSelectedStepUnitary_exp F hu hOrtho (levels labels q) t c)) hE v n

section Dyad

variable {G : OneDateOrdinaryGuard} {W : OneDateDyadWindow G}
  (P : OneDateCubeFloor C W.price) {z : Space3 → ℝ} (hz : Measurable z)
  (hPrice : ∀ i : s, ∀ᵐ k ∂volume, a k ≠ P.price (labels i).1.1 → u i k = 0)
  (hException : ∀ i : s, ∀ᵐ k ∂volume, z k ≠ P.exception W.cheapCutoff (labels i).1.1 → u i k = 0)

/-- The common selected price cut and, in the upper-good branch, the
exceptional-count cut at 32. -/
def priceExceptionCut : Op (faceSelectedFock F u s) :=
  (selectedSpectrum labels F hu hOrtho P.price ha hPrice).P (Iic W.ceiling) *
    if W.upperGood then
      (selectedSpectrum labels F hu hOrtho (P.exception W.cheapCutoff) hz hException).P (Iic 32)
    else 1

private theorem cutPair_lift {X Y : Hilbert} (I : Iso X Y) {A D : Op X} {A' D' : Op Y}
    (hA : ∀ v, A' (I v) = I (A v)) (hD : ∀ v, D' (I v) = I (D v))
    (good : Prop) (v : X.E) :
    (A' * (if good then D' else 1)) (I v) = I ((A * (if good then D else 1)) v) := by
  by_cases h : good
  · simp only [ite_eq_left h, mul_apply_eq_comp, hD, hA]
  · simp only [ite_eq_right h, mul_one, hA]

/-- The same selected sharp cut is the restriction of the original tagged
and ordinary ambient price and upper-good exception cuts. -/
theorem price_exception_cut_inclusions (v : (faceSelectedFock F u s).E) :
    ((C.cubeSpectrum P.price).P (Iic W.ceiling) *
      (if W.upperGood then (C.cubeSpectrum (P.exception W.cheapCutoff)).P (Iic 32) else 1))
        (taggedInclusion B labels F hu hOrtho v) =
      taggedInclusion B labels F hu hOrtho
        (priceExceptionCut labels F hu hOrtho ha P hz hPrice hException v) ∧
    ((faceStepEnergy F ha).P (Iic W.ceiling) *
      (if W.upperGood then (faceStepEnergy F hz).P (Iic 32) else 1)) (ordinaryInclusion F v) =
      ordinaryInclusion F (priceExceptionCut labels F hu hOrtho ha P hz hPrice hException v) := by
  exact ⟨cutPair_lift (taggedInclusion B labels F hu hOrtho)
      (taggedProjection B labels F hu hOrtho P.price ha hPrice _ measurableSet_Iic)
      (taggedProjection B labels F hu hOrtho (P.exception W.cheapCutoff) hz hException _ measurableSet_Iic)
      W.upperGood v,
    cutPair_lift (ordinaryInclusion F)
      (ordinaryProjection B labels F hu hOrtho P.price ha hPrice _ measurableSet_Iic)
      (ordinaryProjection B labels F hu hOrtho (P.exception W.cheapCutoff) hz hException _ measurableSet_Iic)
      W.upperGood v⟩

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Both ambient cuts retain exactly the selected occupations below the
price ceiling and, in the upper-good branch, with at most 32 exceptions. -/
theorem priceExceptionCut_coeff (v : (faceSelectedFock F u s).E) (n : s → ℕ) :
    (faceAuxiliaryOccupationBasis F hu hOrtho).repr
        (priceExceptionCut labels F hu hOrtho ha P hz hPrice hException v) n =
      if faceAuxiliaryOccupationEnergy (levels labels P.price) n ≤ W.ceiling ∧
          (W.upperGood → faceAuxiliaryOccupationEnergy (levels labels (P.exception W.cheapCutoff)) n ≤ 32)
      then (faceAuxiliaryOccupationBasis F hu hOrtho).repr v n else 0 := by
  unfold priceExceptionCut
  rw [mul_apply_eq_comp, selectedProjection_coeff labels F hu hOrtho P.price ha hPrice measurableSet_Iic]
  by_cases h : W.upperGood
  · rw [ite_eq_left h, selectedProjection_coeff labels F hu hOrtho
      (P.exception W.cheapCutoff) hz hException measurableSet_Iic]
    simp only [mem_Iic, h, true_implies]
    split_ifs <;> simp_all
  · simp only [h, ite_false, one_apply_eq_self, mem_Iic, false_implies, and_true]

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem priceExceptionCut_fixed_iff (v : (faceSelectedFock F u s).E) :
    priceExceptionCut labels F hu hOrtho ha P hz hPrice hException v = v ↔
      ∀ n : s → ℕ, ¬ (faceAuxiliaryOccupationEnergy (levels labels P.price) n ≤ W.ceiling ∧
          (W.upperGood → faceAuxiliaryOccupationEnergy (levels labels (P.exception W.cheapCutoff)) n ≤ 32)) →
        (faceAuxiliaryOccupationBasis F hu hOrtho).repr v n = 0 := by
  constructor
  · intro h n hn
    have hc := priceExceptionCut_coeff labels F hu hOrtho ha P hz hPrice hException v n
    rwa [h, ite_eq_right hn] at hc
  · intro h
    apply (faceAuxiliaryOccupationBasis F hu hOrtho).repr.injective
    apply lp.ext
    funext n
    rw [priceExceptionCut_coeff]
    split_ifs with hn
    · rfl
    · exact (h n hn).symm

end Dyad
end OneDateTaggedSelection
end QG.Scalar.Laboratory
