import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSiteExhaustion
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePhysicalSiteChart

/-! The same cube prices act diagonally on the entire occupation chart. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral

open private taggedFinite taggedFinite_total taggedFinite_selected from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePhysicalSiteChart
open private fromCoefficients_support from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePhysicalSiteChart
open private occupationProduct from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private faceOccupationCoefficient_phase from QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryOccupation

variable {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (B : OneDateCubeGeometry C side)

/-- The sum of the original cube prices over the occupied literal sites. -/
def oneDateTaggedOccupationPrice (q : ι → ℝ) (a : OneDateSiteLabel ι →₀ ℕ) : ℝ :=
  a.sum fun l n => q l.1.1 * n

private def phaseCoefficients (q : ι → ℝ) (t : ℝ) (z : OneDateSiteLabel ι →₀ ℂ) :
    OneDateSiteLabel ι →₀ ℂ :=
  Finsupp.onFinset z.support (fun i => wave t (q i.1.1) * z i) fun i hi => by
    by_contra hn
    exact hi (by rw [Finsupp.notMem_support_iff.mp hn, mul_zero])

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem phaseCoefficients_selected (q : ι → ℝ) (t : ℝ)
    (z : OneDateSiteLabel ι →₀ ℂ) :
    phaseCoefficients q t z =
      (Finsupp.equivFunOnFinite.symm
        (fun i : z.support => wave t (q i.val.1.1) * z i)).embDomain
          (Function.Embedding.subtype (· ∈ z.support)) := by
  ext i
  by_cases hi : i ∈ z.support
  · exact (Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ z.support))
      (Finsupp.equivFunOnFinite.symm (fun j : z.support => wave t (q j.val.1.1) * z j)) ⟨i, hi⟩).symm
  · rw [Finsupp.embDomain_of_notMem_range]
    · change wave t (q i.1.1) * z i = 0
      rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
    · rintro ⟨j, rfl⟩
      exact hi j.property

private theorem taggedFinite_phase (q : ι → ℝ) (t : ℝ) (z : OneDateSiteLabel ι →₀ ℂ) :
    (C.cubeSpectrum q).bounded (wave t) (taggedFinite B z) =
      taggedFinite B (phaseCoefficients q t z) := by
  let L : z.support ↪ OneDateSiteLabel ι := Function.Embedding.subtype (· ∈ z.support)
  have h := taggedFinite_selected B L (fun i : z.support => z i)
  rw [fromCoefficients_support z] at h
  rw [h, OneDateTaggedSelection.coherent_phase B L, phaseCoefficients_selected, taggedFinite_selected]
  rfl

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem occupationExp_phase (q : ι → ℝ) (t : ℝ)
    (z : OneDateSiteLabel ι →₀ ℂ) (a : OneDateSiteLabel ι →₀ ℕ) :
    TaggedFock.occupationExp (phaseCoefficients q t z) a =
      wave t (oneDateTaggedOccupationPrice q a) * TaggedFock.occupationExp z a := by
  rw [TaggedFock.occupationExp_apply, TaggedFock.occupationExp_apply]
  simp only [occupationProduct, Finsupp.prod, phaseCoefficients, Finsupp.onFinset_apply,
    faceOccupationCoefficient_phase, Finset.prod_mul_distrib]
  congr 1
  simp only [oneDateTaggedOccupationPrice, Finsupp.sum, wave, Finset.mul_sum, Complex.ofReal_sum,
    ← Complex.exp_sum]

private theorem cube_phase_eq_basis (q : ι → ℝ) (t : ℝ) :
    (C.cubeSpectrum q).bounded (wave t) =
      (basisSpectrum (oneDateTaggedOccupationBasis B) (oneDateTaggedOccupationPrice q)).bounded (wave t) := by
  apply onTotal (taggedFinite_total B)
  intro z
  apply (oneDateTaggedOccupationChart B).injective
  apply lp.ext
  funext a
  have h := Diagonal.boundedCoeff
    (basisDiagonal (oneDateTaggedOccupationBasis B) (oneDateTaggedOccupationPrice q)) (waveBB t) (taggedFinite B z) a
  simp only [← HilbertBasis.repr_apply_apply] at h
  change oneDateTaggedOccupationChart B
      ((basisSpectrum (oneDateTaggedOccupationBasis B) (oneDateTaggedOccupationPrice q)).bounded
        (wave t) (taggedFinite B z)) a =
      wave t (oneDateTaggedOccupationPrice q a) * oneDateTaggedOccupationChart B (taggedFinite B z) a at h
  change oneDateTaggedOccupationChart B ((C.cubeSpectrum q).bounded (wave t) (taggedFinite B z)) a = _
  rw [taggedFinite_phase B, h]
  unfold taggedFinite
  rw [oneDateTaggedOccupationChart_coherent, oneDateTaggedOccupationChart_coherent, occupationExp_phase]

/-- On every tagged Fock vector, the literal cube projection retains
exactly the occupations whose summed cube price belongs to the event. -/
theorem oneDateTaggedCubeProjection_coefficient (q : ι → ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (v : C.fock.E) (a : OneDateSiteLabel ι →₀ ℕ) :
    oneDateTaggedOccupationChart B ((C.cubeSpectrum q).P E v) a =
      if oneDateTaggedOccupationPrice q a ∈ E then oneDateTaggedOccupationChart B v a else 0 := by
  let D := basisSpectrum (oneDateTaggedOccupationBasis B) (oneDateTaggedOccupationPrice q)
  have hP : (C.cubeSpectrum q).P E v = D.P E v := by
    exact oneDateSpectralProjection_lift (LinearIsometry.id) D (C.cubeSpectrum q)
      (fun t x => DFunLike.congr_fun (cube_phase_eq_basis B q t) x) hE v
  rw [hP]
  have h := Diagonal.boundedCoeff
    (basisDiagonal (oneDateTaggedOccupationBasis B) (oneDateTaggedOccupationPrice q)) (indBB hE) v a
  rw [boundedInd _ hE, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply] at h
  change oneDateTaggedOccupationChart B (D.P E v) a =
    ind E (oneDateTaggedOccupationPrice q a) * oneDateTaggedOccupationChart B v a at h
  rw [h]
  by_cases ha : oneDateTaggedOccupationPrice q a ∈ E <;> simp [ind, ha]

/-- Applying a finite-site vacuum test commutes with every sharp tagged cube cut. -/
theorem oneDateFiniteSiteProjection_cubeProjection (S : Finset (OneDateSiteLabel ι))
    (q : ι → ℝ) {E : Set ℝ} (hE : MeasurableSet E) (v : C.fock.E) :
    oneDateFiniteSiteProjection B S ((C.cubeSpectrum q).P E v) =
      (C.cubeSpectrum q).P E (oneDateFiniteSiteProjection B S v) := by
  apply (oneDateTaggedOccupationChart B).injective
  apply lp.ext
  funext a
  change oneDateTaggedOccupationChart B (oneDateFiniteSiteProjection B S ((C.cubeSpectrum q).P E v)) a =
    oneDateTaggedOccupationChart B ((C.cubeSpectrum q).P E (oneDateFiniteSiteProjection B S v)) a
  simp only [oneDateFiniteSiteProjection_coefficient, oneDateTaggedCubeProjection_coefficient B q hE]
  split_ifs <;> rfl

section Dyad

variable {G : OneDateOrdinaryGuard} (W : OneDateDyadWindow G)
  (P : OneDateCubeFloor C W.price) {F₀ : Hilbert} {hbar₀ : ℝ} (F₀₀ : Fock F₀ hbar₀)

/-- Every finite selected-site truncation still obeys the two original cuts
after the physical enlargement of the original dyad. -/
theorem oneDateFiniteSiteProjection_dyad (S : Finset (OneDateSiteLabel ι)) (v : F₀.E) :
    let y := oneDateFiniteSiteProjection B S (C.fockEmbed F₀₀ (W.dyad F₀₀ v))
    (C.cubeSpectrum P.price).P (Iic W.ceiling) y = y ∧
      (W.upperGood → (C.cubeSpectrum (P.exception W.cheapCutoff)).P (Iic 32) y = y) := by
  dsimp only
  constructor
  · rw [← oneDateFiniteSiteProjection_cubeProjection B S P.price measurableSet_Iic,
      oneDateTagged_price_cut W P F₀₀]
  · intro h
    rw [← oneDateFiniteSiteProjection_cubeProjection B S (P.exception W.cheapCutoff) measurableSet_Iic,
      oneDateTagged_exception_cut W P F₀₀ h]

end Dyad
end QG.Scalar.Laboratory
