import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSitePrices
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveSupport

/-! The pre-shear selected marginal on smooth passive cube copies. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Boson QG.Scalar.Binding QG.Scalar.Records
open private coordinateBasis coordinateBasis_apply basis_total remainingEmbedding from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationSplit
open private finiteBasisIso finiteBasisIso_ket from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveSupport
open private dyadRead_left dyadMass_left from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag

variable {ι α : Type} {C : TaggedCubes ι} {side : ι → ℝ} {s : Finset α}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (B : OneDateCubeGeometry C side) (labels : s ↪ OneDateSiteLabel ι)
  {N : ℕ} {Mode : Fin N → Type} [∀ j, Fintype (Mode j)]
  {G : OneDateOrdinaryGuard} (W : OneDateDyadWindow G) (P : OneDateCubeFloor C W.price)
  (e : (Σ j, Mode j) ≃ s)

def oneDateTaggedSelectedCube (i : Σ j, Mode j) : ι := (labels (e i)).1.1

def oneDateTaggedSitePrice (i : Σ j, Mode j) : ℝ := P.price (oneDateTaggedSelectedCube labels e i)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [∀ j, Fintype (Mode j)] in
theorem oneDateTaggedSitePrice_floor
    (hfloor : ∀ i, P.floor (oneDateTaggedSelectedCube labels e i) = (2 : ℝ) ^ (i.1 : ℕ))
    (i : Σ j, Mode j) : (2 : ℝ) ^ (i.1 : ℕ) ≤ oneDateTaggedSitePrice labels W P e i :=
  (hfloor i).symm ▸ P.floor_le_price (oneDateTaggedSelectedCube labels e i)

abbrev oneDateTaggedPassiveSupport :=
  oneDatePassiveSupport (oneDateTaggedSitePrice labels W P e) W.cU W.cD W.B W.t W.good

private def countedSelectedOccupation : ((Σ j, Mode j) → ℕ) ≃ (s →₀ ℕ) :=
  (e.arrowCongr (Equiv.refl ℕ)).trans Finsupp.equivFunOnFinite.symm

/-- The counted space lives in the actual tagged selected occupation factor. -/
def oneDateTaggedPassiveSupportIso :
    Iso (Register ↥(oneDateTaggedPassiveSupport labels W P e)) (SelectedOccupationHilbert s) :=
  finiteBasisIso (coordinateBasis (s →₀ ℕ))
    ((Function.Embedding.subtype _).trans (countedSelectedOccupation e).toEmbedding)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem selected_sum_le (q : ι → ℝ) (hq : ∀ Q, 0 ≤ q Q)
    (a : OneDateSiteLabel ι →₀ ℕ) :
    (∑ i : Σ j, Mode j, q (oneDateTaggedSelectedCube labels e i) * (a (labels (e i)) : ℝ)) ≤
      oneDateTaggedOccupationPrice q a := by
  let f := fun (i : OneDateSiteLabel ι) (n : ℕ) => q i.1.1 * (n : ℝ)
  let b := (occupationPartition labels a).1
  let r := (occupationPartition labels a).2
  have ht : a = b.embDomain labels + r.embDomain (remainingEmbedding labels) :=
    ((occupationPartition labels).symm_apply_apply a).symm.trans (occupationPartition_join labels b r)
  conv_rhs => rw [oneDateTaggedOccupationPrice, ht]
  have hd : Disjoint (b.embDomain labels).support (r.embDomain (remainingEmbedding labels)).support := by
    rw [Finsupp.support_embDomain, Finsupp.support_embDomain]
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj
    exact k.property ⟨j, hk.symm⟩
  change _ ≤ (b.embDomain labels + r.embDomain (remainingEmbedding labels)).sum f
  rw [Finsupp.sum_add_index_of_disjoint hd f,
    Finsupp.sum_embDomain, Finsupp.sum_embDomain]
  apply le_add_of_le_of_nonneg
  · rw [Finsupp.sum_fintype _ _ (fun i => by simp [f]), ← e.sum_comp]
    simp [f, b, oneDateTaggedSelectedCube]
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i.val.1.1) (Nat.cast_nonneg _)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem selectedOccupation_mem
    (hfloor : ∀ i, P.floor (oneDateTaggedSelectedCube labels e i) = (2 : ℝ) ^ (i.1 : ℕ))
    (a : OneDateSiteLabel ι →₀ ℕ) (hp : oneDateTaggedOccupationPrice P.price a ≤ W.ceiling)
    (hx : W.upperGood → oneDateTaggedOccupationPrice (P.exception W.cheapCutoff) a ≤ 32) :
    (fun i => a (labels (e i))) ∈ oneDateTaggedPassiveSupport labels W P e := by
  have hpos (i : Σ j, Mode j) : 0 < oneDateTaggedSitePrice labels W P e i :=
    (pow_pos (by norm_num) _).trans_le (oneDateTaggedSitePrice_floor labels W P e hfloor i)
  have hn (Q : ι) : 0 ≤ P.price Q :=
    le_csInf ((P.nonempty Q).image _) fun _ ⟨k, _, hk⟩ => hk ▸
      OneDateOrdinaryGuard.inputPrice_nonneg (show 0 ≤ W.B from le_trans zero_le_one W.aperture)
        W.positiveFloor.le k
  have hprice : occupationPrice (oneDateTaggedSitePrice labels W P e) (fun i => a (labels (e i))) ≤
      W.ceiling := (selected_sum_le labels e P.price hn a).trans hp
  unfold oneDateTaggedPassiveSupport oneDatePassiveSupport
  split_ifs with hg
  · rw [mem_oneDatePassiveOccupations hpos]
    refine ⟨hprice, ?_⟩
    have h := (selected_sum_le labels e (P.exception W.cheapCutoff)
      (fun _ => OneDateOrdinaryGuard.exceptional_nonneg _ _) a).trans (hx hg)
    have he : (↑(∑ i : Σ j, Mode j, if W.cheapCutoff < (2 : ℝ) ^ (i.1 : ℕ) then
        a (labels (e i)) else 0) : ℝ) =
        ∑ i : Σ j, Mode j, P.exception W.cheapCutoff (oneDateTaggedSelectedCube labels e i) *
          (a (labels (e i)) : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [OneDateCubeFloor.exception, OneDateOrdinaryGuard.exceptional, hfloor i]
      split_ifs <;> simp
    rw [← he] at h
    exact_mod_cast h
  · exact (mem_affordableOccupations hpos).mpr hprice

private theorem cubeProjection_basis (q : ι → ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (a : OneDateSiteLabel ι →₀ ℕ) :
    (C.cubeSpectrum q).P E (oneDateTaggedOccupationBasis B a) =
      if oneDateTaggedOccupationPrice q a ∈ E then oneDateTaggedOccupationBasis B a else 0 := by
  apply (oneDateTaggedOccupationChart B).injective
  apply lp.ext
  funext b
  change oneDateTaggedOccupationChart B ((C.cubeSpectrum q).P E (oneDateTaggedOccupationBasis B a)) b =
    oneDateTaggedOccupationChart B (if _ then _ else _) b
  rw [oneDateTaggedCubeProjection_coefficient B q hE]
  by_cases hb : b = a
  · subst b
    split_ifs <;> simp
  · have h : oneDateTaggedOccupationChart B (oneDateTaggedOccupationBasis B a) b = 0 := by
      change (oneDateTaggedOccupationBasis B).repr (oneDateTaggedOccupationBasis B a) b = 0
      rw [HilbertBasis.repr_self, lp.single_apply]
      simp [Ne.symm hb]
    rw [h, ite_self]
    split_ifs <;> simp [h]

/-- Both original sharp cuts force the counted support on the selected factor
of the pre-shear tagged marginal, with its remaining sites traced out. -/
theorem oneDateTaggedPassiveSupport_vector
    (hfloor : ∀ i, P.floor (oneDateTaggedSelectedCube labels e i) = (2 : ℝ) ^ (i.1 : ℕ))
    (v : C.fock.E) (hp : (C.cubeSpectrum P.price).P (Iic W.ceiling) v = v)
    (hx : W.upperGood → (C.cubeSpectrum (P.exception W.cheapCutoff)).P (Iic 32) v = v) :
    (oneDateTaggedOccupationSplit B labels).left.pull
      (projector (oneDateTaggedPassiveSupportIso labels W P e)) v = v := by
  let J := oneDateTaggedOccupationSplit B labels
  let V := oneDateTaggedPassiveSupportIso labels W P e
  let T := J.left.pull (projector V)
  let AP := (C.cubeSpectrum P.price).P (Iic W.ceiling)
  let AQ := if W.upperGood then (C.cubeSpectrum (P.exception W.cheapCutoff)).P (Iic 32)
    else (1 : Op C.fock)
  have hAQ : AQ v = v := by
    dsimp [AQ]
    split_ifs with hg
    · exact hx hg
    · rfl
  have hT (a : OneDateSiteLabel ι →₀ ℕ) (ha : (fun i => a (labels (e i))) ∈ oneDateTaggedPassiveSupport labels W P e) :
      T (oneDateTaggedOccupationBasis B a) = oneDateTaggedOccupationBasis B a := by
    let k : ↥(oneDateTaggedPassiveSupport labels W P e) := ⟨_, ha⟩
    have he : countedSelectedOccupation e k.val = (occupationPartition labels a).1 := by
      ext i
      simp [countedSelectedOccupation, k]
    have hket : V (ket k) = lp.single 2 (occupationPartition labels a).1 1 := by
      unfold V oneDateTaggedPassiveSupportIso
      rw [finiteBasisIso_ket]
      change coordinateBasis (s →₀ ℕ) (countedSelectedOccupation e k.val) = _
      rw [he, coordinateBasis_apply]
    rw [← oneDateTaggedOccupationSplit_basis B labels a]
    change J.left.pull (projector V) (J.pair _ _) = J.pair _ _
    rw [J.first, ← hket]
    change J.pair (V (V.toContinuousLinearMap.adjoint (V (ket k)))) _ = _
    rw [adjointIso V]
  have h : T.comp (AP.comp AQ) = AP.comp AQ := by
    apply onTotal (basis_total (oneDateTaggedOccupationBasis B))
    intro a
    change T (AP (AQ (oneDateTaggedOccupationBasis B a))) = AP (AQ (oneDateTaggedOccupationBasis B a))
    by_cases hg : W.upperGood
    · rw [show AQ = (C.cubeSpectrum (P.exception W.cheapCutoff)).P (Iic 32) by simp [AQ, hg],
        cubeProjection_basis B _ measurableSet_Iic]
      split_ifs with hE
      · unfold AP
        rw [cubeProjection_basis B _ measurableSet_Iic]
        split_ifs with hP
        · exact hT a (selectedOccupation_mem labels W P e hfloor a hP (fun _ => hE))
        · exact map_zero T
      · rw [map_zero AP, map_zero T]
    · rw [show AQ = 1 by simp [AQ, hg], one_apply_eq_self]
      unfold AP
      rw [cubeProjection_basis B _ measurableSet_Iic]
      split_ifs with hP
      · exact hT a (selectedOccupation_mem labels W P e hfloor a hP (fun h => (hg h).elim))
      · exact map_zero T
  have hv := DFunLike.congr_fun h v
  change T (AP (AQ v)) = AP (AQ v) at hv
  rwa [hAQ, hp] at hv


section Dyad

variable {F₀ R L : Hilbert} {hbar : ℝ} (F : Fock F₀ hbar) (X : Split F₀ R L)

/-- The original field is passively embedded with vacuum and read on the
selected factor of the smooth cube copies. -/
def oneDateTaggedPassiveFieldChannel : Channel F₀ (SelectedOccupationHilbert s) :=
  process (oneDateTaggedOccupationSplit B labels).left (C.fockEmbed F)

/-- The pre-shear selected marginal on the original joint field and reference. -/
def oneDateTaggedPassiveJointChannel : Channel L (SelectedOccupationHilbert s) :=
  let D := oneDateTaggedPassiveFieldChannel B labels F
  ⟨feed X.left D.toOperation, by
    change X.left.pull (D.pull 1) = 1
    rw [D.total, X.left.total]⟩

/-- The counted support has mass one on the actual normalized positive-mass
tagged marginal, with the reference and remaining tagged sites discarded. -/
theorem oneDateTaggedPassiveSupport_positiveDyad
    (hfloor : ∀ i, P.floor (oneDateTaggedSelectedCube labels e i) = (2 : ℝ) ^ (i.1 : ℕ))
    (ρ ρ' : State F₀) (ω' : State L) (hfield : Reduced X.left.pull ω' ρ')
    (hm : 0 < dyadMass ρ (W.dyad F))
    (hread : ∀ T, dyadRead ρ (W.dyad F) T = (dyadMass ρ (W.dyad F) : ℂ) * ρ'.read T)
    (σ : State (SelectedOccupationHilbert s))
    (hσ : Reduced (oneDateTaggedPassiveJointChannel B labels F X).pull ω' σ) :
    σ.read (projector (oneDateTaggedPassiveSupportIso labels W P e)) = 1 := by
  let J := oneDateTaggedOccupationSplit B labels
  let D := oneDateTaggedPassiveFieldChannel B labels F
  let E := C.fockEmbed F
  let A := W.dyad F
  let T := projector (oneDateTaggedPassiveSupportIso labels W P e)
  have hT (x : F₀.E) : J.left.pull T (E (A x)) = E (A x) :=
    oneDateTaggedPassiveSupport_vector B labels W P e hfloor _
      (oneDateTagged_price_cut W P F x) (fun hg => oneDateTagged_exception_cut W P F hg x)
  have hcol (n : ℕ) : ev (A (ρ.vec n)) (D.pull T) = (‖A (ρ.vec n)‖ ^ 2 : ℝ) := by
    change ⟪A (ρ.vec n), sandwich E.toContinuousLinearMap (J.left.pull T) (A (ρ.vec n))⟫_ℂ = _
    rw [sandwichEntry]
    change ⟪E (A (ρ.vec n)), J.left.pull T (E (A (ρ.vec n)))⟫_ℂ = _
    rw [hT, E.inner_map_map]
    simp
  have hmass : dyadRead ρ A (D.pull T) = (dyadMass ρ A : ℂ) := by
    rw [dyadRead, dyadMass, Complex.ofReal_tsum]
    exact tsum_congr hcol
  have hρ' : ρ'.read (D.pull T) = 1 := by
    have he := (hread (D.pull T)).symm.trans hmass
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne') (he.trans (mul_one _).symm)
  change σ.read T = 1
  refine (hσ T).trans ?_
  change ω'.read (X.left.pull (D.pull T)) = 1
  exact (hfield (D.pull T)).symm.trans hρ'

/-- Normalize the original joint dyad and read the same tagged marginal used
in the count, retaining its exact physical pullback as a comparison premise. -/
theorem oneDateTaggedPassiveSupport_originalPositiveDyad
    (hfloor : ∀ i, P.floor (oneDateTaggedSelectedCube labels e i) = (2 : ℝ) ^ (i.1 : ℕ))
    (Λ : Channel L (SelectedOccupationHilbert s))
    (hΛ : Λ.pull = (oneDateTaggedPassiveJointChannel B labels F X).pull)
    {ρ : State F₀} {ω : State L} (hρ : Reduced X.left.pull ω ρ)
    (hm : 0 < dyadMass ρ (W.dyad F)) :
    ∃ (ω' : State L) (ρ' : State F₀),
      (∀ T, dyadRead ω (X.left.pull (W.dyad F)) T = (dyadMass ρ (W.dyad F) : ℂ) * ω'.read T) ∧
      Reduced X.left.pull ω' ρ' ∧
      (∀ T, dyadRead ρ (W.dyad F) T = (dyadMass ρ (W.dyad F) : ℂ) * ρ'.read T) ∧
      (ReferenceCompression.pushed Λ ω').read
        (projector (oneDateTaggedPassiveSupportIso labels W P e)) = 1 := by
  let A := W.dyad F
  obtain ⟨ω', hω'⟩ := dyadRead_normalized ω (X.left.pull A)
  obtain ⟨ρ', hρ'⟩ := dyadRead_normalized ρ A
  rw [dyadMass_left X hρ A] at hω'
  have hfield : Reduced X.left.pull ω' ρ' := by
    intro T
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne')
    rw [← hρ', ← hω', dyadRead_left X hρ A T]
  refine ⟨ω', ρ', hω', hfield, hρ', ?_⟩
  apply oneDateTaggedPassiveSupport_positiveDyad B labels W P e F X hfloor ρ ρ' ω' hfield hm hρ'
  rw [← hΛ]
  exact ReferenceCompression.pushed_reduced Λ ω'

end Dyad
end QG.Scalar.Laboratory
