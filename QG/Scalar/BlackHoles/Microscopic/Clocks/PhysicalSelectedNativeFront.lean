import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedFeed
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySeedPlacement
import QG.Canonical.BlackHoles.Exchange

/-! Build the labelled old entrance on the selected axes and the literal
release split, from finite physical columns and their row covariance. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Live)
open QG.Canonical.BH.OldSource (Sections Labelled)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalSelectedNativeFront

open PhysicalFrozenChart (labelsAt labelsAt_apply)
open PhysicalStationaryOpening (Family)
open private dyadPos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink
open private basisIso basisIso_ket from QG.Canonical.BlackHoles.Exchange

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {s : IdleLaw.Setting}

private theorem projector_intertwine {P Q : Hilbert} (I : Iso P Q)
    (U : Unitary Q Q) (V : Unitary P P)
    (h : ∀ v, U (I v) = I (V v)) :
    Commute (unitaryOp U) (projector I) := by
  let T := I.toContinuousLinearMap
  let A := unitaryOp U
  let C := unitaryOp V
  have hT : A.comp T = T.comp C := by
    ext v
    exact h v
  have hi : (unitaryOp U.symm).comp T = T.comp (unitaryOp V.symm) := by
    ext v
    change U.symm (I v) = I (V.symm v)
    apply U.injective
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (V.symm v)).symm
  have hAdj : T.adjoint.comp A = C.comp T.adjoint := by
    have ht := congrArg (fun L : Between P Q => L.adjoint) hi
    have hU : (unitaryOp U.symm).adjoint = A := U.symm.adjoint_eq_symm
    have hV : (unitaryOp V.symm).adjoint = C := V.symm.adjoint_eq_symm
    simpa only [ContinuousLinearMap.adjoint_comp, hU, hV] using ht
  change A.comp (T.comp T.adjoint) = (T.comp T.adjoint).comp A
  rw [← ContinuousLinearMap.comp_assoc, hT, ContinuousLinearMap.comp_assoc, ← hAdj,
    ContinuousLinearMap.comp_assoc]

/-- The literal ordered embedding and actions on the entire selected
orientation. The proper rotation is the frame already in the table. -/
structure OrderedSections (O : Opening B s) where
  pre : Iso (Dits O.orient) x.H
  rotation : ∀ g, spinFrame g → ∀ v, O.axes.rotation g (pre v) = pre (O.frame.rotate g v)
  parity : Unitary (Dits O.orient) (Dits O.orient)
  parityOn : ∀ v, O.axes.parity (pre v) = pre (parity v)
  scalar : Unitary (Dits O.orient) (Dits O.orient)
  scalarOn : ∀ v, x.θ.boundary.symmetry.sign (pre v) = pre (scalar v)

variable {O : Opening B s} (S : OrderedSections O)

private theorem intertwine_of_kets {n : ℕ} (E : Iso (Dits n) x.H)
    (U : Unitary x.H x.H) (V : Unitary (Dits n) (Dits n))
    (h : ∀ i, U (E (ket i)) = E (V (ket i))) (v : (Dits n).E) :
    U (E v) = E (V v) := by
  have hEq : U.toLinearEquiv.toLinearMap.comp E.toLinearMap =
      E.toLinearMap.comp V.toLinearEquiv.toLinearMap :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext h
  exact LinearMap.congr_fun hEq v

/-- The isometry that sends each register ket to its specified column. -/
abbrev orderedEmbedding {n : ℕ} (u : Fin n → x.H.E) (hu : Orthonormal ℂ u) :
    Iso (Dits n) x.H :=
  basisIso u hu

/-- Assemble the ordered embedding from the prescribed orthonormal
columns. The frame and both signs are tested on those same columns. -/
def OrderedSections.ofColumns
    (u : Fin O.orient → x.H.E) (hu : Orthonormal ℂ u)
    (parity scalar : Unitary (Dits O.orient) (Dits O.orient))
    (hrotate : ∀ g, spinFrame g → ∀ i, O.axes.rotation g (u i) =
      orderedEmbedding u hu (O.frame.rotate g (ket i)))
    (hparity : ∀ i, O.axes.parity (u i) = orderedEmbedding u hu (parity (ket i)))
    (hscalar : ∀ i, x.θ.boundary.symmetry.sign (u i) = orderedEmbedding u hu (scalar (ket i))) :
    OrderedSections O where
  pre := orderedEmbedding u hu
  rotation g hg := intertwine_of_kets _ _ _ fun i => by
    rw [basisIso_ket]
    exact hrotate g hg i
  parity := parity
  parityOn := intertwine_of_kets _ _ _ fun i => by
    rw [basisIso_ket]
    exact hparity i
  scalar := scalar
  scalarOn := intertwine_of_kets _ _ _ fun i => by
    rw [basisIso_ket]
    exact hscalar i

theorem OrderedSections.ofColumns_pre_ket
    (u : Fin O.orient → x.H.E) (hu : Orthonormal ℂ u)
    (parity scalar : Unitary (Dits O.orient) (Dits O.orient))
    (hrotate : ∀ g, spinFrame g → ∀ i, O.axes.rotation g (u i) =
      orderedEmbedding u hu (O.frame.rotate g (ket i)))
    (hparity : ∀ i, O.axes.parity (u i) = orderedEmbedding u hu (parity (ket i)))
    (hscalar : ∀ i, x.θ.boundary.symmetry.sign (u i) = orderedEmbedding u hu (scalar (ket i)))
    (i : Fin O.orient) :
    (ofColumns u hu parity scalar hrotate hparity hscalar).pre (ket i) = u i :=
  basisIso_ket u hu i

/-- Form the canonical sections with the whole physical rotation. -/
def sections : Sections x O.frame where
  pre := S.pre
  rotate := O.axes.rotation
  signed := projector_intertwine S.pre _ S.scalar S.scalarOn
  rotateOn := S.rotation

/-- Use the same two signed actions on the finite orientation that
the physical split applies to the entire Fock space. -/
def signedAction (g : Mat3) (e : PartnerFrame.Signs) :
    Unitary (Dits O.orient) (Dits O.orient) :=
  let one := LinearIsometryEquiv.refl ℂ (Dits O.orient).E
  ((O.frame.rotate g).trans (if e.1 then S.parity else one)).trans
    (if e.2 then S.scalar else one)

theorem signedAction_on (g : Mat3) (hg : spinFrame g) (e : PartnerFrame.Signs)
    (v : (Dits O.orient).E) :
    O.axes.full g e (S.pre v) = S.pre (signedAction S g e v) := by
  rcases e with ⟨e₁, e₂⟩
  cases e₁ <;> cases e₂ <;>
    simp [PartnerSplit.Data.full, PartnerSplit.signedAction, signedAction,
      S.rotation g hg, S.parityOn, S.scalarOn]

/-- The exact angular reproduction is already forced by the selected
frame and the partner basis. -/
def admission : PartnerEntry.Admission O.axes (sections S) where
  rotate := signedAction S
  unsigned g _ := by ext v; rfl
  action := signedAction_on S
  reproduce g h _ hh u v := StationaryExterior.physicalPartner_reproduce O.frame O.partnerFrame g h hh u v

private theorem releaseMeasure_ne_zero (a : QG.Canonical.BH.Inputs B) (R : ℝ) :
    (a.released.placement R).labelMeasure ≠ 0 := by
  intro hz
  let u := (a.released.placement R).output.read x.o
  have h : (∫ p, ⟪u p, u p⟫_ℂ ∂(a.released.placement R).labelMeasure.prod volume) =
      ⟪x.o, x.o⟫_ℂ := (a.released.placement R).output.inner x.o x.o
  rw [hz, Measure.zero_prod, integral_zero_measure] at h
  have hn : ‖x.o‖ ≠ 0 := by rw [QG.Cutoffs.vacuumNorm x.D]; norm_num
  exact (inner_self_ne_zero.mpr (norm_ne_zero_iff.mp hn)) h.symm

private theorem labelSpace_infinite (a : QG.Canonical.BH.Inputs B) (R : ℝ)
    [IsFiniteMeasure (a.released.placement R).labelMeasure] (hH : ¬FiniteDimensional ℂ x.H.E) :
    ¬FiniteDimensional ℂ (Lp x.H.E 2 (a.released.placement R).labelMeasure) := by
  let μ := (a.released.placement R).labelMeasure
  let C := Lp.constₗ 2 μ ℂ (E := x.H.E)
  have hμ : 0 < μ.real Set.univ := by
    apply ENNReal.toReal_pos
    · exact (Measure.measure_univ_ne_zero.mpr (releaseMeasure_ne_zero a R))
    · exact measure_ne_top _ _
  have hC : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hn := Lp.norm_const' (p := 2) μ v (by norm_num) (by norm_num)
    change ‖C v‖ = _ at hn
    rw [hv, norm_zero] at hn
    exact norm_eq_zero.mp ((mul_eq_zero.mp hn.symm).resolve_right
      (ne_of_gt (Real.rpow_pos_of_pos hμ _)))
  intro hfin
  exact hH (FiniteDimensional.of_injective C hC)

private def ontoRange {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (E : P →ₗᵢ[ℂ] Q) :
    P ≃ₗᵢ[ℂ] E.toLinearMap.range :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := E.toLinearMap.rangeRestrict
      norm_map' := E.norm_map }
    (fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩)

variable (a : QG.Canonical.BH.Inputs B)

/-- Complete only beyond the finite physical sections. The finite
coefficient data are vectors on the native label measure. -/
theorem exists_labels
    [IsFiniteMeasure (a.released.placement (r s.1)).labelMeasure]
    [IsSeparable (a.released.placement (r s.1)).labelMeasure]
    (rows : (Dits O.orient).E →ₗᵢ[ℂ] Lp x.H.E 2 (a.released.placement (r s.1)).labelMeasure) :
    ∃ L : x.H.E ≃ₗᵢ[ℂ] Lp x.H.E 2 (a.released.placement (r s.1)).labelMeasure,
      ∀ v, L (S.pre v) = rows v := by
  have hH : ¬FiniteDimensional ℂ x.H.E := by
    intro hf
    let A := PhysicalLowBodyRotation.lowAxes B.H s x
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) A.vector
      A.orthonormal.linearIndependent
  let V := S.pre.toLinearMap.range
  let W := rows.toLinearMap.range
  let _ : FiniteDimensional ℂ V := LinearMap.finiteDimensional_range _
  let _ : FiniteDimensional ℂ W := LinearMap.finiteDimensional_range _
  let I : V ≃ₗᵢ[ℂ] W := (ontoRange S.pre).symm.trans (ontoRange rows)
  obtain ⟨L, hL⟩ := QG.Registration.extendSubspaces hH (labelSpace_infinite a (r s.1) hH) I
  refine ⟨L, fun v => ?_⟩
  have h := hL (ontoRange S.pre v)
  change L (S.pre v) = ((ontoRange rows ((ontoRange S.pre).symm (ontoRange S.pre v))) :
    Lp x.H.E 2 (a.released.placement (r s.1)).labelMeasure) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  unfold ontoRange at h
  exact h

section PhysicalRows

variable {A : Family B} {key : Live B}
  (S₀ : OrderedSections (A.table.atKey key))


abbrev SectionRead (a : QG.Canonical.BH.Inputs B) (A : Family B) (key : Live B) :=
  (Dits (A.table.atKey key).orient).E →ₗᵢ[ℂ]
    Lp x.H.E 2 (a.released.placement (r key.val.1)).labelMeasure

/-- Synthesize the selected finite read on the original label measure. -/
def sectionReadOfColumns
    (z : Fin (A.table.atKey key).orient →
      Lp x.H.E 2 (a.released.placement (r key.val.1)).labelMeasure)
    (hz : Orthonormal ℂ z) : SectionRead a A key := by
  let basis := (EuclideanSpace.basisFun (Fin (A.table.atKey key).orient) ℂ).toBasis
  let T := basis.constr ℂ z
  have hT : T ∘ basis = z := funext (basis.constr_basis ℂ z)
  exact T.isometryOfOrthonormal (v := basis)
    (EuclideanSpace.basisFun _ ℂ).orthonormal (hT.symm ▸ hz)

theorem sectionReadOfColumns_ket
    (z : Fin (A.table.atKey key).orient →
      Lp x.H.E 2 (a.released.placement (r key.val.1)).labelMeasure)
    (hz : Orthonormal ℂ z) (i : Fin (A.table.atKey key).orient) :
    sectionReadOfColumns a z hz (ket i) = z i :=
  (EuclideanSpace.basisFun _ ℂ).toBasis.constr_basis ℂ z i

/-- Covariance of the native left coefficients can be checked on the
ordered kets, with the same multiplicity action for every ket. -/
theorem sectionRead_covariant_of_kets
    (rows : SectionRead a A key)
    (V : Unitary (Dits (A.table.atKey key).orient) (Dits (A.table.atKey key).orient))
    (M : Front.Fine → Unitary x.H x.H) (e : PartnerFrame.Signs)
    (hReverse : MeasurePreserving Front.reverse (a.released.placement (r key.val.1)).labelMeasure
      (a.released.placement (r key.val.1)).labelMeasure)
    (hKets : ∀ i, ∀ᵐ q ∂(a.released.placement (r key.val.1)).labelMeasure,
      rows (V (ket i)) (EntryFrame.label e q) = M q (rows (ket i) q))
    (v : (Dits (A.table.atKey key).orient).E) :
    ∀ᵐ q ∂(a.released.placement (r key.val.1)).labelMeasure,
      rows (V v) (EntryFrame.label e q) = M q (rows v q) := by
  let μ := (a.released.placement (r key.val.1)).labelMeasure
  have hLabel : MeasurePreserving (EntryFrame.label e) μ μ := by
    unfold EntryFrame.label
    split
    · exact hReverse
    · exact MeasurePreserving.id μ
  let basis := (EuclideanSpace.basisFun (Fin (A.table.atKey key).orient) ℂ).toBasis
  let c := basis.repr v
  have hExpand : ∑ i, c i • (ket i : (Dits (A.table.atKey key).orient).E) = v :=
    basis.sum_repr v
  have hRows (W : Unitary (Dits (A.table.atKey key).orient) (Dits (A.table.atKey key).orient)) :
      (fun q => rows (W v) q) =ᵐ[μ] fun q => ∑ i, c i • rows (W (ket i)) q := by
    have hsum : rows (W v) = ∑ i, c i • rows (W (ket i)) := by
      conv_lhs => rw [← hExpand]
      simp only [map_sum, map_smul]
    rw [hsum]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • rows (W (ket i))),
      ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (rows (W (ket i)))] with q hsum hsmul
    simp only [hsum, Finset.sum_apply, hsmul, Pi.smul_apply]
  have hId := hRows (LinearIsometryEquiv.refl ℂ (Dits (A.table.atKey key).orient).E)
  filter_upwards [hLabel.quasiMeasurePreserving.ae_eq_comp (hRows V), hId,
    ae_all_iff.mpr hKets] with q hV hI hq
  change rows (V v) (EntryFrame.label e q) =
    ∑ i, c i • rows (V (ket i)) (EntryFrame.label e q) at hV
  change rows v q = ∑ i, c i • rows (ket i) q at hI
  rw [hV, hI, map_sum]
  simp only [map_smul, hq]

/-- Three covariance identities on the same physical carrier. The
left coefficients are tested on each ordered ket before adjoining
the travelling vector. Both ambient reads use the same multiplicity action. -/
def RowCovariance (rows : SectionRead a A key) (R : ℝ) (hR : 0 < R) : Prop :=
  ∀ g, spinFrame g → ∀ e : PartnerFrame.Signs,
    let U := (A.table.atKey key).axes.full g e
    let K := a.released.placement R
    ∃ M : Front.Fine → Unitary x.H x.H,
      let move := fun q => K.residual.left.pull (unitaryOp (M q)) *
        K.residual.right.pull (unitaryOp U)
      (∀ v, ∀ᵐ p : ReleasedColumn.JointIndex ∂K.labelMeasure.prod volume,
        p.1.1.1 = key.val.1 →
        K.output.read (K.working (U v))
          (EntryFrame.label e p.1, p.2.1, p.2.2.1, EntryFrame.turn g e p.2.2.2) =
          move p.1 (K.output.read (K.working v) p)) ∧
      (∀ t v, ∀ᵐ p ∂QG.Canonical.BH.OldSource.measure a R,
        QG.Canonical.BH.OldSource.actual a R hR key.val t (U v)
          (EntryFrame.label e p.1, p.2.1, EntryFrame.turn g e p.2.2) =
          move p.1 (QG.Canonical.BH.OldSource.actual a R hR key.val t v p)) ∧
      ∀ i, ∀ᵐ q ∂K.labelMeasure,
        rows (signedAction S₀ g e (ket i)) (EntryFrame.label e q) = M q (rows (ket i) q)

variable {a}
  (calibration : IncidentCalibration.OnInputs a)
  (rows : SectionRead a A key)

/-- The label completion preserves the literal residual split at the
native radius. -/
def labelled (L : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 (a.released.placement (r key.val.1)).labelMeasure) :
    Labelled a (r key.val.1) (dyadPos key) (sections S₀) :=
  ⟨(a.released.placement (r key.val.1)).residual, L⟩

/-- The full induced entrance follows from the finite left-row
covariance by the two operator actions of the physical split. -/
theorem induced_of_rows
    (L : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 (a.released.placement (r key.val.1)).labelMeasure)
    (hL : ∀ v, L (S₀.pre v) = rows v)
    (hReverse : MeasurePreserving Front.reverse (a.released.placement (r 0)).labelMeasure
      (a.released.placement (r 0)).labelMeasure)
    {R : ℝ} (hR : 0 < R) (hCov : RowCovariance a S₀ rows R hR) :
    EntryFrame.Induced (admission S₀) (labelsAt (labelled S₀ L) calibration R hR) := by
  refine ⟨?_, fun g hg e => ?_⟩
  · simpa only [calibration.commonMeasure R 0] using hReverse
  · obtain ⟨M, hOutput, hActual, hrows⟩ := hCov g hg e
    refine ⟨M, hOutput, hActual, fun v u => ?_⟩
    have hNativeReverse : MeasurePreserving Front.reverse
        (a.released.placement (r key.val.1)).labelMeasure
        (a.released.placement (r key.val.1)).labelMeasure := by
      simpa only [calibration.commonMeasure (r key.val.1) 0] using hReverse
    have hNativeKets (i : Fin (A.table.atKey key).orient) :
        ∀ᵐ q ∂(a.released.placement (r key.val.1)).labelMeasure,
          rows (signedAction S₀ g e (ket i)) (EntryFrame.label e q) = M q (rows (ket i) q) := by
      simpa only [calibration.commonMeasure (r key.val.1) 0, calibration.commonMeasure R 0]
        using hrows i
    have hRows := sectionRead_covariant_of_kets a rows (signedAction S₀ g e) M e
      hNativeReverse hNativeKets v
    have hAtRadius : ∀ᵐ q ∂(a.released.placement R).labelMeasure,
        rows (signedAction S₀ g e v) (EntryFrame.label e q) = M q (rows v q) := by
      simpa only [calibration.commonMeasure (r key.val.1) 0, calibration.commonMeasure R 0]
        using hRows
    filter_upwards [hAtRadius] with q hq
    rw [labelsAt_apply, labelsAt_apply]
    have hs : (a.released.placement (r key.val.1)).residual = (a.released.placement R).residual :=
      (a.released.residualCoordinates _).trans (a.released.residualCoordinates _).symm
    change (a.released.placement (r key.val.1)).residual.pair (L (S₀.pre (signedAction S₀ g e v)) (EntryFrame.label e q))
        ((A.table.atKey key).axes.full g e u) =
      ((a.released.placement R).residual.left.pull (unitaryOp (M q)) *
        (a.released.placement R).residual.right.pull (unitaryOp ((A.table.atKey key).axes.full g e)))
        ((a.released.placement (r key.val.1)).residual.pair (L (S₀.pre v) q) u)
    rw [hL, hL, hq, hs, mul_apply_eq_comp, Split.second, Split.first]
    rfl

/-- Construct the actual feed front from its finite selected sections
and physical covariance. Both splits are the literal residual split,
and the completion does not change the supplied finite labelled rows. -/
theorem exists_front
    [IsFiniteMeasure (a.released.placement (r key.val.1)).labelMeasure] [IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
    (hReverse : MeasurePreserving Front.reverse (a.released.placement (r 0)).labelMeasure
      (a.released.placement (r 0)).labelMeasure)
    (hCov : ∀ R (hR : 0 < R), BH.active R key.val.1 → RowCovariance a S₀ rows R hR) :
    ∃ G : PhysicalSelectedFeed.Front calibration A key,
      G.sections.pre = S₀.pre ∧
      G.original.split = (a.released.placement (r key.val.1)).residual ∧ G.divide = (a.released.placement (r key.val.1)).residual ∧
      (∀ v, G.original.labels (G.sections.pre v) = rows v) := by
  obtain ⟨L, hL⟩ := exists_labels S₀ a rows
  let G : PhysicalSelectedFeed.Front calibration A key :=
    { sections := sections S₀
      original := labelled S₀ L.toLinearIsometry
      divide := (a.released.placement (r key.val.1)).residual
      right := fun _ => rfl
      admission := admission S₀
      induced := fun R hR ha =>
        induced_of_rows S₀ calibration rows L.toLinearIsometry hL hReverse hR (hCov R hR ha) }
  exact ⟨G, rfl, rfl, rfl, hL⟩

end PhysicalRows

end QG.Scalar.Microscopic.PhysicalSelectedNativeFront
