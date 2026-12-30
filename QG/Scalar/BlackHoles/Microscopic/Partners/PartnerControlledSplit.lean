import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation

/-! Localize the physical frame actions to the ordinary factor while
preserving the partner packet on the very same Fock space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
variable {D : PartnerFrame.Data s μ} (P : PartnerPorts.Data x H F d D)

private abbrev ordinary := PartnerSplit.ordinaryAmp P
private abbrev partner := PartnerSplit.partnerAmp P

private def ordinaryCoherent : Set x.H.E :=
  x.F.expVec '' {f | Amplitude f ∧ ordinary P f = f}

private theorem ordinary_idem (f : Amp) : ordinary P (ordinary P f) = ordinary P f := by
  funext k a
  by_cases hk : k ∈ PartnerSplit.partnerMomenta P <;> simp [ordinary, PartnerSplit.ordinaryAmp, hk]

private theorem ordinary_join (f g : Amp) (hg : ordinary P g = g) :
    ordinary P (g + partner P f) = g ∧ partner P (g + partner P f) = partner P f := by
  have hz (k : Space3) (hk : k ∈ PartnerSplit.partnerMomenta P) : g k = 0 := by
    rw [← hg]
    simp [ordinary, PartnerSplit.ordinaryAmp, hk]
  constructor <;> funext k a <;> by_cases hk : k ∈ PartnerSplit.partnerMomenta P
  all_goals simp [ordinary, partner, PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp, hk, hz]

variable {K : Hilbert} (J : Split x.H x.H K)

private theorem controlled_column (U : Unitary x.H x.H)
    (hU : MapsTo U (ordinaryCoherent P) (ordinaryCoherent P)) (f : ValidAmp) :
    ∃ g : ValidAmp, partnerFrequencySplit P J (x.F.expVec g.val) =
      J.pair (U (x.F.expVec (ordinary P f.val))) (x.F.expVec (partner P f.val)) := by
  obtain ⟨g, ⟨hg, hcut⟩, he⟩ := hU (show x.F.expVec (ordinary P f.val) ∈ ordinaryCoherent P from
    ⟨ordinary P f.val, ⟨PartnerSplit.ordinaryAmplitude P f.property, ordinary_idem P f.val⟩, rfl⟩)
  let z : ValidAmp := ⟨g + partner P f.val, amplitude_add hg (PartnerSplit.partnerAmplitude P f.property)⟩
  refine ⟨z, ?_⟩
  have hj := ordinary_join P f.val g hcut
  rw [partnerFrequencySplit_expVec P J _ z.property]
  change J.pair (x.F.expVec (ordinary P (g + partner P f.val)))
      (x.F.expVec (partner P (g + partner P f.val))) = _
  rw [hj.1, hj.2, he]

/-- Both directions of the ordinary coherent action give one controlled
unitary on the full field, with the identity on the partner factor. -/
private theorem controlled_exists (U : Unitary x.H x.H)
    (hU : MapsTo U (ordinaryCoherent P) (ordinaryCoherent P))
    (hV : MapsTo U.symm (ordinaryCoherent P) (ordinaryCoherent P)) :
    ∃ V : Unitary x.H x.H, ∀ v, partnerFrequencySplit P J (V v) =
      J.left.pull (unitaryOp U) (partnerFrequencySplit P J v) := by
  let E := partnerFrequencySplit P J
  let v (f : ValidAmp) := x.F.expVec f.val
  let w (f : ValidAmp) := v (controlled_column P J U hU f).choose
  have hw (f : ValidAmp) : E (w f) =
      J.left.pull (unitaryOp U) (E (v f)) := by
    rw [show E (v f) = _ from partnerFrequencySplit_expVec P J f.val f.property, J.first]
    exact (controlled_column P J U hU f).choose_spec
  have ht : Total v := by
    convert (visitSectors x).total using 1
    funext f
    exact (visitSectors_expVec x f.val f.property).symm
  have ha : Set.range v ⊆ Set.range w := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := controlled_column P J U.symm hV f
    refine ⟨g, E.injective ?_⟩
    rw [hw, show E (v g) = _ from hg, J.first, show unitaryOp U (U.symm _) = _ from U.apply_symm_apply _]
    exact (partnerFrequencySplit_expVec P J f.val f.property).symm
  have hwt : Total w := (totalSpan w).mpr
    (((totalSpan v).mp ht).mono (Submodule.span_mono ha))
  have hgram : Matrix.gram ℂ v = Matrix.gram ℂ w := by
    ext f g
    have hf (a : ValidAmp) := partnerFrequencySplit_expVec P J a.val a.property
    simp only [Matrix.gram_apply]
    rw [← E.inner_map_map (v f) (v g), ← E.inner_map_map (w f) (w g),
      hw f, hw g, show E (v f) = _ from hf f, show E (v g) = _ from hf g, J.first, J.first, J.inner,
      J.inner]
    change _ = ⟪U (x.F.expVec (ordinary P f.val)), U (x.F.expVec (ordinary P g.val))⟫_ℂ * _
    rw [U.inner_map_map]
  obtain ⟨V, hV⟩ := totalEquiv ht hwt hgram
  have he := onTotal ht (T := E.toContinuousLinearMap.comp (unitaryOp V))
    (U := (J.left.pull (unitaryOp U)).comp E.toContinuousLinearMap) (fun f => by
      change E (V (v f)) = _
      rw [hV f]
      exact hw f)
  exact ⟨V, fun z => DFunLike.congr_fun he z⟩


private theorem ordinary_fixed_iff (f : Amp) :
    ordinary P f = f ↔ ∀ k ∈ PartnerSplit.partnerMomenta P, f k = 0 := by
  constructor
  · intro hf k hk
    rw [← hf]
    simp [ordinary, PartnerSplit.ordinaryAmp, hk]
  · intro hf
    funext k
    by_cases hk : k ∈ PartnerSplit.partnerMomenta P
    · rw [hf k hk]
      simp [ordinary, PartnerSplit.ordinaryAmp, hk]
    · simp [ordinary, PartnerSplit.ordinaryAmp, hk]

open private partnerParityAmp_valid spatialFrame spatialFrame_inner
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation

private theorem ordinary_parity_mapsTo :
    MapsTo (partnerFieldParity x) (ordinaryCoherent P) (ordinaryCoherent P) := by
  rintro _ ⟨f, ⟨hf, he⟩, rfl⟩
  refine ⟨partnerParityAmp f, ⟨partnerParityAmp_valid hf, (ordinary_fixed_iff P _).mpr ?_⟩,
    (partnerFieldParity_expVec x f hf).symm⟩
  intro k hk
  change f (-k) = 0
  apply (ordinary_fixed_iff P f).mp he
  simpa [PartnerSplit.partnerMomenta, frequency] using hk

private theorem ordinary_sign_mapsTo :
    MapsTo x.θ.boundary.symmetry.sign (ordinaryCoherent P) (ordinaryCoherent P) := by
  rintro _ ⟨f, ⟨hf, he⟩, rfl⟩
  refine ⟨signAmp f, ⟨sign_valid hf, (ordinary_fixed_iff P _).mpr ?_⟩,
    (x.θ.boundary.symmetry.onSign f hf).symm⟩
  intro k hk
  funext a
  have hz := (ordinary_fixed_iff P f).mp he k hk
  simp [signAmp, hz]

private theorem physical_sign_symm : x.θ.boundary.symmetry.sign.symm = x.θ.boundary.symmetry.sign := by
  let U := x.θ.boundary.symmetry.sign
  let S := visitSectors x
  have h : U.trans U = LinearIsometryEquiv.refl ℂ x.H.E := by
    apply unitaryOnTotal S.total
    rintro ⟨f, hf⟩
    rw [show S.expVec f = x.F.expVec f from visitSectors_expVec x f hf]
    change U (U (x.F.expVec f)) = x.F.expVec f
    rw [x.θ.boundary.symmetry.onSign f hf, x.θ.boundary.symmetry.onSign _ (sign_valid hf),
      sign_involutive f]
  ext v
  apply U.injective
  change U (U.symm v) = U (U v)
  rw [U.apply_symm_apply]
  exact (DFunLike.congr_fun h v).symm

private theorem ordinary_boost_mapsTo (A : Lorentz)
    (hA : ∀ k, frequency c (momentumMap (inverseBoost A) k) = frequency c k) :
    MapsTo (x.F.boost A) (ordinaryCoherent P) (ordinaryCoherent P) := by
  rintro _ ⟨f, ⟨hf, he⟩, rfl⟩
  refine ⟨transformAmp A f, ⟨transform_valid A hf, (ordinary_fixed_iff P _).mpr ?_⟩,
    (x.F.helicity A f hf).symm⟩
  intro k hk
  have hkm : momentumMap (inverseBoost A) k ∈ PartnerSplit.partnerMomenta P := by
    change frequency c (momentumMap (inverseBoost A) k) ∈ PartnerSplit.partnerBand P
    exact hA k ▸ hk
  have hz := (ordinary_fixed_iff P f).mp he _ hkm
  change f ((A.L.symm (nullVec k)).2) = 0 at hz
  funext a
  cases a <;> simp [transformAmp, hz]

private theorem partner_inverseBoost_inverse (A : Lorentz) : inverseBoost (inverseBoost A) = A := by
  cases A
  rfl

private theorem partner_boost_inverse (A : Lorentz) :
    (x.F.boost A).symm = x.F.boost (inverseBoost A) := by
  let S := visitSectors x
  apply unitaryOnTotal S.total
  rintro ⟨f,hf⟩
  rw [show S.expVec f = x.F.expVec f from visitSectors_expVec x f hf]
  apply (x.F.boost A).injective
  rw [LinearIsometryEquiv.apply_symm_apply, x.F.helicity _ _ hf,
    x.F.helicity _ _ (transform_valid (inverseBoost A) hf)]
  have he := transform_inverse (inverseBoost A) hf
  rw [partner_inverseBoost_inverse] at he
  have hc : S.expVec (transformAmp A (transformAmp (inverseBoost A) f)) = S.expVec f :=
    S.expVec_congr (transform_valid _ (transform_valid _ hf)) hf he
  rw [show S.expVec f = x.F.expVec f from visitSectors_expVec x f hf,
    show S.expVec (transformAmp A (transformAmp (inverseBoost A) f)) =
      x.F.expVec (transformAmp A (transformAmp (inverseBoost A) f)) from
        visitSectors_expVec x _ (transform_valid _ (transform_valid _ hf))] at hc
  exact hc.symm

private theorem restFrame_norms (g : Mat3) (hg : spinFrame g) (k : Space3) :
    ‖momentumMap (partnerRestFrame g hg) k‖ = ‖k‖ ∧
      ‖momentumMap (inverseBoost (partnerRestFrame g hg)) k‖ = ‖k‖ := by
  let R := spatialFrame g hg
  have hr (p : Space3) : ‖R p‖ = ‖p‖ := by
    rw [norm_eq_sqrt_real_inner (R p), norm_eq_sqrt_real_inner p, spatialFrame_inner]
  refine ⟨hr k, ?_⟩
  change ‖R.symm k‖ = ‖k‖
  exact (hr (R.symm k)).symm.trans (congrArg norm (R.apply_symm_apply k))

private theorem ordinary_rotation_mapsTo (g : Mat3) (hg : spinFrame g) :
    MapsTo (partnerFieldRotation x g) (ordinaryCoherent P) (ordinaryCoherent P) ∧
    MapsTo (partnerFieldRotation x g).symm (ordinaryCoherent P) (ordinaryCoherent P) := by
  rw [partnerFieldRotation, dite_eq_left hg, partner_boost_inverse]
  refine ⟨ordinary_boost_mapsTo P _ (fun k => ?_),
    ordinary_boost_mapsTo P _ (fun k => ?_)⟩
  · rw [frequency, frequency, (restFrame_norms g hg k).2]
  · rw [partner_inverseBoost_inverse, frequency, frequency, (restFrame_norms g hg k).1]

private theorem signed_mapsTo (g : Mat3) (hg : spinFrame g) (a : PartnerFrame.Signs) :
    let U := PartnerSplit.signedAction x (partnerFieldRotation x g) (partnerFieldParity x) a
    MapsTo U (ordinaryCoherent P) (ordinaryCoherent P) ∧
    MapsTo U.symm (ordinaryCoherent P) (ordinaryCoherent P) := by
  obtain ⟨hU, hV⟩ := ordinary_rotation_mapsTo P g hg
  have hI := ordinary_parity_mapsTo P
  have hS := ordinary_sign_mapsTo P
  obtain ⟨a, b⟩ := a
  cases a <;> cases b
  · exact ⟨hU, hV⟩
  · refine ⟨hS.comp hU, ?_⟩
    change MapsTo (fun v => (partnerFieldRotation x g).symm (x.θ.boundary.symmetry.sign.symm v)) _ _
    rw [physical_sign_symm (x := x)]
    exact hV.comp hS
  · refine ⟨hI.comp hU, ?_⟩
    change MapsTo (fun v => (partnerFieldRotation x g).symm ((partnerFieldParity x).symm v)) _ _
    rw [partnerFieldParity_symm]
    exact hV.comp hI
  · refine ⟨hS.comp (hI.comp hU), ?_⟩
    change MapsTo (fun v => (partnerFieldRotation x g).symm
      ((partnerFieldParity x).symm (x.θ.boundary.symmetry.sign.symm v))) _ _
    rw [physical_sign_symm (x := x), partnerFieldParity_symm]
    exact hV.comp (hI.comp hS)

private def rotateOrdinary (g : Mat3) (a : PartnerFrame.Signs) : Unitary x.H x.H :=
  if hg : spinFrame g then
    (controlled_exists P J _ (signed_mapsTo P g hg a).1 (signed_mapsTo P g hg a).2).choose
  else LinearIsometryEquiv.refl ℂ _

/-- Realize the canonical controlled axes on the original field and
on the frequency split of the actual partner packets. -/
def physicalPartnerSplit : PartnerSplit.Data P where
  tensorSpace := K
  tensor := J
  split := partnerFrequencySplit P J
  exponential f hf := partnerFrequencySplit_expVec P J f hf
  packetSplit := partnerFrequencySplit_packet P J
  rotation := partnerFieldRotation x
  physical := partnerFieldRotation_physical x
  parity := partnerFieldParity x
  parityAction := partnerFieldParity_expVec x
  rotate := rotateOrdinary P J
  controlled g hg a v := by
    rw [rotateOrdinary, dite_eq_left hg]
    exact (controlled_exists P J _ (signed_mapsTo P g hg a).1 (signed_mapsTo P g hg a).2).choose_spec v

end QG.Scalar.Microscopic
