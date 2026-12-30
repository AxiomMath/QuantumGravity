import QG.Scalar.Integration.Shapes.RegisteredShapePartnerExit
import QG.Scalar.Integration.Shapes.RegisteredShapeFibreRotation
import QG.Scalar.Integration.Shapes.RegisteredShapeFibreSign
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

/-! The partner actions preserve the common vacuum-word spectator on
the actual stationary slot. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Canonical QG.Canonical.Precut QG.Scalar.Binding QG.Scalar.Microscopic
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Canonical.BH.IdleLaw (Opening)
open QG.Scalar.Geometry.DifferenceProof (pairSumLeft)
open private rotMatrix from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private sign_mask from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOpticalActions
open private physical_sign_symm partner_boost_inverse from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerControlledSplit
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private portBand_apart from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryMean
open private visit_coeff_eq from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates
open private oldMode_smul from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBand
open private sign_oldMode modeSign from QG.Scalar.Integration.Shapes.RegisteredShapeFibreSign
open private oldMode_rotation withComponent mixing from QG.Scalar.Integration.Shapes.RegisteredShapeFibreRotation
open private partnerAmplitude partnerAmplitude_off partnerAmplitude_valid partnerMask_rotation
  partner_coherent_of from QG.Scalar.Integration.Shapes.RegisteredShapePartnerFree
open private partner_inverse_split from QG.Scalar.Integration.Shapes.RegisteredShapePartnerExit

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} (P : OriginalWalk x H F s)

private abbrev zeroSlotWave (i : VisitPositiveBin) : Amp := IdleLaw.wave c H P.d i.val 0

private abbrev zeroSlotOrthogonal (f : Amp) : Prop := ∀ i, pairAmp (zeroSlotWave P i) f = 0

private theorem sign_zeroSlotOrthogonal {f : Amp} (hf : zeroSlotOrthogonal P f) :
    zeroSlotOrthogonal P (signAmp f) := by
  intro i
  have h := sign_pair (zeroSlotWave P i) (signAmp f)
  have hm : signAmp (zeroSlotWave P i) = modeSign i.val.1 • zeroSlotWave P i :=
    (sign_oldMode c H i.val.1 (port P.d i.val.2 0)).trans (oldMode_smul _ _ _ _ _)
  rw [hm, sign_involutive, pair_smul_left, hf i, mul_zero] at h
  exact h.symm

private theorem rotation_zeroSlotOrthogonal (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    {f : Amp} (hf : Amplitude f) (hzero : zeroSlotOrthogonal P f) :
    zeroSlotOrthogonal P (transformAmp L f) := by
  intro i
  let I := inverseBoost L
  have hI := vacancyInverse_rest L hL
  have hi : Amplitude (zeroSlotWave P i) :=
    visitWave_valid P.d P.ports.spacingPositive c H i.val i.property 0
  let j (a : Fin (2 * i.val.1.degree + 1)) : VisitPositiveBin :=
    ⟨(withComponent i.val.1 a, i.val.2), i.property⟩
  let z (a : Fin (2 * i.val.1.degree + 1)) : ℂ :=
    mixing H (vacancyLorentzRotation I hI).val i.val.1 a
  have he : transformAmp I (zeroSlotWave P i) =ᵐ[volume] ∑ a, z a • zeroSlotWave P (j a) :=
    oldMode_rotation c H I hI i.val.1 hi
  have hpair := transform_pair I hi (transform_valid L hf)
  rw [realFrame_pair_congr he (transform_inverse L hf),
    pairSumLeft _ (fun a _ => amplitude_smul (z a)
      (visitWave_valid P.d P.ports.spacingPositive c H (j a).val (j a).property 0)) hf] at hpair
  rw [← hpair]
  exact Finset.sum_eq_zero fun a _ => by rw [pair_smul_left, hzero (j a), mul_zero]

private theorem partnerAmplitude_zeroSlotOrthogonal {T : Amp → Amp} {f : Amp}
    (hf : zeroSlotOrthogonal P f) (hTf : zeroSlotOrthogonal P (T f)) :
    zeroSlotOrthogonal P (partnerAmplitude P T f) := by
  intro i
  by_cases hi : i.val.2 ∈ P.ports.lines
  · refine (visit_coeff_eq H i.val 0 ?_).trans (hTf i)
    intro k hk
    have hm : k ∈ PartnerSplit.partnerMomenta P.ports := mem_iUnion₂.mpr ⟨i.val.2, hi, hk⟩
    simp [partnerAmplitude, PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp, hm]
  · refine (visit_coeff_eq H i.val 0 ?_).trans (hf i)
    intro k hk
    refine partnerAmplitude_off P f k ?_
    intro h
    obtain ⟨l, hl, hp⟩ := mem_iUnion₂.mp h
    have hne : i.val.2 ≠ l := fun he => hi (he ▸ hl)
    exact Set.disjoint_left.mp (portBand_apart (d := P.d) P.ports.spacingPositive hne) hk hp

private theorem spectator_range_of {U V : Unitary x.H x.H} {T : Amp → Amp}
    (hRange : Set.range (P.walk.slot.V PartnerWalk.vacuumWord) =
      (visitSlotSpace x H P.d (· ≠ 0) : Set x.H.E))
    (hSplit : ∀ v, P.axes.split (V v) = P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v))
    (hU : ∀ f, Amplitude f → U (x.F.expVec f) = x.F.expVec (T f))
    (hMask : ∀ f, T (PartnerSplit.partnerAmp P.ports f) = PartnerSplit.partnerAmp P.ports (T f))
    (hT : ∀ f, Amplitude f → Amplitude (T f))
    (hZero : ∀ f, Amplitude f → zeroSlotOrthogonal P f → zeroSlotOrthogonal P (T f))
    (v : P.walk.slot.rem.E) :
    ∃ v', V (P.walk.slot.V PartnerWalk.vacuumWord v) = P.walk.slot.V PartnerWalk.vacuumWord v' := by
  let K := Submodule.span ℂ {u : x.H.E | ∃ f, Amplitude f ∧ zeroSlotOrthogonal P f ∧
    u = x.F.expVec f}
  have hK : (visitSlotSpace x H P.d (· ≠ 0) : Set x.H.E) = K.topologicalClosure := by
    rw [← visitSlotSpace_vacuum x H P.d P.ports.spacingPositive, visitSlot_zero_range]
  have hSpan : K ≤ K.topologicalClosure.comap V.toLinearEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, hz, rfl⟩
    change V (x.F.expVec f) ∈ K.topologicalClosure
    rw [partner_coherent_of P hSplit hU hMask hf (hT f hf)]
    exact Submodule.le_topologicalClosure K (Submodule.subset_span
      ⟨_, partnerAmplitude_valid P hf (hT f hf),
        partnerAmplitude_zeroSlotOrthogonal P hz (hZero f hf hz), rfl⟩)
  have hClosed : IsClosed (V ⁻¹' (K.topologicalClosure : Set x.H.E)) :=
    (Submodule.isClosed_topologicalClosure K).preimage V.continuous
  have hIn : P.walk.slot.V PartnerWalk.vacuumWord v ∈ (K.topologicalClosure : Set x.H.E) := by
    rw [← hK, ← hRange]
    exact ⟨v, rfl⟩
  have hOut : V (P.walk.slot.V PartnerWalk.vacuumWord v) ∈ (K.topologicalClosure : Set x.H.E) :=
    closure_minimal hSpan hClosed hIn
  rw [← hK, ← hRange] at hOut
  obtain ⟨v', hv'⟩ := hOut
  exact ⟨v', hv'.symm⟩

/-- The partner-only sign and its inverse preserve the original slot-zero spectator. -/
theorem partnerOnly_sign_spectator
    (hRange : Set.range (P.walk.slot.V PartnerWalk.vacuumWord) =
      (visitSlotSpace x H P.d (· ≠ 0) : Set x.H.E)) (v : P.walk.slot.rem.E) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    (∃ v', V (P.walk.slot.V PartnerWalk.vacuumWord v) = P.walk.slot.V PartnerWalk.vacuumWord v') ∧
    (∃ v', V.symm (P.walk.slot.V PartnerWalk.vacuumWord v) =
      P.walk.slot.V PartnerWalk.vacuumWord v') := by
  have h := partnerOnly_sign_split P
  have hInv := partner_inverse_split h
  rw [physical_sign_symm] at hInv
  exact ⟨spectator_range_of P hRange h x.θ.boundary.symmetry.onSign (sign_mask _)
      (fun _ => sign_valid) (fun _ _ => sign_zeroSlotOrthogonal P) v,
    spectator_range_of P hRange hInv x.θ.boundary.symmetry.onSign (sign_mask _)
      (fun _ => sign_valid) (fun _ _ => sign_zeroSlotOrthogonal P) v⟩

/-- The partner-only rest rotation and its inverse preserve the original slot-zero spectator. -/
theorem partnerOnly_rotation_spectator (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (hRange : Set.range (P.walk.slot.V PartnerWalk.vacuumWord) =
      (visitSlotSpace x H P.d (· ≠ 0) : Set x.H.E)) (v : P.walk.slot.rem.E) :
    let V := partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)
    (∃ v', V (P.walk.slot.V PartnerWalk.vacuumWord v) = P.walk.slot.V PartnerWalk.vacuumWord v') ∧
    (∃ v', V.symm (P.walk.slot.V PartnerWalk.vacuumWord v) =
      P.walk.slot.V PartnerWalk.vacuumWord v') := by
  have h := partnerOnly_rotation_split P L hL
  have hInv := partner_inverse_split h
  rw [partner_boost_inverse] at hInv
  have hLInv := vacancyInverse_rest L hL
  exact ⟨spectator_range_of P hRange h (x.F.helicity L) (partnerMask_rotation P L hL)
      (fun _ => transform_valid L) (fun _ => rotation_zeroSlotOrthogonal P L hL) v,
    spectator_range_of P hRange hInv (x.F.helicity (inverseBoost L))
      (partnerMask_rotation P _ hLInv) (fun _ => transform_valid _)
      (fun _ => rotation_zeroSlotOrthogonal P _ hLInv) v⟩

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {factors : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w factors J F} {s : IdleLaw.Setting} (P : Opening B s)

/-- The partner-only sign and its inverse preserve the original slot-zero spectator. -/
theorem partnerOnly_sign_spectator
    (hRange : Set.range (P.walk.slot.V PartnerWalk.vacuumWord) =
      (visitSlotSpace x B.H P.d (· ≠ 0) : Set x.H.E)) (v : P.walk.slot.rem.E) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    (∃ v', V (P.walk.slot.V PartnerWalk.vacuumWord v) = P.walk.slot.V PartnerWalk.vacuumWord v') ∧
    (∃ v', V.symm (P.walk.slot.V PartnerWalk.vacuumWord v) =
      P.walk.slot.V PartnerWalk.vacuumWord v') :=
  OriginalWalk.partnerOnly_sign_spectator (OriginalWalk.ofOpening P) hRange v

/-- The partner-only rest rotation and its inverse preserve the original slot-zero spectator. -/
theorem partnerOnly_rotation_spectator (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (hRange : Set.range (P.walk.slot.V PartnerWalk.vacuumWord) =
      (visitSlotSpace x B.H P.d (· ≠ 0) : Set x.H.E)) (v : P.walk.slot.rem.E) :
    let V := partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L)
    (∃ v', V (P.walk.slot.V PartnerWalk.vacuumWord v) = P.walk.slot.V PartnerWalk.vacuumWord v') ∧
    (∃ v', V.symm (P.walk.slot.V PartnerWalk.vacuumWord v) =
      P.walk.slot.V PartnerWalk.vacuumWord v') :=
  OriginalWalk.partnerOnly_rotation_spectator (OriginalWalk.ofOpening P) L hL hRange v

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
