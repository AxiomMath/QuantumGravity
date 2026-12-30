import QG.Scalar.Integration.Shapes.RegisteredShapeAdmissionAction
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOpticalActions

/-! The partner action on the original Fock space after removing the
controlled ordinary action. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Binding QG.Boson QG.Recognition

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Canonical.BH.IdleLaw (Opening)
open QG.Scalar.Records (split_commute)
open QG.Witness (pairTotal)
open private rotMatrix inverseRotation rotMatrix_proper from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private spinFrame_identity axes_rotation_one axes_rotation_rest full_sign full_rotation
  from QG.Scalar.Integration.Shapes.RegisteredShapeAdmissionAction
open private sign_mask rotation_mask from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOpticalActions

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} (P : OriginalWalk x H F s)

/-- Remove the controlled ordinary action before applying the full action. -/
def partnerOnly (d : Mat3) (a : PartnerFrame.Signs) (U : Unitary x.H x.H) : Unitary x.H x.H :=
  (P.axes.rotate d a).symm.trans U

private theorem split_full_of_coherent (U : Unitary x.H x.H) (T : Amp → Amp)
    (hT : ∀ a, Amplitude a → Amplitude (T a))
    (hU : ∀ a, Amplitude a → U (x.F.expVec a) = x.F.expVec (T a))
    (hOrdinary : ∀ a, T (PartnerSplit.ordinaryAmp P.ports a) = PartnerSplit.ordinaryAmp P.ports (T a))
    (hPartner : ∀ a, T (PartnerSplit.partnerAmp P.ports a) = PartnerSplit.partnerAmp P.ports (T a))
    (v : x.H.E) :
    P.axes.split (U v) = (P.axes.tensor.left.pull (unitaryOp U) *
      P.axes.tensor.right.pull (unitaryOp U)) (P.axes.split v) := by
  let A := P.axes
  let D := A.tensor
  let L := A.split.toContinuousLinearMap.comp (unitaryOp U)
  let R := (D.left.pull (unitaryOp U) * D.right.pull (unitaryOp U)).comp A.split.toContinuousLinearMap
  have he : L = R := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨a, ha, rfl⟩
    change A.split (U (x.F.expVec a)) =
      (D.left.pull (unitaryOp U) * D.right.pull (unitaryOp U)) (A.split (x.F.expVec a))
    rw [hU a ha, A.exponential _ (hT a ha), A.exponential a ha, mul_apply_eq_comp, D.second, D.first]
    change D.pair (x.F.expVec (PartnerSplit.ordinaryAmp P.ports (T a)))
      (x.F.expVec (PartnerSplit.partnerAmp P.ports (T a))) =
      D.pair (U (x.F.expVec (PartnerSplit.ordinaryAmp P.ports a)))
        (U (x.F.expVec (PartnerSplit.partnerAmp P.ports a)))
    rw [hU _ (PartnerSplit.ordinaryAmplitude P.ports ha),
      hU _ (PartnerSplit.partnerAmplitude P.ports ha), hOrdinary, hPartner]
  exact DFunLike.congr_fun he v

private theorem split_full_sign (v : x.H.E) :
    let U := x.θ.boundary.symmetry.sign
    P.axes.split (U v) = (P.axes.tensor.left.pull (unitaryOp U) *
      P.axes.tensor.right.pull (unitaryOp U)) (P.axes.split v) :=
  split_full_of_coherent P x.θ.boundary.symmetry.sign signAmp (fun _ => sign_valid)
    x.θ.boundary.symmetry.onSign (sign_mask _) (sign_mask _) v

private theorem split_full_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    let U := x.F.boost L
    P.axes.split (U v) = (P.axes.tensor.left.pull (unitaryOp U) *
      P.axes.tensor.right.pull (unitaryOp U)) (P.axes.split v) := by
  have hBand (k : Space3) : (vacancyLorentzRotation L hL).val.symm k ∈ PartnerSplit.partnerMomenta P.ports ↔
      k ∈ PartnerSplit.partnerMomenta P.ports := by
    simp [PartnerSplit.partnerMomenta, frequency]
  exact split_full_of_coherent P (x.F.boost L) (transformAmp L) (fun _ => transform_valid L)
    (x.F.helicity L) (rotation_mask L hL _ (fun k => not_congr (hBand k)))
    (rotation_mask L hL _ hBand) v

private theorem controlled_full {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs) (v : x.H.E) :
    P.axes.split (P.axes.rotate g e v) =
      P.axes.tensor.left.pull (unitaryOp (P.axes.full g e)) (P.axes.split v) :=
  P.axes.controlled g hg e v

private theorem split_partnerOnly_of {d : Mat3} (hd : spinFrame d) {a : PartnerFrame.Signs}
    {U : Unitary x.H x.H} (hGenerator : P.axes.full d a = U)
    (hFull : ∀ v, P.axes.split (U v) = (P.axes.tensor.left.pull (unitaryOp U) *
      P.axes.tensor.right.pull (unitaryOp U)) (P.axes.split v)) (v : x.H.E) :
    P.axes.split (partnerOnly P d a U v) = P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v) := by
  let y := (P.axes.rotate d a).symm v
  have hy := controlled_full P hd a y
  change P.axes.split (P.axes.rotate d a ((P.axes.rotate d a).symm v)) =
    P.axes.tensor.left.pull (unitaryOp (P.axes.full d a)) (P.axes.split y) at hy
  rw [LinearIsometryEquiv.apply_symm_apply, hGenerator] at hy
  change P.axes.split (U y) = _
  rw [hFull, (split_commute P.axes.tensor (unitaryOp U) (unitaryOp U)).eq,
    mul_apply_eq_comp, ← hy]

private theorem rotate_partnerOnly_of {d g g' : Mat3} {a e e' : PartnerFrame.Signs}
    {U : Unitary x.H x.H} (hg : spinFrame g) (hg' : spinFrame g')
    (hRight : ∀ v, P.axes.split (partnerOnly P d a U v) =
      P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v))
    (hFull : ∀ v, P.axes.split (U v) = (P.axes.tensor.left.pull (unitaryOp U) *
      P.axes.tensor.right.pull (unitaryOp U)) (P.axes.split v))
    (hFrame : ∀ v, P.axes.full g e v = U (P.axes.full g' e' v)) (v : x.H.E) :
    P.axes.rotate g e (partnerOnly P d a U v) = U (P.axes.rotate g' e' v) := by
  let D := P.axes.tensor
  have hProduct :
      D.left.pull (unitaryOp (P.axes.full g e)) * D.right.pull (unitaryOp U) =
        (D.left.pull (unitaryOp U) * D.right.pull (unitaryOp U)) *
          D.left.pull (unitaryOp (P.axes.full g' e')) := by
    apply onTotal (pairTotal D)
    rintro ⟨u,z⟩
    simp only [mul_apply_eq_comp, D.first, D.second]
    exact congrArg (fun u' => D.pair u' (U z)) (hFrame u)
  apply P.axes.split.injective
  rw [controlled_full P hg, hRight, hFull, controlled_full P hg']
  exact DFunLike.congr_fun hProduct (P.axes.split v)

private theorem vacuum_partnerOnly_of {d : Mat3} {a : PartnerFrame.Signs}
    {U : Unitary x.H x.H} (hVac : U x.o = x.o)
    (hRight : ∀ v, P.axes.split (partnerOnly P d a U v) =
      P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v)) :
    partnerOnly P d a U x.o = x.o := by
  have hSplit : P.axes.split x.o = P.axes.tensor.pair x.o x.o := by
    have hv : x.o = x.F.expVec 0 := x.Q.vacuum
    rw [hv, P.axes.exponential _ zero_amplitude]
    simp [PartnerSplit.ordinaryAmp, PartnerSplit.partnerAmp]
  apply P.axes.split.injective
  rw [hRight, hSplit, P.axes.tensor.second]
  exact congrArg (P.axes.tensor.pair x.o) hVac

private theorem packet_partnerOnly_of {d : Mat3} {a : PartnerFrame.Signs}
    {U : Unitary x.H x.H} (hVac : U x.o = x.o)
    (hRight : ∀ v, P.axes.split (partnerOnly P d a U v) =
      P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v))
    (hFull : ∀ v, P.axes.split (U v) = (P.axes.tensor.left.pull (unitaryOp U) *
      P.axes.tensor.right.pull (unitaryOp U)) (P.axes.split v))
    (slot : ℤ) (i : P.partnerFrame.Index) :
    partnerOnly P d a U (P.ports.packet slot i) = U (P.ports.packet slot i) := by
  apply P.axes.split.injective
  rw [hRight, hFull]
  simp only [P.axes.packetSplit, mul_apply_eq_comp, P.axes.tensor.second, P.axes.tensor.first]
  exact congrArg (fun u => P.axes.tensor.pair u (U (P.ports.packet slot i))) hVac.symm

private theorem full_sign_generator : P.axes.full 1 (false, true) = x.θ.boundary.symmetry.sign := by
  apply LinearIsometryEquiv.ext
  intro v
  change x.θ.boundary.symmetry.sign (P.axes.rotation 1 v) = x.θ.boundary.symmetry.sign v
  rw [axes_rotation_one]

private theorem full_rotation_generator (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    P.axes.full (rotMatrix (vacancyLorentzRotation L hL)) (false, false) = x.F.boost L := by
  apply LinearIsometryEquiv.ext
  intro v
  change P.axes.rotation (rotMatrix (vacancyLorentzRotation L hL)) v = x.F.boost L v
  rw [axes_rotation_rest L hL]

/-- The scalar partner action is supported on the right factor of the original split. -/
theorem partnerOnly_sign_split (v : x.H.E) :
    let U := x.θ.boundary.symmetry.sign
    P.axes.split (partnerOnly P 1 (false, true) U v) =
      P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v) :=
  split_partnerOnly_of P spinFrame_identity (full_sign_generator P) (split_full_sign P) v

/-- The rest-rotation partner action is supported on the right factor of the original split. -/
theorem partnerOnly_rotation_split (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    let U := x.F.boost L
    let R := vacancyLorentzRotation L hL
    P.axes.split (partnerOnly P (rotMatrix R) (false, false) U v) =
      P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v) :=
  split_partnerOnly_of P (rotMatrix_proper _) (full_rotation_generator P L hL)
    (split_full_rotation P L hL) v

/-- Flipping the second sign on the ordinary axes intertwines scalar sign
and the partner-only scalar action. -/
theorem partnerOnly_sign_rotate {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs) (v : x.H.E) :
    let U := x.θ.boundary.symmetry.sign
    P.axes.rotate g e (partnerOnly P 1 (false, true) U v) =
      U (P.axes.rotate g (e.1, !e.2) v) :=
  rotate_partnerOnly_of P hg hg (partnerOnly_sign_split P) (split_full_sign P) (full_sign g e) v

/-- The pulled-back ordinary axes intertwine the full rest rotation with
the partner-only rotation. -/
theorem partnerOnly_rotation_rotate {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    let U := x.F.boost L
    let R := vacancyLorentzRotation L hL
    let g' := rotMatrix (inverseRotation R) * g
    P.axes.rotate g e (partnerOnly P (rotMatrix R) (false, false) U v) =
      U (P.axes.rotate g' e v) :=
  rotate_partnerOnly_of P hg (QG.Scalar.Microscopic.StoredAngularAction.spinFrame_mul (rotMatrix_proper _) hg)
    (partnerOnly_rotation_split P L hL) (split_full_rotation P L hL) (full_rotation hg e L hL) v

/-- The partner-only scalar action fixes the original vacuum. -/
theorem partnerOnly_sign_vacuum :
    partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign x.o = x.o := by
  apply vacuum_partnerOnly_of P _ (partnerOnly_sign_split P)
  rw [← full_sign_generator P]
  exact P.axes.full_vacuum spinFrame_identity (false, true)

/-- The partner-only rest rotation fixes the original vacuum. -/
theorem partnerOnly_rotation_vacuum (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L) x.o = x.o := by
  apply vacuum_partnerOnly_of P _ (partnerOnly_rotation_split P L hL)
  rw [← full_rotation_generator P L hL]
  exact P.axes.full_vacuum (rotMatrix_proper _) (false, false)

/-- The right-factor scalar action is the full scalar action on each original partner packet. -/
theorem partnerOnly_sign_packet (slot : ℤ) (i : P.partnerFrame.Index) :
    let U := x.θ.boundary.symmetry.sign
    partnerOnly P 1 (false, true) U (P.ports.packet slot i) = U (P.ports.packet slot i) := by
  apply packet_partnerOnly_of P _ (partnerOnly_sign_split P) (split_full_sign P)
  rw [← full_sign_generator P]
  exact P.axes.full_vacuum spinFrame_identity (false, true)

/-- The right-factor rotation is the full rest rotation on each original partner packet. -/
theorem partnerOnly_rotation_packet (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (slot : ℤ) (i : P.partnerFrame.Index) :
    let U := x.F.boost L
    let R := vacancyLorentzRotation L hL
    partnerOnly P (rotMatrix R) (false, false) U (P.ports.packet slot i) = U (P.ports.packet slot i) := by
  apply packet_partnerOnly_of P _ (partnerOnly_rotation_split P L hL) (split_full_rotation P L hL)
  rw [← full_rotation_generator P L hL]
  exact P.axes.full_vacuum (rotMatrix_proper _) (false, false)

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} (P : Opening B s)

/-- Remove the controlled ordinary action before applying the full action. -/
def partnerOnly (d : Mat3) (a : PartnerFrame.Signs) (U : Unitary x.H x.H) : Unitary x.H x.H :=
  OriginalWalk.partnerOnly (OriginalWalk.ofOpening P) d a U

/-- The scalar partner action is supported on the right factor of the installed split. -/
theorem partnerOnly_sign_split (v : x.H.E) :
    let U := x.θ.boundary.symmetry.sign
    P.axes.split (partnerOnly P 1 (false, true) U v) =
      P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v) :=
  OriginalWalk.partnerOnly_sign_split (OriginalWalk.ofOpening P) v

/-- The rest-rotation partner action is supported on the right factor of the installed split. -/
theorem partnerOnly_rotation_split (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    let U := x.F.boost L
    let R := vacancyLorentzRotation L hL
    P.axes.split (partnerOnly P (rotMatrix R) (false, false) U v) =
      P.axes.tensor.right.pull (unitaryOp U) (P.axes.split v) :=
  OriginalWalk.partnerOnly_rotation_split (OriginalWalk.ofOpening P) L hL v

/-- Flipping the second sign on the ordinary axes intertwines scalar sign
and the partner-only scalar action. -/
theorem partnerOnly_sign_rotate {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs) (v : x.H.E) :
    let U := x.θ.boundary.symmetry.sign
    P.axes.rotate g e (partnerOnly P 1 (false, true) U v) =
      U (P.axes.rotate g (e.1, !e.2) v) :=
  OriginalWalk.partnerOnly_sign_rotate (OriginalWalk.ofOpening P) hg e v

/-- The pulled-back ordinary axes intertwine the full rest rotation with
the partner-only rotation. -/
theorem partnerOnly_rotation_rotate {g : Mat3} (hg : spinFrame g) (e : PartnerFrame.Signs)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    let U := x.F.boost L
    let R := vacancyLorentzRotation L hL
    let g' := rotMatrix (inverseRotation R) * g
    P.axes.rotate g e (partnerOnly P (rotMatrix R) (false, false) U v) =
      U (P.axes.rotate g' e v) :=
  OriginalWalk.partnerOnly_rotation_rotate (OriginalWalk.ofOpening P) hg e L hL v

/-- The partner-only scalar action fixes the original vacuum. -/
theorem partnerOnly_sign_vacuum :
    partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign x.o = x.o :=
  OriginalWalk.partnerOnly_sign_vacuum (OriginalWalk.ofOpening P)

/-- The partner-only rest rotation fixes the original vacuum. -/
theorem partnerOnly_rotation_vacuum (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    partnerOnly P (rotMatrix (vacancyLorentzRotation L hL)) (false, false) (x.F.boost L) x.o = x.o :=
  OriginalWalk.partnerOnly_rotation_vacuum (OriginalWalk.ofOpening P) L hL

/-- The right-factor scalar action is the full scalar action on each original partner packet. -/
theorem partnerOnly_sign_packet (slot : ℤ) (i : P.partnerFrame.Index) :
    let U := x.θ.boundary.symmetry.sign
    partnerOnly P 1 (false, true) U (P.ports.packet slot i) = U (P.ports.packet slot i) :=
  OriginalWalk.partnerOnly_sign_packet (OriginalWalk.ofOpening P) slot i

/-- The right-factor rotation is the full rest rotation on each original partner packet. -/
theorem partnerOnly_rotation_packet (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (slot : ℤ) (i : P.partnerFrame.Index) :
    let U := x.F.boost L
    let R := vacancyLorentzRotation L hL
    partnerOnly P (rotMatrix R) (false, false) U (P.ports.packet slot i) = U (P.ports.packet slot i) :=
  OriginalWalk.partnerOnly_rotation_packet (OriginalWalk.ofOpening P) L hL slot i

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
