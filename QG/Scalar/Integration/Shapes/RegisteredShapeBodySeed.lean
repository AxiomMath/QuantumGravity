import QG.Scalar.Integration.Shapes.RegisteredShapeBodyAction
import QG.Scalar.Integration.Shapes.RegisteredShapeSeedAction
import QG.Scalar.Integration.Shapes.RegisteredShapePartnerSplit

/-! Physical transport of both signed seeds by the same action on
the original body columns at every level. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening seed)
open QG.Scalar.Binding
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private rotMatrix inverseRotation rotMatrix_proper rotMatrix_inverse
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private rest_spatial from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedPlacedActions

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {P : OriginalWalk x H F s}

def signMatrix (P : OriginalWalk x H F s) (l i : P.partnerFrame.Index) : ℂ :=
  if l = i then PartnerFrame.character i.2 (false, true) else 0

/-- The scalar sign on a packet acts by its diagonal character. -/
theorem packet_sign (P : OriginalWalk x H F s) (i : P.partnerFrame.Index) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    V (P.ports.packet 0 i) = ∑ l, signMatrix P l i • P.ports.packet 0 l := by
  dsimp only
  rw [partnerOnly_sign_packet P, (P.ports.carries 0).2.1]
  simp [signMatrix, ite_smul]

/-- The action on the travelling packet and on the stored label uses
the same physical rotation. -/
theorem packet_rotation (P : OriginalWalk x H F s) (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (i : P.partnerFrame.Index) :
    let R := rotMatrix (vacancyLorentzRotation L hL)
    let V := partnerOnly P R (false, false) (x.F.boost L)
    V (P.ports.packet 0 i) = ∑ l, P.partnerFrame.rotation R l i • P.ports.packet 0 l := by
  exact (partnerOnly_rotation_packet P L hL 0 i).trans
    ((P.ports.carries 0).2.2.2 _ L (rotMatrix_proper _) hL (rest_spatial L hL) i)

/-- A single transport acts on all signs, frames and input basis vectors. -/
theorem exists_sign_seed (G : Entry P) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    let D := G.admission.rotate 1 (false, true)
    ∃ T : Unitary P.transport.K P.transport.K, BodyAction P V (signMatrix P) T ∧
      ∀ g, spinFrame g → ∀ e j, seed G g e j =
        ∑ k, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G g (e.1, !e.2) k) := by
  obtain ⟨T, act⟩ := exists_body_action P _ _ (packet_sign P)
  refine ⟨T, act, fun g hg e j => ?_⟩
  apply seed_sign G (unitaryOp T) _ (admission_sign G hg e).2.1 _ j
  intro t i
  have h := act.carried P.initial t i x.o
  simp [signMatrix, partnerOnly_sign_vacuum, ite_smul] at h
  exact h

/-- The same transport works on all rotated sectors, at the original
stationary entrance and with its original admission coordinates. -/
theorem exists_rotation_seed (G : Entry P) (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    let R := vacancyLorentzRotation L hL
    let V := partnerOnly P (rotMatrix R) (false, false) (x.F.boost L)
    let D := G.admission.rotate (rotMatrix R) (false, false)
    ∃ T : Unitary P.transport.K P.transport.K,
      BodyAction P V (P.partnerFrame.rotation (rotMatrix R)) T ∧
      ∀ g, spinFrame g → ∀ e j, seed G g e j =
        ∑ k, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G (rotMatrix (inverseRotation R) * g) e k) := by
  let R := vacancyLorentzRotation L hL
  have inv : (rotMatrix R).transpose = rotMatrix (inverseRotation R) := by
    exact left_inv_eq_right_inv (rotMatrix_proper R).1 (mul_eq_one_comm.mp (rotMatrix_inverse R))
  obtain ⟨T, act⟩ := exists_body_action P _ _ (packet_rotation P L hL)
  refine ⟨T, act, fun g hg e j => ?_⟩
  apply seed_change G (unitaryOp T) _ (M := P.partnerFrame.rotation (rotMatrix R))
    (admission_rotation G hg e L hL).2.1 _ _ j
  · intro l
    have h := partner_rotation G hg (rotMatrix_proper R) e l
    rw [inv] at h
    exact h
  · intro t i
    have h := act.carried P.initial t i x.o
    simp only [partnerOnly_rotation_vacuum] at h
    exact h

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
    {P : Opening B s} {b : Radius} {p : Body.Calibration b}

def signMatrix (P : Opening B s) (l i : P.partnerFrame.Index) : ℂ :=
  if l = i then PartnerFrame.character i.2 (false, true) else 0

theorem packet_sign (P : Opening B s) (i : P.partnerFrame.Index) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    V (P.ports.packet 0 i) = ∑ l, signMatrix P l i • P.ports.packet 0 l :=
  OriginalWalk.packet_sign (OriginalWalk.ofOpening P) i

theorem packet_rotation (P : Opening B s) (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (i : P.partnerFrame.Index) :
    let R := rotMatrix (vacancyLorentzRotation L hL)
    let V := partnerOnly P R (false, false) (x.F.boost L)
    V (P.ports.packet 0 i) = ∑ l, P.partnerFrame.rotation R l i • P.ports.packet 0 l :=
  OriginalWalk.packet_rotation (OriginalWalk.ofOpening P) L hL i

theorem exists_sign_seed (G : Feed p P) :
    let V := partnerOnly P 1 (false, true) x.θ.boundary.symmetry.sign
    let D := G.admission.rotate 1 (false, true)
    ∃ T : Unitary P.transport.K P.transport.K, BodyAction P V (signMatrix P) T ∧
      ∀ g, spinFrame g → ∀ e j, seed G g e j =
        ∑ k, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G g (e.1, !e.2) k) := by
  obtain ⟨T, act, seeds⟩ := OriginalWalk.exists_sign_seed (OriginalWalk.ofFeed G)
  exact ⟨T, ⟨act.vacant, act.carried, act.readVacant, act.readCarried⟩, seeds⟩

theorem exists_rotation_seed (G : Feed p P) (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    let R := vacancyLorentzRotation L hL
    let V := partnerOnly P (rotMatrix R) (false, false) (x.F.boost L)
    let D := G.admission.rotate (rotMatrix R) (false, false)
    ∃ T : Unitary P.transport.K P.transport.K,
      BodyAction P V (P.partnerFrame.rotation (rotMatrix R)) T ∧
      ∀ g, spinFrame g → ∀ e j, seed G g e j =
        ∑ k, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G (rotMatrix (inverseRotation R) * g) e k) := by
  obtain ⟨T, act, seeds⟩ := OriginalWalk.exists_rotation_seed (OriginalWalk.ofFeed G) L hL
  exact ⟨T, ⟨act.vacant, act.carried, act.readVacant, act.readCarried⟩, seeds⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
