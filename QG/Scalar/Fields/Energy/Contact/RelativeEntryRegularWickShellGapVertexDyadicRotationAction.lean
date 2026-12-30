import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalRotation
import QG.Boson.Motion.Continuity

/-! The original Fock representation of the spatial rotation group. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition
open private Rotation frame_iff_mem from QG.Scalar.Fields.Occupation.Frames

private def wickVertexDyadic_restFrame (g : Rotation) : Lorentz :=
  QG.Scalar.Microscopic.partnerRestFrame g.val ((frame_iff_mem g.val).mpr g.property)

private theorem wickVertexDyadic_restFrame_apply (g : Rotation) (u : Four) :
    (wickVertexDyadic_restFrame g).L u = (u.1, g.val.toEuclideanLin u.2) := rfl

private theorem wickVertexDyadic_lorentz_ext {A B : Lorentz} (h : A.L = B.L) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem wickVertexDyadic_restFrame_mul (g h : Rotation) :
    wickVertexDyadic_restFrame (g*h) =
      composeBoost (wickVertexDyadic_restFrame g) (wickVertexDyadic_restFrame h) := by
  apply wickVertexDyadic_lorentz_ext
  apply LinearEquiv.ext
  intro p
  change (wickVertexDyadic_restFrame (g*h)).L p =
    (wickVertexDyadic_restFrame g).L ((wickVertexDyadic_restFrame h).L p)
  simp only [wickVertexDyadic_restFrame_apply]
  change (p.1, (g.val*h.val).toEuclideanLin p.2) =
    (p.1, g.val.toEuclideanLin (h.val.toEuclideanLin p.2))
  rw [Matrix.toLpLin_mul_same]
  rfl

private theorem wickVertexDyadic_restFrame_one : wickVertexDyadic_restFrame 1 = identityBoost := by
  apply wickVertexDyadic_lorentz_ext
  apply LinearEquiv.ext
  intro p
  change (wickVertexDyadic_restFrame 1).L p = p
  rw [wickVertexDyadic_restFrame_apply]
  change (p.1, (1 : Mat3).toEuclideanLin p.2) = p
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

theorem wickVertexDyadic_restFrame_fixes_time (g : Rotation) (t : ℝ) :
    (wickVertexDyadic_restFrame g).L (t,0) = (t,0) := by
  rw [wickVertexDyadic_restFrame_apply, map_zero]

private theorem wickVertexDyadic_restFrame_continuous :
    Continuous (boostMatrix ∘ wickVertexDyadic_restFrame) := by
  let spatialBlock : Mat3 →ₗ[ℝ] (Four →L[ℝ] Four) := {
    toFun g := ((0 : ℝ →ₗ[ℝ] ℝ).prodMap g.toEuclideanLin).toContinuousLinearMap
    map_add' g h := by
      apply ContinuousLinearMap.ext
      intro p
      simp [map_add, Prod.mk_add_mk]
    map_smul' a g := by
      apply ContinuousLinearMap.ext
      intro p
      simp [map_smul, Prod.smul_mk] }
  let timeBlock : Four →L[ℝ] Four :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (0 : Space3 →ₗ[ℝ] Space3)).toContinuousLinearMap
  have h : Continuous (fun g : Rotation => timeBlock + spatialBlock g.val) :=
    continuous_const.add (spatialBlock.continuous_of_finiteDimensional.comp continuous_subtype_val)
  convert h using 1
  funext g
  apply ContinuousLinearMap.ext
  intro p
  change (wickVertexDyadic_restFrame g).L p = _
  rw [wickVertexDyadic_restFrame_apply]
  change (p.1, g.val.toEuclideanLin p.2) = (p.1 + 0, 0 + g.val.toEuclideanLin p.2)
  rw [add_zero, zero_add]

/-- The normalized Haar average acts by the existing proper Lorentz
representation restricted to the standard spatial rotation group. -/
def wickVertexDyadic_physicalRotation {H : Hilbert} (S : Sectors H) (g : Rotation) : Unitary H H :=
  S.boost (wickVertexDyadic_restFrame g)

theorem wickVertexDyadic_physicalRotation_mul {H : Hilbert} (S : Sectors H)
    (g h : Rotation) (v : H.E) :
    wickVertexDyadic_physicalRotation S g (wickVertexDyadic_physicalRotation S h v) =
      wickVertexDyadic_physicalRotation S (g*h) v := by
  unfold wickVertexDyadic_physicalRotation
  rw [S.boost_compose, wickVertexDyadic_restFrame_mul]

theorem wickVertexDyadic_physicalRotation_symm {H : Hilbert} (S : Sectors H) (g : Rotation)
    (v : H.E) : (wickVertexDyadic_physicalRotation S g).symm v =
      wickVertexDyadic_physicalRotation S g⁻¹ v := by
  apply (wickVertexDyadic_physicalRotation S g).injective
  rw [(wickVertexDyadic_physicalRotation S g).apply_symm_apply,
    wickVertexDyadic_physicalRotation_mul, mul_inv_cancel, wickVertexDyadic_physicalRotation,
    wickVertexDyadic_restFrame_one, S.boost_identity]

theorem wickVertexDyadic_physicalRotation_continuous {H : Hilbert} (S : Sectors H) (v : H.E) :
    Continuous (fun g => wickVertexDyadic_physicalRotation S g v) :=
  S.boost_continuous wickVertexDyadic_restFrame_continuous v

theorem wickVertexDyadic_physicalRotation_inv_continuous {H : Hilbert} (S : Sectors H) (v : H.E) :
    Continuous (fun g => (wickVertexDyadic_physicalRotation S g).symm v) := by
  simp_rw [wickVertexDyadic_physicalRotation_symm]
  exact (wickVertexDyadic_physicalRotation_continuous S v).comp continuous_inv

/-- The ordering uses this projection before the two energy averages. -/
def wickVertexDyadic_physicalSymmetry {H : Hilbert} (S : Sectors H) (T : Op H) : Op H :=
  wickVertexDyadic_symmetryProjection S (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) T

end QG.Scalar.Fields
