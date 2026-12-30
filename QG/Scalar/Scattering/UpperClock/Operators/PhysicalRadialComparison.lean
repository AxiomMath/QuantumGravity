import QG.Scalar.Scattering.LowerClock.LowerClockPowers
import QG.Scalar.Scattering.Products.FieldLowerInsertion
import QG.Scalar.Scattering.Shifts.FieldShiftAction
import QG.Scalar.Scattering.UpperClock.Operators.FieldUpperInsertion
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionPowers
import QG.Scalar.Scattering.UpperClock.Operators.CellSwapPowers
import QG.Scalar.Scattering.Radial.RadialProductAssembly
import QG.Scalar.Scattering.UpperClock.Operators.UpperFullCellEnds
import QG.Scalar.Scattering.Radial.RadialSingleWaves

/-! Choose the lower interval before the fitted cells. The bounds for the
prescribed product apply to every continuation frame on those cells. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay RadialGroup
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {M : Canonical.RadialDelay.UpperMesh} {d : Design c M} {V : CellReserve.Data x M ϑ}

/-- Bounds on the actual six factors. Registration only identifies the map
with the radial component of the common factor family. -/
structure PhysicalRadialBounds
    (L : LowerClock.Data p A ϑ canonicalActiveBands (c.mass * M.B))
    (U : UpperClock.Data d V) : Prop where
  prescription : LowerClockPrescription L
  mass : ϑ.massUnit = c.mass
  above : M.B < d.windows.high
  outside : ∀ v, let u := x.F.energy.P (Ioo 0 (c.mass * M.B))ᶜ v
    L.shift.run 1 u = u ∧ L.insert.run 1 u = u
  shift : trivialEnds x (L.shift.run 1)
  insertion : ∀ out s, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (L.insert.run s))
  upperInsertion : ∀ out s,
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (U.insert.run s))
  graphs :
    let Y := RadialProduct.comparison L U
    GraphControl x.F.energy Y ∧ GraphControl x.F.energy Y.symm ∧
      DS.jointPowers x.F Y ∧ DS.jointPowers x.F Y.symm
  register : ∀ (f : Factors x) (hf : f.radial = RadialProduct.comparison L U),
    (∀ out, (RadialProduct.assemble L U mass above outside shift hf).EndGraphBounds out) ∧
      RadialEnds f ∧
      (x.energyMap = f.particle.symm.trans f.radial →
        CellFrame.decaysOnFree x (unitaryOp f.particle - 1) → CompleteWaves p f)

/-- The pulse before the fitted comparison, at either time end. -/
theorem fieldBeforeFit (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : LogMass.Cutoff) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp (delayCanonicalPulse p A d ϑ).apply) :=
  fieldDelayCanonicalPulse p A d ϑ false out

/-- The complete tail following the fitted map, in the order of the
physical comparison. Each factor acts on the eventual norm closure. -/
theorem PhysicalRadialBounds.fieldAfterFit
    {L : LowerClock.Data p A ϑ canonicalActiveBands (c.mass * M.B)}
    {U : UpperClock.Data d V} (h : PhysicalRadialBounds L U) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((L.apply.trans U.frame.swap).trans (U.insert.run 1))) :=
  fun _ hu => (h.upperInsertion out 1).close ((fieldFrame_swap U.frame out).close
    ((h.insertion out 1).close (h.prescription.fieldShift out 1 _ hu)))

namespace FullCollisionCoreBounds

attribute [local irreducible] fullSignedRealization
variable (h : FullCollisionCoreBounds p A)

theorem exists_physicalRadialBounds (hr : OrdinaryBandReserve p A)
    (hfr : UpperFrozenReserve p A) (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hmass : ϑ.massUnit = c.mass) :
    ∃ E > (0 : ℝ), ∀ M : Canonical.RadialDelay.UpperMesh, c.mass * M.B ≤ E →
      ∃ L : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands (c.mass * M.B),
        ∀ {d : Design c M} {V : CellReserve.Data h.fullSignedRealization M ϑ} (U : UpperClock.Data d V),
          M.B < d.windows.high → FittedClassMatch U.fit → FittedCountBound U.fit →
          PhysicalRadialBounds L U := by
  obtain ⟨E,hE,hL⟩ := h.exists_prescribed_lowerClockData_with_graphs ϑ hrows hr
  obtain ⟨D,hD,hIns⟩ := h.fieldLowerInsertion ϑ canonicalActiveBands hrows hr
  refine ⟨min E D,lt_min hE hD,fun M hM => ?_⟩
  obtain ⟨hE₀,hD₀⟩ := le_min_iff.mp hM
  obtain ⟨L,hpr,hout,hshift,hins,hlow,htr⟩ :=
    hL (c.mass * M.B) ⟨mul_pos (planck_pos c) M.low,hE₀⟩
  have hi := hIns _ ⟨mul_pos (planck_pos c) M.low,hD₀⟩ L
  refine ⟨L,?_⟩
  intro d V U habove hmatch hcount
  have hI := upperInsertion_graphs h hr hfr U
  have hinv : (U.insert.run 1).symm = U.insert.run (-1) := by
    ext v
    apply (U.insert.run 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← U.insert.group,
      show (1 : ℝ) + (-1) = 0 by norm_num, U.insert.zero]
  have hu : GraphControl h.fullSignedRealization.F.energy (U.insert.run 1) ∧
      GraphControl h.fullSignedRealization.F.energy (U.insert.run 1).symm ∧
      DS.jointPowers h.fullSignedRealization.F (U.insert.run 1) ∧ DS.jointPowers h.fullSignedRealization.F (U.insert.run 1).symm := by
    rw [hinv]
    exact ⟨(hI 1).1,(hI (-1)).1,(hI 1).2,(hI (-1)).2⟩
  have hp := graphs_trans (delayCanonicalPulse_graphs h.fullSignedPackets A d ϑ)
    (fitted_graphs U.fit hmatch hcount)
  refine ⟨hpr,hmass,habove,hout,hshift,hi,h.fieldUpperInsertion hr hrows U,
    graphs_trans (graphs_trans (graphs_trans hp hlow) (swap_graphs U)) hu,?_⟩
  intro f hf
  let R := RadialProduct.assemble L U hmass habove hout hshift hf
  have hgraph (out) : R.EndGraphBounds out :=
    RadialProduct.assemble_endGraphBounds L U hmass habove hout hshift hf out (htr out)
  have g := h.fullSignedRealization_generator
  have he : RadialEnds f := R.radialEnds_of_generator g hgraph hins
    (fun out => U.insert_translates_fullPrescribed g (installedBounds h) out)
  exact ⟨hgraph,he,fun he' => (installedBounds h).completeWaves_of_particle g he' he⟩

end FullCollisionCoreBounds

end QG.Scalar.Scattering
