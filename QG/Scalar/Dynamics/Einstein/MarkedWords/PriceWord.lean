import QG.Scalar.Dynamics.Einstein.MarkedWords.WaitPrice
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedPass

/-! `sp:II:letters`. Keep the signed order of the actual unitaries. Expand a marked map as
the sum of the identity and its confined correction only when pricing its action. -/

noncomputable section
open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c}
    {U V : ℝ → Unitary completedHilbert completedHilbert}

/-- A block between successive marked factors. The ordinary price
and its twice-order error estimate are uniform in length. -/
def OrdinaryBlock (R : ShiftRows c) (U : ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  R.PricedBlock U ∧ ∀ p : ℝ, 0 < p → UniformOrder (base c).F.energy U p

theorem OrdinaryBlock.trans (hU : R.OrdinaryBlock U) (hV : R.OrdinaryBlock V) :
    R.OrdinaryBlock (fun L => (U L).trans (V L)) :=
  ⟨hU.1.trans hV.1,fun p hp => (hU.2 p hp).trans (hV.2 p hp)⟩

theorem OrdinaryBlock.refl (R : ShiftRows c) :
    R.OrdinaryBlock (fun _ => LinearIsometryEquiv.refl ℂ _) :=
  ⟨PricedBlock.refl R,fun _ _ => ⟨1,zero_le_one,fun _ _ _ y hy =>
    ⟨y,hy,(one_mul ‖y‖).symm.le⟩⟩⟩

/-- Unitary part of a zero-strength word in the placed coordinates. -/
inductive PriceWord (R : ShiftRows c) :
    (ℝ → Unitary completedHilbert completedHilbert) → Prop
  | ordinary {U : ℝ → Unitary completedHilbert completedHilbert}
      (h : R.OrdinaryBlock U) : PriceWord R U
  | marked {X : Unitary completedHilbert completedHilbert} (h : R.Confined (unitaryOp X - 1)) :
      PriceWord R (fun _ => X)
  | trans {U V : ℝ → Unitary completedHilbert completedHilbert}
      (hU : PriceWord R U) (hV : PriceWord R V) :
      PriceWord R (fun L => (U L).trans (V L))

theorem PriceWord.const {X : Unitary completedHilbert completedHilbert}
    (hX : R.PricedBlock (fun _ => X))
    (h : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy X univ p p) :
    R.PriceWord (fun _ => X) :=
  .ordinary ⟨hX,fun p hp => UniformOrder.const (h p hp)⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
