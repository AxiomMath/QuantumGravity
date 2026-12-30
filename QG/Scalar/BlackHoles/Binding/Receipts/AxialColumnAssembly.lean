import QG.Scalar.BlackHoles.Binding.Receipts.AxialPhysicalLaunch
import QG.Scalar.BlackHoles.Binding.Receipts.AxialNumberAlgebra
import QG.Scalar.BlackHoles.Binding.Receipts.AxialStandardFrame

/-! Assemble the frozen launch on the assigned realization from the
physical initial and terminal planes and one parity test on the load. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.BH.AxialInput

namespace QG.Scalar.Binding.AxialColumnAssembly

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {L : QG.Canonical.BH.Strip B} {i : Bool} {R κ : ℝ}

/-- The common identification fixes the original vacuum using the vacuum
entry of each of the seven factors in its prescribed order. -/
theorem assigned_vacuum (h : Assigned x f) : x.J x.F.o = x.o := by
  have hp := (f.symmetries f.particle (by simp)).1
  have hr := (f.symmetries f.regular (by simp)).1
  have hq := (f.symmetries f.placement (by simp)).1
  have hb := (f.symmetries f.binding (by simp)).1
  have ht := (f.symmetries f.clockRotation (by simp)).1
  have ho := (f.symmetries f.occupied (by simp)).1
  have he := (f.symmetries f.emission (by simp)).1
  rw [show x.o = x.F.o from x.Q.vacuum, h.2.1, Factors.finalMap]
  simp only [LinearIsometryEquiv.trans_apply, he, ho,
    f.clockRotation.symm_apply_eq.mpr ht.symm, hb, hq, hr, hp]

/-- The packet depends only on its undilated carrier, pulse and incoming
plane. The standard radial profile and exchange are selected together. -/
def choosePacket (rails : Fin 2 ↪ Fin 5)
    (ha : canonical (QG.Canonical.BH.oddAxes L i false κ))
    (hAxial : ∀ j p, axial B.H (QG.Canonical.BH.oddAxes L i false κ j p)) :
    AxialLaunch.Packet L i κ := by
  let h := AxialStandardFrame.exists_standard B.H (QG.Canonical.BH.oddAxes L i false κ)
    (fun j p => by cases p; exacts [(ha.1 j).1,(ha.1 j).2])
  have hS := h.choose_spec
  exact AxialPhysicalLaunch.packet rails h.choose hS.1 hS.2.2.1 hS.2.1 ha hAxial hS.2.2.2

/-- The ordinary-coordinate parity test for the physical load, prior to
the physical dilation. -/
def LoadEven (B : QG.Canonical.BH.System w f J F) (i : Bool) (R : ℝ) : Prop :=
  ∀ z : x.H.E,
    let V := (AxialParity.parity x B.H).flip
    let U := QG.Canonical.BH.load (B.pair.ref i) w R 8
    V (ordinary x (U (x.J z))) = ordinary x (U (x.J (V z)))

/-- For the actual sheared load, the Weyl part preserves parity when its
amplitude is complementary. The remaining commutation is on the single
Wick twist at the fixed load. -/
theorem loadEven_of_twist (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (ha : complement B.H (R • dilate (length c R) (QG.Canonical.BH.initial (B.pair.ref i) 8)))
    (hTwist : ∀ z : x.H.E,
      let V := (AxialParity.parity x B.H).flip
      let u := R • dilate (length c R) (QG.Canonical.BH.initial (B.pair.ref i) 8)
      V (a.twist S b (shift u) z) = a.twist S b (shift u) (V z)) : LoadEven B i R := by
  intro z
  let u : Amp := R • dilate (length c R) (QG.Canonical.BH.initial (B.pair.ref i) 8)
  let V := (AxialParity.parity x B.H).flip
  change V (x.J.symm (w.W u (x.J z))) = x.J.symm (w.W u (x.J (V z)))
  have hD : S.displacement = x.F.D := by unfold Realized.F; rw [hx]; rfl
  have hw (v : x.H.E) : w.W u (x.J v) = x.J (a.W S b u v) :=
    Fields.field_action x a S b hx w ha.1 v
  rw [hw, hw, x.J.symm_apply_apply, x.J.symm_apply_apply, Shear.W_apply, Shear.W_apply, hD]
  change (AxialParity.parity x B.H).flip (x.F.D u (a.twist S b (shift u) z)) = _
  rw [AxialDilation.parity_even_weyl x ha, hTwist z]

/-- One physical load parity identity gives the full signed launch, with
exact rail number algebra on the actual terminal axes. -/
def columns (rails : Fin 2 ↪ Fin 5) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (hf : Assigned x f) (hR : 0 < R) (hκ : 0 < κ)
    (ha : canonical (QG.Canonical.BH.oddAxes L i false κ))
    (hAxial : ∀ j p, axial B.H (QG.Canonical.BH.oddAxes L i false κ j p))
    (hTerminal : canonical (QG.Canonical.BH.oddAxes L i true κ)) (hLoad : LoadEven B i R) :
    QG.Canonical.BH.Columns L i R κ := by
  let P := choosePacket rails ha hAxial
  let h := AxialNumberAlgebra.exists_terminal_physical (L := L) (i := i) rails a S b hx hR hTerminal
  refine AxialLaunch.columns P hR hκ (assigned_vacuum hf) h.choose h.choose_spec.1.some
    h.choose_spec.2 (fun z => ?_)
  have hLength : 0 < length c R :=
    mul_pos hR (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  change _ = ordinary x (QG.Canonical.BH.load (B.pair.ref i) w R 8
    (x.J (x.F.scaling (length c R) ((AxialParity.parity x B.H).flip z))))
  change (AxialParity.parity x B.H).flip
    (ordinary x (QG.Canonical.BH.load (B.pair.ref i) w R 8
      (x.J (x.F.scaling (length c R) z)))) = _
  rw [hLoad (x.F.scaling (length c R) z), AxialDilation.parity_scaling x B.H hLength]

end QG.Scalar.Binding.AxialColumnAssembly
