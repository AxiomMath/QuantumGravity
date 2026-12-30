import QG.Scalar.Scattering.Delay.DelayPulseGraph
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrameEnds
import QG.Scalar.Scattering.Radial.RadialGraphUniformity

/-! Assembly of the exact radial product with the physical cancelling pulse. -/

noncomputable section
open Set

namespace QG.Canonical.RadialProduct
open ScalarModel RadialGroup QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}
variable {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ}
variable {d : RadialDelay.Design c M} {bands : ActiveBands.Data}

/-- The prescribed radial unitary in its physical order. -/
def comparison (L : LowerClock.Data p A ϑ bands (c.mass * M.B)) (U : UpperClock.Data d V) :
    Unitary x.H x.H :=
  ((((delayCanonicalPulse p A d ϑ).apply.trans U.fit.map).trans L.apply).trans U.frame.swap).trans
    (U.insert.run 1)

/-- The actual delayed pulse and frame swap supply their canonical radial
data and both signs of their free ends. -/
def assemble (L : LowerClock.Data p A ϑ bands (c.mass * M.B)) (U : UpperClock.Data d V)
    (hmass : ϑ.massUnit = c.mass) (habove : M.B < d.windows.high)
    (houtside : ∀ v, let u := x.F.energy.P (Ioo 0 (c.mass * M.B))ᶜ v
      L.shift.run 1 u = u ∧ L.insert.run 1 u = u)
    (hshift : trivialEnds x (L.shift.run 1)) (hproduct : f.radial = comparison L U) :
    Data p A f where
  M := M
  ϑ := ϑ
  massUnit := hmass
  V := V
  d := d
  windowsAboveThreshold := habove
  bands := bands
  low := L
  pulse := delayCanonicalPulse p A d ϑ
  upper := U
  lowOutside := houtside
  pulseBelow := delayCanonicalPulse_below p A d ϑ habove
  pulseEnds := delayCanonicalPulse_trivialEnds p A d ϑ
  shiftEnds := hshift
  swapEnds := U.swap_trivialEnds
  product := fun v => by rw [hproduct]; rfl

/-- The lower graph estimates and the checked upper and pulse factors
supply every graph bound in the assembled radial product. -/
theorem assemble_endGraphBounds
    (L : LowerClock.Data p A ϑ bands (c.mass * M.B)) (U : UpperClock.Data d V)
    (hmass : ϑ.massUnit = c.mass) (habove : M.B < d.windows.high)
    (houtside : ∀ v, let u := x.F.energy.P (Ioo 0 (c.mass * M.B))ᶜ v
      L.shift.run 1 u = u ∧ L.insert.run 1 u = u)
    (hshift : trivialEnds x (L.shift.run 1)) (hproduct : f.radial = comparison L U)
    (out : Bool)
    (hL : (UniformTranslateGraphBound x (L.shift.run 1) out ∧
      UniformTranslateGraphBound x (L.shift.run 1).symm out) ∧
      (UniformTranslateGraphBound x (L.insert.run 1) out ∧
      UniformTranslateGraphBound x (L.insert.run 1).symm out)) :
    (assemble L U hmass habove houtside hshift hproduct).EndGraphBounds out := by
  intro W hW
  change W ∈ [(delayCanonicalPulse p A d ϑ).apply, U.fit.map, L.shift.run 1,
    L.insert.run 1, U.frame.swap, U.insert.run 1] at hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl
  · exact delayCanonicalPulse_uniformTranslateGraphBound p A d ϑ out
  · exact ⟨uniformTranslateGraphBound_of_identity_translate _ out (U.fit.ends out).1,
      uniformTranslateGraphBound_of_identity_translate _ out (U.fit.ends out).2⟩
  · exact hL.1
  · exact hL.2
  · exact U.swap_uniformTranslateGraphBounds out
  · exact U.insert_uniformTranslateGraphBounds out

end QG.Canonical.RadialProduct
