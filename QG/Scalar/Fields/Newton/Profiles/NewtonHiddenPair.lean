import QG.Scalar.Integration.LocalTests.RegisteredBandMotion

/-! Spectator pairing on the free-energy window used in the physical
Wick series. The two exterior counts need not agree. -/

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Microscopic.BandFockProduct Scattering.RadialRegistration

set_option autoImplicit false
set_option synthInstance.maxSize 4096

def NewtonHiddenPair (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (D : ℝ) (T : Op completedHilbert) : Prop :=
  let E := (base c).F.energy.P (Iic D)
  let N := (base c).F.number
  ∀ {u v w z : (base c).H.E} (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
      (hw : InRegion (base c) Vᶜ w) (hz : InRegion (base c) V z) {k l : ℕ},
    N.P {(k : ℝ)} u = u → N.P {(l : ℝ)} w = w →
    E v = v → E z = z → E (join hV hu hv) = join hV hu hv → E (join hV hw hz) = join hV hw hz →
    ⟪join hV hu hv, T (join hV hw hz)⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,T z⟫_ℂ

end QG.Scalar.Fields
