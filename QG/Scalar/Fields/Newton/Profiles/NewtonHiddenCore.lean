import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenPair

/-! Matrix tests for the common hidden colour at a fixed count cut.
Only the right operand has a count bound. -/

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The two inputs read the same row on a common finite energy window. -/
def NewtonHiddenCore (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (n : ℕ) (T : Op completedHilbert) : Prop :=
  ∀ D ≥ (0 : ℝ), let E := (base c).F.energy.P (Iic D)
    let N := (base c).F.number
    ∀ {u v w z : (base c).H.E} (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
        (hw : InRegion (base c) Vᶜ w) (hz : InRegion (base c) V z) {k l : ℕ},
      N.P {(k : ℝ)} u = u → N.P {(l : ℝ)} w = w →
      finiteCount (base c) n z → finiteCount (base c) n (join hV hw hz) →
      E v = v → E z = z → E (join hV hu hv) = join hV hu hv → E (join hV hw hz) = join hV hw hz →
      ⟪join hV hu hv, T (join hV hw hz)⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,T z⟫_ℂ

/-- The untruncated energy test for an exact exterior count on either side. -/
def NewtonHiddenExact (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (n : ℕ) (T : Op completedHilbert) : Prop :=
  let N := (base c).F.number
  ∀ {u v w z : (base c).H.E} (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v)
      (hw : InRegion (base c) Vᶜ w) (hz : InRegion (base c) V z) {k l : ℕ},
    N.P {(k : ℝ)} u = u → N.P {(l : ℝ)} w = w →
    l ≤ n → finiteCount (base c) (n-l) z →
    ⟪join hV hu hv, T (join hV hw hz)⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,T z⟫_ℂ

end QG.Scalar.Fields
