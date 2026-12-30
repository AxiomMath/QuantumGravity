import QG.Scalar.Scattering.Products.OrderedDense
import QG.Scalar.Scattering.Products.OrderedExtension

/-! The tensor of slot-dependent one-body maps in the original packet
coordinates. Equality is in the Cartesian sector measure. -/

noncomputable section
open MeasureTheory Filter
namespace QG.Scalar.Scattering
open ScalarModel

structure DatedPacketMap (c : Constants) {n : ℕ} (s : Fin n → Amp → Amp) (B : ℝ) where
  act : Sector n → Sector n
  ordered : ∀ u, Ordered (cartesian c u) → Ordered (cartesian c (act u))
  bound : ∀ u, Ordered (cartesian c u) →
    normSector (cartesian c (act u)) ≤ B * normSector (cartesian c u)
  linear : ∀ u v, Ordered (cartesian c u) → Ordered (cartesian c v) → ∀ a : ℂ,
    cartesian c (act (a • u + v)) =ᵐ[volume] cartesian c (a • act u + act v)
  product : ∀ g, (∀ i, Amplitude (g i)) →
    cartesian c (act (invariant c (productLabel g))) =ᵐ[volume] productLabel (fun i => s i (g i))

end QG.Scalar.Scattering
