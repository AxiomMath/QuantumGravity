import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeTruncation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow

/-! A fixed registered middle only uses a bounded frequency band. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (bandScale)
open Canonical.BH.RegularFlow
open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- One cutoff threshold at a fixed registered stage works for every
order-two input to its signed middle. -/
theorem newton_middle_truncation {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (j : {j : ℕ // P.first ≤ j}) :
    ∀ᶠ N : ℕ in atTop, ∀ {y : Amp} (hy : X 2 y),
      newtonPhysicalMiddle d P j (trialStrongPoint (cutoff_order_bound N hy).1) =
        newtonPhysicalMiddle d P j (trialStrongPoint hy) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * bandScale j ^ 16 / c.length)
  filter_upwards [eventually_ge_atTop N₀] with N hN y hy
  have hRadius : 2 * bandScale j ^ 16 / c.length < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr hN)
  unfold newtonPhysicalMiddle
  rw [newton_physical_edge_truncation c a (P.start.trans j.property) (P.lower j j.property)
    (P.upper j j.property) (P.widths j j.property) hRadius hy]

end QG.Scalar.Laboratory
