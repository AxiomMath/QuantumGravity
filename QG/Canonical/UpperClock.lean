import QG.Canonical.RadialForms
import QG.Canonical.CellFrame
import QG.Canonical.CellRegion
import QG.Canonical.CellReserve

/-! Volumes I and II · The fitted identification, frame and upper transform use the same
free cells, fast tests, active region and reserved directions. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology ComplexOrder
namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay RadialGroup RadialForms

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}

def freeReserve (c : Constants) (b : CellReserve.Blocks M) {n : ℕ} (k : Shell n) : Prop :=
  ∃ j, b.active j ∧ energy c k ∈ M.cell j ∧ CellRegion.reserve c (b.d j) k

/-- Joint spectral coordinates of the rounded trial and spatial momentum.
Clip from below by the spatial norm before taking the cell. -/
def fittedCell (S : Spectral x.H Four) (M : UpperMesh) (j : ℕ) : Op x.H :=
  S.P {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}

structure Fit (d : Design c M) (V : CellReserve.Data x M ϑ) where
  region : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower
  X : Op x.H
  projection : CellFrame.IsProjection X
  union : ∀ n v, x.F.wave n (X v) =ᵐ[volume] fun k =>
    if freeReserve c V.blocks k then x.F.wave n v k else x.F.wave n (region.active v) k
  excludes : ∀ n v, ∀ᵐ k ∂volume, k ∈ windowSet c d.windows n ∨
    CellRegion.carrier c d.windows region.carrierStart k → x.F.wave n (X v) k = 0
  reserve : ∀ j, X * V.R j = V.R j
  flat : Spectral x.H Four
  spatial : ∀ D : Set Space3, MeasurableSet D →
    flat.P (Prod.snd ⁻¹' D) = x.F.charge.P (Prod.snd ⁻¹' D)
  outside : ∀ D, MeasurableSet D → flat.P D * (1 - region.active) =
    x.F.charge.P D * (1 - region.active)
  reduces : ∀ D, MeasurableSet D → Commute X (flat.P D)
  map : Unitary x.H x.H
  realMap : x.θ.boundary.symmetry.equivariant map
  support : ∀ u, map (u - X u) = u - X u
  matching : ∀ j v, map (fittedCell (x := x) flat M j v) = cellProjection x M j (map v)
  ends : trivialEnds x map

variable (d : Design c M) (V : CellReserve.Data x M ϑ) {X : Op x.H}
  (F : CellFrame.Data x M X)

def protectedSpace (j : ℕ) : Op x.H :=
  cellProjection x M j * (F.Pa + F.Pb) + V.R j

def compress (j : ℕ) : Op x.H := (1 - LI x d j) * (1 - protectedSpace V F j)

def upperEntry (T : Op x.H) (_N : ℕ) (u v : x.H.E) (z : ℂ) : Prop :=
  ∃ row : ℕ → ℂ, HasSum row z ∧ ∀ j,
    let P := cellProjection x M j
    let D := compress d V F j
    totalEntry x (P * T * P) (D u) (D v) (row j)

structure Data (d : Design c M) (V : CellReserve.Data x M ϑ) where
  fit : Fit d V
  frame : CellFrame.Data x M fit.X
  total : LogMass.Carrier x ϑ (fun n => some (d.d n))
  delay : ∀ j, let L := LI x d j
    let P := protectedSpace V frame j
    CellFrame.IsProjection P ∧ 0 ≤ L ∧ L ≤ 1 ∧ L * P = 0 ∧
    (∀ D, MeasurableSet D → Commute P (x.F.number.P D) ∧ Commute L (x.F.number.P D)) ∧
    CellFrame.decaysOnFree x P ∧ CellFrame.decaysOnFree x L
  insert : Flow x
  compression : insert.entries (upperEntry d V frame total.op)
  fixed : ∀ j v, insert.run 1 (protectedSpace V frame j v) = protectedSpace V frame j v
  cells : ∀ j, Commute (unitaryOp (insert.run 1)) (cellProjection x M j)
  below : ∀ v, let u := x.F.energy.P (Set.Iio (c.mass*M.B)) v
    insert.run 1 u = u ∧ frame.swap u = u ∧ fit.map u = u

end QG.Canonical.UpperClock
