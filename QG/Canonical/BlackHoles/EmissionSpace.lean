import QG.Canonical.BlackHoles.EmissionRadial
import QG.Canonical.BlackHoles.EmissionRest

/-! Emission spaces for Theorem 16. The clock part of each source enclosure allows all
residual waves on its multiplier supports. A copy changes the polygon shapes at fixed
frame, momentum, price, scalar and rest. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Canonical.EmissionSpace
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw PolygonView

variable {c : Constants} {x : Realized c} {b : Radius} {s : ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape} {p : Packed s}

/-- The residual Fock coefficients can depend on the whole frame and
carrier momentum but are independent of the radial and shape variables. -/
def Residual (x : Realized c) (price : Body.Calibration b) (s : ScalarModel.BH.IdleLaw.Setting)
    (μ : Measure Mat3) (initial : ℕ) (e τ C : ℝ) (F : Mat3 × Space3 → x.H.E) : Prop :=
  MemLp F 2 (μ.prod volume) ∧
  ∀ᵐ q ∂μ.prod volume,
    BodyPlacement.Supported x (F q) (fun _ k σ =>
      ‖q.2‖ ≤ r s.1^(3/4:ℝ) ∧ ‖q.2 + Body.momentum c k‖ ≤ 0.02*r s.1 ∧
        EmissionRest.Allowed c price s initial e τ C k σ)

/-- A simple tensor in the physical symmetric sectors, including its
half density and the optional scalar wave. -/
def Placed (x : Realized c) (A : Chart s μ shape) (f : ℝ → Shape41 → ℂ)
    (F : Mat3 × Space3 → x.H.E) (v : x.H.E) : Prop :=
  BodyPlacement.Supported x v (fun _ k σ => Occupied A c k σ) ∧
  ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
    ∀ n, ∀ᵐ k ∂volume, ∀ σ τ,
      A.factor c odd n a • x.F.wave (16+scalarCount odd+n) v
        (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ σ) =
      A.profile odd a τ • (f a.energy a.shape * x.F.wave n (F (a.frame,a.momentum)) k σ)

def signed (M : Shapes A p) (d : Mesh s) (z : ScalarModel.BH.IdleLaw.Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (reverse : Bool) (ζ : ℝ) :=
  let f := EmissionRadial.slotWave M d z e j ζ
  if reverse then A.timeReverse f else f

structure Copies (price : Body.Calibration b) (initial : ℕ) (τ C : ℝ)
    (d : Mesh s) (M : Shapes A p) (IZ : Iso x.H x.H) where
  shapes : ℕ → Shapes A p
  original : shapes 0 = M
  colours : ℕ → Set Shape41
  disjoint : Pairwise (fun i j => Disjoint (colours i) (colours j))
  support : ∀ k z e j rev ζ y, signed (shapes k) d z e j rev ζ y ≠ 0 → y ∈ colours k
  complete : ∀ F, Residual x price s μ initial d.partner τ C F →
    ∀ k z e j rev, ∃ v, Placed x A (signed (shapes k) d z e j rev) F v
  step : ∀ F, Residual x price s μ initial d.partner τ C F →
    ∀ k z e j rev v, Placed x A (signed (shapes k) d z e j rev) F v →
      Placed x A (signed (shapes (k+1)) d z e j rev) F (IZ v)

variable {price : Body.Calibration b} {initial : ℕ} {τ C : ℝ}
  {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H}

def Copies.generators (D : Copies price initial τ C d M IZ) (k : ℕ) : Set x.H.E :=
  {v | ∃ F, Residual x price s μ initial d.partner τ C F ∧
    ∃ z f, EmissionRadial.InRange (D.shapes k) d z f ∧ Placed x A f F v}

end QG.Canonical.EmissionSpace
