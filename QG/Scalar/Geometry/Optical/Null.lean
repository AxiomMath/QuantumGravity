import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The signed spherical equations in null coordinates u = t + x and v = t − x.
The scalar is differentiated with respect to areal radius on the u rays.
All fields in the transport system extend smoothly through the axis. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false

abbrev Plane := ℝ × ℝ

def chart (p : Plane) : Plane := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)

def du (f : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ f p (1,0)

def dv (f : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ f p (0,1)

/-- Signed area radius, metric coefficient in −E du dv, and scalar. -/
structure Fields where
  r : Plane → ℝ
  E : Plane → ℝ
  φ : Plane → ℝ

namespace Fields

variable (f : Fields)

def A (p : Plane) : ℝ := 2 * du f.r p

def B (p : Plane) : ℝ := -2 * dv f.r p

def k (p : Plane) : ℝ := f.E p / f.B p

def T (p : Plane) : ℝ := -2 * dv f.φ p / f.B p

def H (p : Plane) : ℝ := f.φ p + f.r p * f.T p

/-- The angular Einstein equation, the radial constraint and the wave
equation in the areal chart (u,r). The identities use the signed radius. -/
structure Equations (γ : ℝ) (p : Plane) : Prop where
  angular : dv (f.r * f.A) p = -(f.E p) / 2
  radial : dv f.k p = -(γ/8) * f.E p * f.r p * (f.T p)^2
  wave : du f.H p = -(f.k p - f.A p) * f.T p / 2

/-- The two quantities integrated from the equator together with B.
L uses a positive denominator at the axis. -/
def h : Plane → ℝ := dv f.H

def L (p : Plane) : ℝ := du f.B p / f.B p

end Fields

theorem du_hasDerivAt {f : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun u => f (u,p.2)) (du f p) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem dv_hasDerivAt {f : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v => f (p.1,v)) (dv f p) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

end QG.Scalar.Geometry.Optical
