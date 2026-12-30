import QG.Cosmology.Model.TransportFrame

/-! Volume VI · Single solve on the sum, clock, tangent and endpoint conventions. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

def directional (z : ℝ → Amp) (v : Amp) : Prop :=
  L2Limit (𝓝[≠] (0 : ℝ)) (fun r => r⁻¹ • (z r - z 0)) v

structure Plane where
  e : Chart
  ε : ℝ
  launch : Data → Amp
  path : Amp → ℝ → Amp
  velocity : Amp → ℝ → Amp
  tangent : Amp → ℝ → Tangent

variable (p : Plane)

def traj (d : Data) := p.path (p.launch d)
def clock (y : Space3) (u : ℝ) (v : Amp) := rate (Q p.e u v) (solved p.e u v) y
def proper (y : Space3) (d : Data) (t : ℝ) :=
  ∫ r in start..t, clock p y (date r) (traj p d (date r))

def geometry (u : ℝ) (v : Amp) (y : Space3) : Mat3 × ℝ × (Axis → ℝ) × ℝ :=
  let aux := solved p.e u v
  (deviation (Q p.e u v) aux y, (aux.lapse y - 1)/(1-u)^2,
    (fun i => aux.V i y/(1-u)), (clock p y u v - 1)/(1-u)^2)

def extendsRow (q : ℝ → Row) : Prop :=
  ∀ i y, ∃ b, Tendsto (fun t => q t i y) (𝓝[<] 1) (𝓝 b)

def coordinateFlow (f : Amp) : Prop :=
  let z := p.path f
  z (date start) =ᵐ[volume] f ∧ solution p.e z ∧
  L2Limit (𝓝[<] 1) z (z 1) ∧ extendsRow (fun u => B p.e u (z u)) ∧
  extendsRow (fun u => Pscaled p.e u (z u)) ∧ extendsRow (fun u => Q p.e u (z u)) ∧
  (∀ u ∈ future, u < 1 →
    directional (fun r => z (u+r)) (p.velocity f u)) ∧
  L2Limit (𝓝[<] 1) (p.velocity f) (p.velocity f 1)

def planar : Prop :=
  0 < p.ε ∧ p.launch 0 = 0 ∧
  (∀ u ∈ future, p.path 0 u = 0) ∧
  (∃ C > (0 : ℝ), ∀ d, Launch p.ε d →
    let v := p.launch d
    let s := date start
    coordinateFlow p v ∧ Q p.e s v = d.1 ∧ Pscaled p.e s v = x start • d.2 ∧
    (∀ t ≥ start, ∀ y, 0 < clock p y (date t) (p.path v (date t)) ∧
      |clock p y (date t) (p.path v (date t)) - 1| ≤ C * (size 96 d)^2 * (x t)^2) ∧
    ∀ h, Annular h →
      (∀ᶠ r : ℝ in 𝓝 0, coordinateFlow p (v + r • h)) ∧
      ∀ u ∈ future,
        directional (fun r : ℝ => p.path (v + r • h) u) ((p.tangent v u).direct h))

theorem zeroLaunch {ε : ℝ} (h : 0 ≤ ε) : Launch ε 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨0, ?_⟩, ?_⟩
  · exact fun _ _ => contDiff_const
  · exact fun _ _ => contDiff_const
  · simp [reduced, matrix, partialD, Matrix.trace]
  · simp [reduced, matrix, partialD, Matrix.trace]
  · simp
  · simp
  · have zero : ∀ r, spatialDerivative 0 r = 0 := by
      intro r
      induction r with
      | nil => rfl
      | cons i r ih =>
        change partialD (spatialDerivative 0 r) i = 0
        simp [ih, partialD, funext_iff]
    simpa [size, sob, zero] using h

end DS

end QG.ScalarModel
