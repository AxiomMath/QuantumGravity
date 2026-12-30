import QG.ScalarModel.BlackHoles.ScalarSample

/-! Volumes IV and V · Refine the actual amplitude records by a scalar sign-sensitive
Gaussian readout. All labels use the same end shift. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {w : Field x} {f : Factors x} {F : Barrier} {B : BH.System w f J F}
namespace Front

def redated (t : ℝ) (z : Fine) : Fine :=
  let l := z.1
  ((l.1,total l,l.2.2.1,t+shift l,centre l,l.2.2.2.2.2),z.2)

def slice (j : ℕ) (b z : ℝ) (E : Set ℝ) (S : Set Space3) : Set Fine :=
  {q | q.1.1 = j ∧ total q.1 = b ∧ q.1.2.2.1 = z ∧ shift q.1 ∈ E ∧ centre q.1 ∈ S ∧ q.2.1}

structure Read (B : BH.System w f J F) (e : ℝ) (μ : Measure Mat3) (C : Centre) where
  H : Hilbert
  L : Spectral H Fine
  enter : Between x.H H
  marginal : ∀ t v, ((L.law (enter v)).map (redated t)).map Prod.fst =
    (B.Y.μ t v).restrict {l | selected l}
  covariant : ∀ v, (L.law (enter v)).map reverse =
    L.law (enter (x.θ.boundary.symmetry.sign v))
  U : Splitter x
  probes : Probes
  vac : Op x.H
  selection : IsSelfAdjoint vac ∧ vac*vac = vac ∧ ∀ v, vac v = v ↔ annulusEmpty x e v
  zeros : ∀ v, ∀ᵐ q ∂L.law (enter v), ∀ i ≥ probes.n q.1.1, q.2.2 i = 0
  measure : ∀ v, ∀ j ≥ B.clock.s.floor,
    ∃ y, LineFibre B.clock j (blockVector B.clock j v) y ∧
      ∀ b z, (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
        (∃ n : ℕ, z = n*B.clock.s.ζ j ∧ z ≤ 1/8) →
        ∀ E S, MeasurableSet E → MeasurableSet S → ∀ t,
          (∫ q in slice j b z E S, character probes j t q.2.2 ∂L.law (enter v)) =
            ∫ u in {u | -u ∈ E ∧ 3*Δ B.clock.s j < clockSpeed B.clock.s j*u},
              cloud probes j U μ C t S (vac (analysed B.clock B.Y.Z j b z y u))

variable {e : ℝ} {μ : Measure Mat3} {C : Centre}
def distribution (r : Read B e μ C) (i : Bool) (R : ℝ) :=
  let t := startTime B R
  (r.L.law (r.enter (actual B.pair w i R t))).map (redated t)

end Front

end BH

end QG.ScalarModel
