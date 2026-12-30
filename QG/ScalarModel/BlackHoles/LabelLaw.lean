import QG.ScalarModel.BlackHoles.Orbit

/-! Volumes IV and V · Actual centre, flags, polarity and disintegration. The annulus is
tested before the incident conversion. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

/-- Fourier coordinates of the residual sector, in Planck lengths.
The L² closure in this definition handles arbitrary clock columns. -/
def positionWave {n : ℕ} (c : Constants) (u : Shell n → ℂ) (z : Shell n → ℂ) :=
  ∃ g : ℕ → Shell n → ℂ, (∀ i, Integrable (g i) ∧ MemLp (g i) 2 volume) ∧
    MemLp z 2 volume ∧ Tendsto (fun i => eLpNorm (g i-u) 2 volume) atTop (𝓝 0) ∧
    Tendsto (fun i => eLpNorm ((fun y => ((c.length/(2*Real.pi))^(3*n/2:ℝ):ℝ) *
      ∫ k, cis (c.length*∑ j, ⟪k j,y j⟫_ℝ)*g i k) - z) 2 volume) atTop (𝓝 0)

def medianMass (a : Inputs B) (v : x.H.E) (S : Set Space3) (m : ℝ) :=
  ∃ z : ∀ n, Spins n → Shell n → ℂ,
    (∀ n σ, positionWave c (fun k => x.F.wave n v k σ) (z n σ)) ∧
    HasSum (fun j =>
      let n := j+1
      ∑ σ : Spins n, ∑ h : Fin n → Bool,
        (∫ Q, ∫ y, if a.centre n σ h y Q ∈ S then ‖z n σ y‖^2 else 0
          ∂volume ∂a.rotations)/(2:ℝ)^n) m

def calibratedLabels (a : Inputs B) :=
  ∃ vac : Op x.H, Body.project vac ∧ (∀ v, vac v = v ↔ annulusEmpty x a.e v) ∧
    ∀ t v, ∀ j ≥ B.clock.s.floor, ∃ y, LineFibre B.clock j (blockVector B.clock j v) y ∧
      ∀ b z, (∃ k : ℤ, b = k*weight B.clock.s j ∧ 0 < b) →
        (∃ n : ℕ, z = n*B.clock.s.ζ j ∧ z ≤ 1/8) →
        ∀ E S, MeasurableSet E → MeasurableSet S →
        ∃ m : ℝ → ℝ, Integrable m ∧
          (∀ᵐ u ∂volume, medianMass a (vac (analysed B.clock B.Y.Z j b z y u)) S (m u)) ∧
          (B.Y.μ t v).real {l | selected l ∧ l.1 = j ∧ total l = b ∧ l.2.2.1 = z ∧
            shift l ∈ E ∧ centre l ∈ S} =
            ∫ u in {u | t-u ∈ E ∧ 3*Δ B.clock.s j < clockSpeed B.clock.s j*u}, m u

def mate (x : Realized c) := x.θ.boundary.symmetry.mate

structure Chart (D : Placement Y T) where
  positive : ℕ → Op x.H
  initial : ℕ → Op x.H
  summand : ∀ j, Body.project (initial j) ∧ positive j * initial j = initial j ∧
    ∀ S, MeasurableSet S → Commute (positive j) ((D.sigma j).P S)
  halves : ∀ j, Body.project (positive j) ∧ ∀ v,
    D.Q j v = positive j v + mate x (positive j (mate x v)) ∧
    D.A j (mate x v) = mate x (D.A j v)
  source : ∀ j ≥ B.clock.s.floor, ∀ v,
    initial j (lateInput f v) =
      f.binding.symm (f.placement.symm (clockSector B j v))
  signs : ∀ j, ∀ v,
    D.cosine j (mate x v) = mate x (D.cosine j v) ∧
    D.sine j (mate x v) = mate x (D.sine j v)
  diagonal : ∀ j ≥ B.clock.s.floor, ∀ t v E, MeasurableSet E →
    ((D.sigma j).law (initial j (lateInput f v))).real E =
      (B.Y.μ t v).real {l | l.1 = j ∧ (key l,t-shift l) ∈ E}

variable {D} (L : Chart D)
theorem noAddedRecord (j : ℕ) (hj : B.clock.s.floor ≤ j) (v : x.H.E)
    (h : (B.clock.join j).left.pull (bandProject B.clock.data j) (blockVector B.clock j v) = 0) :
    L.initial j (lateInput f v) = 0 := by
  rw [L.source j hj, outsideOriginal B j v h, map_zero, map_zero]

def original (j : ℕ) (t : ℝ) (a : Letters.E) (A : Occupation B) (i : Bool) (h : R ≥ A.first) :=
  L.initial j (lateInput f (actualAt A i h t a))

def arrive (A : Occupation B) (i : Bool) (h : R ≥ A.first) (δ ε : ℝ) :=
  let a := B.pair
  let e := sourceEnd a i
  let m := atExhaustion a F i
  oldEntropy a F i e < 0.8 ∧ 0.8 < 4*Real.pi*m^2 ∧
  ∀ v, ‖v‖ = 1 →
    let t := startTime B R
    let μ := B.Y.μ t (actualAt A i h t v)
    1-δ ≤ μ.real {l | selected l ∧ active R l.1 ∧ ∃ h : activeKey B (key l),
      let P := T.atKey ⟨key l,h⟩
      |opens (key l)/R^3-e| + |stopped B (key l)/R-(1-m)| +
        |mass (key l) P.initial/R-m| ≤ ε ∧
      Real.log P.orient ≤ R^2*(oldEntropy a F i e+ε)}

end IdleLaw

end BH
end QG.ScalarModel
