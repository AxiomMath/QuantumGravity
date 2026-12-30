import QG.ScalarModel.BlackHoles.RegularEnergy

/-! The binned placement on the direct spectral graph and the two signs of physical time.
See `sp:I:eq:wholeclock` and `sp:I:eq:jointentry`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {H : ℕ → Hilbert} (B : ∀ j, Spectrum (H j)) (f : Factors x)
variable (V : ∀ j, Iso (H j) x.H) (u v : ∀ j, (H j).E)

def blockGraph (start : ℕ) :=
  Summable (fun j => ‖u j‖^2) ∧ Summable (fun j => ‖v j‖^2) ∧
    (∀ j < start, u j = 0 ∧ v j = 0) ∧
    ∀ j ≥ start, Graph (B j).operator (u j) (v j)

def damped :=
  ∑' j, ‖(B j).bounded (fun t => ↑(Real.exp (-(max 0 t)))) (u j)‖^2

def inBins (a : x.H.E) :=
  HasSum (fun j => (f.regular.trans f.particle) (V j (u j))) a

def freeBlocks (t : ℝ) (j : ℕ) := (B j).bounded (forward 1 t) (u j)

def physicalBlocks (K t : ℝ) (a : x.H.E) :=
  ∃ b, inBins f V (freeBlocks B u t) b ∧ ‖elapsed x t a-b‖^2 ≤ (K*t)^2*damped B u

def wholeClock (start : ℕ) : Prop :=
  ∃ K > (0:ℝ), ∀ u v, blockGraph B u v start → ∃ a b h,
    inBins f V u a ∧ inBins f V v b ∧ Graph x.D.energy.operator a h ∧
      ‖(c.mass)⁻¹ • h-b‖^2 ≤ K^2*damped B u ∧ ∀ t : ℝ, physicalBlocks B f V u K t a

theorem bothSigns (start : ℕ) (h : wholeClock B f V start) :
    ∃ K > (0:ℝ), ∀ u v, blockGraph B u v start → ∃ a,
      inBins f V u a ∧ a ∈ x.D.energy.operator.domain ∧
      ∀ t : ℝ, physicalBlocks B f V u K t a ∧ physicalBlocks B f V u K (-t) a := by
  obtain ⟨K, p, m⟩ := h
  refine ⟨K, p, fun u v g => ?_⟩
  obtain ⟨a, _, _, h₁, _, ⟨h₂, _⟩, _, h₃⟩ := m u v g
  exact ⟨a, h₁, h₂, fun t => ⟨h₃ t, h₃ (-t)⟩⟩

/-- Partial placements are required to be isometric on the occupied
ranges only. The inactive and remaining number components are orthogonal
to each other and to the entire active clock. -/
def splitEntry (d : Compression x J s) (enter : ℕ → x.H.E → x.H.E) :=
  let first := d.guard.rows 0
  let low := d.C.bounded (fun t => ↑(s.lowχ t))
  ∃ U : ℕ → Op x.H,
    let row := fun i v => match i with
      | 0 => low (first v)
      | i+1 => d.guard.rows (i+1) v
    (∀ i v, d.guard.Pg v = v → ‖U i (row i v)‖ = ‖row i v‖) ∧
    (∀ i j, i ≠ j → ∀ a b, ⟪U i a,U j b⟫_ℂ = 0) ∧
    (∀ i j, s.floor ≤ j → ∀ a b, ⟪U i a,V j b⟫_ℂ = 0) ∧
    ∀ v, d.guard.Pg v = v →
      ∃ a b, HasSum (fun j => enter j (first v)) a ∧ HasSum (fun i => U i (row i v)) b ∧
        f.placement v = a+b

end BH

end QG.ScalarModel
