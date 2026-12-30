import QG.Scalar.Integration.LocalTests.RegisteredRawColours

/-! The colour installation depends on the schedule through the narrow
gates at active subtraction rows. -/

noncomputable section

open Set
open scoped BigOperators

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Scattering
open Scattering.RadialRegistration (base)
open RegisteredConversionWindow (narrow)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

section SingleColour

variable {c : Constants} {s s' : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near middle T : ℕ → Op completedHilbert}
    {C B : ℝ} {I : Set ℝ}

private theorem GraphReadback.of_gates {G : Spectrum completedHilbert}
    (h : GraphReadback c s G I visible first stage K near middle T)
    (same : ∀ j ≥ first, narrow c s j = narrow c s' j) :
    GraphReadback c s' G I visible first stage K near middle T := by
  intro d n v hE hN
  let P : Op completedHilbert := (base c).F.energy.P I
  let w := P v
  have hTerms :
      (fun j => if first ≤ j then subtractedTerm c s visible stage near middle T j w else 0) =
      (fun j => if first ≤ j then subtractedTerm c s' visible stage near middle T j w else 0) := by
    funext j
    split_ifs with hj
    · unfold subtractedTerm
      rw [same j hj]
    · rfl
  have hOutput := congrArg (fun f : ℕ → completedHilbert.E =>
    P ((∑' j, if visible ≤ j then commonTerm c visible stage K n j w else 0) +
      ∑' j, f j)) hTerms
  exact (congrArg (Graph G.operator v) hOutput).mp (h d n v hE hN)

private theorem matrix_eq_of_gates (same : ∀ j ≥ first, narrow c s j = narrow c s' j) (d : ℝ) :
    matrix c s visible first stage K near T I d = matrix c s' visible first stage K near T I d := by
  have hSum :
      (∑ j ∈ subtractedIndices c first d, polarized c s j (interior c visible stage near T j)) =
      (∑ j ∈ subtractedIndices c first d, polarized c s' j (interior c visible stage near T j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold polarized
    rw [same j (Finset.mem_Ico.mp hj).1]
  funext n
  simp only [matrix, hSum]

/-- Keep the generator, group and cutoff while changing the schedule in the
two readbacks. -/
private def Interval.of_gates (g : Interval c s visible first stage K near T C I)
    (same : ∀ j ≥ first, narrow c s j = narrow c s' j) :
    Interval c s' visible first stage K near T C I where
  generator := g.generator
  flow := g.flow
  stone := g.stone
  core := g.core
  series := g.series.of_gates same
  step := g.step
  kernels := g.kernels
  motion := g.motion
  cutoffs := by
    obtain ⟨d, hd, hAct⟩ := g.cutoffs
    have hMatrix : matrix c s visible first stage K near T I d =
        matrix c s' visible first stage K near T I d := matrix_eq_of_gates same d
    exact ⟨d, hd, hMatrix ▸ hAct⟩

private def Blocks.of_gates (D : Blocks c s visible first stage K near T C B)
    (same : ∀ j ≥ first, narrow c s j = narrow c s' j) :
    Blocks c s' visible first stage K near T C B where
  slab j := (D.slab j).of_gates same
  full j := (D.full j).of_gates same
  left j := (D.left j).of_gates same
  right j := (D.right j).of_gates same

private theorem Installed.of_gates {U : Unitary completedHilbert completedHilbert}
    (h : Installed c s visible first stage K near T C B U)
    (same : ∀ j ≥ first, narrow c s j = narrow c s' j) :
    Installed c s' visible first stage K near T C B U := by
  obtain ⟨D, G, F, X, hG, hU, hSlab, hOff, hOn⟩ := h
  exact ⟨D.of_gates same, G, F, X, hG, hU, hSlab, hOff, hOn⟩

end SingleColour

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {U : Unitary completedHilbert completedHilbert}

/-- Agreement from the first subtraction row preserves the installed
ordered colours and their signed actions on the original rows. -/
theorem FromRows.of_gates (h : FromRows c s visible first stage K A near T C B U)
    {s' : Schedule} (same : ∀ j ≥ first, narrow c s j = narrow c s' j) :
    FromRows c s' visible first stage K A near T C B U := by
  obtain ⟨U₀, U₁, hU, h₀, h₁⟩ := h.ordered
  exact ⟨⟨U₀, U₁, hU, h₀.of_gates same, h₁.of_gates same⟩, h.read, h.bands, h.joint, h.action⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
