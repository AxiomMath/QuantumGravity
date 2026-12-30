import QG.Approximation.GramKernels.Simulation

/-! Use the lists chosen at the actual two dynamics, including their original samples and spectral lines. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson

open QG.Witness

variable {c : Constants} {m : Identification completedHilbert} {k : ℕ}

theorem free_simulates (c : Constants) (P : WeightedAxes)
    (j : ℕ) (d : Levels k) (v : Fin k → completedHilbert.E) :
    let D := (Boson.continuum c).D
    Orthonormal ℂ v → (∀ i, v i ∈ admissible D completedSectors (d.sign i)) →
      Simulates c P (current D) (free_matrices c).choose j d v := by
  obtain ⟨_,a,_⟩ := (free_matrices c).choose_spec
  exact simulates (C := Boson.continuum c) P a (Boson.actions c)
    (free_growth c) (Boson.parity c) j d v

theorem prescribed_simulates (h : MapLaws (elementaryBoundary c) m) (P : WeightedAxes)
    (j : ℕ) (d : Levels k) (v : Fin k → completedHilbert.E) :
    let D := h.onCut.dynamics
    Orthonormal ℂ v → (∀ i, v i ∈ admissible D completedSectors (d.sign i)) →
      Simulates c P (current D) (prescribed_matrices h).choose j d v := by
  obtain ⟨_,a,_⟩ := (prescribed_matrices h).choose_spec
  exact simulates (C := h.onCut.continuum (Boson.cutPowerCore c)) P a
    (prescribedActions h.onCut) (prescribed_growth h.onCut) (prescribedParity h.onCut) j d v

theorem free_prepares (c : Constants) (P : WeightedAxes) :
    Prepares c P (Boson.values c) (free_matrices c).choose.samples := by
  obtain ⟨_,a,_⟩ := (free_matrices c).choose_spec
  exact prepare_priced (C := Boson.continuum c) P a (Boson.actions c)
    (free_growth c) (Boson.parity c) (Boson.runs c)

theorem prescribed_prepares (h : MapLaws (elementaryBoundary c) m) (P : WeightedAxes) :
    Prepares c P (prescribedActions h.onCut).values (prescribed_matrices h).choose.samples := by
  obtain ⟨_,a,_⟩ := (prescribed_matrices h).choose_spec
  exact prepare_priced (C := h.onCut.continuum (Boson.cutPowerCore c)) P a
    (prescribedActions h.onCut) (prescribed_growth h.onCut) (prescribedParity h.onCut)
    (prescribedActions h.onCut).runs

end QG.Approximation
