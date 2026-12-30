import QG.Scalar.Dynamics.Einstein.MarkedWords.ReturnPower

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Boson

namespace QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The uncovered projection removes a convergent series of retained
inputs and contracts the graph bound of the remaining column. -/
theorem response_uncovered_of_retained (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {C R₀ : ℝ} {patch : SpinShellObservable (ResponseRetainedRow → Prop)}
    {v w : x.H.E} {z : ℕ → x.H.E} {p P : ℝ}
    (hw : x.F.energy.graphBound p w P) (hz : HasSum z (v - w))
    (hs : ∀ j, ResponseRetainedInput (x := x) S C R₀ patch j (z j)) (A : ℝ) :
    x.F.energy.graphBound p (responseUncoveredVector S C R₀ patch A v) P := by
  let O := responseRetainedObservable c C R₀ patch
  let U := (O.spectral S).P (responseUncoveredHigh A)
  have hZero (j : ℕ) : U (z j) = 0 := by
    apply (O.event_zero_iff S (responseUncoveredHigh_measurable A) (z j)).mpr
    intro n
    filter_upwards [hs j n] with k hk σ hUncovered
    by_contra hNonzero
    obtain ⟨i, l, hTest⟩ := hk σ hNonzero
    exact hUncovered.2 (i, j, l) hTest
  have hProjected : U (v - w) = 0 :=
    ((hz.mapL U).congr_fun fun j => (hZero j).symm).unique hasSum_zero
  have hEq : U v = U w := sub_eq_zero.mp (by simpa only [map_sub] using hProjected)
  change x.F.energy.graphBound p (U v) P
  rw [hEq, hF]
  exact responseUncovered_graph S C R₀ patch A (by simpa only [hF] using hw)

end QG.Scalar.Fields
