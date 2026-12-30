import QG.Scalar.BlackHoles.Binding.Vacancies.BindingStripCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph

/-! A single fixed head from the depth-zero copies of every refined bin. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators

namespace QG.Scalar.Binding.BindingHeadCopies

open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
open private index_injective from QG.Scalar.BlackHoles.Binding.Vacancies.BindingStripCopies

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j)
  {V : ∀ a : BindingHeadBins.Index, BindingHeadBins.component G a →ₗᵢ[ℂ] x.H.E}
  (orthogonal : OrthogonalFamily ℂ (fun a => BindingHeadBins.component G a) V)

/-- The fixed head with the given depth-zero refined-bin copies. -/
abbrev head : Op x.H := BindingHeadBins.assemble G orthogonal

/-- The head is isometric on the fixed range and vanishes on its orthogonal complement. -/
theorem head_laws : head G orthogonal * G.fixed = head G orthogonal ∧
    (head G orthogonal).adjoint * head G orthogonal = G.fixed :=
  BindingCompletion.head_laws G.fixed (head G orthogonal) (fixedProjection G)
    (BindingHeadBins.norm_assemble G orthogonal)

include orthogonal in
/-- Global orthogonality restricts to the refined bins of each assigned strip. -/
theorem stripOrthogonal (m i : ℕ) : OrthogonalFamily ℂ (fun k => ↥(BindingStripCopies.bin G m i k))
    (fun k => V (m, ⟨i, k⟩)) :=
  orthogonal.comp (index_injective m i)

/-- The global head and the finite strip copy agree on the actual strip range. -/
theorem head_apply_strip (m i : ℕ) (u : BindingStripCopies.strip G m i) :
    head G orthogonal u.val = BindingStripCopies.assemble G m i (stripOrthogonal G orthogonal m i) u := by
  calc
    _ = ∑ k, head G orthogonal (BindingStripCopies.binVector G m i k u.val).val := by
      rw [← map_sum, BindingStripCopies.sum_binVector]
    _ = ∑ k, V (m, ⟨i, k⟩) (BindingStripCopies.binVector G m i k u.val) :=
      Finset.sum_congr rfl fun k _ => BindingHeadBins.assemble_component G orthogonal (m, ⟨i, k⟩) _
    _ = _ := (BindingStripCopies.assemble_apply G m i (stripOrthogonal G orthogonal m i) u).symm

/-- The fixed head preserves the exact ordinary-energy event of each refined bin. -/
theorem exactBinSupport
    (support : ∀ a u, x.F.energy.P ((fun e : ℝ => e / c.mass) ⁻¹' BindingHeadBins.window a.2)
      (V a u) = V a u) : BindingCompletionGraph.ExactBinSupport G (head G orthogonal) := by
  intro a u
  rw [BindingHeadBins.assemble_component G orthogonal a u]
  exact support a u

/-- The framed insertion energy event gives exactly the event used by the graph bound. -/
theorem exactBinSupport_of_insertion
    (support : ∀ a u, x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹'
      BindingHeadBins.window a.2) (V a u) = V a u) :
    BindingCompletionGraph.ExactBinSupport G (head G orthogonal) := by
  apply exactBinSupport G orthogonal
  simpa only [funext (BindingCompletionGraph.insertion_energy_eq c)] using support

/-- The head intertwines a continuous additive destination action whenever the
source action commutes with the actual component projections and the copies carry
its restrictions. This applies to conjugate-linear mates. -/
theorem head_intertwines (R : x.H.E → x.H.E) (T : x.H.E →+ x.H.E) (hT : Continuous T)
    (Rbin : ∀ a : BindingHeadBins.Index, BindingHeadBins.component G a → BindingHeadBins.component G a)
    (commutes : ∀ a, Function.Commute (BindingHeadBins.projection G a) R)
    (restricts : ∀ a u, (Rbin a u).val = R u.val)
    (intertwines : ∀ a u, T (V a u) = V a (Rbin a u)) (v : x.H.E) :
    T (head G orthogonal v) = head G orthogonal (R v) := by
  refine ((BindingHeadBins.sum_assemble G orthogonal v).map T hT).unique
    ((BindingHeadBins.sum_assemble G orthogonal (R v)).congr_fun fun a => ?_)
  change T (V a (BindingHeadBins.coordinates G v a)) = V a (BindingHeadBins.coordinates G (R v) a)
  rw [intertwines]
  apply congrArg (V a)
  apply Subtype.ext
  rw [restricts, BindingHeadBins.coordinates_apply, BindingHeadBins.coordinates_apply, commutes a v]

end QG.Scalar.Binding.BindingHeadCopies
