import QG.Geometry.Hamiltonian.TaylorRecursion
import QG.Geometry.Hamiltonian.ScalarVertex
import QG.Geometry.Constraints.NewtonPotential

/-! The Newtonian normalization in the scalar recursion and in U.
All integrals here use Lebesgue measure, also at the singularity. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

theorem scalar_layer_eq (C : Chart c) (z : Label) (j : ℕ) (x : Space3) :
    -grad2 (rayPot C z j).u x = scalarLayer C z j x := by
  obtain ⟨v, h⟩ := source_recursion C z j (le_refl 5)
  exact ((poisson_coeffs C z j).1 x).trans (((h.actual (none, x)).symm).trans
    (h.truncated le_rfl (none, x)))

theorem vector_layer_eq (C : Chart c) (z : Label) (j : ℕ) :
    vectorLap (rayPot C z j).Y = vectorLayer C z j := by
  obtain ⟨v, h⟩ := source_recursion C z j (le_refl 5)
  funext i x
  exact ((poisson_coeffs C z j).2 i x).trans (((h.actual (some i, x)).symm).trans
    (h.truncated le_rfl (some i, x)))

theorem newton_layer (C : Chart c) (z : Label) (j : ℕ) (x : Space3) :
    Integrable (fun y => scalarLayer C z j y / (4 * Real.pi * ‖x - y‖)) ∧
    (rayPot C z j).u x = newton (scalarLayer C z j) x := by
  have hu := (rayPot_end C z j).scalar
  obtain ⟨_, _, _, _, hi, _⟩ := taylor_recursion C z j (le_refl 5)
  exact newton_representation hu.smooth (hu.field.limit (by decide)) hi
    (scalar_layer_eq C z j) x

theorem newton_vertex (C : Chart c) (z : Label) (x : Space3) :
    Integrable (fun y => quadraticSource z y / (4 * Real.pi * ‖x - y‖)) ∧
    vertexU C z x = newton (quadraticSource z) x := by
  have hu := (rayPot_end C z 2).scalar
  have hs : ContDiff ℝ 2 (vertexU C z) := hu.smooth.div_const _
  have hd : Falls 3 (vertexU C z) := hu.field.div_const _
  exact newton_representation hs (hd.limit (by decide))
    ((quadratic_falls C z).integrable (by decide)) (scalar_vertex C z) x

theorem newton_scale (r : ℝ) (f : Function3) (x : Space3) :
    newton (fun y => r * f y) x = r * newton f x := by
  simp only [newton, mul_div_assoc, integral_const_mul]

end QG.Geometry
