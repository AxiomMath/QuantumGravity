import QG.Scalar.Laboratory.Newton.Flow.NewtonLowShell
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowLow

/-! The low-frequency estimate for the physical finite Hamiltonian.
Only the installed trial bounds and diverging reserve and width enter. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- One positive cap works for all admissible lists, both signs of
the Newton experiment and every inverse-frequency allowance. -/
theorem newton_gradient_shell (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀),
      TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass) →
      P.controls → a ≤ a₀ → Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      NewtonGradientShell d P := by
  obtain ⟨r,M,hr,hM,rows⟩ := newton_row_low c
  obtain ⟨a₀,ha₀,cap⟩ := newton_energy_cap c hr hM zero_lt_one
  refine ⟨a₀,ha₀,?_⟩
  intro x U a C₀ m b ℓ d A P G hP ha hb hℓ
  obtain ⟨_,_,_,ht,hV,hBudget,_⟩ := cap ⟨A.a_pos,ha⟩ P hP
  exact newton_gradient_shell_of_low d P G (rows d P ht hV hBudget hb hℓ)

end QG.Scalar.Laboratory
