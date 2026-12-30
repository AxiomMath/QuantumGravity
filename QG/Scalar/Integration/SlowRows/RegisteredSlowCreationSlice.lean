import QG.Scalar.Integration.SlowRows.RegisteredSlowShellDecay
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeContact
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactSeries

/-! The unprojected raising row between two sharp annular counts.
The creation phase multiplies the corrected integral before the sum. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
  {I : Finset (WickVertexShellCell N)}

def slowShellTerm (k M : ℕ) (u v : completedHilbert.E)
    (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) : ℂ :=
  slowShellCoefficient C c cut k t n * slowCubeForm c C (slowShellLabels t n) k M u v

/-- The sharp block has a fixed price for every total count restriction.
At each restriction the matrix element is the absolutely convergent
series of the physical translated integrals. -/
theorem slow_creation_slice {k : ℕ} (hk : 2 ≤ r k)
    (hI : ∀ v ∈ I, ∃ x ∈ v.region, x ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k))
    (hZ : ∀ t : WickVertexShellIndex I, Summable fun n => ‖slowShellCoefficient C c cut k t n‖)
    (M : ℕ) :
    let P (m : ℕ) := (slowAnnularCount c (slowCubeLo c) (slowCubeHi c) k).P {(m : ℝ)}
    let Z := ∑ t : WickVertexShellIndex I, ∑' n, ‖slowShellCoefficient C c cut k t n‖
    ∃ T : Op completedHilbert, T ∈ slowActions c ∧ P (M+3) * T * P M = T ∧
      ‖T‖ ≤ Z * (3 * slowCubePrice N k M) ∧
      ∀ d u v,
        let F := slowShellTerm C c cut (I := I) k M u (particleCut completedSectors d v)
        (∀ t, Summable fun n => ‖F t n‖) ∧
        ⟪u, T (particleCut completedSectors d v)⟫_ℂ = ∑ t, ∑' n, F t n := by
  intro P Z
  let z := slowShellCoefficient C c cut (I := I) k
  choose Y hY using fun (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) =>
    slow_cube_contact c C (slowShellLabels t n) hk (fun j => hI _ (t.1 j).property) M
  obtain ⟨hSum, hAct, hPrice, hCut, hRead⟩ := slow_contact_series c (P (M+3)) (P M)
    z hZ (3 * slowCubePrice N k M) Y
    (fun t n => ⟨(hY t n).1, (hY t n).2.1, (hY t n).2.2.1⟩)
  refine ⟨_, hAct, hCut, hPrice, ?_⟩
  intro d u v F
  let w := particleCut completedSectors d v
  have he (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) :
      F t n = z t n * ⟪u, Y t n w⟫_ℂ :=
    congrArg (z t n * ·) ((hY t n).2.2.2 d u v).symm
  refine ⟨fun t => ?_, (hRead u w).trans (Finset.sum_congr rfl fun t _ =>
    tsum_congr fun n => (he t n).symm)⟩
  have hBound (n : Fin 9 → ℕ) : ‖F t n‖ ≤ ‖u‖ * (‖z t n • Y t n‖ * ‖w‖) := by
    rw [he, ← inner_smul_right, ← smul_apply]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((z t n • Y t n).le_opNorm w) (norm_nonneg _))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
    (((hSum t).mul_right ‖w‖).mul_left ‖u‖)

end QG.Scalar.Integration.RegisteredSplitting
