import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCountCore
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadGateStone

/-! Transfer a sharp finite-count gate estimate from a nearby vector to
the full generator graph. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A crude finite-count comparison extends to the graph of the incident
generator. Splitting off the sharply controlled approximation then
retains its sharper error at the nearby vector. -/
theorem broad_gate_approx (c : Constants) (A B : Spectrum completedHilbert)
    (F : ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hStep : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      Graph B.operator v (F n v) ∧ finiteCount (base c) (n+1) (F n v) ∧
        ‖F n v‖ ≤ C*((n : ℝ)+1)*‖v‖)
    (G : Op completedHilbert) (hG : ‖G‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (crude : ∀ n v, finiteCount (base c) n v →
      ∃ z, Graph A.operator (G v) z ∧ ‖G (F n v)-z‖ ≤ K*‖v‖)
    {n : ℕ} {x u : completedHilbert.E} {ε M : ℝ}
    (hu : finiteCount (base c) n u) (hne : ‖u-x‖ ≤ ε) (hGu : G u = u)
    (hSharp : ∃ z, Graph A.operator u z ∧ ‖G (F n u)-z‖ ≤ M) :
    ‖G x-x‖ ≤ 2*ε ∧ ∀ v w, Graph B.operator v w →
      ∃ a, Graph A.operator (G v) a ∧ ‖G w-a‖ ≤ (M+K*ε)+K*‖v-x‖ := by
  have hDiff : ‖x-u‖ ≤ ε := by rwa [norm_sub_rev]
  constructor
  · have hResidual : G x-x = G (x-u)-(x-u) := by
      rw [map_sub, hGu]
      abel
    rw [hResidual]
    have hContract : ‖G (x-u)‖ ≤ ‖x-u‖ := by
      simpa only [one_mul] using G.le_of_opNorm_le hG (x-u)
    calc
      _ ≤ ‖G (x-u)‖+‖x-u‖ := norm_sub_le _ _
      _ ≤ ε+ε := add_le_add (hContract.trans hDiff) hDiff
      _ = 2*ε := by ring
  · intro v w hGraph
    obtain ⟨E, hCount, core⟩ := broad_count_graph_core c B F hC hStep
    obtain ⟨z, hz, hSharp'⟩ := hSharp
    have hzG : Graph A.operator (G u) z := by simpa only [hGu] using hz
    have coreCrude : ∀ y ∈ E, ∀ b, Graph B.operator y b →
        ∃ a, Graph A.operator (G y) a ∧ ‖G b-a‖ ≤ K*‖y-(0 : Op completedHilbert) y‖ := by
      intro y hy b hb
      obtain ⟨m, hyCount⟩ := (hCount y).mp hy
      rw [graphUnique hb (hStep m y hyCount).1, zero_apply, sub_zero]
      exact crude m y hyCount
    obtain ⟨a, ha, hBound⟩ := broad_gate_graph A B core G 0 hK coreCrude
      (graphSub hGraph (hStep n u hu).1)
    rw [zero_apply, sub_zero] at hBound
    have hSum : Graph A.operator (G (v-u)+G u) (a+z) :=
      graphMem.mpr (A.operator.graph.add_mem (graphMem.mp ha) (graphMem.mp hzG))
    rw [← map_add, sub_add_cancel] at hSum
    refine ⟨a+z, hSum, ?_⟩
    have hDefect : G w-(a+z) = (G (w-F n u)-a)+(G (F n u)-z) := by
      rw [map_sub]
      abel
    have hDistance : ‖v-u‖ ≤ ‖v-x‖+ε :=
      (norm_sub_le_norm_sub_add_norm_sub v x u).trans (add_le_add le_rfl hDiff)
    rw [hDefect]
    calc
      _ ≤ ‖G (w-F n u)-a‖+‖G (F n u)-z‖ := norm_add_le _ _
      _ ≤ K*‖v-u‖+M := add_le_add hBound hSharp'
      _ ≤ K*(‖v-x‖+ε)+M :=
        add_le_add (mul_le_mul_of_nonneg_left hDistance hK) le_rfl
      _ = (M+K*ε)+K*‖v-x‖ := by ring

end QG.Scalar.Dynamics.Radiation
