import QG.Scalar.Integration.SlowRows.RegisteredSlowShellCoefficient
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeAnnulus
import QG.Scalar.Fields.Occupation.OccupiedCreationCoefficient

/-! Support of the actual slow shell on the Cartesian conserving plane. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich QG.Scalar.Evaporation.TerminalContractedPhase
open private weightTerm scale from QG.Boson.Dyadic
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private slow_cube_scale_pos slow_cube_width_pos from QG.Scalar.Integration.SlowRows.RegisteredSlowCubeAnnulus

set_option autoImplicit false

theorem slow_shell_support (c : Constants) (cut : ShearCut) {k : ℕ} (hk : cut.first ≤ k)
    (p : Shell 3) (a : Spins 3) (h : cubicLabCreation c cut k p a ≠ 0) (j : Fin 3) :
    p j ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k) := by
  have hz : weightTerm cut (-p) (k - cut.first) ≠ 0 := by
    intro he
    apply h
    simp [cubicLabCreation, cubicProjectSpins, cubicLabCreationRaw, cubicLabWhiteShell, he]
  have hs : scale cut (k - cut.first) = r k := by rw [scale, Nat.sub_add_cancel hk, r]
  have hf := dyadicWeightTerm_frequency hz j
  rw [hs, Pi.neg_apply, norm_neg] at hf
  have hS := slow_cube_scale_pos k
  have hW := slow_cube_width_pos k
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
  · unfold slowCubeScale slowCubeWidth
    nlinarith only [hf.1]
  · rw [← one_div]
    apply (le_div_iff₀ hS).mpr
    unfold slowCubeScale
    nlinarith only [hf.2]

theorem slow_shell_off {N : ℕ} (C : WickVertexCubeFamily N)
    {I : Finset (WickVertexShellCell N)} (t : WickVertexShellIndex I)
    (p : Shell 3) (a : Spins 3) (h : ¬ ∀ j, p j ∈ (t.1 j).val.region) (n : Fin 9 → ℕ) :
    slowShellComponent C t n p a = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (congrFun (wickVertexCubeMode_zero_off C (slowShellLabels t n j) hj) (a j))

end QG.Scalar.Integration.RegisteredSplitting
