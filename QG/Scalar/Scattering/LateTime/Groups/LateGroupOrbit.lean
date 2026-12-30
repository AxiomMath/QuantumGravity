import QG.Scalar.Scattering.LateTime.Groups.LateGroupMove

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
variable {m : ℕ}

set_option maxHeartbeats 500000 in
theorem late_group_move_line (c : Constants) (ϑ : Cutoff) (v : Space3) {q : Shell m}
    (hq : total q = (1,0)) (y u : ℝ) :
    let p := fun x => c.hbar⁻¹ • shellAt q (massAt ϑ x) (momentumAt ϑ v x)
    lateGroupMove c (Real.exp u) (p y) = p (y+u) := by
  intro p
  have he : massAt ϑ (y+u) = Real.exp u * massAt ϑ y := by
    rw [massAt,massAt,Real.exp_add]
    ring
  have hs := restShape_shellAt q hq (momentumAt ϑ v y) (momentumAt_future ϑ v y)
  rw [invariantMass_momentumAt] at hs
  have hP : lateGroupFour (Real.exp u) (momentumAt ϑ v y) = momentumAt ϑ v (y+u) := by
    rw [lateGroupFour,invariantMass_momentumAt,← he]
    rfl
  have hp : c.hbar • p y = shellAt q (massAt ϑ y) (momentumAt ϑ v y) :=
    smul_inv_smul₀ c.quantum.ne' (shellAt q (massAt ϑ y) (momentumAt ϑ v y))
  dsimp only [lateGroupMove]
  rw [hp,total_shellAt_momentumAt ϑ q hq,hs,hP,invariantMass_momentumAt,← he]

end QG.Scalar.Scattering
