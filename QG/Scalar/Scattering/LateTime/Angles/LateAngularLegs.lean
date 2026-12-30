import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalLine
import QG.Scalar.Scattering.LateTime.Angles.LateRestBoost
import QG.Scalar.Scattering.Collision.Occupation.LateBlockLegs

/-! Apply the common support bound to each spin slot in the resting
kernel, before summing the boosts. A further mass power suffices for
the laboratory output even at a nearly null total. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

theorem late_angular_legs (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ (d : Data) (b : ℕ) {m l : ℕ}
      {p : Shell (2+m)} {q : Shell (2+l)}, total p = (1,0) → total q = (1,0) →
    ∀ (i : Spins (2+m)) (j : Spins (2+l)) (ϑ : Cutoff) (v : Space3) (y : ℝ),
      (momentumAt ϑ v y).1 ≤ 1 →
      lateRestCurve (ActiveBands.block d A c b (2+m) (2+l)) p q i j
        (Real.log ϑ.massUnit + y) ≠ 0 →
      ∀ a, κ * massAt ϑ y ^ 9 ≤ ‖shellAt q (massAt ϑ y) (momentumAt ϑ v y) a‖ := by
  obtain ⟨J,hJ,h⟩ := late_block_legs A c hR
  refine ⟨J/2,⟨half_pos hJ.1,(half_le_self hJ.1.le).trans hJ.2⟩,?_⟩
  intro d b m l p q hp hq i j ϑ v y hE hne a
  let M := massAt ϑ y
  have hm : 0 < M := massAt_pos ϑ y
  have hM : M ≤ 1 := by
    unfold M
    rw [← invariantMass_momentumAt ϑ v y]
    exact (mass_le_lab_energy (momentumAt ϑ v y) (momentumAt_future ϑ v y)).trans hE
  have hp' : total (M • p) = (M,0) := by
    rw [total_smul M hm.le,hp]
    simp [Prod.smul_mk]
  have hq' : total (M • q) = (M,0) := by
    rw [total_smul M hm.le,hq]
    simp [Prod.smul_mk]
  have hP : total (M • p) ∈ futureCone := by simpa [hp',futureCone] using hm
  have hM' : invariantMass (total (M • p)) = M := by rw [hp',invariantMass_rest M hm.le]
  have hN : ActiveBands.block d A c b (2+m) (2+l) (M • p) (M • q) i j ≠ 0 := by
    rw [lateRestCurve,Real.exp_add,Real.exp_log ϑ.massUnit_pos] at hne
    exact right_ne_zero_of_mul hne
  have hl := (h d b _ _ (by omega) (by omega) (M • p) (M • q) (hp'.trans hq'.symm) hP
    (by rwa [hp']) i j hN).2 a
  rw [hM'] at hl
  apply le_trans _ (late_shell_floor ϑ v y hE q a)
  calc
    _ = M/2 * (J*M^8) := by unfold M; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (half_pos hm).le

end QG.Scalar.Scattering
