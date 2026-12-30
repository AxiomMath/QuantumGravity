import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Spacetime.Restart

/-! Size and reverse-time bounds at the end of a regular wait. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open QG.Scalar.Fields (regular_restart)
open QG.Scalar.Geometry (EinsteinFlow followTakeSucc)

set_option autoImplicit false

/-- The next exact prefix lies in the entrance size range and has enough
time for the reverse wait at its actual order-six size. -/
theorem orbit_window_end {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {F : EinsteinFlow c} (he : e.flow = F.flow) {d : ℝ} (hd : d ∈ Set.Ioc 0 F.size)
    (hsize : e.small ≤ d / F.growth) (htime : e.time ≤ F.time / F.growth / 2)
    {h : History} {i : ℕ} (hh : Canonical.Regular e h) (hi : i < h.length) :
    let z := Canonical.follow e (h.take (i + 1))
    xNorm 6 z ≤ d ∧ |waitTime h i| * xNorm 6 z ≤ F.time / 2 := by
  obtain ⟨hy, δ, hδ, hStart, hWait⟩ := regular_restart e hh hi
  have hg : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hg₀ : 0 < F.growth := zero_lt_one.trans_le hg
  have hδd := hδ.2.trans hsize
  have hδF : δ ∈ Set.Ioc 0 (2 * F.size) := by
    refine ⟨hδ.1, (hδd.trans ((div_le_self hd.1.le hg).trans hd.2)).trans ?_⟩
    linarith only [F.sizes.1]
  have hTime : e.time ≤ 4 * F.time := calc
    e.time ≤ F.time / F.growth / 2 := htime
    _ ≤ F.time / F.growth := half_le_self (div_pos F.sizes.2.1 hg₀).le
    _ ≤ F.time := div_le_self F.sizes.2.1.le hg
    _ ≤ 4 * F.time := by linarith only [F.sizes.2.1]
  have hEnd := (F.solved _ hy δ hStart hδF).2 _
    (hWait.trans (div_le_div_of_nonneg_right hTime hδ.1.le))
  dsimp only
  rw [followTakeSucc e hi, Canonical.segment, he]
  refine ⟨hEnd.trans ?_, ?_⟩
  · simpa only [mul_comm F.growth δ] using (le_div_iff₀ hg₀).mp hδd
  · calc
      _ ≤ |waitTime h i| * (F.growth * δ) := mul_le_mul_of_nonneg_left hEnd (abs_nonneg _)
      _ = F.growth * (|waitTime h i| * δ) := by ac_rfl
      _ ≤ F.growth * e.time := mul_le_mul_of_nonneg_left ((le_div_iff₀ hδ.1).mp hWait) hg₀.le
      _ ≤ F.growth * (F.time / F.growth / 2) := mul_le_mul_of_nonneg_left htime hg₀.le
      _ = F.time / 2 := by rw [← mul_div_assoc, mul_div_cancel₀ _ hg₀.ne']

end QG.Scalar.Dynamics.Einstein
