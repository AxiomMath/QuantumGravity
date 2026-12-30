import QG.Scalar.Scattering.Shifts.HardShiftNull

/-! Both exact hard shifts stay in the reducing lower energy interval.
The two active energies differ by at most five halves of the physical
marked radius, uniformly in both smoothing variables. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

theorem hardShiftMask_radius_le (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) :
    radius k ≤ energy k / 256 := by
  have hP := future_total_of_massShell hk
  have he : 0 < energy k := (norm_nonneg _).trans_lt hP
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hv : arguments k ∈ positiveWindow := ⟨he, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  obtain ⟨heB, _, _, hr⟩ := hardShiftMask_support c hB ⟨subset_tsupport _ hm, hv⟩
  change energy k < B / 2 at heB
  have hs : scale c k ≤ 1/4 := (div_le_iff₀ hc).mpr (by linarith only [heB, hsmall])
  have hs₀ : 0 ≤ scale c k := div_nonneg he.le hc.le
  have hs' : scale c k ^ 4 ≤ (1/4 : ℝ)^4 := pow_le_pow_left₀ hs₀ hs _
  change radius k / energy k ≤ scale c k ^ 4 at hr
  rw [div_eq_inv_mul]
  apply (div_le_iff₀ he).mp
  exact hr.trans (hs'.trans_eq (by norm_num))

theorem hardShiftMask_incomingBand (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (i : Fin 2) {b : ℝ} (hb : |b| < 1/2)
    (n : Angle) :
    (total (incoming c k i b n)).1 ∈ Ioo 0 (B/2) ∧
      (total (incoming c k i b n)).2 = (total k).2 ∧
      (total (incoming c k i b n)).1 ∈ Icc (energy k / 2) (2 * energy k) := by
  have hP := future_total_of_massShell hk
  have he : 0 < energy k := (norm_nonneg _).trans_lt hP
  have hv : arguments k ∈ positiveWindow := ⟨he, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  have heB := (hardShiftMask_closedBounds c hB hv (subset_tsupport _ hm)).1
  change energy k ≤ 3 * B / 8 at heB
  have hf := (hardShiftMask_geometry c hB hsmall k hk hm).2.2 i b hb
  have hr := hardShiftMask_radius_le c hB hsmall hk hm
  have hd := abs_le.mp (hardShift_energy_displacement c k i hb.le)
  rw [hardShift_incoming_total c k i b n hf]
  exact ⟨⟨hf.1, by linarith only [hd.2, hr, heB, hB]⟩, rfl,
    ⟨by linarith only [hd.1, hr, he], by linarith only [hd.2, hr, he]⟩⟩

end QG.Scalar.Scattering
