import QG.Scalar.Scattering.LateTime.Groups.LatePassMap
import QG.Scalar.Scattering.LateTime.Waves.LateManyTrim

/-! The gated Cartesian column and its adjoint preserve the late profile families. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lowerClock_rawColumn LowerClockCartesianL2
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private latePassMap_small from QG.Scalar.Scattering.LateTime.Groups.LatePassMap
open private lateMany_mul_pow from QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

def lateGroupRaw {c : Constants} (x : Realized c) (ϑ : Cutoff) (B : ℝ)
    (N m n : ℕ) (a : Spins n) (i : Spins (2+m)) :
    x.H.E →L[ℂ] LowerClockCartesianL2 m n :=
  (lowerClock_rawColumn ϑ m n a i).comp (Canonical.LowerClock.cut x B N)

private theorem lateGroupRaw_energy (c : Constants) (m n : ℕ) {F B : ℝ}
    (hF : 0 < F) (hB : 0 < B) :
    ∃ E > (0 : ℝ), E ≤ F ∧ E < B ∧
      E ≤ c.mass * Real.exp (-(((2+m+n : ℕ) : ℝ)^2)) := by
  let A := c.mass * Real.exp (-(((2+m+n : ℕ) : ℝ)^2))
  have hA : 0 < A := mul_pos (planck_pos c) (Real.exp_pos _)
  refine ⟨min F (min (B/2) A), lt_min hF (lt_min (by positivity) hA),
    min_le_left _ _, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
  exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)

theorem late_group_raw_pass {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {B : ℝ} (hB : 0 < B) {N m n : ℕ} (hN : 2+m+n ≤ N)
    (a : Spins n) (i : Spins (2+m)) :
    LatePass (LateManyWave x N) (LateGroupSum c m n)
      (fun _ : Unit => lateGroupRaw x ϑ B N m n a i) := by
  refine ⟨⟨_, norm_nonneg _, fun _ => le_rfl⟩, ?_⟩
  intro F hF
  obtain ⟨E, hE, hEF, hEB, hcap⟩ := lateGroupRaw_energy c m n hF hB
  refine ⟨E, hE, fun p k => ⟨p, fun b => ⟨b, fun _ _ => ?_⟩⟩⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
  intro t _ _ u hu
  refine ⟨lateGroupRaw x ϑ B N m n a i u, ?_, ?_⟩
  · simpa only [sub_self, norm_zero] using pow_nonneg hs.1.le k
  have hD : 0 ≤ (s^p)⁻¹ := inv_nonneg.mpr (pow_nonneg hs.1.le _)
  have hL : 0 ≤ |t| * s^b := mul_nonneg (abs_nonneg _) (pow_nonneg hs.1.le _)
  have hv := LateGroupSum.raw hu ϑ a i hEB hcap hN hD hL
  exact (LateGroupSum.linear c m n).mono hv hEF le_rfl le_rfl

/-- Trim each mode at scale `s^(p+k+1)` before summing the returned profiles. -/
theorem late_group_return_pass {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {B : ℝ} (hB : 0 < B) {N m n : ℕ} (hN : 2+m+n ≤ N)
    (a : Spins n) (i : Spins (2+m)) :
    LatePass (LateGroupSum c m n) (LateManyWave x N)
      (fun _ : Unit => (lateGroupRaw x ϑ B N m n a i).adjoint) := by
  apply LatePass.ofGroupModes _ (late_many_linear x N)
  obtain ⟨C, hC, htrim⟩ := late_many_trim c m n
  refine ⟨⟨_, norm_nonneg _, fun _ => le_rfl⟩, ?_⟩
  intro F hF
  obtain ⟨E, hE, hEF, hEB, hcap⟩ := lateGroupRaw_energy c m n hF hB
  refine ⟨E, hE, ?_⟩
  intro p k
  let d := p+k+1
  refine ⟨p, ?_⟩
  intro b
  let r := b+d*4+1
  refine ⟨p+r, ?_⟩
  intro H hH
  filter_upwards [latePassMap_small (2*C) (mul_nonneg (by norm_num) hC)] with s hs
  intro t ht _ z hz
  have hε : s^d ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos hs.1 _, pow_le_one₀ hs.1.le hs.2.1⟩
  have hD : 0 ≤ (s^p)⁻¹ := inv_nonneg.mpr (pow_nonneg hs.1.le _)
  have hL : 0 ≤ |t| * s^(p+r) := mul_nonneg (abs_nonneg _) (pow_nonneg hs.1.le _)
  obtain ⟨π, hπ, f, hf, he⟩ := hz
  have hSupport (y : Shell n × Shell (2+m)) (hy : f y ≠ 0) :
      ‖Fin.append y.2 y.1‖ ≤ 1 ∧ (freeTotal c.hbar (Fin.append y.2 y.1)).1 ≤ E :=
    ⟨(late_group_label_norm y).trans_le (hf.support y hy).1, (hf.support y hy).2⟩
  obtain ⟨v, hv, hvWave⟩ :=
    htrim ϑ a i hε hD hL hEB hcap hN hN π hπ f z he hSupport hf.size hf.lip
  have hTwo : C ≤ 2*C := by
    rw [two_mul]
    exact le_add_of_nonneg_right hC
  have hSmall : C*s ≤ 1 := (mul_le_mul_of_nonneg_right hTwo hs.1.le).trans hs.2.2
  refine ⟨v, ?_, hvWave.mono hEF le_rfl ?_⟩
  · rw [lateGroupRaw, adjoint_comp, comp_apply]
    refine hv.trans ?_
    calc
      _ = C*s^(k+1) := by
        dsimp only [d]
        rw [show p+k+1 = p+(k+1) by omega, pow_add, mul_assoc C,
          ← mul_assoc ((s^p)⁻¹), inv_mul_cancel₀ (pow_pos hs.1 p).ne', one_mul]
      _ ≤ _ := lateMany_mul_pow hs.1.le hSmall k
  · have hSize : (s^p)⁻¹ ≤ |t| * s^r := by
      rw [ht, ← div_eq_inv_mul, ← one_div]
      apply (div_le_div_iff₀ (pow_pos hs.1 p) (pow_pos hs.1 H)).mpr
      rw [one_mul, ← pow_add, add_comm r p]
      exact pow_le_pow_of_le_one hs.1.le hs.2.1 hH
    have hVar : |t| * s^(p+r) ≤ |t| * s^r := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs.1.le hs.2.1 (by omega)) (abs_nonneg _)
    apply (div_le_iff₀ (pow_pos hε.1 4)).mpr
    calc
      _ ≤ C*(|t| * s^r + |t| * s^r) :=
        mul_le_mul_of_nonneg_left (add_le_add hSize hVar) hC
      _ = (|t| * ((2*C)*s^(b+1))) * (s^d)^4 := by
        dsimp only [r]
        rw [← pow_mul, show b+d*4+1 = (b+1)+d*4 by omega, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lateMany_mul_pow hs.1.le hs.2.2 b) (abs_nonneg _))
        (pow_nonneg hε.1.le _)

end QG.Scalar.Scattering
