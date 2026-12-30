import QG.Scalar.Scattering.LateTime.Groups.LateRadialComparison
import QG.Scalar.Scattering.LateTime.Groups.LateRadialSymbol
import QG.Scalar.Scattering.Radial.RadialPVKernelTest

/-! Apply the comparison to the exact physical dispersion on each
log-mass fibre. The phase estimates are needed only on an enlargement
by two of the log support, even when the width tends to zero. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private continuous_momentumAt_energy_twice from QG.Scalar.Scattering.Radial.RadialNonstationary

open private compactC1_bounds from QG.Scalar.Scattering.Radial.RadialPVKernelTest

theorem late_cutoff_price (ϑ : Cutoff) :
    ∃ K ≥ (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K := by
  obtain ⟨K,hK,h⟩ := compactC1_bounds (ϑ.smooth 1) (ϑ.support.trans Ioo_subset_Icc_self)
  exact ⟨K,hK,fun r _ => h r⟩

/-- The radial comparison on the actual energy dispersion.
The variable t includes the division by the physical Planck constant. -/
theorem late_radial_physical (ϑ : Cutoff) (v : Space3) {x M K w t N m E : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hm : 0 < m) (hE : 0 < E)
    (hw : 0 < w) (hw₁ : w ≤ 1) (hN : 1 ≤ N) (ht : N^3 ≤ |t|)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hb : ∀ y ∈ Icc (x-1) (x+1), m ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E ∧
      ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M) :
    ‖(∫ r in (0 : ℝ)..1, (ϑ.value r / (Real.pi * r) : ℝ) •
        (freeRadialColumn ϑ v f t (x - w*r) - freeRadialColumn ϑ v f t (x + w*r))) -
      cis (-(t * (momentumAt ϑ v x).1)) *
        (lateRadialSymbol ϑ w t (energyJacobian ϑ v x) * f x)‖ ≤
      52 * K * M * (1+E/m^2+2*E)^3 / N := by
  let L := 1+E/m^2+2*E
  have hL : 1 ≤ L := by
    unfold L
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  let φ := fun y => (momentumAt ϑ v y).1
  have hφ := continuous_momentumAt_energy_twice ϑ v
  have hphase (y : ℝ) (hy : y ∈ Icc (x-1) (x+1)) :
      ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M ∧ 1 ≤ L * |deriv φ y| ∧ |deriv (deriv φ) y| ≤ L := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb y hy
    obtain ⟨hlo,hhi⟩ := momentumAt_energy_derivatives_on_band ϑ v hm h₁ h₂
    have hLE : E/m^2 ≤ L := by unfold L; linarith
    refine ⟨h₃,h₄,?_,hhi.trans (by unfold L; linarith [div_nonneg hE.le (sq_nonneg m)])⟩
    calc
      1 = E/m^2 * (m^2/E) := by field_simp
      _ ≤ L * |deriv φ y| := mul_le_mul hLE (hlo.trans (le_abs_self _))
        (by positivity) (zero_le_one.trans hL)
  have htime : N^3 ≤ |-t| := by rwa [abs_neg]
  have h := late_radial_comparison ϑ (x := x) hM hL hK hw hw₁ hN htime hf hφ hc hphase
  dsimp only at h
  change ‖_ - cis _ * (lateRadialSymbol ϑ w t (energyJacobian ϑ v x) * f x)‖ ≤ _
  rw [mul_left_comm (cis _)]
  simpa only [φ,neg_mul,freeRadialColumn,lateRadialSymbol,
    (hasDerivAt_momentumAt_energy ϑ v x).deriv,energyJacobian] using h

theorem late_radial_compact (ϑ : Cutoff) (v : Space3) {a b M K w t N m E : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hm : 0 < m) (hE : 0 < E)
    (hw : 0 < w) (hw₁ : w ≤ 1) (hN : 1 ≤ N) (ht : N^3 ≤ |t|)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hs : ∀ y ∉ Icc a b, f y = 0)
    (hb : ∀ y ∈ Icc (a-2) (b+2), m ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E ∧
      ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M) (x : ℝ) :
    ‖(∫ r in (0 : ℝ)..1, (ϑ.value r / (Real.pi * r) : ℝ) •
        (freeRadialColumn ϑ v f t (x - w*r) - freeRadialColumn ϑ v f t (x + w*r))) -
      cis (-(t * (momentumAt ϑ v x).1)) *
        (lateRadialSymbol ϑ w t (energyJacobian ϑ v x) * f x)‖ ≤
      (Icc (a-1) (b+1)).indicator (fun _ => 52 * K * M * (1+E/m^2+2*E)^3 / N) x := by
  by_cases hx : x ∈ Icc (a-1) (b+1)
  · rw [indicator_of_mem hx]
    exact late_radial_physical ϑ v hM hK hm hE hw hw₁ hN ht hf hc
      (fun y hy => hb y ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩)
  have hz (y : ℝ) (hy : y ∈ Icc (x-1) (x+1)) : f y = 0 :=
    hs y (fun h => hx ⟨by linarith [h.1,hy.2],by linarith [h.2,hy.1]⟩)
  have hzero (r : ℝ) (hr : r ∈ uIcc 0 1) :
      (ϑ.value r / (Real.pi * r) : ℝ) •
        (freeRadialColumn ϑ v f t (x - w*r) - freeRadialColumn ϑ v f t (x + w*r)) = 0 := by
    rw [uIcc_of_le zero_le_one] at hr
    have hle := (mul_le_of_le_one_left hr.1 hw₁).trans hr.2
    have hge := mul_nonneg hw.le hr.1
    rw [freeRadialColumn,freeRadialColumn,hz (x-w*r) ⟨by linarith,by linarith⟩,
      hz (x+w*r) ⟨by linarith,by linarith⟩,mul_zero,mul_zero,sub_zero,smul_zero]
  rw [indicator_of_notMem hx,hz x ⟨by linarith,by linarith⟩,
    intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun r hr => hzero r hr)]
  simp

end QG.Scalar.Scattering
