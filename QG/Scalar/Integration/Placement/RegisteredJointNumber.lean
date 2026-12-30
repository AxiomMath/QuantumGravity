import QG.Scalar.Integration.Placement.RegisteredJointCut
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPolynomialPowers

/-! The same excess-count identity yields the separate number and
energy bounds, in the form used by the earlier principal factors.
The untouched input count enters the finite-count estimate additively. -/

noncomputable section

open MeasureTheory Set
namespace QG.Scalar.Integration.CutGrowth

open ScalarModel Boson Scattering

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {m : ℕ} {K : ℝ}

private theorem above {u : x.H.E} {s : ℝ} {N : ℕ} (hK : 0 ≤ K)
    (hE : x.F.energy.P (Iic s) u = u) (ht : ⌊K * (1 + s) ^ m⌋₊ ≤ N) :
    ExcessCount x m K (x.F.number.P (Ioi (N : ℝ)) u) := by
  rw [x.F.totalEnergy _ measurableSet_Iic] at hE
  intro n
  filter_upwards [x.F.count (Ioi (N : ℝ)) measurableSet_Ioi n u,
    x.F.particles (Prod.fst ⁻¹' Iic s) (measurable_fst measurableSet_Iic) n u] with k hn he σ hu
  rw [hE] at he
  have h : (n : ℝ) ∈ Ioi (N : ℝ) := by
    by_contra h
    rw [hn, ite_eq_right h] at hu
    exact hu rfl
  have hD : freeTotal c.hbar k ∈ Prod.fst ⁻¹' Iic s := by
    by_contra hz
    rw [ite_eq_right hz] at he
    rw [hn, ite_eq_left h, he] at hu
    exact hu rfl
  have h₀ : 0 ≤ (freeTotal c.hbar k).1 := (norm_nonneg _).trans (freeTotal_mem_cone c.quantum.le k)
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (freeTotal c.hbar k).1)
      (add_le_add_right (show (freeTotal c.hbar k).1 ≤ s from hD) 1) m) hK
  refine hb.trans_lt (lt_of_not_ge ?_)
  intro hge
  have h' : N < n := Nat.cast_lt.mp (show (N : ℝ) < n from h)
  exact h'.not_ge ((Nat.le_floor hge).trans ht)

theorem number {U : Unitary x.H x.H} {α : ℝ}
    (h : CutGrowth x.F.energy (unitaryOp U) α) (hα : α ≤ 2)
    (hm : 1 ≤ m) (hK : 0 ≤ K) (hf : ∀ v, ExcessCount x m K v → U v = v) :
    Canonical.DS.jointPowers x.F U := by
  obtain ⟨C, hC, hU⟩ := h.mono hα
  have hC₀ := zero_le_one.trans hC
  have energy (D : ℝ) (hD : 0 ≤ D) (v : x.H.E) (hv : boundedEnergy x D v) :
      boundedEnergy x (C * (1 + D)^2 - 1) (U v) := by
    have hd : 1 + D - 1 = D := by ring
    have he := hU (1+D) (le_add_of_nonneg_right hD) v (by rwa [hd])
    rw [Real.rpow_two] at he
    exact he
  have count : FittedCountSupport x U (K * C ^ m) (2*m) := by
    intro n D hD v hn hv
    refine fixed_tail U hn (Nat.cast_le.mpr (Nat.le_add_right _ _)) (hf _ ?_)
    refine above hK (energy D hD v hv) ?_
    rw [show 1 + (C * (1 + D) ^ 2 - 1) = C * (1 + D) ^ 2 by ring, mul_pow, ← pow_mul,
      ← mul_assoc]
    exact Nat.le_add_left _ _
  have h2 : 2 ≤ 2 * m := by omega
  refine (graphControl_jointPowers_of_polynomialSupport U (by omega : 1 ≤ 2*m)
    (mul_nonneg hK (pow_nonneg hC₀ m)) hC count ?_).2
  intro D hD v hv
  exact boundedEnergy_mono ((sub_le_self _ zero_le_one).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right hD) h2) hC₀))
    (energy D hD v hv)

end QG.Scalar.Integration.CutGrowth
