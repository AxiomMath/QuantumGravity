import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.LowerClock.LiftIntegrability
import Mathlib.Data.Nat.Choose.Sum

/-! Gaussian lab-energy caps at each spectator count. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private total_le_freeTotal_append from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {c : Constants} {x : Realized c}

/-- Both the global lab threshold and the first allowed count at a
fixed spectator number bound the energy of the active variables. -/
def gateActiveCap (c : Constants) (B : ℝ) (n : ℕ) : ℝ :=
  min B (c.mass * Real.exp (-(((n : ℝ) + 2) ^ 2)))

theorem gateActiveCap_pos {B : ℝ} (hB : 0 < B) (n : ℕ) :
    0 < gateActiveCap c B n :=
  lt_min hB (mul_pos (planck_pos c) (Real.exp_pos _))

theorem gateActiveCap_le {B : ℝ} (n : ℕ) : gateActiveCap c B n ≤ B := min_le_left _ _

/-- For the fixed count participating in a lifted kernel, the untransformed
Cartesian column of the canonical cut vanishes above its active cap. -/
theorem cut_append_activeEnergy_support {r n : ℕ} (hr : 2 ≤ r) (B : ℝ) (N : ℕ)
    (u : x.H.E) (i : Spins (r+n)) :
    ∀ᵐ z : Shell n × Shell r ∂(volume : Measure (Shell n)).prod volume,
      gateActiveCap c B n < (total z.2).1 →
        x.F.wave (r+n) (LowerClock.cut x B N u) (Fin.append (c.hbar⁻¹ • z.2) z.1) i = 0 := by
  classical
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')
  have hscale' := QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving hscale
  have hmap := ((fin_append_volume_preserving (V := Space3) r n).comp hswap).quasiMeasurePreserving.comp hscale'
  filter_upwards [hmap.ae (LowerClock.cut_wave x B N (r+n) u)] with z hz hD
  let k := Fin.append (c.hbar⁻¹ • z.2) z.1
  let E := (freeTotal c.hbar k).1
  change x.F.wave (r+n) (LowerClock.cut x B N u) k =
    (if r+n ∈ Finset.Icc 2 N ∧ E ∈ LowerClock.energySlice c B (r+n) then
      x.F.wave (r+n) u k else 0) at hz
  have hn : 0 < r+n := by omega
  have hcap (h : E ∈ LowerClock.energySlice c B (r+n)) : E ≤ gateActiveCap c B n := by
    rw [LowerClock.energySlice_eq (c := c) B _ hn] at h
    have hpow : ((n : ℝ) + 2)^2 ≤ ((r+n : ℕ) : ℝ)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast
      linarith
    exact le_min h.1.2.le
      (h.2.trans (mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg hpow)) (planck_pos c).le))
  have he : E ∉ LowerClock.energySlice c B (r+n) := fun h =>
    not_lt_of_ge ((total_le_freeTotal_append z.2 z.1).trans (hcap h)) hD
  rw [hz, ite_eq_right (fun h => he h.2)]
  rfl

private theorem coefficient_eq_choose (r s n : ℕ) :
    RadialForms.coefficient r s n =
      Real.sqrt (((r+n).choose r : ℝ) * ((s+n).choose s : ℝ)) := by
  have nh (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have hc (m : ℕ) : ((m+n).choose m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) =
      (m+n).factorial := by
    exact_mod_cast (by
      simpa only [show m+n-m = n by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m+n) : (m+n).choose m * m.factorial * n.factorial = (m+n).factorial)
  have h r : ((r+n).choose r : ℝ) = (r+n).factorial / ((r.factorial : ℝ) * n.factorial) := by
    apply (eq_div_iff (mul_ne_zero (nh r) (nh n))).2
    simpa only [mul_assoc] using hc r
  unfold RadialForms.coefficient
  rw [h r, h s, div_mul_div_comm, Real.sqrt_div (by positivity),
    show ((r.factorial : ℝ) * n.factorial) * ((s.factorial : ℝ) * n.factorial) =
      ((n.factorial : ℝ) ^ 2) * (r.factorial * s.factorial) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- A rough exponential bound on the exact factorial. The Gaussian gate
pays this bound even without applying occupation-weighted removal. -/
theorem coefficient_le_exp_count (r s n : ℕ) :
    RadialForms.coefficient r s n ≤ (2 : ℝ)^(r+s+n) := by
  rw [coefficient_eq_choose]
  have hc (a : ℕ) : ((a+n).choose a : ℝ) ≤ (2 : ℝ)^(a+n) := by
    exact_mod_cast (by
      rw [← Nat.sum_range_choose (a+n)]
      exact Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)) :
      (a+n).choose a ≤ 2^(a+n))
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    _ ≤ (2 : ℝ)^(r+n) * (2 : ℝ)^(s+n) := mul_le_mul (hc r) (hc s) (by positivity) (by positivity)
    _ ≤ ((2 : ℝ)^(r+s+n))^2 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by omega)

end QG.Scalar.Scattering
