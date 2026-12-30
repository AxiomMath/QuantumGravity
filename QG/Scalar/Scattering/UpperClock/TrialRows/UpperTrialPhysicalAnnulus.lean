import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

/-! The physical active count and the energy transfer of a localized
Wick row, with unrestricted inactive occupation. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialDelay Canonical.CellRegion
open private omega_eq_scale_legEnergy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

/-- The closed annulus containing the primed and unprimed taper supports,
expressed in the dimensionless rescaled wave-vector coordinate. -/
def trialPhysicalAnnulus (c : Constants) (j : ℕ) (r : ℝ) : Set Space3 :=
  (omega c r) ⁻¹' Icc (Real.exp (-(j : ℝ)^4) / 2) (2 * bandScale j ^ 16)

theorem trialPhysicalAnnulus_measurable (c : Constants) (j : ℕ) (r : ℝ) :
    MeasurableSet (trialPhysicalAnnulus c j r) :=
  measurableSet_Icc.preimage (by unfold omega; fun_prop)

private theorem trialLegEnergy_nonneg (c : Constants) (k : Space3) : 0 ≤ legEnergy c k := by
  unfold legEnergy Constants.mass
  exact div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) (Real.sqrt_nonneg _)

private theorem trialEnergy_sum (c : Constants) {n : ℕ} (k : Shell n) :
    energy c k = ∑ i, legEnergy c (k i) := by
  simp only [energy, Boson.freeTotal_time, legEnergy, Finset.sum_div]

theorem trialPhysicalAnnulus_legEnergy (c : Constants) (j : ℕ) {r : ℝ} (hr : 0 < r)
    {k : Space3} (hk : k ∈ trialPhysicalAnnulus c j r) :
    legEnergy c k ∈ Icc ((Real.exp (-(j : ℝ)^4) / 2) / r) ((2 * bandScale j ^ 16) / r) := by
  change omega c r k ∈ Icc (Real.exp (-(j : ℝ)^4) / 2) (2 * bandScale j ^ 16) at hk
  rw [omega_eq_scale_legEnergy, mul_comm r] at hk
  exact ⟨(div_le_iff₀ hr).mpr hk.1, (le_div_iff₀ hr).mpr hk.2⟩

/-- An upper energy cut bounds the active count in every occupation. -/
theorem trialPhysicalAnnulus_activeCount (c : Constants) (j : ℕ) {a r : ℝ}
    (hr : 0 < r) {n : ℕ} (k : Shell n) (h : energy c k ≤ 4*a*r) :
    ((trialActiveLegs (trialPhysicalAnnulus c j r) k).card : ℝ) ≤
      (4*a / (Real.exp (-(j : ℝ)^4) / 2)) * r^2 := by
  refine trialActiveCount_le _ _ (fun i => trialLegEnergy_nonneg c (k i)) hr
    (div_pos (Real.exp_pos _) (by norm_num)) (fun i hi => ?_) ((trialEnergy_sum c k).symm ▸ h)
  exact (trialPhysicalAnnulus_legEnergy c j hr (Finset.mem_filter.mp hi).2).1

private theorem trialEnergy_append (c : Constants) {p q : ℕ} (k : Shell p) (l : Shell q) :
    energy c (Fin.append k l) = energy c k + energy c l := by
  simp only [trialEnergy_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The energy-transfer bound used in the internal polynomial
compressions. The untouched legs cancel before estimating the difference. -/
theorem trialPhysicalAnnulus_transfer (c : Constants) (j : ℕ) {r : ℝ} (hr : 0 < r)
    {p q d : ℕ} (k : Shell p) (l : Shell q) (z : Shell d)
    (hk : ∀ i, k i ∈ trialPhysicalAnnulus c j r)
    (hl : ∀ i, l i ∈ trialPhysicalAnnulus c j r) :
    |energy c (Fin.append z k) - energy c (Fin.append z l)| ≤
      ((p : ℝ) + q) * (2 * bandScale j ^ 16) / r := by
  let U := (2 * bandScale j ^ 16) / r
  have hsum {n : ℕ} (x : Shell n) (hx : ∀ i, x i ∈ trialPhysicalAnnulus c j r) :
      energy c x ≤ (n : ℝ) * U := by
    rw [trialEnergy_sum]
    calc
      _ ≤ ∑ _ : Fin n, U := Finset.sum_le_sum fun i _ => (trialPhysicalAnnulus_legEnergy c j hr (hx i)).2
      _ = _ := by simp [nsmul_eq_mul]
  have hnon {n : ℕ} (x : Shell n) : 0 ≤ energy c x := by
    rw [trialEnergy_sum]
    exact Finset.sum_nonneg fun i _ => trialLegEnergy_nonneg c (x i)
  have hd : |energy c k - energy c l| ≤ energy c k + energy c l := by
    rw [abs_le]
    constructor <;> linarith [hnon k, hnon l]
  rw [trialEnergy_append, trialEnergy_append, add_sub_add_left_eq_sub]
  exact hd.trans ((add_le_add (hsum k hk) (hsum l hl)).trans_eq (by dsimp [U]; ring))

end QG.Scalar.Scattering
