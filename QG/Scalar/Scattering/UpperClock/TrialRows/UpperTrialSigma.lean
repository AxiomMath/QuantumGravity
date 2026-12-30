import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier

/-! The annular energy test controls the sum of the squared one-leg energies. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay

private theorem length_mul_mass (c : Constants) : c.length * c.mass = c.hbar := by
  unfold Constants.length Constants.mass
  rw [← Real.sqrt_mul (mul_nonneg c.gravity.le c.quantum.le)]
  have h : c.G * c.hbar * (c.hbar / c.G) = c.hbar ^ 2 := by
    field_simp [c.gravity.ne']
  rw [h, Real.sqrt_sq c.quantum.le]

private theorem omega_eq_scale_legEnergy (c : Constants) (r : ℝ) (k : Space3) :
    omega c r k = r * legEnergy c k := by
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  unfold omega legEnergy
  congr 1
  apply (eq_div_iff hm.ne').mpr
  calc
    c.length * ‖k‖ * c.mass = (c.length * c.mass) * ‖k‖ := by ring
    _ = _ := by rw [length_mul_mass]

/-- The lower bound from the active low-frequency gate applies to every
occupation. Energies are expressed in Planck masses. -/
theorem trialSigma_ge_of_U (c : Constants) (F : Profiles) {j n : ℕ} (hj : 3 ≤ j)
    {a r : ℝ} (hr : 0 < r) (k : Shell n) (hU : a/8 ≤ U c F j r k) :
    a/(16*j) ≤ ∑ i, (legEnergy c (k i))^2 := by
  let e (i : Fin n) := legEnergy c (k i)
  let l (i : Fin n) := F.lambda j (omega c r (k i))
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  let B := 2 * (j : ℝ) * r
  have hB : 0 < B := by dsimp [B]; positivity
  have hsum (i : Fin n) : e i * (l i)^2 / B ≤ (e i)^2 := by
    have he : 0 ≤ e i := legEnergy_nonneg c (k i)
    by_cases hz : l i = 0
    · simpa [hz] using sq_nonneg (e i)
    · have hmem : omega c r (k i) ∈ tsupport (F.lambda j) :=
        subset_closure (show omega c r (k i) ∈ Function.support (F.lambda j) from hz)
      have hlow : (2 * (j : ℝ))⁻¹ < omega c r (k i) := (F.lambdaSupport j hj hmem).1
      rw [omega_eq_scale_legEnergy] at hlow
      have hlow' : 1/B ≤ e i := by
        have ha := (div_le_iff₀ (show 0 < 2*(j : ℝ) by positivity)).mp
          (show 1 / (2*(j : ℝ)) ≤ r * e i from by simpa [one_div] using hlow.le)
        exact (div_le_iff₀ hB).2 (by dsimp [B]; convert ha using 1; ring)
      have hl := F.lambdaRange j (omega c r (k i))
      have hl' : (l i)^2 ≤ 1 := by
        simpa only [one_pow] using (pow_le_pow_left₀ hl.1 hl.2 2)
      calc
        _ ≤ e i / B := div_le_div_of_nonneg_right (mul_le_of_le_one_right he hl') hB.le
        _ = e i * (1/B) := by ring
        _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hlow' he
  have hu : a/8*r ≤ ∑ i, e i * (l i)^2 := (le_div_iff₀ hr).mp hU
  calc
    _ = (a/8*r)/B := by dsimp [B]; field_simp; ring
    _ ≤ (∑ i, e i * (l i)^2) / B := div_le_div_of_nonneg_right hu hB.le
    _ = ∑ i, e i * (l i)^2 / B := Finset.sum_div _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hsum i

/-- The literal canonical active region carries the stated low-frequency guard. -/
theorem trialSigma_ge_of_dyadRegion (c : Constants) (W : Windows) (F : Profiles)
    (hstage : ∀ r > (0 : ℝ), 3 ≤ W.stage r) {a start : ℝ} {i n : ℕ} {k : Shell n}
    (h : dyadRegion c W F a start i k) :
    a/(16 * (W.stage (scale i) : ℝ)) ≤ ∑ l, (legEnergy c (k l))^2 := by
  have hr : 0 < scale i := by unfold scale; positivity
  exact trialSigma_ge_of_U c F (hstage _ hr) hr k h.2.2.2.2.1

end QG.Scalar.Scattering
