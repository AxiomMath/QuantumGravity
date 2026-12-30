import QG.Scalar.Geometry.Dirichlet.ScalarFourier
import QG.Canonical.CarrierLabels

/-! Test the velocity fields by arbitrary real momentum labels. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson.Labels

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem momentum_data (c : Constants) (q : Slice) {k : Space3} (hk : k ≠ 0)
    (i : Component) :
    energyData c (0, q) k i = Complex.I * transform (sliceComponent i q) k / Real.sqrt 2 := by
  have hroot : (Real.sqrt (c.hbar * ‖k‖) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
  have hzero : fourierSlice 0 k i = 0 := by rw [fourierSlice_component, map_zero, map_zero]; rfl
  simp only [energyData, toEnergy, weightedAmp, amplitude, Pi.smul_apply, hzero, mul_zero, zero_add,
    Complex.real_smul, fourierSlice_component, transformSchwartz_apply]
  rw [mul_assoc (2 : ℝ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_mul,
    mul_comm (Real.sqrt 2 : ℂ), ← div_div, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hroot]

/-- Pairing with a pure momentum label tests all components of reconstructed velocity. -/
theorem momentum_pair (c : Constants) {g : Amp} (hg : SmoothEnergy g) (q : Slice) :
    2 * (pairAmp g (energyData c (0, q))).re =
      ∑ i : Component, ∫ x, velocity g i x * sliceComponent i q x := by
  classical
  let A (i : Component) (k : Space3) := conj (g k i) * energyData c (0, q) k i
  have hA (i : Component) : Integrable (A i) := by
    have hg0 : MemLp (fun k => g k i) 2 volume := by
      simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hg 0).1 i
    have hq0 : MemLp (fun k => energyData c (0, q) k i) 2 volume := by
      simpa only [xWeight, weightedAmp, pow_zero, one_smul] using
        (QG.Canonical.CarrierLabels.smoothLabels c (0, q) 0).1 i
    exact hg0.star.integrable_mul hq0
  have hpair : pairAmp g (energyData c (0, q)) =
      ∑ i : Component, ∫ k, conj (g k i) * (Complex.I * transform (sliceComponent i q) k / Real.sqrt 2) := by
    change (∫ k, ∑ i : Component, A i k) = _
    rw [integral_finsetSum _ (fun i _ => hA i)]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    have hzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hzero] with k hk
    change conj (g k i) * energyData c (0, q) k i = _
    rw [momentum_data c q hk i]
  rw [hpair, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (velocity_test_pair hg i (sliceComponent i q)).symm

/-- The scalar momentum test isolates the physical scalar velocity. -/
theorem scalar_momentum_pair (c : Constants) {g : Amp} (hg : SmoothEnergy g) (q : Test) :
    2 * (pairAmp g (energyData c ((0, 0), (0, q)))).re = ∫ x, velocity g sc x * q x := by
  classical
  change 2 * (pairAmp g (energyData c (0, (0, q)))).re = _
  rw [momentum_pair c hg]
  rw [Finset.sum_eq_single sc]
  · rfl
  · intro i _ hi
    rcases i with ⟨j, k⟩ | ⟨⟩
    · simp [sliceComponent, TT]
    · exact (hi rfl).elim
  · simp

end QG.Scalar.Geometry.Dirichlet
