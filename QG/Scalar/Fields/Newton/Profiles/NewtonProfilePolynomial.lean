import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTaylor
import QG.Scalar.Fields.Transfers.MovingNormalCore
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

/-! Ordered Taylor polynomials of one Newton occupation profile on the
common free energy domain. Each extra charge costs two graph orders. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private movingCorePower_zero from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H}

/-- Powers are taken after adding the Stone and additive columns. -/
def newtonProfilePolynomial (χ : ℝ → ℝ) (a : ℝ) (n : ℕ)
    (K : Module.End ℂ (movingEnergyCore E)) : Module.End ℂ (movingEnergyCore E) :=
  ∑ i ∈ Finset.range (n+1), ((iteratedDeriv i χ a / i.factorial : ℝ) : ℂ) • K^i

/-- Bound each term before summation. The input graph pays for the
largest number of ordered charge insertions. -/
theorem newton_profile_polynomial_bound (hE : E.nonnegative) {χ : ℝ → ℝ} (a : ℝ)
    {m n : ℕ} {M price : ℝ} (hM : 0 ≤ M) (hPrice : price ∈ Set.Icc (0 : ℝ) 1)
    (hχ : ∀ i ≤ n, ‖iteratedDeriv i χ a‖ ≤ M)
    {K : Module.End ℂ (movingEnergyCore E)}
    (hK : ∀ i ≤ n, movingCoreBound (K^i) m (m+2*i) (price^i)) :
    movingCoreBound (newtonProfilePolynomial χ a n K) m (m+2*n) (((n:ℝ)+1)*M) := by
  have hSum : ((n:ℝ)+1)*M = ∑ _ ∈ Finset.range (n+1), M := by simp
  rw [hSum, newtonProfilePolynomial]
  apply movingCoreBound_sum
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : ‖((iteratedDeriv i χ a / i.factorial : ℝ) : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ))]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos i)).trans (hχ i hin)
  apply movingCoreBound_mono_input hE (show m+2*i ≤ m+2*n by omega) hM
  exact movingCoreBound_mono
    ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hPrice.1 hPrice.2)).trans hc)
    (movingCoreBound_smul _ (hK i hin))

/-- Evaluate the spectral Taylor estimate on the displaced column,
retaining the polynomial output on the common comoving domain. -/
theorem newton_profile_polynomial_error (A : Spectral H ℝ) (U : Unitary H H)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hb : IsBoundedBorel (fun q => (χ q : ℂ)))
    (a : ℝ) (n : ℕ) {M price : ℝ} (hM : 0 ≤ M)
    (hDer : ∀ z, ‖iteratedDeriv (n+1) χ z‖ ≤ M)
    {K : Module.End ℂ (movingEnergyCore E)}
    (hK : ∀ i (v : movingEnergyCore E),
      Graph (A.mult ((fun q : ℝ => ((q-a:ℝ):ℂ))^i)) (U v.1) (U ((K^i) v).1))
    (hBound : movingCoreBound (K^(n+1)) 0 (2*(n+1)) (price^(n+1)))
    (v : movingEnergyCore E) :
    ‖A.bounded (fun q => (χ q : ℂ)) (U v.1) -
      U (newtonProfilePolynomial χ a n K v).1‖ ≤
      M * price^(n+1) * ‖movingCorePower E (2*(n+1)) v‖ := by
  have h := newton_profile_taylor A hχ hb n hM hDer a (U v.1)
    (fun i => U ((K^i) v).1) (fun i _ => hK i v)
  have hPoly : U (newtonProfilePolynomial χ a n K v).1 =
      ∑ i ∈ Finset.range (n+1), ((iteratedDeriv i χ a / i.factorial : ℝ) : ℂ) • U ((K^i) v).1 := by
    change U ((movingEnergyCore E).subtype (newtonProfilePolynomial χ a n K v)) = _
    simp only [newtonProfilePolynomial, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rfl
  rw [hPoly, mul_assoc]
  have hp := hBound v
  rw [movingCorePower_zero] at hp
  rw [U.norm_map] at h
  exact h.trans (mul_le_mul_of_nonneg_left hp hM)

end QG.Scalar.Fields
