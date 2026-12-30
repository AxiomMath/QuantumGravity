import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreRemoval
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRawRemoval

/-! Identify the squared incoming removal norm with the energy density
of the original Cartesian Fock sector. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def trialTripleSpins : Component × Component × Component ≃ Spins 3 where
  toFun z := ![z.1,z.2.1,z.2.2]
  invFun d := (d 0,d 1,d 2)
  left_inv _ := rfl
  right_inv d := by
    funext i
    fin_cases i <;> rfl

private theorem trialTripleSpins_apply (a b e : Component) :
    trialTripleSpins (a,b,e) = ![a,b,e] := rfl

private theorem trialLocalTripleLegWeight_sq (c : Constants) (θ : Space3 → ℝ)
    (P : Space3) (z : Space3 × Space3) :
    trialLocalTripleLegWeight c θ P z ^ 2 =
      θ ((trialLocalTripleChart P z) 0)^2 *
        ∏ i, c.hbar * ‖trialLocalTripleChart P z i‖ := by
  unfold trialLocalTripleLegWeight
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))

private theorem trialLocalTripleInput_enorm_sq (c : Constants) (θ : Space3 → ℝ)
    (P : Space3) (u : Space3 × Space3 → Spins 3 → ℂ) (z : Space3 × Space3)
    (a b e : Component) :
    ‖trialLocalTripleInput c θ P u a z b e‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (trialLocalTripleLegWeight c θ P z ^ 2) * ‖u z ![a,b,e]‖ₑ ^ (2 : ℕ) := by
  unfold trialLocalTripleInput
  rw [enorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The spin sums of the actual removed column recover the full
sector density on the conserving plane, including the actual
unlocalized taper. -/
theorem trialLocalTripleInput_energy (c : Constants) {θ : Space3 → ℝ} (hθ : Measurable θ)
    (P : Space3) (u : Space3 × Space3 → Spins 3 → ℂ)
    (hu : ∀ d, Measurable (fun z => u z d)) :
    (∑ a, trialLocalPairEnergy (trialLocalTripleInput c θ P u a)) =
      ∫⁻ z, ENNReal.ofReal (θ ((trialLocalTripleChart P z) 0)^2 *
        ∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) * (∑ d, ‖u z d‖ₑ ^ (2 : ℕ))
        ∂((volume : Measure Space3).prod volume) := by
  have hm (a b e : Component) :
      Measurable (fun z => trialLocalTripleInput c θ P u a z b e) :=
    (Complex.continuous_ofReal.measurable.comp (trialLocalTripleLegWeight_measurable c hθ P)).mul
      (hu ![a,b,e])
  unfold trialLocalPairEnergy
  rw [← lintegral_finsetSum _ (fun a _ => Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun e _ => (hm a b e).enorm.pow_const 2)]
  apply lintegral_congr
  intro z
  simp_rw [trialLocalTripleInput_enorm_sq, trialLocalTripleLegWeight_sq, ← Finset.mul_sum]
  apply congrArg (fun q : ℝ≥0∞ =>
    ENNReal.ofReal (θ (trialLocalTripleChart P z 0)^2 *
      ∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) * q)
  let f (p : Component × Component × Component) := ‖u z (trialTripleSpins p)‖ₑ ^ (2 : ℕ)
  have he : ∑ p, f p = ∑ d, ‖u z d‖ₑ ^ (2 : ℕ) :=
    Fintype.sum_equiv trialTripleSpins _ _ (fun _ => rfl)
  rw [Fintype.sum_prod_type] at he
  simpa only [Fintype.sum_prod_type, f, trialTripleSpins_apply] using he

/-- Dropping the incoming taper leaves the exact product of the three
original one-leg energy weights as the price. -/
theorem trialLocalTripleInput_energy_le (c : Constants) {θ : Space3 → ℝ} (hθ : Measurable θ)
    (hθ₁ : ∀ k, θ k ∈ Icc 0 1) (P : Space3) (u : Space3 × Space3 → Spins 3 → ℂ)
    (hu : ∀ d, Measurable (fun z => u z d)) :
    (∑ a, trialLocalPairEnergy (trialLocalTripleInput c θ P u a)) ≤
      ∫⁻ z, ENNReal.ofReal (∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) *
        (∑ d, ‖u z d‖ₑ ^ (2 : ℕ)) ∂((volume : Measure Space3).prod volume) := by
  rw [trialLocalTripleInput_energy c hθ P u hu]
  apply lintegral_mono
  intro z
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => mul_nonneg c.quantum.le (norm_nonneg _)) ?_
  exact (pow_le_pow_left₀ (hθ₁ _).1 (hθ₁ _).2 2).trans_eq (one_pow _)

end QG.Scalar.Scattering
