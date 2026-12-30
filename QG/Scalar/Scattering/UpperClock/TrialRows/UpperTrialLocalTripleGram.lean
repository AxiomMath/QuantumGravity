import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalWeightedGram
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalTripleChart

/-! Literal three-leg Gram coefficient with the unlocalized spin kept
and the reserve weight on the last localized output. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- The two localized output kernels act at the same centre. The first
leg is retained in its original spin and has only the incoming taper. -/
def trialLocalTripleRemovalKernel (c : Constants) (g θ θ' w : Space3 → ℝ)
    (p q : Space3) (a b e : Component) (k : Shell 3) (d : Spins 3) : ℂ :=
  if a = d 0 then
    ((θ (k 0) * ∏ i, Real.sqrt (c.hbar * ‖k i‖) : ℝ) : ℂ) *
      trialLocalizedColumn g θ θ' b (d 1) p (k 1) *
      ((Real.sqrt (w q) : ℂ) * trialLocalizedColumn g θ θ' e (d 2) q (k 2))
  else 0

/-- The conserving coefficient with two localized Gram factors and the
unlocalized spin pairing. -/
def trialLocalizedWeightedGuardCoeff (c : Constants) (g θ θ' w : Space3 → ℝ)
    (k l : Shell 3) (d e : Spins 3) : ℂ :=
  (if d 0 = e 0 then (θ (k 0) * θ (l 0) : ℝ) else 0) *
    trialLocalizedGram g θ θ' (k 1) (l 1) (d 1) (e 1) *
    trialLocalizedWeightedGram g θ θ' w (k 2) (l 2) (d 2) (e 2) *
    ∏ i, (Real.sqrt (c.hbar * ‖k i‖) * Real.sqrt (c.hbar * ‖l i‖) : ℝ)

theorem trialLocalizedWeightedGuardCoeff_one (c : Constants) (g θ θ' : Space3 → ℝ)
    (k l : Shell 3) (d e : Spins 3) :
    trialLocalizedWeightedGuardCoeff c g θ θ' (fun _ => 1) k l d e =
      trialLocalizedGuardCoeff c 1 g θ θ' k l d e := by
  simp [trialLocalizedWeightedGuardCoeff, trialLocalizedGuardCoeff]

/-- The literal six-leg density is the Gram coefficient of the divided
three-leg removal kernel. The equality is pointwise before spectator
integration and before either physical energy cap. -/
theorem trialLocalizedWeightedGuardCoeff_gram (c : Constants) (g θ θ' : Space3 → ℝ)
    {w : Space3 → ℝ} (hw : ∀ p, 0 ≤ w p)
    (k l : Shell 3) (d e : Spins 3) :
    trialLocalizedWeightedGuardCoeff c g θ θ' w k l d e =
      ∑ a : Component, ∑ b : Component, ∑ f : Component, ∫ p : Space3, ∫ q : Space3,
        conj (trialLocalTripleRemovalKernel c g θ θ' w p q a b f k d) *
          trialLocalTripleRemovalKernel c g θ θ' w p q a b f l e := by
  classical
  by_cases hs : d 0 = e 0
  · rw [Finset.sum_eq_single (d 0)]
    · simp only [trialLocalTripleRemovalKernel, ite_eq_left hs, ite_true]
      let K : ℝ := θ (k 0) * ∏ i, Real.sqrt (c.hbar * ‖k i‖)
      let L : ℝ := θ (l 0) * ∏ i, Real.sqrt (c.hbar * ‖l i‖)
      let A (b : Component) (p : Space3) :=
        conj (trialLocalizedColumn g θ θ' b (d 1) p (k 1)) *
          trialLocalizedColumn g θ θ' b (e 1) p (l 1)
      let B (f : Component) (q : Space3) :=
        conj (trialLocalizedColumn g θ θ' f (d 2) q (k 2)) *
          ((w q : ℂ) * trialLocalizedColumn g θ θ' f (e 2) q (l 2))
      have hp (b f : Component) (p q : Space3) :
          conj ((K : ℂ) * trialLocalizedColumn g θ θ' b (d 1) p (k 1) *
              ((Real.sqrt (w q) : ℂ) * trialLocalizedColumn g θ θ' f (d 2) q (k 2))) *
            ((L : ℂ) * trialLocalizedColumn g θ θ' b (e 1) p (l 1) *
              ((Real.sqrt (w q) : ℂ) * trialLocalizedColumn g θ θ' f (e 2) q (l 2))) =
            ((K : ℂ) * (L : ℂ) * A b p) * B f q := by
        simp only [A, B, map_mul, Complex.conj_ofReal]
        have hsqrt : (Real.sqrt (w q) : ℂ) * (Real.sqrt (w q) : ℂ) = (w q : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw q)]
        calc
          _ = ((Real.sqrt (w q) : ℂ) * (Real.sqrt (w q) : ℂ)) *
              ((K : ℂ) * (L : ℂ) * (conj (trialLocalizedColumn g θ θ' b (d 1) p (k 1)) *
                trialLocalizedColumn g θ θ' b (e 1) p (l 1)) *
                  (conj (trialLocalizedColumn g θ θ' f (d 2) q (k 2)) *
                    trialLocalizedColumn g θ θ' f (e 2) q (l 2))) := by ring
          _ = _ := by rw [hsqrt]; ring
      change _ = ∑ b : Component, ∑ f : Component, ∫ p : Space3, ∫ q : Space3,
        conj ((K : ℂ) * trialLocalizedColumn g θ θ' b (d 1) p (k 1) *
            ((Real.sqrt (w q) : ℂ) * trialLocalizedColumn g θ θ' f (d 2) q (k 2))) *
          ((L : ℂ) * trialLocalizedColumn g θ θ' b (e 1) p (l 1) *
            ((Real.sqrt (w q) : ℂ) * trialLocalizedColumn g θ θ' f (e 2) q (l 2)))
      simp only [hp, integral_const_mul, integral_mul_const]
      have hsep :
          (∑ b : Component, ∑ f : Component,
            ((K : ℂ) * (L : ℂ) * (∫ p, A b p)) * (∫ q, B f q)) =
          ((K : ℂ) * (L : ℂ) * (∑ b, ∫ p, A b p)) * (∑ f, ∫ q, B f q) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsep]
      have hprod :
          (∏ i : Fin 3, Real.sqrt (c.hbar * ‖k i‖) * Real.sqrt (c.hbar * ‖l i‖)) =
            (∏ i : Fin 3, Real.sqrt (c.hbar * ‖k i‖)) *
              ∏ i : Fin 3, Real.sqrt (c.hbar * ‖l i‖) := Finset.prod_mul_distrib
      unfold trialLocalizedWeightedGuardCoeff trialLocalizedGram trialLocalizedWeightedGram
      rw [ite_eq_left hs, hprod]
      change _ = ((K : ℂ) * (L : ℂ) * (∑ b, ∫ p, A b p)) * (∑ f, ∫ q, B f q)
      simp only [K, L, Complex.ofReal_mul]
      ring
    · intro a _ ha
      simp [trialLocalTripleRemovalKernel, ha]
    · simp
  · have hz (a : Component) :
        (∑ b : Component, ∑ f : Component, ∫ p : Space3, ∫ q : Space3,
          conj (trialLocalTripleRemovalKernel c g θ θ' w p q a b f k d) *
            trialLocalTripleRemovalKernel c g θ θ' w p q a b f l e) = 0 := by
      by_cases ha : a = d 0
      · have he : a ≠ e 0 := fun he => hs (ha.symm.trans he)
        simp [trialLocalTripleRemovalKernel, he]
      · simp [trialLocalTripleRemovalKernel, ha]
    simp only [trialLocalizedWeightedGuardCoeff, ite_eq_right hs, Complex.ofReal_zero, zero_mul, hz, Finset.sum_const_zero]

end QG.Scalar.Scattering
