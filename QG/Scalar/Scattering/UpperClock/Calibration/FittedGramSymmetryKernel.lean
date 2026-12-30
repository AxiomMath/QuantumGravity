import QG.Scalar.Scattering.UpperClock.Calibration.FittedGramSymmetryLocal

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedGramSymmetry

open QG.Scalar.Binding FittedCartesianSymmetry
open BindingSourceRotation (spinWeight spinEntry)
open BindingInternalRotation (spatial)
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy

private def deltaSpin (a b : Component) : ℂ := if a = b then 1 else 0

private def gramLeg (g θ θ' w : Space3 → ℝ) (k l : Shell 3) :
    Fin 3 → Component → Component → ℂ :=
  ![deltaSpin, trialLocalizedGram g θ θ' (k 1) (l 1),
    trialLocalizedWeightedGram g θ θ' w (k 2) (l 2)]

private def gramEnergy (c : Constants) (θ : Space3 → ℝ) (k l : Shell 3) : ℂ :=
  (θ (k 0) * θ (l 0) : ℝ) * ∏ i, (Real.sqrt (c.hbar * ‖k i‖) * Real.sqrt (c.hbar * ‖l i‖) : ℝ)

set_option maxHeartbeats 1000000 in
private theorem tripleKernel_tensor (c : Constants) (g θ θ' w : Space3 → ℝ)
    (k l : Shell 3) (a b : Spins 3) :
    trialTripleKernel c g θ θ' w a b (k,l) =
      gramEnergy c θ k l * ∏ i, gramLeg g θ θ' w k l i (a i) (b i) := by
  rw [Fin.prod_univ_three]
  change trialLocalizedWeightedGuardCoeff c g θ θ' w k l a b =
    gramEnergy c θ k l * (deltaSpin (a 0) (b 0) * trialLocalizedGram g θ θ' (k 1) (l 1) (a 1) (b 1) *
      trialLocalizedWeightedGram g θ θ' w (k 2) (l 2) (a 2) (b 2))
  unfold trialLocalizedWeightedGuardCoeff gramEnergy deltaSpin
  by_cases h : a 0 = b 0
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    ring
  · simp only [ite_eq_right h, Complex.ofReal_zero, zero_mul, mul_zero]

private theorem gramEnergy_rotation (c : Constants) {θ : Space3 → ℝ} (hθ : Radial θ)
    (Q : Space3 ≃ₗᵢ[ℝ] Space3) (k l : Shell 3) :
    gramEnergy c θ (ShellMotion Q 3 k) (ShellMotion Q 3 l) = gramEnergy c θ k l := by
  have h (k : Shell 3) (i : Fin 3) : ShellMotion Q 3 k i = Q (k i) := rfl
  simp only [gramEnergy, h, Q.norm_map, hθ Q]

private theorem gramEnergy_mate (c : Constants) {θ : Space3 → ℝ} (hθ : Radial θ) (k l : Shell 3) :
    gramEnergy c θ (-k) (-l) = conj (gramEnergy c θ k l) := by
  simp only [gramEnergy, Pi.neg_apply, norm_neg, radial_neg hθ, map_mul, Complex.conj_ofReal]

private theorem spin_tensor_matrix (Q : Space3 ≃ₗᵢ[ℝ] Space3)
    (A B : Fin 3 → Component → Component → ℂ)
    (h : ∀ i a b, (∑ d, A i a d * spinEntry Q d b) = ∑ d, spinEntry Q a d * B i d b)
    (a b : Spins 3) :
    (∑ d : Spins 3, (∏ i, A i (a i) (d i)) * spinWeight Q d b) =
      ∑ d : Spins 3, spinWeight Q a d * (∏ i, B i (d i) (b i)) := by
  simp only [spinWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (d : Component) => A i (a i) d * spinEntry Q d (b i)),
    ← Fintype.prod_sum (fun (i : Fin 3) (d : Component) => spinEntry Q (a i) d * B i d (b i))]
  exact Finset.prod_congr rfl fun i _ => h i (a i) (b i)

variable {c : Constants} {g θ θ' w : Space3 → ℝ}

set_option maxHeartbeats 1000000 in
theorem tripleKernel_rotation (hg : Measurable g) (hmθ : Measurable θ) (hmθ' : Measurable θ')
    (hmw : Measurable w) (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ p, θ' p ∈ Icc 0 1)
    (hS : HasCompactSupport θ') {W : ℝ} (hW : ∀ k, |w k| ≤ W)
    (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ') (hwQ : Radial w) :
    RotationLaw c (trialTripleKernel c g θ θ' w) := by
  intro g0 k l _ a b
  let Q := spatial g0
  have hLeg (i : Fin 3) (a b : Component) :
      (∑ d, gramLeg g θ θ' w (ShellMotion Q 3 k) (ShellMotion Q 3 l) i a d * spinEntry Q d b) =
        ∑ d, spinEntry Q a d * gramLeg g θ θ' w k l i d b := by
    fin_cases i
    · simp [gramLeg, deltaSpin, eq_comm]
    · change (∑ d, trialLocalizedGram g θ θ' (Q (k 1)) (Q (l 1)) a d * spinEntry Q d b) =
        ∑ d, spinEntry Q a d * trialLocalizedGram g θ θ' (k 1) (l 1) d b
      simpa only [trialLocalizedWeightedGram_one] using
        trialLocalizedWeightedGram_rotation hg hmθ hmθ' measurable_const hθ hθ' hS
          (w := fun _ => 1) (W := 1) (fun _ => abs_one.le) hgQ hθQ hθ'Q
          (fun _ _ => rfl) g0 (k 1) (l 1) a b
    · exact trialLocalizedWeightedGram_rotation hg hmθ hmθ' hmw hθ hθ' hS hW hgQ hθQ hθ'Q hwQ
        g0 (k 2) (l 2) a b
  change (∑ d, trialTripleKernel c g θ θ' w a d (ShellMotion Q 3 k,ShellMotion Q 3 l) *
    spinWeight Q d b) = ∑ d, spinWeight Q a d * trialTripleKernel c g θ θ' w d b (k,l)
  simp_rw [tripleKernel_tensor, gramEnergy_rotation c hθQ Q]
  have h := spin_tensor_matrix Q (gramLeg g θ θ' w (ShellMotion Q 3 k) (ShellMotion Q 3 l))
    (gramLeg g θ θ' w k l) hLeg a b
  simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm, Q] using
    congrArg (gramEnergy c θ k l * ·) h

theorem tripleKernel_mate (hθ : Radial θ) (hθ' : Radial θ') (hw : Radial w) :
    MomentumMateLaw c (trialTripleKernel c g θ θ' w) := by
  intro k l _ a b
  have hLeg (i : Fin 3) : gramLeg g θ θ' w (-k) (-l) i (a i) (b i) =
      conj (gramLeg g θ θ' w k l i (a i) (b i)) := by
    fin_cases i
    · simp [gramLeg, deltaSpin, apply_ite (starRingEnd ℂ)]
    · change trialLocalizedGram g θ θ' (-(k 1)) (-(l 1)) (a 1) (b 1) =
        conj (trialLocalizedGram g θ θ' (k 1) (l 1) (a 1) (b 1))
      simpa only [trialLocalizedWeightedGram_one] using
        trialLocalizedWeightedGram_mate (g := g) hθ hθ' (w := fun _ => 1)
          (fun _ _ => rfl) (k 1) (l 1) (a 1) (b 1)
    · exact trialLocalizedWeightedGram_mate hθ hθ' hw (k 2) (l 2) (a 2) (b 2)
  simp only [tripleKernel_tensor, gramEnergy_mate c hθ, hLeg, map_mul, map_prod]

theorem tripleKernel_sign : ScalarSignLaw c (trialTripleKernel c g θ θ' w) := by
  intro k l _ a b
  have hLeg (i : Fin 3) : gramLeg g θ θ' w k l i (a i) (b i) * scalarSign (b i) =
      scalarSign (a i) * gramLeg g θ θ' w k l i (a i) (b i) := by
    fin_cases i
    · by_cases h : a 0 = b 0 <;> simp [gramLeg, deltaSpin, h, mul_comm]
    · change trialLocalizedGram g θ θ' (k 1) (l 1) (a 1) (b 1) * scalarSign (b 1) =
        scalarSign (a 1) * trialLocalizedGram g θ θ' (k 1) (l 1) (a 1) (b 1)
      simpa only [trialLocalizedWeightedGram_one] using
        trialLocalizedWeightedGram_sign g θ θ' (fun _ => 1) (k 1) (l 1) (a 1) (b 1)
    · exact trialLocalizedWeightedGram_sign g θ θ' w (k 2) (l 2) (a 2) (b 2)
  simp only [tripleKernel_tensor, RowSign.weight]
  change gramEnergy c θ k l * (∏ i, gramLeg g θ θ' w k l i (a i) (b i)) * (∏ i, scalarSign (b i)) =
    (∏ i, scalarSign (a i)) * (gramEnergy c θ k l * ∏ i, gramLeg g θ θ' w k l i (a i) (b i))
  rw [mul_assoc, mul_left_comm (∏ i : Fin 3, scalarSign (a i)), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact congrArg (gramEnergy c θ k l * ·) (Finset.prod_congr rfl fun i _ => hLeg i)

end FittedGramSymmetry
end QG.Scalar.Scattering
