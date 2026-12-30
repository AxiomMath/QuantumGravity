import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalPairBound
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalTripleGram

/-! The three-leg removal bound at every original conserved momentum. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The first spin stays on the unlocalized leg. Its momentum is
resolved by the conserving chart before the other legs are localized. -/
def trialLocalTripleLegWeight (c : Constants) (θ : Space3 → ℝ) (P : Space3)
    (z : Space3 × Space3) : ℝ :=
  let k := trialLocalTripleChart P z
  θ (k 0) * ∏ i, Real.sqrt (c.hbar * ‖k i‖)

def trialLocalTripleInput (c : Constants) (θ : Space3 → ℝ) (P : Space3)
    (u : (Space3 × Space3) → Spins 3 → ℂ) (a : Component) :
    TrialPairAmplitude :=
  fun z b e => (trialLocalTripleLegWeight c θ P z : ℂ) * u z ![a,b,e]

/-- The reserve is applied to the last localized output of the
original ordered three-leg removal. -/
def trialLocalTripleFibreRemoval (c : Constants) (g θ θ' w : Space3 → ℝ) (P : Space3)
    (u : (Space3 × Space3) → Spins 3 → ℂ) (a : Component) :
    TrialPairAmplitude :=
  fun z b e => (Real.sqrt (w z.2) : ℂ) *
    trialLocalGramPair g θ θ' (trialLocalTripleInput c θ P u a) z b e

theorem trialLocalTripleLegWeight_measurable (c : Constants) {θ : Space3 → ℝ}
    (hθ : Measurable θ) (P : Space3) : Measurable (trialLocalTripleLegWeight c θ P) := by
  have hk (i : Fin 3) : Measurable (fun z => trialLocalTripleChart P z i) := by
    fin_cases i
    · exact (measurable_const.sub measurable_fst).sub measurable_snd
    · exact measurable_fst
    · exact measurable_snd
  exact (hθ.comp (hk 0)).mul (Finset.measurable_prod _ fun i _ =>
    Real.continuous_sqrt.measurable.comp ((hk i).norm.const_mul _))

private theorem trialLocalTripleLegWeight_bound (c : Constants) {θ : Space3 → ℝ}
    (hθ : ∀ k, θ k ∈ Icc 0 1) (P : Space3) {R : ℝ} (hR : 0 ≤ R)
    (z : Space3 × Space3) (h₁ : ‖z.1‖ ≤ R) (h₂ : ‖z.2‖ ≤ R) :
    ‖trialLocalTripleLegWeight c θ P z‖ ≤ (Real.sqrt (c.hbar * (‖P‖ + 2*R)))^3 := by
  let k := trialLocalTripleChart P z
  have hTop : 0 ≤ ‖P‖ + 2*R := by positivity
  have hk (i : Fin 3) : ‖k i‖ ≤ ‖P‖ + 2*R := by
    fin_cases i
    · change ‖P-z.1-z.2‖ ≤ _
      calc
        _ ≤ ‖P-z.1‖ + ‖z.2‖ := norm_sub_le _ _
        _ ≤ ‖P‖ + ‖z.1‖ + ‖z.2‖ := add_le_add (norm_sub_le P z.1) le_rfl
        _ ≤ _ := by linarith
    · change ‖z.1‖ ≤ _
      linarith [norm_nonneg P]
    · change ‖z.2‖ ≤ _
      linarith [norm_nonneg P]
  unfold trialLocalTripleLegWeight
  change ‖θ (k 0) * ∏ i, Real.sqrt (c.hbar * ‖k i‖)‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (hθ (k 0)).1,
    Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _) (hθ (k 0)).2).trans ?_
  calc
    _ ≤ ∏ _ : Fin 3, Real.sqrt (c.hbar * (‖P‖ + 2*R)) :=
      Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) (fun i _ =>
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hk i) c.quantum.le))
    _ = _ := by simp

/-- The weighted removal on a conserving fibre has squared cost at
most the supremum of the output reserve times the actual raw incoming
three-leg energy. The input spins, conserved momentum, and spectator
coordinates can be chosen independently. -/
theorem trialLocalTripleFibreRemoval_energy_le (c : Constants)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hG : ∀ x, |g x| ≤ 1)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) (hgi : Integrable g)
    {W : ℝ} (hw : ∀ p, w p ∈ Icc 0 W) (P : Space3)
    (u : (Space3 × Space3) → Spins 3 → ℂ)
    (hum : ∀ d, Measurable (fun z => u z d))
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ z d, ‖u z d‖ ≤ B)
    {R : ℝ} (hR : 0 ≤ R)
    (hR' : ∀ z d, u z d ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) :
    (∑ a, trialLocalPairEnergy (trialLocalTripleFibreRemoval c g θ θ' w P u a)) ≤
      ENNReal.ofReal W * ∑ a, trialLocalPairEnergy (trialLocalTripleInput c θ P u a) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let f := trialLocalTripleInput c θ P u a
  have hf (b e : Component) : Measurable (fun z => f z b e) :=
    (Complex.continuous_ofReal.measurable.comp (trialLocalTripleLegWeight_measurable c hθ P)).mul
      (hum ![a,b,e])
  have hbound (z : Space3 × Space3) (b e : Component) :
      ‖f z b e‖ ≤ (Real.sqrt (c.hbar * (‖P‖ + 2*R)))^3 * B := by
    by_cases hz : u z ![a,b,e] = 0
    · have hR₀ : 0 ≤ ‖P‖ + 2*R := by positivity
      simp [f, trialLocalTripleInput, hz, hB, mul_nonneg]
    · obtain ⟨h₁,h₂⟩ := hR' z _ hz
      simp only [f, trialLocalTripleInput, norm_mul, Complex.norm_real]
      exact mul_le_mul (trialLocalTripleLegWeight_bound c hθ₁ P hR z h₁ h₂)
        (hu _ _) (norm_nonneg _) (by positivity)
  have hz (z : Space3 × Space3) (b e : Component) :
      f z b e ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
    intro h
    exact hR' z ![a,b,e] (fun h' => h (by simp [f, trialLocalTripleInput, h']))
  have hsupport₁ (x : Space3) (h : x ∉ Metric.closedBall 0 R) (y : Space3)
      (b e : Component) : f (x,y) b e = 0 := by
    by_contra hne
    exact h (by simpa [Metric.mem_closedBall, dist_zero_right] using (hz _ _ _ hne).1)
  have hsupport₂ (y : Space3) (h : y ∉ Metric.closedBall 0 R) (x : Space3)
      (b e : Component) : f (x,y) b e = 0 := by
    by_contra hne
    exact h (by simpa [Metric.mem_closedBall, dist_zero_right] using (hz _ _ _ hne).2)
  exact (trialLocalPairEnergy_weighted_le _ (trialLocalGramPair_measurable hg hθ hθ' hf) hw).trans
    (mul_le_mul' le_rfl (trialLocalGramPair_energy_le_of_bounded hg hG hθ hθ₁ hθ' hθ'₁
      hgi f hf (isCompact_closedBall 0 R) (isCompact_closedBall 0 R) hbound hsupport₁ hsupport₂))

end QG.Scalar.Scattering
