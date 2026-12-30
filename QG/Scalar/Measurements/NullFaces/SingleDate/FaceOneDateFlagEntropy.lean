import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDomination
import QG.Scalar.BlackHoles.Records.Memory.EntropyPurity
import QG.Scalar.BlackHoles.Records.Memory.Subadditive

/-! Finite-dimensional entropy comparison on the extracted state. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Witness QG.Scalar.Records

private def readOutput {H K : Hilbert} (C : Channel H K) (ρ : State H) : State K :=
  (channelState C ρ).choose

private theorem readOutput_read {H K : Hilbert} (C : Channel H K) (ρ : State H) (B : Op K) :
    (readOutput C ρ).read B = ρ.read (C.pull B) := ((channelState C ρ).choose_spec B).symm

/-- The entropy-difference expression on the joint extraction and its two marginals. -/
def splitEntropyInformation {A R E : Hilbert} (Y : Split A R E) (ρ : State E) : ℝ :=
  entropy (readOutput Y.left ρ) + entropy (readOutput Y.right ρ) - entropy ρ

section Finite

variable {A R E : Hilbert} [FiniteDimensional ℂ A.E] [FiniteDimensional ℂ R.E]
  [FiniteDimensional ℂ E.E]

private theorem splitEntropyInformation_nonneg (Y : Split A R E) (ρ : State E) :
    0 ≤ splitEntropyInformation Y ρ := by
  apply sub_nonneg.mpr
  exact entropy_subadditive Y (readOutput_read Y.left ρ) (readOutput_read Y.right ρ)
    (finiteEntropy _) (finiteEntropy _) (finiteEntropy _)

private theorem finiteInformationMixture {ι : Type} (Y : Split A R E) (J : Finset ι)
    (p : ι → ℝ) (ρ : ι → State E) (hp : ∀ j ∈ J, 0 ≤ p j) (hp₁ : ∑ j ∈ J, p j = 1)
    (γ : State E) (hγ : ∀ B, γ.read B = ∑ j ∈ J, (p j : ℂ) * (ρ j).read B) :
    (∑ j ∈ J, p j * splitEntropyInformation Y (ρ j)) -
        (∑ j ∈ J, entropyWeight (p j)) ≤ splitEntropyInformation Y γ ∧
      splitEntropyInformation Y γ ≤
        (∑ j ∈ J, p j * splitEntropyInformation Y (ρ j)) + 2 * (∑ j ∈ J, entropyWeight (p j)) := by
  obtain ⟨hjl, hjh⟩ := entropy_finite_mixture J ρ p hp hp₁ γ hγ
  obtain ⟨hal, hah⟩ := entropy_finite_mixture J (fun j => readOutput Y.left (ρ j))
    p hp hp₁ (readOutput Y.left γ) (by intro B; simp only [readOutput_read, hγ])
  obtain ⟨hrl, hrh⟩ := entropy_finite_mixture J (fun j => readOutput Y.right (ρ j))
    p hp hp₁ (readOutput Y.right γ) (by intro B; simp only [readOutput_read, hγ])
  simp only [splitEntropyInformation, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  exact ⟨by linarith only [hal, hrl, hjh], by linarith only [hah, hrh, hjl]⟩

private theorem coherentInformationBinary (Y : Split A R E) (τ ζ γ : State E) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hγ : ∀ B, γ.read B = ((1-a : ℝ) : ℂ) * ζ.read B + (a : ℂ) * τ.read B) :
    a * splitEntropyInformation Y τ ≤
      splitEntropyInformation Y γ + (entropyWeight a + entropyWeight (1-a)) := by
  have hl := (entropy_mixture ha (τ := readOutput Y.left γ) (σ := readOutput Y.left τ)
    (ρ := readOutput Y.left ζ) (by intro B; simp only [readOutput_read, hγ])).1
  have hr := (entropy_mixture ha (τ := readOutput Y.right γ) (σ := readOutput Y.right τ)
    (ρ := readOutput Y.right ζ) (by intro B; simp only [readOutput_read, hγ])).1
  have hj := (entropy_mixture ha hγ).2
  have hz := mul_nonneg (sub_nonneg.mpr ha.2) (splitEntropyInformation_nonneg Y ζ)
  simp only [splitEntropyInformation] at hz ⊢
  simp only [mul_sub, mul_add] at hz ⊢
  linarith only [hl, hr, hj, hz]

/-- Entropy information of a finite joint extraction from the exact dyad
remainder, with two component-label charges. Both extracted legs are finite. -/
theorem finiteEntropyInformation_of_dyadRemainder {ι : Type}
    (Y : Split A R E) (J : Finset ι) (t : ι → ℝ) (τ ζ : State E)
    (τj : ι → State E) (ht : ∀ j ∈ J, 0 ≤ t j)
    (hT : 1 ≤ ∑ j ∈ J, t j)
    (hremainder : ∀ B, (∑ j ∈ J, (t j : ℂ) * (τj j).read B) =
      τ.read B + ((((∑ j ∈ J, t j) - 1 : ℝ)) : ℂ) * ζ.read B) :
    let T := ∑ j ∈ J, t j
    splitEntropyInformation Y τ ≤ (∑ j ∈ J, t j * splitEntropyInformation Y (τj j)) +
      2 * T * (∑ j ∈ J, entropyWeight (t j / T)) +
      T * (entropyWeight T⁻¹ + entropyWeight (1-T⁻¹)) := by
  let T := ∑ j ∈ J, t j
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let p (j : ι) := t j / T
  have hp₁ : ∑ j ∈ J, p j = 1 := by
    change ∑ j ∈ J, t j / T = 1
    rw [← Finset.sum_div]
    exact div_self hT₀.ne'
  have hp (j : ι) (hj : j ∈ J) : 0 ≤ p j := div_nonneg (ht j hj) hT₀.le
  obtain ⟨γ, hγ, _, _⟩ := finite_mixture J τj p hp hp₁
  have ha : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hT₀.le, (inv_le_one₀ hT₀).mpr hT⟩
  have hbin (B : Op E) :
      γ.read B = ((1-T⁻¹ : ℝ) : ℂ) * ζ.read B + ((T⁻¹ : ℝ) : ℂ) * τ.read B := by
    have hscaled : γ.read B = ((T⁻¹ : ℝ) : ℂ) * (∑ j ∈ J, (t j : ℂ) * (τj j).read B) := by
      rw [hγ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, show T⁻¹ * t j = p j by simp [p, div_eq_mul_inv, mul_comm]]
    rw [hscaled, hremainder]
    change _ * (τ.read B + ((T-1 : ℝ) : ℂ) * ζ.read B) = _
    have hfac : T⁻¹ * (T-1) = 1 - T⁻¹ := by field_simp [hT₀.ne']
    rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, hfac, add_comm]
  have hlo := coherentInformationBinary Y τ ζ γ ha hbin
  have hhi := (finiteInformationMixture Y J p τj hp hp₁ γ hγ).2
  have htlo := mul_le_mul_of_nonneg_left hlo hT₀.le
  have hthi := mul_le_mul_of_nonneg_left hhi hT₀.le
  have hterm (j : ι) : T * (p j * splitEntropyInformation Y (τj j)) =
        t j * splitEntropyInformation Y (τj j) := by
    rw [← mul_assoc, show T * p j = t j from mul_div_cancel₀ _ hT₀.ne']
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hT₀.ne', one_mul] at htlo
  rw [mul_add, Finset.mul_sum] at hthi
  simp only [hterm] at hthi
  change _ ≤ _ + 2 * T * (∑ j ∈ J, entropyWeight (p j)) +
    T * (entropyWeight T⁻¹ + entropyWeight (1-T⁻¹))
  exact htlo.trans (by linarith only [hthi])

/-- Read the finite entropy bound on the same component states produced by
the joint extraction. -/
theorem finiteEntropyInformation_afterDyadChannel {H : Hilbert} {ι : Type}
    (Y : Split A R E) (ρ : State H) (J : Finset ι) (P : ι → Op H) (w : ι → ℝ)
    (M : Channel H E) (hP : ∑ j ∈ J, P j = 1) (hw : ∀ j ∈ J, 0 < w j)
    (hrecip : ∑ j ∈ J, (w j)⁻¹ ≤ 1) {τ : State E} (hτ : Reduced M.pull ρ τ) :
    let t (j : ι) := w j * dyadMass ρ (P j)
    let T := ∑ j ∈ J, t j
    1 ≤ T ∧ ∃ σ : ι → State H, ∃ τj : ι → State E,
      (∀ j B, dyadRead ρ (P j) B = (dyadMass ρ (P j) : ℂ) * (σ j).read B) ∧
      (∀ j, Reduced M.pull (σ j) (τj j)) ∧
      splitEntropyInformation Y τ ≤ (∑ j ∈ J, t j * splitEntropyInformation Y (τj j)) +
        2 * T * (∑ j ∈ J, entropyWeight (t j / T)) +
        T * (entropyWeight T⁻¹ + entropyWeight (1-T⁻¹)) := by
  obtain ⟨hT, σ, τj, ζ, hσ, hτj, hr⟩ := coherentRemainder_afterChannel ρ J P w M hP hw hrecip hτ
  refine ⟨hT, σ, τj, hσ, hτj, finiteEntropyInformation_of_dyadRemainder Y J _ τ ζ τj ?_ hT hr⟩
  exact fun j hj => mul_nonneg (hw j hj).le (tsum_nonneg fun _ => sq_nonneg _)

end Finite
end QG.Scalar.Laboratory
