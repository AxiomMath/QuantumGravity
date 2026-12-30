import QG.Scalar.Laboratory.Communication.WorkingSpace.ReferenceGram

/-! Weighted inverse-power approximation by the reference cutoff and the
literal mixed-Gram correction at a fixed finite design. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson QG.Scalar.Laboratory
open private referenceCut from QG.Scalar.Laboratory.Controls.LowGram
open private mixColumns mixColumns_one mixedAmplitude amplitude_finset_sum from
  QG.Scalar.Laboratory.Controls.WorkingCorrection

variable {c : Constants} (x : Realized c) {ι : Type} [Fintype ι]

private theorem reference_weight_mix (b : Space3 → ℝ) (M : Matrix ι ι ℝ) (p : ι → Amp) (j : ι) :
    weightAmp b (mixColumns M p j) = mixColumns M (fun i => weightAmp b (p i)) j := by
  funext k a
  simp only [weightAmp, mixColumns, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem reference_mix_sub (M K : Matrix ι ι ℝ) (p : ι → Amp) (j : ι) :
    mixColumns (M - K) p j = mixColumns M p j - mixColumns K p j := by
  simp only [mixColumns, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem reference_mix_norm (M : Matrix ι ι ℝ) (p : ι → Amp)
    (hp : ∀ i, Amplitude (p i)) (j : ι) :
    normAmp (mixColumns M p j) ≤ ∑ i, |M i j| * normAmp (p i) := by
  let u (i : ι) : Amp := (M i j : ℂ) • p i
  have hu (i : ι) : Amplitude (u i) := amplitude_smul _ (hp i)
  have hs (s : Finset ι) : ampLp (∑ i ∈ s, u i) = ∑ i ∈ s, ampLp (u i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ampLp_add (hu i)
        (amplitude_finset_sum _ _ fun a _ => hu a), ih]
  have he : mixColumns M p j = ∑ i, u i :=
    Finset.sum_congr rfl fun i _ => (Complex.coe_smul (M i j) (p i)).symm
  rw [← ampLp_norm (mixedAmplitude M p hp j), he, hs]
  simpa only [u, ampLp_smul _ (hp _), norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm (hp _)]
    using norm_sum_le Finset.univ (fun i => ampLp (u i))

private theorem reference_norm_add_le {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    normAmp (u + v) ≤ normAmp u + normAmp v := by
  rw [← ampLp_norm (amplitude_add hu hv), ampLp_add hu hv, ← ampLp_norm hu, ← ampLp_norm hv]
  exact norm_add_le _ _

theorem referenceMomentum_weighted {q p : ι → Amp} (hpA : ∀ i, Amplitude (p i))
    (hp : ∀ i, WeightedLabel (p i)) (L : ℝ) (j : ι) :
    WeightedLabel (correctMomentum (referenceCut x L ∘ q) (referenceCut x L ∘ p) j) := by
  intro m
  rw [correctMomentum, reference_weight_mix]
  exact mixedAmplitude _ _ (fun i => referenceCut_weighted x (hpA i) (hp i) L m) j

/-- Every finite reference axis remains admissible in all weighted norms,
and one tail gives both errors at the requested order and for every slot. -/
theorem eventually_referenceAxes {q p : ι → Amp} (h : Shift q p)
    (hq : ∀ i, WeightedLabel (q i)) (hp : ∀ i, WeightedLabel (p i)) (m N : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      let qL := referenceCut x L ∘ q
      let pL := correctMomentum qL (referenceCut x L ∘ p)
      ∀ i, Amplitude (qL i) ∧ Amplitude (pL i) ∧ WeightedLabel (qL i) ∧ WeightedLabel (pL i) ∧
        normAmp (weightAmp (labelWeight m) (qL i - q i)) ≤ L ^ (-(N : ℤ)) ∧
        normAmp (weightAmp (labelWeight m) (pL i - p i)) ≤ L ^ (-(N : ℤ)) := by
  let B := ∑ k, normAmp (weightAmp (labelWeight m) (p k))
  have hqA (i : ι) := (h.1 i).1
  have hpA (i : ι) := (h.1 i).2
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (B + 1),
    eventually_all.mpr (fun i => referenceCut_weight_eventually x (hqA i) (hq i) m N),
    eventually_all.mpr (fun i => referenceCut_weight_eventually x (hpA i) (hp i) m (N+1)),
    referenceGram_inv_eventually x h hq hp (N+1)] with L hL hB hqE hpE hM
  let Q := referenceCut x L ∘ q
  let P := referenceCut x L ∘ p
  let G := referenceGram x q p L
  let a := labelWeight m
  change ∀ j : ι, Amplitude (Q j) ∧ Amplitude (correctMomentum Q P j) ∧
    WeightedLabel (Q j) ∧ WeightedLabel (correctMomentum Q P j) ∧
    normAmp (weightAmp a (Q j - q j)) ≤ L ^ (-(N : ℤ)) ∧
    normAmp (weightAmp a (correctMomentum Q P j - p j)) ≤ L ^ (-(N : ℤ))
  intro j
  have hPW (i : ι) := referenceCut_weighted x (hpA i) (hp i) L m
  have hCorr := referenceMomentum_weighted x (q := q) hpA hp L j
  refine ⟨referenceCut_amplitude x (hqA j) L,
    correctMomentum_amplitude Q P (fun i => referenceCut_amplitude x (hpA i) L) j,
    referenceCut_weighted x (hqA j) (hq j) L, hCorr, ?_, ?_⟩
  · simpa only [Q, a, Function.comp_apply, zpow_neg, zpow_natCast] using hqE j
  ·
    have he : correctMomentum Q P j - P j = mixColumns (G⁻¹ - 1) P j := by
      rw [reference_mix_sub]
      change mixColumns G⁻¹ P j - P j = mixColumns G⁻¹ P j - mixColumns 1 P j
      rw [mixColumns_one]
    have hCorrE : normAmp (weightAmp a (correctMomentum Q P j - P j)) ≤
        B * (L ^ (N+1))⁻¹ := by
      rw [he, reference_weight_mix]
      refine (reference_mix_norm _ _ hPW _).trans ?_
      calc
        _ ≤ ∑ k, (L ^ (N+1))⁻¹ * normAmp (weightAmp a (p k)) := by
          apply Finset.sum_le_sum
          intro k _
          rw [Matrix.sub_apply]
          exact mul_le_mul (hM k j) (referenceCut_weight_bound x (hpA k) (hp k) L m).2
            (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by rw [← Finset.mul_sum, mul_comm]
    have hv : Amplitude (weightAmp a (correctMomentum Q P j - P j)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hCorr m) (hPW j)
    have ht : Amplitude (weightAmp a (P j - p j)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hPW j) (hp j m)
    rw [show correctMomentum Q P j - p j =
        (correctMomentum Q P j - P j) + (P j - p j) by abel]
    have hAdd : weightAmp a ((correctMomentum Q P j - P j) + (P j - p j)) =
        weightAmp a (correctMomentum Q P j - P j) + weightAmp a (P j - p j) := by
      funext k i
      simp only [weightAmp, Pi.add_apply, smul_add]
    rw [hAdd, zpow_neg, zpow_natCast]
    calc
      _ ≤ _ := reference_norm_add_le hv ht
      _ ≤ B * (L ^ (N+1))⁻¹ + (L ^ (N+1))⁻¹ := add_le_add hCorrE (hpE j)
      _ = (B + 1) * (L ^ (N+1))⁻¹ := by ring
      _ ≤ _ := reference_absorb_decay hL hB N

end QG.Scalar.Measurements.Laboratory
