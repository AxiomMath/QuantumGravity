import QG.Scalar.Fields.Newton.Spin.NewtonPositiveAnnuli
import QG.Boson.AmpSpace

/-! Positive masses on the three leg-energy intervals persist under small
changes of the amplitude in its physical norm. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Canonical.RadialDelay (legEnergy)

set_option autoImplicit false

private theorem annulus_indicator_valid {S : Set Space3} (hS : MeasurableSet S)
    {a : Amp} (ha : Amplitude a) : Amplitude (S.indicator a) := by
  classical
  refine ⟨fun i => ?_, ha.2.mono fun k hk => ?_⟩
  · convert (ha.1 i).indicator (s := S) hS.nullMeasurableSet using 1
    funext k
    by_cases h : k ∈ S <;> simp [h]
  · by_cases h : k ∈ S
    · rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact screen_zero k

private theorem annulus_indicator_pair (S : Set Space3) (a : Amp) :
    pairAmp a (S.indicator a) = pairAmp (S.indicator a) (S.indicator a) := by
  apply integral_congr_ae
  exact ae_of_all _ fun k => by by_cases h : k ∈ S <;> simp [h]

private theorem annulus_indicator_contracts {S : Set Space3} (hS : MeasurableSet S)
    {a : Amp} (ha : Amplitude a) : normAmp (S.indicator a) ≤ normAmp a := by
  have hPair := pair_bound ha (annulus_indicator_valid hS ha)
  rw [annulus_indicator_pair, pair_norm_sq (annulus_indicator_valid hS ha),
    ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hPair
  by_contra! h
  have hPositive : 0 < normAmp (S.indicator a) := (Real.sqrt_nonneg _).trans_lt h
  exact (not_le_of_gt (mul_lt_mul_of_pos_right h hPositive)) (by simpa [pow_two] using hPair)

/-- One lower bound controls the energies and gaps, and twice that bound
controls the mass on each interval throughout the specified amplitude ball. -/
theorem newton_annulus_stability (c : Constants) {f : Amp} (hf : Amplitude f)
    (hp : 0 < normAmp f) :
    ∃ (I : Fin 3 → Set ℝ) (b : ℝ), 0 < b ∧
      (∀ i, MeasurableSet (I i)) ∧
      (∀ i, ∀ u ∈ I i, b ≤ u) ∧
      (∀ i j, i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, b ≤ |u - v|) ∧
      (∀ g : Amp, Amplitude g → normAmp (g - f) ≤ b → ∀ i,
        2 * b ≤ (pairAmp g
          (weightAmp (fun k => (I i).indicator (fun _ => (1 : ℝ)) (legEnergy c k)) g)).re) := by
  classical
  obtain ⟨I, d, hd, hI, hEnergy, hGap, hMass⟩ := newton_positive_annuli c hf hp
  let b := min (Real.sqrt d / 2) (d / 8)
  have hb : 0 < b := lt_min (half_pos (Real.sqrt_pos.2 hd)) (div_pos hd (by norm_num))
  have hbNorm : b ≤ Real.sqrt d / 2 := min_le_left _ _
  have hbMass : b ≤ d / 8 := min_le_right _ _
  have hbd : b ≤ d := by linarith
  refine ⟨I, b, hb, hI, fun i u hu => hbd.trans (hEnergy i u hu),
    fun i j hij u hu v hv => hbd.trans (hGap i j hij u hu v hv), ?_⟩
  intro g hg hClose i
  have hE : Measurable (legEnergy c) := by
    change Measurable (fun k : Space3 => c.hbar * ‖k‖ / c.mass)
    fun_prop
  let S := legEnergy c ⁻¹' I i
  have hS : MeasurableSet S := hE (hI i)
  have hRead (a : Amp) (ha : Amplitude a) :
      (pairAmp a
        (weightAmp (fun k => (I i).indicator (fun _ => (1 : ℝ)) (legEnergy c k)) a)).re =
        normAmp (S.indicator a) ^ 2 := by
    have hWeight :
        weightAmp (fun k => (I i).indicator (fun _ => (1 : ℝ)) (legEnergy c k)) a =
          S.indicator a := by
      funext k j
      by_cases h : legEnergy c k ∈ I i <;> simp [weightAmp, Pi.smul_apply, S, h]
    rw [hWeight, annulus_indicator_pair, pair_norm_sq (annulus_indicator_valid hS ha),
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hBase : d ≤ normAmp (S.indicator f) ^ 2 := (hRead f hf) ▸ hMass i
  have hBaseNorm : Real.sqrt d ≤ normAmp (S.indicator f) := by
    have hNonneg : 0 ≤ normAmp (S.indicator f) := Real.sqrt_nonneg _
    simpa only [Real.sqrt_sq hNonneg] using Real.sqrt_le_sqrt hBase
  have hDifference : S.indicator g - S.indicator f = S.indicator (g - f) := by
    funext k
    by_cases h : k ∈ S <;> simp [h, Pi.sub_apply]
  have hMaskedClose : normAmp (S.indicator g - S.indicator f) ≤ b := by
    rw [hDifference]
    exact (annulus_indicator_contracts hS (amplitude_sub hg hf)).trans hClose
  have hfS := annulus_indicator_valid hS hf
  have hgS := annulus_indicator_valid hS hg
  have hTriangle :
      normAmp (S.indicator f) ≤ normAmp (S.indicator g) +
        normAmp (S.indicator g - S.indicator f) := by
    rw [← ampLp_norm hfS, ← ampLp_norm hgS, ← ampLp_norm (amplitude_sub hgS hfS),
      ampLp_sub hgS hfS]
    calc
      _ = ‖ampLp (S.indicator g) - (ampLp (S.indicator g) - ampLp (S.indicator f))‖ := by
        rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hNorm : Real.sqrt d / 2 ≤ normAmp (S.indicator g) := by
    linarith
  have hSquare := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg d) (by norm_num)) hNorm 2
  rw [div_pow, Real.sq_sqrt hd.le] at hSquare
  rw [hRead g hg]
  linarith

end QG.Scalar.Fields
