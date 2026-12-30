import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeCoefficient
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The envelope commutator in the compressed Fourier evolution. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped Convolution ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

local instance cylinderEnvelopeCutSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

local instance cylinderEnvelopeCutRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

private theorem memLp_cylinderCutEnvelopeSymbol {m : ℕ} (I : Fin m → Index)
    (n : ℕ) :
    MemLp ((cylinderCutSet n).indicator (fun p => ∏ j, cylinderEnvelopeSymbol (I j) p))
      ∞ phaseFrequencyMeasure := by
  have hmeas : Measurable (fun p => ∏ j, cylinderEnvelopeSymbol (I j) p) :=
    Finset.measurable_prod _ fun j _ => cylinderEnvelopeSymbol_measurable (I j)
  let B := Real.sqrt (1 + 2 * (n : ℝ) ^ 2)
  apply memLp_top_of_bound (hmeas.indicator (cylinderCutSet_measurable n)).aestronglyMeasurable (B ^ m)
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hp, norm_prod]
    have hl : |(p.1 : ℝ)| ≤ n := hp.1
    have hk : ‖p.2‖ ≤ n := by simpa [mem_closedBall, dist_eq_norm] using hp.2
    have hl₂ := pow_le_pow_left₀ (abs_nonneg _) hl 2
    have hk₂ := pow_le_pow_left₀ (norm_nonneg _) hk 2
    rw [sq_abs] at hl₂
    have hB : Real.sqrt (1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2) ≤ B :=
      Real.sqrt_le_sqrt (by linarith)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
        (fun j _ => norm_nonneg (cylinderEnvelopeSymbol (I j) p))
        (fun j _ => (norm_cylinderEnvelopeSymbol_le (I j) p).trans hB))
  · rw [indicator_of_notMem hp, norm_zero]
    exact pow_nonneg (Real.sqrt_nonneg _) _

/-- The selected ordinary derivatives on the Galerkin range, realized as
a bounded Fourier multiplier on cylindrical L². -/
def cylinderCutEnvelopeJet {m : ℕ} (I : Fin m → Index) (n : ℕ) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL phaseFrequencyMeasure ∞ 2 2)
    ((memLp_cylinderCutEnvelopeSymbol I n).toLp _)

theorem cylinderCutEnvelopeJet_ae {m : ℕ} (I : Fin m → Index) (n : ℕ) (v : CylinderL2) :
    ⇑(cylinderCutEnvelopeJet I n v) =ᵐ[phaseFrequencyMeasure]
      (cylinderCutSet n).indicator (cylinderEnvelopeJet I Finset.univ v) := by
  let w := (cylinderCutSet n).indicator (fun p => ∏ j, cylinderEnvelopeSymbol (I j) p)
  let hw := memLp_cylinderCutEnvelopeSymbol I n
  filter_upwards [((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hw.toLp w) v), hw.coeFn_toLp]
    with p h hp
  change (cylinderCutEnvelopeJet I n v) p = (hw.toLp w) p * v p at h
  rw [h, hp]
  by_cases hcut : p ∈ cylinderCutSet n <;> simp [hcut, cylinderEnvelopeJet]

theorem cylinderCutEnvelopeJet_ae_of_projected {m : ℕ} (I : Fin m → Index)
    (n : ℕ) (v : CylinderL2) (hv : cylinderCut n v = v) :
    ⇑(cylinderCutEnvelopeJet I n v) =ᵐ[phaseFrequencyMeasure]
      cylinderEnvelopeJet I Finset.univ v := by
  filter_upwards [cylinderCutEnvelopeJet_ae I n v, cylinderCut_ae n v] with p hj hp
  rw [hv] at hp
  rw [hj]
  by_cases hcut : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hcut]
  · rw [indicator_of_notMem hcut] at hp ⊢
    simp [cylinderEnvelopeJet, hp]

theorem cylinderCutEnvelopeJet_cut {m : ℕ} (I : Fin m → Index) (n : ℕ) (v : CylinderL2) :
    cylinderCutEnvelopeJet I n (cylinderCut n v) = cylinderCutEnvelopeJet I n v := by
  apply Lp.ext
  filter_upwards [cylinderCutEnvelopeJet_ae I n (cylinderCut n v),
    cylinderCutEnvelopeJet_ae I n v, cylinderCut_ae n v] with p hj hv hp
  by_cases hcut : p ∈ cylinderCutSet n <;> simp [hj, hv, hp, hcut, cylinderEnvelopeJet]

theorem cylinderCut_cutEnvelopeJet {m : ℕ} (I : Fin m → Index) (n : ℕ) (v : CylinderL2) :
    cylinderCut n (cylinderCutEnvelopeJet I n v) = cylinderCutEnvelopeJet I n v := by
  apply Lp.ext
  filter_upwards [cylinderCut_ae n (cylinderCutEnvelopeJet I n v),
    cylinderCutEnvelopeJet_ae I n v] with p hp hv
  by_cases hcut : p ∈ cylinderCutSet n <;> simp [hp, hv, hcut]

theorem cylinderCutEnvelopeJet_cutDerivative {m : ℕ} (I : Fin m → Index)
    (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    cylinderCutEnvelopeJet I n (cylinderCutDerivative Q n i v) =
      cylinderCutDerivative Q n i (cylinderCutEnvelopeJet I n v) := by
  apply Lp.ext
  filter_upwards [cylinderCutEnvelopeJet_ae I n (cylinderCutDerivative Q n i v),
    cylinderCutDerivative_ae Q n i (cylinderCutEnvelopeJet I n v),
    cylinderCutEnvelopeJet_ae I n v, cylinderCutDerivative_ae Q n i v] with p hj hd hv hu
  by_cases hcut : p ∈ cylinderCutSet n
  · simp only [hj, hd, indicator_of_mem hcut, cylinderEnvelopeJet, hu, hv]
    ring
  · simp only [hj, hd, indicator_of_notMem hcut]

/-- On a projected input, the compressed commutator is the projection
of the ordinary full-cylinder commutator. -/
theorem cylinderCutEnvelopeJet_commutator_ae {m : ℕ} (I : Fin m → Index) (n : ℕ)
    (f : CylinderL1) (g : CylinderL2) (hg : cylinderCut n g = g) :
    ⇑(cylinderCutEnvelopeJet I n (cylinderCut n (cylinderConvolution f g)) -
      cylinderCut n (cylinderConvolution f (cylinderCutEnvelopeJet I n g)) : CylinderL2)
      =ᵐ[phaseFrequencyMeasure] (cylinderCutSet n).indicator
        (cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) -
          cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g)) := by
  let P := cylinderCut n
  let J := cylinderCutEnvelopeJet I n
  let A := cylinderConvolution f
  have hAJ : ⇑(A (J g)) =ᵐ[phaseFrequencyMeasure]
      cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g) :=
    (cylinderConvolution_ae f (J g)).trans (EventuallyEq.of_eq
      (convolution_congr _ EventuallyEq.rfl (cylinderCutEnvelopeJet_ae_of_projected I n g hg)))
  filter_upwards [Lp.coeFn_sub (J (P (A g))) (P (A (J g))),
    cylinderCutEnvelopeJet_ae I n (P (A g)), cylinderCut_ae n (A g), cylinderCut_ae n (A (J g)),
    cylinderConvolution_ae f g, hAJ] with p hsub hjet hcut hlead hconv hcomm
  change (P (A g)) p = _ at hcut
  change (A g) p = _ at hconv
  change (J (P (A g)) - P (A (J g))) p = _
  rw [hsub, Pi.sub_apply, hjet, hlead]
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [indicator_of_mem hp, Pi.sub_apply, cylinderEnvelopeJet, hcut, hconv, hcomm]
  · simp only [indicator_of_notMem hp, sub_zero]

/-- The projected spatial forcing uses only the order-(2r) envelope norm
of the projected rate. The constant depends on the derivative count and
the carrier's contribution on the selected axis, uniformly in the cut. -/
theorem enorm_cylinderCutEnvelopeJet_coefficient_commutator_le {m s r : ℕ}
    (I : Fin m → Index) (hs : m ≤ s) (hr : m ≤ 2 * r) (Q : ℝ) (n : ℕ) (i : Axis)
    (a : HarmonicLp 1) (v : CylinderL2)
    (hW : MemLp (cylinderWeightedMode r (fun l k => cylinderCut n v (l, k))) 2 phaseFrequencyMeasure) :
    let P := cylinderCut n
    let J := cylinderCutEnvelopeJet I n
    let A := cylinderConvolution (normalizedCylinderCoefficient s a)
    let g := cylinderCutDerivative Q n i (P v)
    ‖J (P (A g)) - P (A (J g))‖ₑ ≤
      (↑(2 ^ m - 1 : ℕ) : ℝ≥0∞) *
        ((‖(auxFourierNormalization : ℂ)‖ₑ * ‖a‖ₑ) *
          (ENNReal.ofReal (1 + |Q| * kr i 2) *
            eLpNorm (cylinderWeightedMode r (fun l k => P v (l, k))) 2 phaseFrequencyMeasure)) := by
  let P := cylinderCut n
  let J := cylinderCutEnvelopeJet I n
  let f := normalizedCylinderCoefficient s a
  let A := cylinderConvolution f
  let g := cylinderCutDerivative Q n i (P v)
  let d := cylinderDerivativeDensity Q i (P v)
  have hPg : P g = g := cylinderCut_cutDerivative Q n i (P v)
  have hd : ⇑g =ᵐ[phaseFrequencyMeasure] d := cylinderCutDerivative_ae_uncut Q n i v
  have hdJ : cylinderEnvelopeJet I Finset.univ g =ᵐ[phaseFrequencyMeasure]
      cylinderEnvelopeJet I Finset.univ d :=
    hd.mono fun p hp => by simp only [cylinderEnvelopeJet, hp]
  have hTop : MemLp (cylinderEnvelopeJet I Finset.univ d) 2 phaseFrequencyMeasure :=
    (Lp.memLp (J g)).ae_eq ((cylinderCutEnvelopeJet_ae_of_projected I n g hPg).trans hdJ)
  have hconv : cylinderConvolutionRaw f g = cylinderConvolutionRaw f d :=
    convolution_congr _ EventuallyEq.rfl hd
  have hconvJ : cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g) =
      cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ d) :=
    convolution_congr _ EventuallyEq.rfl hdJ
  have hproj := cylinderCutEnvelopeJet_commutator_ae I n f g hPg
  rw [hconv, hconvJ] at hproj
  change ‖J (P (A g)) - P (A (J g))‖ₑ ≤ _
  rw [Lp.enorm_def, eLpNorm_congr_ae hproj]
  apply (eLpNorm_indicator_le _ (cylinderCutSet_measurable n).nullMeasurableSet).trans
  exact eLpNorm_cylinderEnvelopeJet_coefficient_commutator_le I hs hr Q i a
    (Lp.stronglyMeasurable (P v)).measurable hW hTop

/-- The projected time-coefficient commutator needs at most `m - 1`
ordinary derivatives on the time rate. Its bound has no carrier or
cutoff factor. -/
theorem enorm_cylinderCutEnvelopeJet_time_commutator_le {m s r : ℕ}
    (I : Fin m → Index) (hs : m ≤ s) (hr : m ≤ 2 * r + 1) (n : ℕ)
    (a : HarmonicLp 1) (v : CylinderL2)
    (hW : MemLp (cylinderWeightedMode r (fun l k => cylinderCut n v (l, k))) 2 phaseFrequencyMeasure) :
    let P := cylinderCut n
    let J := cylinderCutEnvelopeJet I n
    let A := cylinderConvolution (normalizedCylinderCoefficient s a)
    let g := P v
    ‖J (P (A g)) - P (A (J g))‖ₑ ≤
      (↑(2 ^ m - 1 : ℕ) : ℝ≥0∞) *
        ((‖(auxFourierNormalization : ℂ)‖ₑ * ‖a‖ₑ) *
          eLpNorm (cylinderWeightedMode r (fun l k => g (l, k))) 2 phaseFrequencyMeasure) := by
  let P := cylinderCut n
  let J := cylinderCutEnvelopeJet I n
  let f := normalizedCylinderCoefficient s a
  let A := cylinderConvolution f
  let g := P v
  have hPg : P g = g := cylinderCut_idem n v
  have hg : Measurable (⇑g) := (Lp.stronglyMeasurable g).measurable
  have hTop : MemLp (cylinderEnvelopeJet I Finset.univ g) 2 phaseFrequencyMeasure :=
    (Lp.memLp (J g)).ae_eq (cylinderCutEnvelopeJet_ae_of_projected I n g hPg)
  change ‖J (P (A g)) - P (A (J g))‖ₑ ≤ _
  rw [Lp.enorm_def, eLpNorm_congr_ae (cylinderCutEnvelopeJet_commutator_ae I n f g hPg)]
  apply (eLpNorm_indicator_le _ (cylinderCutSet_measurable n).nullMeasurableSet).trans
  apply eLpNorm_cylinderEnvelopeJet_commutator_le_of_left_L1 I
    (Lp.stronglyMeasurable f).measurable hg
    (‖(auxFourierNormalization : ℂ)‖ₑ * ‖a‖ₑ) _ (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)
    hW.eLpNorm_lt_top
  · intro S
    have hS : S.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ S)
    exact eLpNorm_cylinderEnvelopeJet_normalizedCoefficient_le s I S (hS.trans hs) a
  · intro S hS
    exact eLpNorm_mono_ae (cylinderEnvelopeJet_measurable I S hg).aestronglyMeasurable
      (Eventually.of_forall (norm_cylinderEnvelopeJet_le I S (by omega) g))
  · exact hTop

end QG.Scalar.Geometry.AuxiliaryPrice
