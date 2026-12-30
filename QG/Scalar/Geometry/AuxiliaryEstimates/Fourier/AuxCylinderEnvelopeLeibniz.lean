import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Leibniz's rule for ordinary angular and spatial derivatives on the
full frequency cylinder. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The ordinary angular symbol followed by the three unmodulated spatial
symbols. The carrier parameter does not enter these derivatives. -/
def cylinderEnvelopeSymbol (i : Index) (p : PhaseFrequency) : ℂ :=
  Fin.cases (Complex.I * (p.1 : ℂ)) (fun j => auxModeMultiplier 0 j p.1 p.2) i

theorem cylinderEnvelopeSymbol_add (i : Index) (p q : PhaseFrequency) :
    cylinderEnvelopeSymbol i (p + q) = cylinderEnvelopeSymbol i p + cylinderEnvelopeSymbol i q := by
  induction i using Fin.cases with
  | zero => simp [cylinderEnvelopeSymbol, mul_add]
  | succ j => exact auxModeMultiplier_add 0 j p.1 q.1 p.2 q.2

theorem cylinderEnvelopeSymbol_measurable (i : Index) : Measurable (cylinderEnvelopeSymbol i) := by
  apply measurable_from_prod_countable_right
  intro l
  induction i using Fin.cases with
  | zero =>
    change Measurable (fun _ : Space3 => Complex.I * (l : ℂ))
    exact measurable_const
  | succ j =>
    change Measurable (fun k : Space3 => auxModeMultiplier 0 j l k)
    unfold auxModeMultiplier
    fun_prop

theorem norm_cylinderEnvelopeSymbol_le (i : Index) (p : PhaseFrequency) :
    ‖cylinderEnvelopeSymbol i p‖ ≤ Real.sqrt (1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2) := by
  induction i using Fin.cases with
  | zero =>
    change ‖Complex.I * (p.1 : ℂ)‖ ≤ _
    rw [show (p.1 : ℂ) = ((p.1 : ℝ) : ℂ) by norm_cast, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ‖p.2‖])
  | succ j =>
    change ‖auxModeMultiplier 0 j p.1 p.2‖ ≤ _
    have h : ‖auxModeMultiplier 0 j p.1 p.2‖ ≤ ‖p.2‖ := by
      simpa [shiftedFrequency] using norm_auxModeMultiplier_le 0 j p.1 p.2
    exact h.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (p.1 : ℝ)]))

/-- A selected subset of differentiation slots. Repeated directions retain
their multiplicity because the slots are distinct. -/
def cylinderEnvelopeJet {m : ℕ} (I : Fin m → Index) (S : Finset (Fin m))
    (f : PhaseFrequency → ℂ) (p : PhaseFrequency) : ℂ :=
  (∏ i ∈ S, cylinderEnvelopeSymbol (I i) p) * f p

theorem cylinderEnvelopeJet_measurable {m : ℕ} (I : Fin m → Index) (S : Finset (Fin m))
    {f : PhaseFrequency → ℂ} (hf : Measurable f) : Measurable (cylinderEnvelopeJet I S f) :=
  (Finset.measurable_prod _ fun i _ => cylinderEnvelopeSymbol_measurable (I i)).mul hf

/-- Ordinary envelope derivatives through order twice the weight index
are bounded by the corresponding cylindrical Sobolev weight. -/
theorem norm_cylinderEnvelopeJet_le {m s : ℕ} (I : Fin m → Index) (S : Finset (Fin m))
    (hS : S.card ≤ 2 * s) (f : PhaseFrequency → ℂ) (p : PhaseFrequency) :
    ‖cylinderEnvelopeJet I S f p‖ ≤ ‖cylinderWeightedMode s (fun l k => f (l, k)) p‖ := by
  let b := 1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb₁ : 1 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by dsimp [b]; nlinarith)
  have hpow : (Real.sqrt b) ^ (2 * s) = b ^ s := by rw [pow_mul, Real.sq_sqrt hb]
  change ‖(∏ i ∈ S, cylinderEnvelopeSymbol (I i) p) * f p‖ ≤ ‖((b ^ s : ℝ) : ℂ) * f p‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hb _), norm_prod]
  refine mul_le_mul_of_nonneg_right ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_cylinderEnvelopeSymbol_le (I i) p)).trans ?_) (norm_nonneg _)
  rw [Finset.prod_const]
  exact (pow_le_pow_right₀ hb₁ hS).trans_eq hpow

theorem memLp_cylinderEnvelopeJet_of_weighted {m s : ℕ} (I : Fin m → Index)
    (S : Finset (Fin m)) (hS : S.card ≤ 2 * s) {f : PhaseFrequency → ℂ}
    (hf : Measurable f) {p : ℝ≥0∞}
    (hW : MemLp (cylinderWeightedMode s (fun l k => f (l, k))) p phaseFrequencyMeasure) :
    MemLp (cylinderEnvelopeJet I S f) p phaseFrequencyMeasure :=
  hW.of_le (cylinderEnvelopeJet_measurable I S hf).aestronglyMeasurable
    (Eventually.of_forall (norm_cylinderEnvelopeJet_le I S hS f))

/-- The weighted L¹ configuration price also bounds its envelope
derivatives directly, without a cylindrical L² assumption on the value. -/
theorem eLpNorm_cylinderEnvelopeJet_sourceDensity_le {m : ℕ} (s : ℕ) (I : Fin m → Index)
    (S : Finset (Fin m)) (hS : S.card ≤ s) (a : HarmonicLp 1) :
    eLpNorm (cylinderEnvelopeJet I S (fun p => sourceDensity s a p.1 p.2)) 1 phaseFrequencyMeasure ≤
      ‖a‖ₑ := by
  let f := sourceDensity s a
  let F (p : PhaseFrequency) := weightedMode s f p.1 p.2
  have hf (l : ℤ) : Measurable (f l) := sourceDensity_measurable s a l
  have hF : Measurable F := measurable_from_prod_countable_right fun l =>
    (Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.mul (hf l)
  have hf' : Measurable (fun q : PhaseFrequency => f q.1 q.2) :=
    measurable_from_prod_countable_right hf
  have hjet := cylinderEnvelopeJet_measurable I S hf'
  have hcmp (p : PhaseFrequency) : ‖cylinderEnvelopeJet I S (fun q => f q.1 q.2) p‖ ≤ ‖F p‖ := by
    let b := Real.sqrt (1 + (p.1 : ℝ) ^ 2) * bracket p.2
    have hb₀ : Real.sqrt (1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2) ≤ b := by
      dsimp [b, bracket]
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_nonneg (sq_nonneg (p.1 : ℝ)) (sq_nonneg ‖p.2‖)]
    have hb₁ : 1 ≤ b := (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ‖p.2‖])).trans hb₀
    change ‖(∏ i ∈ S, cylinderEnvelopeSymbol (I i) p) * f p.1 p.2‖ ≤ ‖weightedMode s f p.1 p.2‖
    rw [norm_mul, norm_prod, norm_weightedMode]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      (norm_cylinderEnvelopeSymbol_le (I i) p).trans hb₀)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hb₁ hS
  refine (eLpNorm_mono_ae hjet.aestronglyMeasurable (Eventually.of_forall hcmp)).trans_eq ?_
  change eLpNorm F 1 phaseFrequencyMeasure = _
  rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable, phaseFrequencyMeasure,
    lintegral_prod _ hF.enorm.aemeasurable, lintegral_count, ← modeSourceNorm_sourceDensity s a]
  exact tsum_congr fun l =>
    (eLpNorm_one_eq_lintegral_enorm (weightedMode_measurable (hf l).aestronglyMeasurable)).symm

/-- The complete ordinary-envelope Leibniz expansion of the cylinder
convolution. The complement indexes the derivatives falling on the L²
factor. -/
private theorem cylinderEnvelopeJet_convolution_of_exists {m : ℕ} (I : Fin m → Index)
    {f g : PhaseFrequency → ℂ}
    (hsplit : ∀ᵐ p ∂phaseFrequencyMeasure, ∀ S : Finset (Fin m),
      Integrable (fun q => cylinderEnvelopeJet I S f q *
        cylinderEnvelopeJet I (Finset.univ \ S) g (p - q)) phaseFrequencyMeasure) :
    cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) =ᵐ[phaseFrequencyMeasure]
      fun p => ∑ S ∈ Finset.univ.powerset,
        cylinderConvolutionRaw (cylinderEnvelopeJet I S f)
          (cylinderEnvelopeJet I (Finset.univ \ S) g) p := by
  filter_upwards [hsplit] with p hp
  change (∏ i, cylinderEnvelopeSymbol (I i) p) * (∫ q, f q * g (p - q) ∂phaseFrequencyMeasure) =
    ∑ S ∈ Finset.univ.powerset, ∫ q, cylinderEnvelopeJet I S f q *
      cylinderEnvelopeJet I (Finset.univ \ S) g (p - q) ∂phaseFrequencyMeasure
  rw [← integral_const_mul, ← integral_finsetSum _ (fun S _ => hp S)]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have hadd (i : Fin m) : cylinderEnvelopeSymbol (I i) p =
      cylinderEnvelopeSymbol (I i) q + cylinderEnvelopeSymbol (I i) (p - q) := by
    rw [← cylinderEnvelopeSymbol_add, show q + (p - q) = p by abel]
  simp only [hadd, Finset.prod_add, Finset.sum_mul, cylinderEnvelopeJet]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- Each term in the ordinary-envelope Leibniz expansion can price either
factor in L¹ and the other in L², according to where the derivatives land. -/
theorem cylinderEnvelopeJet_convolution_of_mixed_prices {m : ℕ} (I : Fin m → Index)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hprice : ∀ S : Finset (Fin m),
      (MemLp (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 2 phaseFrequencyMeasure) ∨
      (MemLp (cylinderEnvelopeJet I S f) 2 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 1 phaseFrequencyMeasure)) :
    cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) =ᵐ[phaseFrequencyMeasure]
      fun p => ∑ S ∈ Finset.univ.powerset,
        cylinderConvolutionRaw (cylinderEnvelopeJet I S f)
          (cylinderEnvelopeJet I (Finset.univ \ S) g) p := by
  apply cylinderEnvelopeJet_convolution_of_exists I
  apply ae_all_iff.mpr
  intro S
  have hfS := cylinderEnvelopeJet_measurable I S hf
  have hgS := cylinderEnvelopeJet_measurable I (Finset.univ \ S) hg
  rcases hprice S with ⟨hF, hG⟩ | ⟨hF, hG⟩
  · exact cylinderConvolutionRaw_exists_ae hfS hgS hF hG
  · exact cylinderConvolutionRaw_exists_ae_right hfS hgS hF hG

theorem cylinderEnvelopeJet_convolution {m : ℕ} (I : Fin m → Index)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfp : ∀ S : Finset (Fin m), MemLp (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure)
    (hgp : ∀ S : Finset (Fin m), MemLp (cylinderEnvelopeJet I S g) 2 phaseFrequencyMeasure) :
    cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) =ᵐ[phaseFrequencyMeasure]
      fun p => ∑ S ∈ Finset.univ.powerset,
        cylinderConvolutionRaw (cylinderEnvelopeJet I S f)
          (cylinderEnvelopeJet I (Finset.univ \ S) g) p :=
  cylinderEnvelopeJet_convolution_of_mixed_prices I hf hg (fun S => Or.inl ⟨hfp S, hgp _⟩)

/-- After removing the term with no derivatives on the coefficient, the
ordinary differentiated product has exactly the remaining split terms. -/
theorem cylinderEnvelopeJet_convolution_commutator {m : ℕ} (I : Fin m → Index)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hprice : ∀ S : Finset (Fin m),
      (MemLp (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 2 phaseFrequencyMeasure) ∨
      (MemLp (cylinderEnvelopeJet I S f) 2 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 1 phaseFrequencyMeasure)) :
    (cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) -
      cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g)) =ᵐ[phaseFrequencyMeasure]
      fun p => ∑ S ∈ Finset.univ.powerset.erase ∅,
        cylinderConvolutionRaw (cylinderEnvelopeJet I S f)
          (cylinderEnvelopeJet I (Finset.univ \ S) g) p := by
  classical
  filter_upwards [cylinderEnvelopeJet_convolution_of_mixed_prices I hf hg hprice] with p hp
  let T (S : Finset (Fin m)) := cylinderConvolutionRaw (cylinderEnvelopeJet I S f)
    (cylinderEnvelopeJet I (Finset.univ \ S) g) p
  have hempty : cylinderEnvelopeJet I ∅ f = f := by
    funext q
    simp [cylinderEnvelopeJet]
  have hzero : T ∅ = cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g) p := by
    simp [T, hempty]
  change cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) p = ∑ S ∈ Finset.univ.powerset, T S at hp
  change cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) p -
    cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g) p =
      ∑ S ∈ Finset.univ.powerset.erase ∅, T S
  rw [hp, ← hzero, ← Finset.sum_erase_add _ _ (by simp : (∅ : Finset (Fin m)) ∈ Finset.univ.powerset),
    add_sub_cancel_right]

end QG.Scalar.Geometry.AuxiliaryPrice
