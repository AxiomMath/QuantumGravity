import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedConvolutionBound

/-! The shifted divided product with physical low factors and cylindrical L²
high factors. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 1500000 in
/-- Bound the divided convolution at ordinary derivative order `2*m` without
requiring the coefficient or its lifted gradient in order-`2*m` Fourier L¹.
The coefficient's high price multiplies only the order-four divided price of
the input. -/
theorem exists_carrierDividedRescaledNorm_convolution_physical_tame_le
    {m : ℕ} (hm : 3 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ) (a : CylinderL1) (da : Axis → CylinderL1)
      (f : CylinderL2) {B H E Elow : ℝ}, 0 ≤ B → 0 ≤ H → 0 ≤ E → 0 ≤ Elow →
      (∀ i, ⇑(da i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a) →
      ModeConjugateSymmetric (fun l k => a (l,k)) →
      (∀ i, ModeConjugateSymmetric (fun l k => da i (l,k))) →
      ModeConjugateSymmetric (fun l k => f (l,k)) →
      (∀ t x, ‖(evalMode 0 (fun l k => a (l,k)) t x).re‖ ≤ B) →
      (∀ i t x, ‖(evalMode 0 (fun l k => da i (l,k)) t x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l k => a (l,k)) ≤ ENNReal.ofReal H →
      (∀ i, carrierRescaledNorm ε m (fun l k => da i (l,k)) ≤ ENNReal.ofReal H) →
      carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal E →
      carrierDividedRescaledNorm ε Q 2 f ≤ ENNReal.ofReal Elow →
      carrierDividedRescaledNorm ε Q m (cylinderConvolution a f) ≤
        ENNReal.ofReal (C * (B * E + H * ε ^ (-3/2 : ℝ) * Elow)) := by
  obtain ⟨KL,hKL,hFourier⟩ := exists_cylinderRescaledL1_bound
  obtain ⟨KS,hKS,hSup⟩ := exists_cylinderRescaled_sup_bound
  let A : ℝ≥0∞ := ‖((auxFourierNormalization : ℝ) : ℂ)‖ₑ⁻¹ *
    ((Fintype.card (Fin (2*m) → Option Index) : ℝ≥0∞) * 2^(2*m))
  let L := max 1 (Real.exp (Real.log (2 * ((2*m : ℕ) : ℝ)) * ((2*m : ℕ) : ℝ)^2))
  have hN : ‖((auxFourierNormalization : ℝ) : ℂ)‖ₑ ≠ 0 :=
    enorm_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by dsimp [auxFourierNormalization]; positivity))
  have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_lt_top_iff.mpr (Or.inl (by norm_num))).ne)
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  let C₀ := A.toReal * L * max 1 KS.toReal
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨7 * C₀, by positivity, ?_⟩
  intro ε hε hε₁ Q a da f B H E Elow hB hH hE hElow hda har hdar hfr hBa hBda hHa hHda hEf hElowf
  let G (i : Option Axis) := carrierDividedPart Q i f
  let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l k => v (l,k))
  let b := ε ^ (-3/2 : ℝ)
  have hb : 0 ≤ b := Real.rpow_nonneg hε.le _
  have hGH (i : Option Axis) : N (G i) ≤ ENNReal.ofReal E :=
    (carrierRescaledNorm_dividedPart_le ε Q m i f).trans hEf
  have hGL (i : Option Axis) : carrierRescaledNorm ε 2 (fun l k => G i (l,k)) ≤ ENNReal.ofReal Elow :=
    (carrierRescaledNorm_dividedPart_le ε Q 2 i f).trans hElowf
  have hMeas (i : Option Axis) (l : ℤ) : Measurable (fun k => G i (l,k)) :=
    (Lp.stronglyMeasurable (G i)).measurable.comp (measurable_const.prodMk measurable_id)
  have hG₁ (i : Option Axis) : MemLp (⇑(G i)) 1 phaseFrequencyMeasure := by
    rw [memLp_iff, eLpNorm_cylinderMode_L1_eq _ (hMeas i)]
    exact ((hFourier hε (hMeas i)).trans (mul_le_mul_right (hGL i) _)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hKL ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have hBpart (i : Option Axis) (t : ℝ) (x : Space3) :
      ‖(evalMode 0 (fun l k => G i (l,k)) t x).re‖ ≤ KS.toReal * (b * Elow) := by
    have he := (hSup hε (hMeas i) 0 t x).trans (mul_le_mul_right (hGL i) _)
    have hf : KS * ENNReal.ofReal b * ENNReal.ofReal Elow ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hKS.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hh := ENNReal.toReal_mono hf he
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb,
      ENNReal.toReal_ofReal hElow] at hh
    exact (Complex.abs_re_le_norm _).trans (hh.trans_eq (mul_assoc _ _ _))
  let J := C₀ * (B * E + H * b * Elow)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hp (v : CylinderL1) (i : Option Axis)
      (hvr : ModeConjugateSymmetric (fun l k => v (l,k)))
      (hVb : ∀ t x, ‖(evalMode 0 (fun l k => v (l,k)) t x).re‖ ≤ B)
      (hVH : carrierRescaledNorm ε m (fun l k => v (l,k)) ≤ ENNReal.ofReal H) :
      N (cylinderConvolution v (G i)) ≤ ENNReal.ofReal J := by
    have hTmp := eLpNorm_cylinderRescaledMode_convolution_physical_tame_le v (G i) hε hε₁ hm
      hB (by positivity : 0 ≤ KS.toReal * (b * Elow)) (hG₁ i) hVb (hBpart i)
      hvr (carrierDividedPart_conjugateSymmetric Q i f hfr) (hVH.trans_lt ENNReal.ofReal_lt_top)
      ((hGH i).trans_lt ENNReal.ofReal_lt_top)
    let P := carrierRescaledNorm ε m (fun l k => v (l,k))
    have hTmp' : N (cylinderConvolution v (G i)) ≤ A *
        ENNReal.ofReal (L * (B * (N (G i)).toReal + P.toReal * (KS.toReal * (b * Elow)))) := by
      simpa only [A, mul_assoc] using hTmp
    have hP : P.toReal ≤ H := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hVH).trans_eq
      (ENNReal.toReal_ofReal hH)
    have hV : (N (G i)).toReal ≤ E := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGH i)).trans_eq
      (ENNReal.toReal_ofReal hE)
    refine hTmp'.trans ?_
    have hpos : 0 ≤ L * (B * (N (G i)).toReal + P.toReal * (KS.toReal * (b * Elow))) := by positivity
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hM₁ : 1 ≤ max 1 KS.toReal := le_max_left _ _
    have hM₂ : KS.toReal ≤ max 1 KS.toReal := le_max_right _ _
    have h₁ : B * (N (G i)).toReal ≤ max 1 KS.toReal * (B * E) :=
      (mul_le_mul_of_nonneg_left hV hB).trans (le_mul_of_one_le_left (by positivity) hM₁)
    have h₂ : P.toReal * (KS.toReal * (b * Elow)) ≤ max 1 KS.toReal * (H * b * Elow) := by
      calc
        _ ≤ H * (KS.toReal * (b * Elow)) := mul_le_mul_of_nonneg_right hP (by positivity)
        _ = KS.toReal * (H * b * Elow) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM₂ (by positivity)
    calc
      _ = (A.toReal * L) * (B * (N (G i)).toReal + P.toReal * (KS.toReal * (b * Elow))) := by ring
      _ ≤ (A.toReal * L) * (max 1 KS.toReal * (B * E + H * b * Elow)) :=
        mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm) (by positivity)
      _ = J := by dsimp [J,C₀]; ring
  refine (carrierDividedRescaledNorm_convolution_le_bessel_parts ε Q m a da f hda).trans ?_
  change N (cylinderConvolution a (G none)) +
    (∑ i : Axis, (N (cylinderConvolution a (G (some i))) + N (cylinderConvolution (da i) (G (some i))))) ≤ _
  refine (add_le_add (hp a none har hBa hHa) (Finset.sum_le_sum fun i _ =>
    add_le_add (hp a (some i) har hBa hHa) (hp (da i) (some i) (hdar i) (hBda i) (hHda i)))).trans ?_
  rw [← ENNReal.ofReal_add hJ hJ, Finset.sum_const, Finset.card_univ]
  have hCard : Fintype.card Axis = 3 := by rfl
  rw [hCard, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add hJ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by dsimp [J,b]; ring_nf; exact le_rfl)

end QG.Scalar.Geometry.AuxiliaryPrice
