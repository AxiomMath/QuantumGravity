import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierTimeBlockTopDefect

/-! The divided time-block inverse and its defect with a fixed Fourier L¹
coefficient and a developed tame coefficient. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierDividedRescaledNorm_add_le carrierDividedRescaledNorm_neg carrierDividedRescaledNorm_cut_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

set_option maxHeartbeats 1600000 in
/-- The divided inverse absorbs the fixed coefficient by weighted Young
and its increment by the physical tame bound. -/
theorem exists_carrierDividedRescaledNorm_timeBlock_split {m : ℕ} (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ) (n : ℕ)
      (a a₀ : CylinderL1) (dD : Axis → CylinderL1) {F B H : ℝ}, 0 ≤ F → 0 ≤ B → 0 ≤ H →
      ‖a‖ < 1 → F + C * (B + H * ε ^ (-3/2 : ℝ)) ≤ 1 / 2 →
      carrierDividedCoefficientPrice ε Q m a₀ ≤ ENNReal.ofReal F →
      let D := a - a₀
      (∀ i, ⇑(dD i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i D) →
      ((fun p => a (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (a p)) →
      ModeConjugateSymmetric (fun l k => D (l,k)) →
      (∀ i, ModeConjugateSymmetric (fun l k => dD i (l,k))) →
      (∀ t x, ‖(evalMode 0 (fun l k => D (l,k)) t x).re‖ ≤ B) →
      (∀ i t x, ‖(evalMode 0 (fun l k => dD i (l,k)) t x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l k => D (l,k)) ≤ ENNReal.ofReal H →
      (∀ i, carrierRescaledNorm ε m (fun l k => dD i (l,k)) ≤ ENNReal.ofReal H) →
      let P := cylinderCut n
      let W := carrierDividedRescaledNorm ε Q m
      let I := Ring.inverse (cylinderTimeBlock n a)
      (∀ f : CylinderL2, cylinderRealityReflection f = f → W (I (P f)) ≤ 2 * W (P f)) ∧
      (∀ (f : CylinderL2) {E Elow : ℝ}, cylinderRealityReflection f = f → 0 ≤ E → 0 ≤ Elow →
          W (f - P f) ≤ ENNReal.ofReal E →
          carrierDividedRescaledNorm ε Q 2 (f - P f) ≤ ENNReal.ofReal Elow →
          W (I (P (f + cylinderConvolution a f)) - P f) ≤
            ENNReal.ofReal (2 * ((F + C*B) * E + C*H * ε ^ (-3/2 : ℝ) * Elow))) := by
  obtain ⟨C,hC,hConv⟩ := exists_carrierDividedRescaledNorm_convolution_physical_tame_le hm
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ Q n a a₀ dD F B H hF hB hH ha hSmall hA₀ D hdD har hDr hdDr hBD hBdD hHD hHdD P W I
  have hC' (v : CylinderL2) {E Elow : ℝ} (hE : 0 ≤ E) (hElow : 0 ≤ Elow)
      (hvr : ModeConjugateSymmetric (fun l k => v (l,k)))
      (hHi : W v ≤ ENNReal.ofReal E)
      (hLo : carrierDividedRescaledNorm ε Q 2 v ≤ ENNReal.ofReal Elow) :
      W (cylinderConvolution a v) ≤
        ENNReal.ofReal ((F + C*B) * E + C*H * ε ^ (-3/2 : ℝ) * Elow) := by
    have hSplit : cylinderConvolution a v = cylinderConvolution a₀ v + cylinderConvolution D v := by
      conv_lhs => rw [show a = a₀ + D by dsimp only [D]; abel]
      rw [map_add, add_apply]
    have hFixed := (carrierDividedRescaledNorm_convolution_le ε Q m a₀ v).trans
      (mul_le_mul' hA₀ hHi)
    rw [← ENNReal.ofReal_mul hF] at hFixed
    have hDeveloped := hConv hε hε₁ Q D dD v hB hH hE hElow hdD hDr hdDr hvr
      hBD hBdD hHD hHdD hHi hLo
    rw [hSplit]
    refine (carrierDividedRescaledNorm_add_le ε Q m _ _).trans
      ((add_le_add hFixed hDeveloped).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hInverse (f : CylinderL2) (hf : cylinderRealityReflection f = f) : W (I (P f)) ≤ 2 * W (P f) := by
    let u := I (P f)
    obtain ⟨hCut, hBlock⟩ := cylinderTimeBlock_inverse_projected n a ha f
    change P u = u at hCut
    have hu : u = P f + -(P (cylinderConvolution a u)) := by
      change cylinderTimeBlock n a u = P f at hBlock
      rw [cylinderTimeBlock_apply, hCut] at hBlock
      exact eq_add_neg_of_add_eq hBlock
    have hur : cylinderRealityReflection u = u := cylinderTimeBlock_inverse_real n a ha har f hf
    have hU : W u < ∞ := by
      rw [← hCut]
      exact carrierDividedRescaledNorm_cut_lt_top (by rwa [abs_of_pos hε]) Q m n u
    have hF : W (P f) < ∞ := carrierDividedRescaledNorm_cut_lt_top (by rwa [abs_of_pos hε]) Q m n f
    let E := (W u).toReal
    have hE : 0 ≤ E := ENNReal.toReal_nonneg
    have hEW : ENNReal.ofReal E = W u := ENNReal.ofReal_toReal hU.ne
    have hLow : carrierDividedRescaledNorm ε Q 2 u ≤ ENNReal.ofReal E :=
      (carrierDividedRescaledNorm_order_mono ε Q (by omega : 2 ≤ m) u).trans_eq hEW.symm
    have hProduct := hC' u hE hE ((cylinderRealityReflection_eq_iff _).mp hur) hEW.ge hLow
    have hProduct' : W (P (cylinderConvolution a u)) ≤ (1 / 2 : ℝ≥0∞) * W u := by
      refine (carrierDividedRescaledNorm_cut_le ε Q m n _).trans (hProduct.trans ?_)
      have he : (F + C*B) * E + C*H * ε ^ (-3/2 : ℝ) * E ≤ (1 / 2) * E := by
        rw [show (F + C*B) * E + C*H * ε ^ (-3/2 : ℝ) * E =
          (F + C * (B + H * ε ^ (-3/2 : ℝ))) * E by ring]
        exact mul_le_mul_of_nonneg_right hSmall hE
      refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hEW,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hAbs : W u ≤ W (P f) + (1 / 2 : ℝ≥0∞) * W u := by
      calc
        W u ≤ W (P f) + W (P (cylinderConvolution a u)) := by
          simpa only [carrierDividedRescaledNorm_neg] using
            (le_of_eq (congrArg W hu)).trans
              (carrierDividedRescaledNorm_add_le ε Q m (P f) (-(P (cylinderConvolution a u))))
        _ ≤ _ := add_le_add le_rfl hProduct'
    have hReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hF.ne, ENNReal.mul_ne_top (by norm_num) hU.ne⟩) hAbs
    rw [ENNReal.toReal_add hF.ne (ENNReal.mul_ne_top (by norm_num) hU.ne), ENNReal.toReal_mul,
      ENNReal.toReal_div] at hReal
    norm_num at hReal
    have hResult : (W u).toReal ≤ 2 * (W (P f)).toReal := by linarith
    simpa only [u, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hU.ne, ENNReal.ofReal_toReal hF.ne] using
      ENNReal.ofReal_le_ofReal hResult
  refine ⟨hInverse,?_⟩
  intro f E Elow hf hE hElow hHi hLo
  change W (Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) - cylinderCut n f) ≤ _
  rw [cylinderTimeBlock_inverse_undivided_sub_cut n a ha]
  let g := f - P f
  have hg : cylinderRealityReflection g = g := by
    simp [g, P, cylinderRealityReflection_cut, hf]
  have hag : cylinderRealityReflection (cylinderConvolution a g) = cylinderConvolution a g :=
    (cylinderRealityReflection_convolution a har g).trans (congrArg (cylinderConvolution a) hg)
  have hProd := hC' g hE hElow ((cylinderRealityReflection_eq_iff _).mp hg) hHi hLo
  calc
    _ ≤ 2 * W (P (cylinderConvolution a g)) := hInverse _ hag
    _ ≤ 2 * ENNReal.ofReal ((F + C*B) * E + C*H * ε ^ (-3/2 : ℝ) * Elow) :=
      mul_le_mul_right ((carrierDividedRescaledNorm_cut_le ε Q m n _).trans hProd) _
    _ = _ := by rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]

set_option maxHeartbeats 1000000 in
theorem exists_eventually_carrierTimeBlock_topDefect_split_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ)
      {F B H E η : ℝ}, 0 ≤ F → 0 ≤ B → 0 ≤ H → 0 ≤ E → 0 < η →
      F + C * (B + H * ε ^ (-3/2 : ℝ)) ≤ 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ (a a₀ : CylinderL1) (dD : Axis → CylinderL1),
      ‖a‖ < 1 →
      carrierDividedCoefficientPrice ε Q m a₀ ≤ ENNReal.ofReal F →
      let D := a - a₀
      (∀ i, ⇑(dD i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i D) →
      ((fun p => a (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (a p)) →
      ModeConjugateSymmetric (fun l k => D (l,k)) →
      (∀ i, ModeConjugateSymmetric (fun l k => dD i (l,k))) →
      (∀ t x, ‖(evalMode 0 (fun l k => D (l,k)) t x).re‖ ≤ B) →
      (∀ i t x, ‖(evalMode 0 (fun l k => dD i (l,k)) t x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l k => D (l,k)) ≤ ENNReal.ofReal H →
      (∀ i, carrierRescaledNorm ε m (fun l k => dD i (l,k)) ≤ ENNReal.ofReal H) →
      ∀ (f : CylinderL2) {e : ℝ}, cylinderRealityReflection f = f → 0 ≤ e →
        carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal E →
        carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal e →
        carrierDividedRescaledNorm ε Q m
          (Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) -
            cylinderCut n f) ≤ ENNReal.ofReal (2 * (F + C*B) * e + η) := by
  obtain ⟨C,hC,hInv⟩ := exists_carrierDividedRescaledNorm_timeBlock_split hm
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ Q F B H E η hF hB hH hE hη hs
  let L := 2 * C * H * ε^(-3/2 : ℝ)
  let d := η / (1+L)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hd : 0 < d := div_pos hη (by positivity)
  have hDle : L*d ≤ η := by
    calc
      _ ≤ (1+L)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = η := by unfold d; field_simp
  filter_upwards [eventually_carrierDividedRescaledNorm_tail_small hε hε₁ Q (by omega : 2 < m) hE hd]
    with n hn
  intro a a₀ dD ha hFixed D hdD har hDr hdDr hBD hBdD hHD hHdD f e hf he hCap hInstant
  have hHi : carrierDividedRescaledNorm ε Q m (f - cylinderCut n f) ≤ ENNReal.ofReal e := by
    simpa only [Nat.add_zero,pow_zero,inv_one,ENNReal.ofReal_one,one_mul] using
      (carrierDividedRescaledNorm_sub_cut_le_reserve hε hε₁ Q m 0 n f).trans
        (mul_le_mul' le_rfl hInstant)
  obtain ⟨_,hDefect⟩ := hInv hε hε₁ Q n a a₀ dD hF hB hH ha hs hFixed hdD har hDr hdDr hBD hBdD hHD hHdD
  refine (hDefect f hf he hd.le hHi (hn f hCap)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = 2*(F+C*B)*e + L*d := by dsimp only [L]; ring
    _ ≤ _ := add_le_add_right hDle _

end QG.Scalar.Geometry.AuxiliaryPrice
