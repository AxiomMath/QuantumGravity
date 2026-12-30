import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedRowProducts
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedWeight

/-! The projected flat source has quadratic order-twelve mean cost. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private density meanPrice from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedMeanRows
open private coeffDensity coeffDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedRowProducts

set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

/-- One pair of constants controls the order-twelve projected flat mean by its
quadratic rate size and its fixed entrance's order-fourteen mean configuration.
All ordinary Fourier L¹ prices use counting times Lebesgue measure. -/
theorem exists_meanPrice_projected_actual_flatSource_le {c : Constants}
    (P : ReducedTaylorData c) (s : ℕ) (hs : 0 < s) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
    ∀ (n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (v₀ : ReducedRate → CylinderL2)
      (G : ReducedRate → ModeDensity) (j : ReducedComponent) {h A : ℝ≥0∞}, h ≤ δ →
    let Z := configurationSources s n a u
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let T := ∑ i : Axis, cylinderCutDerivative Q n i (v₀ (i.succ,j))
    let g := (∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))) - T
    P.Fits s Z →
    (∀ k, ModeConjugateSymmetric (sourceDensity s (Z k))) →
    (∀ q t x, (fun k => (evalMode Q (sourceDensity s (Z k)) t x).re) ∈
      eball (0 : ReducedComponent → ℝ) (P.radius q)) →
    (∀ k, modeSourceNorm 13 1 (sourceDensity s (a k)) ≤ h) →
    (∀ k, modeSourceNorm 13 1 (density (u (.inl k))) ≤ h) →
    (∀ k, modeSourceNorm 13 1 (density (u (.inr k))) ≤ h) →
    (∀ k, modeSourceNorm 13 1 (G k) ≤ h) →
    (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2) →
    (∀ i k l, density (v₀ (i.succ,k)) l =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a k)) l) →
    (∀ i k, u (.inr (i.succ,k)) =
      cylinderCut n (v₀ (i.succ,k)) + cylinderCutDerivative Q n i (u (.inl k))) →
    modeSourceNorm 14 1 (carrierMeanMode (sourceDensity s (a j))) ≤ A →
    meanPrice 12 (cylinderCut n (f-g)) ≤ K*(h*h + A) := by
  classical
  choose d₀ K₀ hd₀ hK₀ hA using fun q => exists_normalizedCoefficient_weighted_L1 P q s 13
  choose d₁ K₁ hd₁ hK₁ hB using fun q => exists_normalizedCoefficientDerivative_mode_L1 P q 13
  let T₀ := Finset.univ.inf' Finset.univ_nonempty d₀
  let T₁ := Finset.univ.inf' Finset.univ_nonempty d₁
  let d := min 1 (min (T₀/2) (T₁/3))
  let C₀ := ∑ q, K₀ q
  let C₁ := ∑ q, K₁ q
  let C₂ := ∑ q : ReducedCoefficient, ‖(reducedCoefficient c q 0 : ℂ)‖ₑ
  let B₁ := ENNReal.ofReal ((2:ℝ)^13)
  let B₀ := ENNReal.ofReal ((2:ℝ)^12)
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ
  let X := B₁ * (C₀ * 2)
  let Y := B₀ * (C₁ * 3)
  let W := (C₂+B₀*(C₀*2))*(N*B₀)
  let K := (∑ _i : Axis, ∑ _b : Index, (X+Y)) +
    (∑ _ : ReducedRate, ∑ _ : ReducedRate, W) + ∑ _ : Axis, (1 : ℝ≥0∞)
  have hT₀ : 0 < T₀ := (Finset.lt_inf'_iff _).2 fun q _ => hd₀ q
  have hT₁ : 0 < T₁ := (Finset.lt_inf'_iff _).2 fun q _ => hd₁ q
  have hd : 0 < d := lt_min zero_lt_one (lt_min
    (ENNReal.div_pos hT₀.ne' (by norm_num)) (ENNReal.div_pos hT₁.ne' (by norm_num)))
  have hC₀ : C₀ < ∞ := ENNReal.sum_lt_top.mpr fun q _ => hK₀ q
  have hC₁ : C₁ < ∞ := ENNReal.sum_lt_top.mpr fun q _ => hK₁ q
  have hC₂ : C₂ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  have hX : X < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hC₀ (by norm_num))
  have hY : Y < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hC₁ (by norm_num))
  have hW : W < ∞ := ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨hC₂, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hC₀ (by norm_num))⟩) (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
  have hKF : K < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ =>
      ENNReal.add_lt_top.mpr ⟨hX,hY⟩,
    ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => hW⟩,
    ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.one_lt_top⟩
  refine ⟨d,K,hd,hKF,?_⟩
  intro n Q a u v₀ G j h A hh Z f T g hFit hReal hBall ha hu hv hG hRep hGrad hCompat hA₀
  have hh₁ : h ≤ 1 := hh.trans (min_le_left _ _)
  have hd₀' (q : ReducedCoefficient) : 2*h ≤ d₀ q := by
    have e : h ≤ T₀/2 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_comm]
    exact ((ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mp e).trans
      (Finset.inf'_le _ (Finset.mem_univ q))
  have hd₁' (q : ReducedCoefficient) : 3*h ≤ d₁ q := by
    have e : h ≤ T₁/3 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm]
    exact ((ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mp e).trans
      (Finset.inf'_le _ (Finset.mem_univ q))
  have hCfg k : modeSourceNorm 13 1 (sourceDensity s (Z k)) ≤ 2*h := by
    have hCfg' : modeSourceNorm 13 1 (sourceDensity s (Z k)) ≤ h+h := by
      have ha' := sourceDensity_add s (a k) (cylinderCutToSource s n (Or.inl rfl) (u (.inl k)))
      have he l := (ha' l).trans (EventuallyEq.rfl.add
        (cylinderCutToSource_density s n (Or.inl rfl) (u (.inl k)) l))
      change modeSourceNorm 13 1 (sourceDensity s (a k + _)) ≤ _
      rw [modeSourceNorm_congr_ae he]
      exact (modeSourceNorm_add_le 13 le_rfl _ _).trans (add_le_add (ha k)
        ((modeSourceNorm_cylinderCut_le_of_ae 13 n (u (.inl k)) _ EventuallyEq.rfl).trans (hu k)))
    rw [two_mul]
    exact hCfg'
  have hTail (q : ReducedCoefficient) : modeSourceNorm 13 1
      (coeffDensity (normalizedCylinderCoefficient s (coefficientTail P s Z q))) ≤ (C₀*2)*h := by
    rw [mul_assoc]
    exact (hA q Z (hd₀' q) hFit hCfg).trans
      (mul_le_mul_left (Finset.single_le_sum (f := K₀) (fun _ _ => bot_le) (Finset.mem_univ q)) _)
  have hDTail (i : Axis) (q : ReducedCoefficient) : modeSourceNorm 13 1
      (coeffDensity (normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s Z q))) ≤
      (C₁*3)*h := by
    have hLift := liftedCoefficientInputs_weighted_L1_le_of_compatible 13 s n Q i a u v₀ G
      ha hu (fun k => hv (i.succ,k)) (fun k => hG (i.succ,k))
      (fun k => hRep (i.succ,k)) (hGrad i) (hCompat i)
    have hHH (k : Bool × ReducedComponent) : modeSourceNorm 13 1
        (liftedCoefficientInputs s Q i Z k) ≤ 3*h := by
      refine (hLift k).trans (max_le ?_ ?_)
      · rw [show (3 : ℝ≥0∞) = 2+1 by norm_num, add_mul, one_mul, two_mul]
        exact le_self_add
      · rw [show (3 : ℝ≥0∞) = 1+2 by norm_num, add_mul, one_mul, two_mul]
    rw [mul_assoc]
    exact (hB q hs Q i Z (hd₁' q) hFit hReal (hBall q) hHH).trans
      (mul_le_mul_left (Finset.single_le_sum (f := K₁) (fun _ _ => bot_le) (Finset.mem_univ q)) _)
  have hV (m : ℕ) (hm : m ≤ 13) (k : ReducedRate) : modeSourceNorm m 1 (density (u (.inr k))) ≤ h :=
    (modeSourceNorm_order_mono hm 1 _).trans (hv k)
  change meanPrice 12 (cylinderCut n (f-g)) ≤ _
  refine (meanPrice_projected_actual_flatSource_le_of_rows P s n hs Q a u v₀ j
    (fun i => hGrad i j) hA₀ (C := X*(h*h)) (D := Y*(h*h)) (E := W*(h*h)) ?_).trans ?_
  · refine ⟨?_,?_,?_⟩
    · intro i b
      have he := (modeSourceNorm_cylinderCut_le_of_ae 13 n (u (.inr (b,j))) _ EventuallyEq.rfl).trans
        (hV 13 (by decide) (b,j))
      exact (meanPrice_convolution_le 13 _ _ (hTail (.inl (i,b))) he).trans_eq (by dsimp only [X,B₁]; ac_rfl)
    · intro i b
      have he := (modeSourceNorm_cylinderCut_le_of_ae 12 n (u (.inr (b,j))) _ EventuallyEq.rfl).trans
        (hV 12 (by decide) (b,j))
      have hD := (modeSourceNorm_order_mono (by decide : 12 ≤ 13) 1 _).trans (hDTail i (.inl (i,b)))
      exact (meanPrice_convolution_le 12 _ _ hD he).trans_eq (by dsimp only [Y,B₀]; ac_rfl)
    · intro k l
      have hC := (modeSourceNorm_order_mono (by decide : 12 ≤ 13) 1 _).trans (hTail (.inr (j,k,l)))
      have hC' := hC.trans (mul_le_of_le_one_right bot_le hh₁)
      refine (meanPrice_quadratic_le P 12 s n Z u j k l hC' (hV 12 (by decide))).trans ?_
      have hCoeff := Finset.single_le_sum
        (f := fun q : ReducedCoefficient => ‖(reducedCoefficient c q 0 : ℂ)‖ₑ)
        (fun _ _ => bot_le) (Finset.mem_univ (.inr (j,k,l) : ReducedCoefficient))
      have hCoeff' : ‖(reducedCoefficient c (.inr (j,k,l)) 0 : ℂ)‖ₑ + B₀*(C₀*2) ≤
          C₂+B₀*(C₀*2) := add_le_add_left hCoeff _
      refine (mul_le_mul_left hCoeff' (N*B₀*(h*h))).trans_eq ?_
      exact (mul_assoc (C₂+B₀*(C₀*2)) (N*B₀) (h*h)).symm
  · let K₁' := ∑ _i : Axis, ∑ _b : Index, (X+Y)
    let K₂' := ∑ _k : ReducedRate, ∑ _l : ReducedRate, W
    let K₃' := ∑ _i : Axis, (1 : ℝ≥0∞)
    have h₁ : (∑ _i : Axis, ∑ _b : Index, (X*(h*h)+Y*(h*h))) = K₁'*(h*h) := by
      simp only [K₁',Finset.sum_mul,add_mul]
    have h₂ : (∑ _k : ReducedRate, ∑ _l : ReducedRate, W*(h*h)) = K₂'*(h*h) := by
      simp only [K₂',Finset.sum_mul]
    have h₃ : (∑ _i : Axis, A) = K₃'*A := by simp only [K₃',Finset.sum_mul,one_mul]
    rw [h₁,h₂,h₃]
    change _ ≤ (K₁'+K₂'+K₃')*(h*h+A)
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_right (le_self_add : h*h ≤ h*h + A) _)
      (mul_le_mul_right (le_self_add : h*h ≤ h*h + A) _)) (mul_le_mul_right le_add_self _)

end QG.Scalar.Geometry.AuxiliaryPrice
