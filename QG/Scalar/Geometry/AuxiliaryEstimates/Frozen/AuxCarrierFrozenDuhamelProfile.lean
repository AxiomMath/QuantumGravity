import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitQuadratic
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenDividedPointwise
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux

/-! Uniform configuration forcing rows from the reached and fixed profiles. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- The three configuration forcing rows are priced on the same cutoff
state. The fixed inputs use weighted Fourier L¹ and the developed
differences use rescaled Fourier L². -/
theorem exists_carrierReached_duhamel_fortyFour_split_rows {c : Constants}
    (P : ReducedTaylorData c) {A : ℝ} (hA : 1 ≤ A) :
    ∃ δ D B : ℝ, ∃ δF : ℝ≥0∞, 0 < δ ∧ 0 ≤ D ∧ A ≤ B ∧ 0 < δF ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {s : ℕ} (hs : 0 < s) (n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (g : Axis → ReducedComponent → CylinderL2) {μ E : ℝ},
    0 ≤ μ → μ ≤ 1 → 0 ≤ E →
    let Z := configurationSources s n a u
    let N (v : CylinderL2) := carrierRescaledNorm ε 22 (fun l ξ => v (l,ξ))
    let H := carrierReachedConfigurationHigh ε 22 n u
    let p := D*(μ^2+μ*(E+H))
    P.Fits s a → P.Fits s Z → u.FourierReal →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ θ x, let y j := (evalMode Q (sourceDensity s (a j)) θ x).re
      (∀ q, y ∈ eball (0 : ReducedComponent → ℝ) (P.radius q)) ∧ ‖y‖ < δ ∧ ‖y‖ ≤ μ) →
    (∀ θ x, let z j := (evalMode Q (sourceDensity s (Z j)) θ x).re
      (∀ q, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius q)) ∧ ‖z‖ < δ ∧ ‖z‖ ≤ μ) →
    (∀ i θ x, ‖fun j => (evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re‖ ≤ A*μ) →
    (∀ i θ x, ‖fun j => (evalMode Q (phaseModeDerivative Q i (sourceDensity s (Z j))) θ x).re‖ ≤ A*μ) →
    (∀ j, modeSourceNorm 44 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (A*μ^2)) →
    (∀ j, modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ ENNReal.ofReal (A*μ)) →
    (∀ q : ReducedCoefficient,
      (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^22))) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * ENNReal.ofReal (B*μ)) ≤ (P.inner q : ℝ≥0∞)) →
    ENNReal.ofReal (A*μ) ≤ δF →
    (∀ i k, modeSourceNorm 44 1 (liftedCoefficientInputs s Q i a k) ≤ ENNReal.ofReal (A*μ)) →
    (∀ i k, modeSourceNorm 0 1 (liftedCoefficientInputs s Q i Z k) ≤ δF) →
    (∀ i j l, (fun ξ => g i j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ i j, u (.inr (i.succ,j)) = cylinderCut n (g i j) + cylinderCutDerivative Q n i (u (.inl j))) →
    (∀ k, cylinderCut n (u k) = u k) →
    (∀ i j, N (cylinderCut n (g i j)) ≤ ENNReal.ofReal (A*μ)) →
    (∀ k : ReducedRate, N (cylinderCut n (u (.inr k))) ≤ ENNReal.ofReal E) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ A*μ) →
    ∀ j,
      (∀ i b, N (cylinderConfigurationFlux P s n a u j i b) ≤ ENNReal.ofReal p) ∧
      (∀ i b, N (cylinderConvolution (normalizedCylinderCoefficientDerivative s hs Q i
        (coefficientTail P s Z (.inl (i,b)))) (cylinderCut n (u (.inr (b,j))))) ≤ ENNReal.ofReal p) ∧
      (∀ k l, N (accelerationToCylinder s (applyCoefficient P s Z (.inr (j,k,l))
        (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) ≤ ENNReal.ofReal p) := by
  classical
  have hA₀ := zero_le_one.trans hA
  obtain ⟨δ,J,hδ,hJ,hPoint⟩ := exists_carrierDividedCoefficient_pointwise_prices P
  let B := A + J + 2*J*A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A ≤ B := by dsimp only [B]; nlinarith only [hJ,mul_nonneg hJ hA₀]
  have hJB : J ≤ B := by dsimp only [B]; nlinarith only [hA₀,mul_nonneg hJ hA₀]
  have hJAB : 2*J*A ≤ B := le_add_of_nonneg_left (add_nonneg hA₀ hJ)
  obtain ⟨Kp,hKp,hFlux⟩ := exists_reached_configurationFlux_split_rows P 22 (by decide) hB
  choose d Kd Ld hd hKd hLd hDeriv using fun x : Axis × Index =>
    exists_reached_derivativeCoefficient_split_row P x.1 x.2 22 (by decide)
  choose Kq Jq Lq hKq hJq hLq hQuad using fun x : ReducedComponent × ReducedRate × ReducedRate =>
    exists_reached_quadratic_split_row P 22 (by decide) x.1 x.2.1 x.2.2
  let δF := Finset.univ.inf' Finset.univ_nonempty d
  let Dd x := 2^22*Ld x*A + Kd x*B*(1+(2+A)*Ld x)
  let Dq (x : ReducedComponent × ReducedRate × ReducedRate) :=
    Jq x*Lq x*A*B + Kq x*((‖reducedQuadratic c 0 x.1 x.2.1 x.2.2‖+2*B)*B + Lq x*B^2)
  let D := Kp + (∑ x, Dd x) + ∑ x, Dq x
  have hDd x : 0 ≤ Dd x := by
    have := hKd x
    have := hLd x
    dsimp only [Dd]
    positivity
  have hDq x : 0 ≤ Dq x := by
    have := hKq x
    have := hJq x
    have := hLq x
    dsimp only [Dq]
    positivity
  have hD₁ : 0 ≤ ∑ x, Dd x := Finset.sum_nonneg fun x _ => hDd x
  have hD₂ : 0 ≤ ∑ x, Dq x := Finset.sum_nonneg fun x _ => hDq x
  have hD : 0 ≤ D := add_nonneg (add_nonneg hKp hD₁) hD₂
  refine ⟨δ,D,B,δF,hδ,hD,hAB,(Finset.lt_inf'_iff _).2 fun x _ => hd x,?_⟩
  intro ε hε hε₁ s hs n Q a u g μ E hμ hμ₁ hE Z N H p ha hz hu har haChart hZChart haGrad hZGrad
    hFixed hLow hFit hδA hFixLift hLowLift hMatch hCompat hProj hEntry hRate hRateSup j
  have hH : 0 ≤ H := norm_nonneg _
  have hμ₂ : μ^2 ≤ μ := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ
  have hAr := modeConjugateSymmetric_configurationSources s n a har u hu
  have hPointZ := hPoint hs Q Z hμ (mul_nonneg hA₀ hμ) hz fun θ x =>
    ⟨(hZChart θ x).1,fun k => evalMode_eq_ofReal_re (hAr k) θ x,
      (hZChart θ x).2.1,(hZChart θ x).2.2,fun i => hZGrad i θ x⟩
  have hPointA := hPoint hs Q a hμ (mul_nonneg hA₀ hμ) ha fun θ x =>
    ⟨(haChart θ x).1,fun k => evalMode_eq_ofReal_re (har k) θ x,
      (haChart θ x).2.1,(haChart θ x).2.2,fun i => haGrad i θ x⟩
  let C (Y : ReducedComponent → HarmonicLp 1) q := normalizedCylinderCoefficient s (coefficientTail P s Y q)
  have hZsup q θ x : ‖(evalMode 0 (fun l ξ => C Z q (l,ξ)) θ x).re‖ ≤ B*μ :=
    ((hPointZ.1 q).2 θ x).trans (mul_le_mul_of_nonneg_right hJB hμ)
  have hAsup q θ x : ‖(evalMode 0 (fun l ξ => C a q (l,ξ)) θ x).re‖ ≤ B*μ :=
    ((hPointA.1 q).2 θ x).trans (mul_le_mul_of_nonneg_right hJB hμ)
  have hRate' k θ x : ‖(evalMode 0 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) θ x).re‖ ≤ B*μ := by
    rw [← cylinderCutReadout_apply]
    exact (hRateSup k θ x).trans (mul_le_mul_of_nonneg_right hAB hμ)
  have hReal k := carrierCutJetDensity_reality n _ ((cylinderRealityReflection_eq_iff _).mp (hu (.inr k)))
  let X := μ^2+μ*(E+H)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hXE : μ*E ≤ X := by dsimp only [X]; nlinarith only [sq_nonneg μ,mul_nonneg hμ hH]
  have hXH : μ*H ≤ X := by dsimp only [X]; nlinarith only [sq_nonneg μ,mul_nonneg hμ hE]
  have hXμ : μ^2 ≤ X := le_add_of_nonneg_right (mul_nonneg hμ (add_nonneg hE hH))
  have hFitSmall q :
      (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^22))) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * ENNReal.ofReal (A*μ)) ≤ (P.inner q : ℝ≥0∞) :=
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB hμ)))).trans (hFit q)
  refine ⟨?_,?_,?_⟩
  · intro i b
    have h := hFlux hε hε₁ s n a u hμ hμ₁ hE hz ha
      (fun k => (hFixed k).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB (sq_nonneg μ))))
      (fun k => (hLow k).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB hμ)))
      (fun i b => hFit (.inl (i,b)))
      (fun i b => ⟨(hPointZ.1 (.inl (i,b))).1,(hPointA.1 (.inl (i,b))).1,
        fun θ x => ⟨hZsup _ θ x,hAsup _ θ x⟩⟩)
      (fun k => ⟨hReal k,hRate' k,hRate k⟩) j i b
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change Kp*μ*(E+H) ≤ D*X
    have hKD : Kp ≤ D := (le_add_of_nonneg_right hD₁).trans (le_add_of_nonneg_right hD₂)
    calc
      Kp*μ*(E+H) = Kp*(μ*(E+H)) := by ring
      _ ≤ Kp*X := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg μ)) hKp
      _ ≤ D*X := mul_le_mul_of_nonneg_right hKD hX
  · intro i b
    let dL (Y : ReducedComponent → HarmonicLp 1) :=
      normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s Y (.inl (i,b)))
    have hGradSup θ x : ‖(evalMode 0 (fun l ξ => (dL Z-dL a) (l,ξ)) θ x).re‖ ≤ B*μ := by
      have hZ := hPointZ.2 i (.inl (i,b)) θ x
      have hA := hPointA.2 i (.inl (i,b)) θ x
      change ‖(evalMode 0 (fun l ξ => (dL Z) (l,ξ)) θ x).re‖ ≤ J*(A*μ) at hZ
      change ‖(evalMode 0 (fun l ξ => (dL a) (l,ξ)) θ x).re‖ ≤ J*(A*μ) at hA
      simp only [← cylinderL1Readout_apply, map_sub, Complex.sub_re] at hZ hA ⊢
      calc
        _ ≤ ‖(cylinderL1Readout 0 θ x (dL Z)).re‖ + ‖(cylinderL1Readout 0 θ x (dL a)).re‖ :=
          norm_sub_le _ _
        _ ≤ J*(A*μ)+J*(A*μ) := add_le_add hZ hA
        _ = (2*J*A)*μ := by ring
        _ ≤ B*μ := mul_le_mul_of_nonneg_right hJAB hμ
    let x : Axis × Index := (i,b)
    have hsmall : δF ≤ d x := Finset.inf'_le _ (Finset.mem_univ x)
    have h := hDeriv x hε hε₁ hs n Q a u (g i) j (mul_nonneg hB hμ) hE (mul_nonneg hA₀ hμ)
      (mul_nonneg hA₀ hμ) hsmall hδA hz ha hAr har
      (fun θ x => (hZChart θ x).1 _) (fun θ x => (haChart θ x).1 _) (hLowLift i) (hFixLift i)
      (hMatch i) (hCompat i) (fun k => by rw [← hProj (.inr (i.succ,k))]; exact hRate (i.succ,k))
      (hEntry i) (hReal (b,j)) hGradSup (hRate' (b,j)) (hRate (b,j))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hSum : Dd x ≤ D := by
      have hd' := Finset.single_le_sum (fun y _ => hDd y) (Finset.mem_univ x)
      dsimp only [D]
      linarith only [hd',hKp,hD₂]
    apply le_trans _ (mul_le_mul_of_nonneg_right hSum hX)
    change 2^22*Ld x*(A*μ)*E + Kd x*(B*μ)*(E+Ld x*(H+E+A*μ)) ≤ Dd x*X
    have hDE : μ*(E+Ld x*(H+E+A*μ)) ≤ (1+(2+A)*Ld x)*X := by
      nlinarith only [hXE,mul_le_mul_of_nonneg_left hXE (hLd x),mul_le_mul_of_nonneg_left hXH (hLd x),
        mul_le_mul_of_nonneg_left hXμ (mul_nonneg (hLd x) hA₀)]
    have := hLd x
    dsimp only [Dd]
    nlinarith only [
      mul_le_mul_of_nonneg_left hXE (show 0 ≤ 2^22*Ld x*A by positivity),
      mul_le_mul_of_nonneg_left hDE (mul_nonneg (hKd x) hB)]
  · intro k l
    let x : ReducedComponent × ReducedRate × ReducedRate := (j,k,l)
    have h := hQuad x hε hε₁ s n a u (mul_nonneg hB hμ) hE (mul_nonneg hA₀ (sq_nonneg μ))
      (mul_le_mul_of_nonneg_left hμ₂ hA₀) hz ha hFixed hLow (hFitSmall _)
      (hPointZ.1 _).1 (hPointA.1 _).1 (hZsup _) (hAsup _) (hReal k) (hReal l)
      (hRate' k) (hRate' l) (hRate k) (hRate l)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hSum : Dq x ≤ D := by
      have hq' := Finset.single_le_sum (fun y _ => hDq y) (Finset.mem_univ x)
      dsimp only [D]
      linarith only [hq',hKp,hD₁]
    apply le_trans _ (mul_le_mul_of_nonneg_right hSum hX)
    let q := ‖reducedQuadratic c 0 j k l‖
    change Jq x*Lq x*(A*μ^2)*(B*μ)*E + Kq x*((q+2*(B*μ))*(B*μ)*E+Lq x*H*(B*μ)^2) ≤ Dq x*X
    have hBμ : B*μ ≤ B := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ₁ hB
    have hμsq : μ^2 ≤ 1 := hμ₂.trans hμ₁
    have hHead := mul_le_mul_of_nonneg_right hμsq (mul_nonneg hμ hE)
    have hTail := mul_le_mul_of_nonneg_right hμ₂ hH
    have hMid := mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left hBμ (show 0 ≤ (2:ℝ) by norm_num)) q) (mul_nonneg hμ hE)
    have := hJq x
    have := hKq x
    have := hLq x
    dsimp only [Dq]
    change _ ≤ (Jq x*Lq x*A*B + Kq x*((q+2*B)*B + Lq x*B^2))*X
    nlinarith only [
      mul_le_mul_of_nonneg_left hHead (show 0 ≤ Jq x*Lq x*A*B by positivity),
      mul_le_mul_of_nonneg_left hXE (show 0 ≤ Jq x*Lq x*A*B by positivity),
      mul_le_mul_of_nonneg_left hMid (show 0 ≤ Kq x*B by positivity),
      mul_le_mul_of_nonneg_left hXE (show 0 ≤ Kq x*(q+2*B)*B by positivity),
      mul_le_mul_of_nonneg_left hTail (show 0 ≤ Kq x*Lq x*B^2 by positivity),
      mul_le_mul_of_nonneg_left hXH (show 0 ≤ Kq x*Lq x*B^2 by positivity)]

end QG.Scalar.Geometry.AuxiliaryPrice
