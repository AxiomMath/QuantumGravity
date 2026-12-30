import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

/-! The actual undivided Fourier coefficients inherit the ordinary L²
Lipschitz bound of the Taylor series from which they are assembled. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeL2 modeL2_const_mul modeL2_normalizedModeProduct_sub_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private formalTaylorTail_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries
open private normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

private theorem modeL2_sourceDensity_sub_smul (s : ℕ) (k : ℂ) (a b : HarmonicLp 1) :
    modeL2 (sourceDensity s (k • a) - sourceDensity s (k • b)) =
      ‖k‖ₑ * modeL2 (sourceDensity s a - sourceDensity s b) := by
  let F := fun l ξ => k * (sourceDensity s a - sourceDensity s b) l ξ
  have h (l : ℤ) : (sourceDensity s (k • a) - sourceDensity s (k • b)) l =ᵐ[volume] F l := by
    filter_upwards [sourceDensity_smul s k a l, sourceDensity_smul s k b l] with x hx hy
    simp [F, mul_sub, hx, hy]
  have hF (l : ℤ) : Measurable (F l) :=
    measurable_const.mul ((sourceDensity_measurable s a l).sub (sourceDensity_measurable s b l))
  have hM (l : ℤ) : Measurable ((sourceDensity s (k • a) - sourceDensity s (k • b)) l) :=
    (sourceDensity_measurable s (k • a) l).sub (sourceDensity_measurable s (k • b) l)
  exact (eLpNorm_congr_ae (cylinder_ae_of_mode hM hF h)).trans (modeL2_const_mul k _)

private theorem modeL2_sourceDensity_sub_add_le (s : ℕ) (a b c d : HarmonicLp 1) :
    modeL2 (sourceDensity s (a+b) - sourceDensity s (c+d)) ≤
      modeL2 (sourceDensity s a - sourceDensity s c) + modeL2 (sourceDensity s b - sourceDensity s d) := by
  let F := sourceDensity s a - sourceDensity s c
  let G := sourceDensity s b - sourceDensity s d
  have h (l : ℤ) : (sourceDensity s (a+b) - sourceDensity s (c+d)) l =ᵐ[volume] (F+G) l := by
    filter_upwards [sourceDensity_add s a b l, sourceDensity_add s c d l] with x hx hy
    simp only [F,G,Pi.add_apply,Pi.sub_apply] at hx hy ⊢
    rw [hx,hy]
    abel
  have hF (l : ℤ) : Measurable (F l) :=
    (sourceDensity_measurable s a l).sub (sourceDensity_measurable s c l)
  have hG (l : ℤ) : Measurable (G l) :=
    (sourceDensity_measurable s b l).sub (sourceDensity_measurable s d l)
  have hM (l : ℤ) : Measurable ((sourceDensity s (a+b) - sourceDensity s (c+d)) l) :=
    (sourceDensity_measurable s (a+b) l).sub (sourceDensity_measurable s (c+d) l)
  exact (eLpNorm_congr_ae (cylinder_ae_of_mode hM (fun l => (hF l).add (hG l)) h)).le.trans
    (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private theorem modeL2_sourceProductCLM_sub_le (s : ℕ) (a b c d : HarmonicLp 1)
    (ha : modeSourceNorm 0 1 (sourceDensity s a) < ∞) (hb : modeSourceNorm 0 1 (sourceDensity s b) < ∞)
    (hc : modeSourceNorm 0 1 (sourceDensity s c) < ∞) (hd : modeSourceNorm 0 1 (sourceDensity s d) < ∞)
    (hA : modeL2 (sourceDensity s a - sourceDensity s c) < ∞)
    (hB : modeL2 (sourceDensity s b - sourceDensity s d) < ∞) :
    modeL2 (sourceDensity s (sourceProductCLM s a b) - sourceDensity s (sourceProductCLM s c d)) ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ *
        (modeSourceNorm 0 1 (sourceDensity s a) * modeL2 (sourceDensity s b - sourceDensity s d) +
          modeL2 (sourceDensity s a - sourceDensity s c) * modeSourceNorm 0 1 (sourceDensity s d)) := by
  let F := normalizedModeProduct (sourceDensity s a) (sourceDensity s b)
  let G := normalizedModeProduct (sourceDensity s c) (sourceDensity s d)
  have h (l : ℤ) :
      (sourceDensity s (sourceProductCLM s a b) - sourceDensity s (sourceProductCLM s c d)) l
      =ᵐ[volume] (F-G) l :=
    (sourceDensity_sourceProductCLM s a b l).sub (sourceDensity_sourceProductCLM s c d l)
  have hMeas (x : HarmonicLp 1) := sourceDensity_measurable s x
  have hF (l : ℤ) : Measurable (F l) := normalizedModeProduct_measurable (hMeas a) (hMeas b) l
  have hG (l : ℤ) : Measurable (G l) := normalizedModeProduct_measurable (hMeas c) (hMeas d) l
  have hM (l : ℤ) : Measurable
      ((sourceDensity s (sourceProductCLM s a b) - sourceDensity s (sourceProductCLM s c d)) l) :=
    (hMeas (sourceProductCLM s a b) l).sub (hMeas (sourceProductCLM s c d) l)
  exact (eLpNorm_congr_ae (cylinder_ae_of_mode hM (fun l => (hF l).sub (hG l)) h)).le.trans
    (modeL2_normalizedModeProduct_sub_le (hMeas a) (hMeas b) (hMeas c) (hMeas d) ha hb hc hd hA hB)

private theorem eLpNorm_normalizedCylinderCoefficient_sub (s : ℕ) (a b : HarmonicLp 1) :
    eLpNorm (⇑(normalizedCylinderCoefficient s a - normalizedCylinderCoefficient s b)) 2
      phaseFrequencyMeasure =
        ‖(auxFourierNormalization : ℂ)‖ₑ * modeL2 (sourceDensity s a - sourceDensity s b) := by
  have h : ⇑(normalizedCylinderCoefficient s a - normalizedCylinderCoefficient s b)
      =ᵐ[phaseFrequencyMeasure] fun p =>
        (auxFourierNormalization : ℂ) * (sourceDensity s a - sourceDensity s b) p.1 p.2 := by
    filter_upwards [Lp.coeFn_sub (normalizedCylinderCoefficient s a) (normalizedCylinderCoefficient s b),
      normalizedCylinderCoefficient_ae s a, normalizedCylinderCoefficient_ae s b] with p hp hA hB
    simp only [hp, Pi.sub_apply, hA, hB, mul_sub]
  rw [eLpNorm_congr_ae h]
  exact modeL2_const_mul _ _

/-- The undivided time and principal entries and the quadratic coefficient
all obey the same two-cutoff norm contract. The constants retain the
mass and velocity Taylor prices and their two background L¹ factors. -/
theorem eLpNorm_cylinderUndividedCoefficient_sub_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (A B : ReducedComponent → HarmonicLp 1)
    (hPA : P.Fits s A) (hPB : P.Fits s B) (hMA : M.Fits s A) (hMB : M.Fits s B)
    {h d : ℝ≥0∞} (hh : h < ∞) (hd : d < ∞)
    (hF : ∀ j, modeSourceNorm 0 1 (sourceDensity s (A j)) ≤ h)
    (hG : ∀ j, modeSourceNorm 0 1 (sourceDensity s (B j)) ≤ h)
    (hD : ∀ j, modeL2 (sourceDensity s (A j) - sourceDensity s (B j)) ≤ d)
    (hfitM : 2 * ‖(auxFourierNormalization : ℂ)‖ₑ *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * h) ≤ (M.inner : ℝ≥0∞))
    (hfitP : ∀ i, 2 * ‖(auxFourierNormalization : ℂ)‖ₑ *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * h) ≤ (P.inner i : ℝ≥0∞))
    (k : Option ReducedCoefficient) :
    let K := ‖(auxFourierNormalization : ℂ)‖ₑ
    let N := (Fintype.card ReducedComponent : ℝ≥0∞)
    let T := N * ∑' n : ℕ, ‖M.series (n+1)‖ₑ * (M.inner : ℝ≥0∞)^n
    let R i := N * ∑' n : ℕ, ‖P.series i (n+1)‖ₑ * (P.inner i : ℝ≥0∞)^n
    let m := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
    let p i := coefficientTail P s B i
    let L i := R i + ‖(reducedCoefficient c i 0 : ℂ)‖ₑ * T +
      K * (modeSourceNorm 0 1 (sourceDensity s m) * R i +
        T * modeSourceNorm 0 1 (sourceDensity s (p i)))
    eLpNorm (⇑(cylinderUndividedCoefficient P M s A k - cylinderUndividedCoefficient P M s B k))
      2 phaseFrequencyMeasure ≤ (K * k.elim T L) * d := by
  intro K N T R m p L
  let m' := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum B
  let p' i := coefficientTail P s A i
  have hMr := M.inner_lt.trans_le M.hasSeries.r_le
  have hPr (i : ReducedCoefficient) := (P.inner_lt i).trans_le (P.hasSeries i).r_le
  have hM : modeL2 (sourceDensity s m - sourceDensity s m') ≤ T*d :=
    modeL2_sourceTaylorSum_sub_le M.series M.inner_pos hMr s A B hMA hMB hh hd hF hG hD hfitM
  cases k with
  | none =>
    change eLpNorm (⇑(normalizedCylinderCoefficient s m - normalizedCylinderCoefficient s m'))
      2 phaseFrequencyMeasure ≤ _
    rw [eLpNorm_normalizedCylinderCoefficient_sub, mul_assoc]
    exact mul_le_mul' le_rfl hM
  | some i =>
    have hP : modeL2 (sourceDensity s (p' i) - sourceDensity s (p i)) ≤ R i*d :=
      modeL2_sourceTaylorSum_sub_le (P.series i) (P.inner_pos i) (hPr i) s A B
        (hPA i) (hPB i) hh hd hF hG hD (hfitP i)
    have hMt : T < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (formalTaylorTail_lt_top M.series M.inner_pos hMr)
    have hPt : R i < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (formalTaylorTail_lt_top (P.series i) (P.inner_pos i) (hPr i))
    let C : ℂ := reducedCoefficient c i 0
    let Q (x : HarmonicLp 1) := modeSourceNorm 0 1 (sourceDensity s x)
    have hQ (x : HarmonicLp 1) : Q x < ∞ := by
      exact (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_lt (normL1_finite s x)
    have hprod := modeL2_sourceProductCLM_sub_le s m (p' i) m' (p i)
      (hQ m) (hQ (p' i)) (hQ m') (hQ (p i))
      (hM.trans_lt (ENNReal.mul_lt_top hMt hd)) (hP.trans_lt (ENNReal.mul_lt_top hPt hd))
    have hsum := modeL2_sourceDensity_sub_add_le s (p' i+C • m) (sourceProductCLM s m (p' i))
      (p i+C • m') (sourceProductCLM s m' (p i))
    have hadd := modeL2_sourceDensity_sub_add_le s (p' i) (C • m) (p i) (C • m')
    rw [modeL2_sourceDensity_sub_smul] at hadd
    change eLpNorm (⇑(normalizedCylinderCoefficient s _ - normalizedCylinderCoefficient s _))
      2 phaseFrequencyMeasure ≤ (K * L i) * d
    rw [eLpNorm_normalizedCylinderCoefficient_sub, mul_assoc]
    apply mul_le_mul' le_rfl
    change modeL2 (sourceDensity s (p' i+C • m+sourceProductCLM s m (p' i)) -
      sourceDensity s (p i+C • m'+sourceProductCLM s m' (p i))) ≤ _
    have hprod' : modeL2 (sourceDensity s (sourceProductCLM s m (p' i)) -
        sourceDensity s (sourceProductCLM s m' (p i))) ≤
          K * (Q m * (R i*d) + (T*d) * Q (p i)) :=
      hprod.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hP) (mul_le_mul' hM le_rfl)))
    calc
      _ ≤ _ := hsum
      _ ≤ R i*d + ‖C‖ₑ*(T*d) + K*(Q m*(R i*d) + (T*d)*Q (p i)) :=
        add_le_add (hadd.trans (add_le_add hP (mul_le_mul' le_rfl hM))) hprod'
      _ = _ := by dsimp only [L,Q,C]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
