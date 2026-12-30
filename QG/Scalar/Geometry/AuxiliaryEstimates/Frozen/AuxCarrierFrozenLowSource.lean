import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedNormalizedSource

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

set_option maxHeartbeats 7000000
set_option maxRecDepth 4000

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private meanCoefficient exists_meanCoefficient_prices from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanCoefficientPrices

private theorem hasDerivAt_normalizedLiftedLine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : ℝ) (hQ : Q ≠ 0) (f : Space3 × ℝ → X) (p : Space3 × ℝ)
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun r : ℝ => f (p.1 + (r / Q) • axis 2,p.2 + r))
      (Q⁻¹ • fderiv ℝ f p (axis 2,Q)) 0 := by
  let V : Space3 × ℝ := (axis 2,Q)
  have hL : HasDerivAt (fun r : ℝ => p + (r / Q) • V) (Q⁻¹ • V) 0 := by
    simpa only [one_div] using (((hasDerivAt_id' (0 : ℝ)).div_const Q).smul_const V).const_add p
  have hAt : p + ((0 : ℝ) / Q) • V = p := by simp
  have hD := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL hAt.symm
  rw [map_smul] at hD
  convert hD using 1
  funext r
  congr 1
  ext
  · rfl
  · change p.2 + r = p.2 + r / Q * Q
    rw [div_mul_cancel₀ r hQ]

theorem exists_reached_normalizedLongitudinalSource_le_of_pointwise_jets (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (Q : ℝ) (a : CylinderReducedState) (j : ReducedComponent) (p : Space3 × ℝ)
      (z : Space3 × ℝ → ReducedComponent → ℝ) {μ L : ℝ},
    1 ≤ Q → 0 ≤ μ → 1 ≤ L → L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ →
    DifferentiableAt ℝ z p → ‖z p‖ ≤ L * μ ^ 2 →
    ‖(Q⁻¹ : ℝ) • fderiv ℝ z p (axis 2,Q)‖ ≤ L * μ ^ 2 →
    let w (q : Space3 × ℝ) k := (cylinderCutReadout n 0 q.2 q.1 (a (.inr k))).re
    let m (q : Space3 × ℝ) b k :=
      (cylinderCutReadout n 0 q.2 q.1 (cylinderCutDerivative Q n b (a (.inr (k,j))))).re
    (∀ k, |w p k| ≤ L * μ) →
    (∀ k, |Q⁻¹ * envelopeLiftedD Q (fun q => w q k) p| ≤ L * μ) →
    (∀ b k, b ≠ 2 → |m p b k| ≤ L * μ) →
    (∀ b k, b ≠ 2 → |Q⁻¹ * envelopeLiftedD Q (fun q => m q b k) p| ≤ L * μ) →
    (∀ b, b ≠ 2 → |m p b b.succ| ≤ L * μ ^ 2) →
    (∀ b, b ≠ 2 → |Q⁻¹ * envelopeLiftedD Q (fun q => m q b b.succ) p| ≤ L * μ ^ 2) →
    let R q := reducedLongitudinalSource c (z q) j (w q) (m q)
    DifferentiableAt ℝ R p ∧ |R p| ≤ C * (L ^ 2 * μ ^ 2) ∧
      |Q⁻¹ * envelopeLiftedD Q R p| ≤ C * (L ^ 2 * μ ^ 2) := by
  obtain ⟨δ₂,_,hδ₂,_,hCoeff⟩ := exists_meanCoefficient_prices c
  obtain ⟨δ₀,C₀,hδ₀,hC₀,hRaw⟩ := exists_abs_reducedLongitudinalSource_le_of_coarse_rates c
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hComm⟩ := exists_abs_deriv_reducedLongitudinalSource_le_of_coarse_rates c
  refine ⟨min δ₀ (min δ₁ δ₂),max C₀ C₁,lt_min hδ₀ (lt_min hδ₁ hδ₂),hC₀.trans (le_max_left _ _),?_⟩
  intro n Q a j p z μ L hQ hμ hL hScale hSmall hZd hZ hZder w m hW hWd hM hMd hFlat hFlatD R
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hLμ : L * μ ≤ 1 := (mul_le_mul_of_nonneg_right (by nlinarith : L ≤ L^2) hμ).trans hScale
  have hμ₁ : μ ≤ 1 := (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hμ :
    μ ≤ L * μ).trans hLμ
  let Zd := Q⁻¹ • fderiv ℝ z p (axis 2,Q)
  let Wd k := Q⁻¹ * envelopeLiftedD Q (fun q => w q k) p
  let Md b k := Q⁻¹ * envelopeLiftedD Q (fun q => m q b k) p
  have hRdiff : DifferentiableAt ℝ R p := by
    have hWdiff : DifferentiableAt ℝ w p := (differentiableAt_pi.mpr fun k =>
      (contDiff_cylinderCutReadout_unshifted n 1 _).differentiable one_ne_zero p)
    have hMdiff : DifferentiableAt ℝ m p := (differentiableAt_pi.mpr fun b =>
      differentiableAt_pi.mpr fun k =>
        (contDiff_cylinderCutReadout_unshifted n 1 _).differentiable one_ne_zero p)
    rw [show R = (fun q => reducedLongitudinalSource c (z q) j (w q) (m q)) from rfl]
    simp only [reducedLongitudinalSource_eq_transverseFlat_add]
    have hs : ‖z p‖ < δ₂ := hZ.trans_lt
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hA (b : Axis) (k : Index) :
        DifferentiableAt ℝ (fun q => reducedPrincipalPerturbation (z q) b k) p :=
      (((hCoeff (z p) hs (.inl (b,k))).1.differentiableAt (by decide)).comp p hZd)
    have hB (b k : ReducedRate) :
        DifferentiableAt ℝ (fun q => reducedQuadratic c (z q) j b k) p :=
      (((hCoeff (z p) hs (.inr (j,b,k))).1.differentiableAt (by decide)).comp p hZd)
    have hw k := differentiableAt_pi.mp hWdiff k
    have hm b k := differentiableAt_pi.mp (differentiableAt_pi.mp hMdiff b) k
    have h₁ : DifferentiableAt ℝ (fun q => ∑ b ∈ Finset.univ.erase 2, m q b b.succ) p :=
      DifferentiableAt.fun_sum fun b _ => hm b b.succ
    have h₂ : DifferentiableAt ℝ
        (fun q => ∑ b ∈ Finset.univ.erase 2, ∑ k, reducedPrincipalPerturbation (z q) b k * m q b k) p :=
      DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun k _ => (hA b k).mul (hm b k)
    have h₃ : DifferentiableAt ℝ
        (fun q => ∑ b ∈ Finset.univ.erase 2, reducedPrincipalPerturbation (z q) 2 b.succ *
          m q b ((2 : Axis).succ)) p :=
      DifferentiableAt.fun_sum fun b _ => (hA 2 b.succ).mul (hm b ((2 : Axis).succ))
    have h₄ : DifferentiableAt ℝ
        (fun q => ∑ b, ∑ k, reducedQuadratic c (z q) j b k * (w q b * w q k)) p :=
      DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun k _ => (hB b k).mul ((hw b).mul (hw k))
    exact ((h₁.add h₂).add h₃).add h₄
  have hRaw' := hRaw (z p) j (w p) (m p) hμ hL hμ₁ (hZ.trans_lt
    (hSmall.trans_le (min_le_left _ _))) hZ hW hM hFlat
  let line (r : ℝ) := (p.1 + (r / Q) • axis 2,p.2 + r)
  have hzline := hasDerivAt_normalizedLiftedLine Q hQ₀.ne' z p hZd
  have hwline k : HasDerivAt (fun r => w (line r) k) (Wd k) 0 :=
    hasDerivAt_normalizedLiftedLine Q hQ₀.ne' (fun q => w q k) p
      ((contDiff_cylinderCutReadout_unshifted n 1 _).differentiable one_ne_zero p)
  have hmline b k : HasDerivAt (fun r => m (line r) b k) (Md b k) 0 :=
    hasDerivAt_normalizedLiftedLine Q hQ₀.ne' (fun q => m q b k) p
      ((contDiff_cylinderCutReadout_unshifted n 1 _).differentiable one_ne_zero p)
  have hline : line 0 = p := by simp [line]
  obtain ⟨d,hd,hD⟩ := hComm j 0 (fun r => z (line r)) (fun r => w (line r)) (fun r => m (line r)) Zd Wd Md
    hμ hL hLμ (by rw [hline]; exact hZ.trans_lt (hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    (by simpa only [hline] using hZ) hZder hzline hwline hmline
    (by simpa only [hline] using hW) hWd (by simpa only [hline] using hM) hMd
    (by simpa only [hline] using hFlatD)
  have hrline := hasDerivAt_normalizedLiftedLine Q hQ₀.ne' R p hRdiff
  have hsame : Q⁻¹ * envelopeLiftedD Q R p = d := hrline.unique hd
  exact ⟨hRdiff,hRaw'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    by rw [hsame]; exact hD.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
