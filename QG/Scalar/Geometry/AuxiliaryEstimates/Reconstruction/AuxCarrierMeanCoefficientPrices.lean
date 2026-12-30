import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMeanForcing
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

/-! Uniform physical coefficient prices for the value and first ordinary
spatial derivative of the angularly integrated forcing. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500

open private exists_nearZero_differential_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

private def meanCoefficient (c : Constants) (k : ReducedCoefficient) (z : ReducedComponent → ℝ) : ℝ :=
  match k with
  | .inl (a,b) => reducedPrincipalPerturbation z a b
  | .inr (j,i,k) => reducedQuadratic c z j i k

private theorem analyticAt_meanCoefficient (c : Constants) (k : ReducedCoefficient) :
    AnalyticAt ℝ (meanCoefficient c k) 0 := by
  rcases k with ⟨a,b⟩ | ⟨j,i,k⟩
  · exact (analyticAt_reducedPrincipal a b).fun_sub analyticAt_const
  · exact analyticAt_reducedQuadratic c j i k

private theorem exists_meanCoefficient_prices (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : ReducedComponent → ℝ, ‖z‖ < δ →
      ∀ k : ReducedCoefficient,
        ContDiffAt ℝ 2 (meanCoefficient c k) z ∧
        |meanCoefficient c k z| ≤ K ∧ ‖fderiv ℝ (meanCoefficient c k) z‖ ≤ K ∧
        ‖fderiv ℝ (fderiv ℝ (meanCoefficient c k)) z‖ ≤ K ∧
        |meanCoefficient c k z - meanCoefficient c k 0| ≤ K * ‖z‖ := by
  let F := meanCoefficient c
  choose d L hd hL hfirst using fun k => exists_nearZero_differential_bound (F k)
    (analyticAt_meanCoefficient c k)
  let B k := |F k 0| + ‖fderiv ℝ (fderiv ℝ (F k)) 0‖ + L k + 1
  let K := ∑ k : ReducedCoefficient, B k
  have hB k : 0 ≤ B k := by
    dsimp [B]
    exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ (F k)) 0))) (hL k)) zero_le_one
  have hK : 0 ≤ K := Finset.sum_nonneg (fun k _ => hB k)
  have hBound k : B k ≤ K := Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ k)
  have hnear k : ∀ᶠ z : ReducedComponent → ℝ in 𝓝 0,
      ContDiffAt ℝ 2 (F k) z ∧ ‖z‖ < d k ∧ |F k z| < B k ∧
        ‖fderiv ℝ (fderiv ℝ (F k)) z‖ < B k := by
    have hA := analyticAt_meanCoefficient c k
    have h₂ := hA.contDiffAt (n := (2 : ℕ∞ω))
    have hD := (hA.fderiv.contDiffAt (n := (1 : ℕ∞ω))).continuousAt_fderiv one_ne_zero
    have h₀ : |F k 0| < B k := by dsimp [B]; linarith [norm_nonneg (fderiv ℝ (fderiv ℝ (F k)) 0),hL k]
    have h₁ : ‖fderiv ℝ (fderiv ℝ (F k)) 0‖ < B k := by dsimp [B]; linarith [abs_nonneg (F k 0),hL k]
    exact (h₂.eventually (by decide)).and
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hd k))).and
        (hA.continuousAt.abs.eventually (gt_mem_nhds h₀) |>.and (hD.norm.eventually (gt_mem_nhds h₁))))
  have hNear := eventually_all.mpr hnear
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨δ,K,hδ,hK,fun z hz k => ?_⟩
  obtain ⟨hSmooth,hSmall,hValue,hSecond⟩ := hBall (by simpa only [mem_ball,dist_zero_right] using hz) k
  obtain ⟨_,hFirst,hLinear⟩ := hfirst k z hSmall
  have hLK : L k ≤ K := (show L k ≤ B k by
    dsimp [B]
    linarith [abs_nonneg (F k 0), norm_nonneg (fderiv ℝ (fderiv ℝ (F k)) 0)]).trans (hBound k)
  exact ⟨hSmooth,hValue.le.trans (hBound k),hFirst.trans hLK,hSecond.le.trans (hBound k),
    (by simpa only [Real.norm_eq_abs] using
      hLinear.trans (mul_le_mul_of_nonneg_right hLK (norm_nonneg z)))⟩

/-- A first ordinary spatial derivative of the exact integrated forcing
obeys the weak-scale price. The order-ten bounds enter only through
the ordinary value and first configuration jet and the second rate jet.
The two bounds on the angular column use the lifted compatibility
identity, including the discarded entrance derivative when present. -/
theorem exists_reducedMeanForcingDensity_value_and_deriv_le (c : Constants) :
    ∃ δ K₀ : ℝ, 0 < δ ∧ 0 ≤ K₀ ∧
      ∀ (j : ReducedComponent) (r : ℝ)
        (z xz : ℝ → ReducedComponent → ℝ) (w : ℝ → ReducedRate → ℝ)
        (m : ℝ → Axis → Index → ℝ) (zd vd : ReducedComponent → ℝ)
        (wd : ReducedRate → ℝ) (md : Axis → Index → ℝ)
        {μ L G W : ℝ},
      0 ≤ μ → 1 ≤ L → L ^ 2 * μ ≤ 1 → 0 ≤ G → 0 ≤ W →
      ‖z r‖ < δ → ‖z r‖ ≤ L * μ ^ 2 → ‖zd‖ ≤ L * μ ^ 2 →
      HasDerivAt z zd r →
      (∀ k, HasDerivAt (fun y => w y k) (wd k) r) →
      (∀ a b, HasDerivAt (fun y => m y a b) (md a b) r) →
      HasDerivAt (fun y k => w y (((2 : Axis).succ),k) - xz y k) vd r →
      (∀ k, |w r k| ≤ G * μ) → (∀ k, |wd k| ≤ W) →
      (∀ a b, |m r a b| ≤ W) → (∀ a b, |md a b| ≤ L * μ) →
      ‖fun k => w r (((2 : Axis).succ),k) - xz r k‖ ≤ G * μ → ‖vd‖ ≤ W + G * μ →
      let K := max K₀ G
      let C := 12 * K + 9256 * K ^ 2 + 4632 * K ^ 3
      let F (x : ℝ) := reducedMeanForcingDensity c (z x) j (w x) (m x) (xz x)
      |F r| ≤ C * (μ ^ 2 + μ * W) ∧
        ∃ d, HasDerivAt F d r ∧ |d| ≤ C * (μ ^ 2 + μ * W) := by
  obtain ⟨δ,K₀,hδ,hK₀,hCoeff⟩ := exists_meanCoefficient_prices c
  refine ⟨δ,K₀,hδ,hK₀,?_⟩
  intro j r z xz w m zd vd wd md μ L G W hμ hL hScale hG hW hSmall hZ hZd
    hz hw hm hv hWval hWder hMval hMder hV hVder K C F
  have hL₀ : 0 ≤ L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hLμ : L * μ ≤ 1 := (mul_le_mul_of_nonneg_right hLL hμ).trans hScale
  have hμ₁ : μ ≤ 1 := ((le_mul_of_one_le_left hμ hL)).trans hLμ
  have hSmallScale : L * μ ^ 2 ≤ μ := by calc
    _ = (L * μ) * μ := by ring
    _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hLμ hμ
    _ = μ := one_mul μ
  have hK : 0 ≤ K := hK₀.trans (le_max_left _ _)
  have hGμ : G * μ ≤ K * μ := mul_le_mul_of_nonneg_right (le_max_right _ _) hμ
  let A (a : Axis) (b : Index) := fun y => reducedPrincipalPerturbation y a b
  let B (i k : ReducedRate) := fun y => reducedQuadratic c y j i k
  have hA a b := hCoeff (z r) hSmall (.inl (a,b))
  have hB i k := hCoeff (z r) hSmall (.inr (j,i,k))
  have hAz a b : |A a b (z r)| ≤ K₀ * ‖z r‖ := by
    simpa only [A,meanCoefficient,reducedPrincipalPerturbation,sub_self,sub_zero] using (hA a b).2.2.2.2
  have hAvalue a b : |A a b (z r)| ≤ K * μ :=
    (hAz a b).trans (mul_le_mul (le_max_left _ _) (hZ.trans hSmallScale) (norm_nonneg _) hK)
  have hBvalue i k : |B i k (z r)| ≤ K := ((hB i k).2.1).trans (le_max_left _ _)
  have hAop a b : ‖fderiv ℝ (A a b) (z r)‖ ≤ K₀ := (hA a b).2.2.1
  have hBop i k : ‖fderiv ℝ (B i k) (z r)‖ ≤ K₀ := (hB i k).2.2.1
  let ad a b := fderiv ℝ (A a b) (z r) zd
  let bd i k := fderiv ℝ (B i k) (z r) zd
  let dd b := fderiv ℝ (fderiv ℝ (A 2 b)) (z r) zd
  have hAd a b : HasDerivAt (fun y => A a b (z y)) (ad a b) r :=
    ((hA a b).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hz
  have hBd i k : HasDerivAt (fun y => B i k (z y)) (bd i k) r :=
    ((hB i k).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hz
  have hDd b : HasDerivAt (fun y => fderiv ℝ (A 2 b) (z y)) (dd b) r :=
    (((hA 2 b).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hz
  have had a b : |ad a b| ≤ K * μ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (A a b) (z r)).le_opNorm zd).trans
      (mul_le_mul ((hAop a b).trans (le_max_left _ _)) (hZd.trans hSmallScale) (norm_nonneg _) hK)
  have hbd i k : |bd i k| ≤ K := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (B i k) (z r)).le_opNorm zd).trans ?_
    simpa only [mul_one] using
      mul_le_mul ((hBop i k).trans (le_max_left _ _)) ((hZd.trans hSmallScale).trans hμ₁) (norm_nonneg _) hK
  have hdd b : ‖dd b‖ ≤ K := by
    have hSecond : ‖fderiv ℝ (fderiv ℝ (A 2 b)) (z r)‖ ≤ K₀ := (hA 2 b).2.2.2.1
    refine ((fderiv ℝ (fderiv ℝ (A 2 b)) (z r)).le_opNorm zd).trans ?_
    simpa only [mul_one] using
      mul_le_mul (hSecond.trans (le_max_left _ _)) ((hZd.trans hSmallScale).trans hμ₁)
        (norm_nonneg _) hK
  have hproduct a b : |A a b (z r) * md a b| ≤ K * μ ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ (K * (L * μ ^ 2)) * (L * μ) :=
        mul_le_mul ((hAz a b).trans (mul_le_mul (le_max_left _ _) hZ (norm_nonneg _) hK))
          (hMder a b) (abs_nonneg _) (by positivity)
      _ = (K * μ ^ 2) * (L ^ 2 * μ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hScale
  have hValue := abs_reducedMeanForcingDensity_le_weakScale c (z r) j (w r) (m r) (xz r)
    hμ hK hW hAvalue hBvalue (fun b => (hAop 2 b).trans (le_max_left _ _))
    (fun k => (hWval k).trans hGμ) hMval (hV.trans hGμ)
  have hD := hasDerivAt_reducedMeanForcingDensity c j r z xz w m ad bd dd wd md vd
    hAd hBd hDd hw hm hv
  have hDer := abs_reducedMeanForcingDensity_spatial_le c (z r) (xz r) j (w r) (m r)
    ad bd dd wd md vd hμ hK hW had hBvalue hbd (fun b => (hAop 2 b).trans (le_max_left _ _)) hdd
    (fun k => (hWval k).trans hGμ) hWder hMval hproduct (hV.trans hGμ)
    (hVder.trans (add_le_add_right hGμ W))
  have hC₁ : 12*K + 4628*K^3 ≤ C := by dsimp [C]; nlinarith [sq_nonneg K, pow_nonneg hK 3]
  have hC₂ : 12*K + 4632*K^3 ≤ C := by dsimp [C]; nlinarith [sq_nonneg K]
  have hC₃ : 12*K + 9256*K^2 ≤ C := by dsimp [C]; nlinarith [pow_nonneg hK 3]
  refine ⟨hValue.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity)), _, hD, hDer.trans ?_⟩
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hC₃ (mul_nonneg hμ hW))

end QG.Scalar.Geometry.AuxiliaryPrice
