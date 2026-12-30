import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Analytic coefficient bounds needed to differentiate the rescaled
nonlinear source while preserving its small principal coefficient. -/

noncomputable section
open Filter Metric QG.ScalarModel QG.Geometry
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private valueCoefficientAt fluxCoefficientAt exists_value_and_flux_bounds from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound

private theorem finite_analytic_family_jet_bounds {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (f : ι → E → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : E, ‖z‖ < δ → ∀ i,
      AnalyticAt ℝ (f i) z ∧ ‖f i z‖ ≤ K ∧ ‖fderiv ℝ (f i) z‖ ≤ K ∧
        ‖iteratedFDeriv ℝ 2 (f i) z‖ ≤ K := by
  classical
  let J (i : ι) := ‖f i 0‖ + ‖fderiv ℝ (f i) 0‖ + ‖iteratedFDeriv ℝ 2 (f i) 0‖ + 1
  let K := ∑ i, J i
  have hJ i : 0 ≤ J i := by dsimp [J]; positivity
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hJ i
  have hBound i : J i ≤ K := Finset.single_le_sum (fun j _ => hJ j) (Finset.mem_univ i)
  have hNear i : ∀ᶠ z : E in 𝓝 0, AnalyticAt ℝ (f i) z ∧ ‖f i z‖ ≤ K ∧
      ‖fderiv ℝ (f i) z‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 (f i) z‖ ≤ K := by
    have h : ContDiffAt ℝ 3 (f i) 0 := (hf i).contDiffAt
    have h₁ : ‖f i 0‖ < J i := by
      dsimp [J]
      linarith [norm_nonneg (fderiv ℝ (f i) 0), norm_nonneg (iteratedFDeriv ℝ 2 (f i) 0)]
    have h₂ : ‖fderiv ℝ (f i) 0‖ < J i := by
      dsimp [J]
      linarith [abs_nonneg (f i 0), norm_nonneg (iteratedFDeriv ℝ 2 (f i) 0)]
    have h₃ : ‖iteratedFDeriv ℝ 2 (f i) 0‖ < J i := by
      dsimp [J]
      linarith [abs_nonneg (f i 0), norm_nonneg (fderiv ℝ (f i) 0)]
    have hc₂ := ((h.fderiv_right (m := 1) (by decide)).continuousAt).norm
    have hc₃ : ContinuousAt (fun z => ‖iteratedFDeriv ℝ 2 (f i) z‖) 0 :=
      (h.continuousAt_iteratedFDeriv (by decide : (2 : WithTop ℕ∞) ≤ 3)).norm
    filter_upwards [(hf i).eventually_analyticAt, h.continuousAt.norm.eventually (gt_mem_nhds h₁),
      hc₂.eventually (gt_mem_nhds h₂), hc₃.eventually (gt_mem_nhds h₃)] with z hz h₁z h₂z h₃z
    exact ⟨hz,h₁z.le.trans (hBound i),h₂z.le.trans (hBound i),h₃z.le.trans (hBound i)⟩
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hNear)
  exact ⟨δ,K,hδ,hK,fun z hz => hBall (by simpa only [mem_ball,dist_zero_right] using hz)⟩

private theorem norm_partialD₂_comp_le {Z : Space3 → ValueCoordinates} {F : ValueCoordinates → ℝ}
    {x : Space3} (hZ : ContDiff ℝ 2 Z) (hF : AnalyticAt ℝ F (Z x)) (i k : Axis) :
    ‖partialD (partialD (F ∘ Z) i) k x‖ ≤
      ‖fderiv ℝ F (Z x)‖ * ‖fderiv ℝ (fun y => fderiv ℝ Z y (axis i)) x (axis k)‖ +
        ‖iteratedFDeriv ℝ 2 F (Z x)‖ * ‖fderiv ℝ Z x (axis k)‖ * ‖fderiv ℝ Z x (axis i)‖ := by
  let D : Space3 → ValueCoordinates →L[ℝ] ℝ := fun y => fderiv ℝ F (Z y)
  let E : Space3 → ValueCoordinates := fun y => fderiv ℝ Z y (axis i)
  have hZ₁ : ContDiff ℝ 1 Z := hZ.of_le (by decide)
  have hEq : partialD (F ∘ Z) i =ᶠ[𝓝 x] fun y => D y (E y) := by
    filter_upwards [hZ.continuous.continuousAt.eventually hF.eventually_analyticAt] with y hy
    simp only [partialD, D, E, fderiv_comp y hy.differentiableAt (hZ₁.differentiable one_ne_zero y),
      ContinuousLinearMap.comp_apply]
  have hFd : DifferentiableAt ℝ (fderiv ℝ F) (Z x) :=
    ((hF.contDiffAt (n := 2)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hD : DifferentiableAt ℝ D x := hFd.comp x (hZ₁.differentiable one_ne_zero x)
  have hE : DifferentiableAt ℝ E x :=
    ((hZ.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x).clm_apply (differentiableAt_const _)
  change ‖fderiv ℝ (partialD (F ∘ Z) i) x (axis k)‖ ≤ _
  rw [hEq.fderiv_eq, fderiv_clm_apply hD hE, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  have hFormula :
      fderiv ℝ D x (axis k) (E x) =
        iteratedFDeriv ℝ 2 F (Z x) ![fderiv ℝ Z x (axis k), fderiv ℝ Z x (axis i)] := by
    rw [iteratedFDeriv_two_apply]
    simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one]
    change fderiv ℝ (fderiv ℝ F ∘ Z) x (axis k) _ = _
    rw [fderiv_comp x hFd (hZ₁.differentiable one_ne_zero x), ContinuousLinearMap.comp_apply]
  refine (norm_add_le _ _).trans (add_le_add ((D x).le_opNorm _) ?_)
  rw [hFormula]
  have h1 := (iteratedFDeriv ℝ 2 F (Z x)).le_opNorm
    ![fderiv ℝ Z x (axis k), fderiv ℝ Z x (axis i)]
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc] using h1


private theorem partialD_differentiableAt_of_contDiffAt {f : Function3} {x : Space3}
    (hf : ContDiffAt ℝ 2 f x) (i : Axis) : DifferentiableAt ℝ (partialD f i) x :=
  ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)

private theorem partialD_add_at {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Axis) :
    partialD (fun y => f y + g y) k x = partialD f k x + partialD g k x := by
  simp only [partialD, fderiv_fun_add hf hg, add_apply]

private theorem partialD_sub_at {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Axis) :
    partialD (fun y => f y - g y) k x = partialD f k x - partialD g k x := by
  simp only [partialD, fderiv_fun_sub hf hg, sub_apply]

private theorem partialD₂_mul {f g : Function3} {x : Space3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hfN : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hgN : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (i k : Axis) :
    partialD (partialD (fun y => f y * g y) i) k x =
      (f x * partialD (partialD g i) k x + partialD f k x * partialD g i x) +
        (partialD f i x * partialD g k x + partialD (partialD f i) k x * g x) := by
  have he : partialD (fun y => f y * g y) i =ᶠ[𝓝 x]
      fun y => f y * partialD g i y + partialD f i y * g y := by
    filter_upwards [hfN,hgN] with y hfy hgy
    rw [partialD_mul hfy hgy i, mul_comm (g y)]
  have hf₁ := (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hg₁ := (hg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hfD := partialD_differentiableAt_of_contDiffAt hf i
  have hgD := partialD_differentiableAt_of_contDiffAt hg i
  rw [show partialD (partialD (fun y => f y * g y) i) k x =
    partialD (fun y => f y * partialD g i y + partialD f i y * g y) k x by
      unfold partialD
      exact DFunLike.congr_fun he.fderiv_eq _,
    ]
  have h₁ : DifferentiableAt ℝ (fun y => f y * partialD g i y) x := hf₁.mul hgD
  have h₂ : DifferentiableAt ℝ (fun y => partialD f i y * g y) x := hfD.mul hg₁
  rw [partialD_add_at h₁ h₂, partialD_mul hf₁ hgD, partialD_mul hfD hg₁]
  ring

private theorem partialD₂_sum {ι : Type*} [Fintype ι] {f : ι → Function3} {x : Space3}
    (hf : ∀ j, ContDiffAt ℝ 2 (f j) x) (hfN : ∀ᶠ y in 𝓝 x, ∀ j, DifferentiableAt ℝ (f j) y)
    (i k : Axis) :
    partialD (partialD (fun y => ∑ j, f j y) i) k x = ∑ j, partialD (partialD (f j) i) k x := by
  have he : partialD (fun y => ∑ j, f j y) i =ᶠ[𝓝 x] fun y => ∑ j, partialD (f j) i y := by
    filter_upwards [hfN] with y hy
    exact partialD_sum _ (fun j _ => hy j) i
  change fderiv ℝ (partialD (fun y => ∑ j, f j y) i) x (axis k) = _
  rw [he.fderiv_eq]
  change partialD (fun y => ∑ j, partialD (f j) i y) k x = _
  exact partialD_sum _ (fun j _ => partialD_differentiableAt_of_contDiffAt (hf j) i) k

private theorem partialD_right_linear {ι : Type*} [Fintype ι] {f : ι → Function3} {x : Space3}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) (i : Axis) (a : ι → ℝ) :
    partialD (fun y => ∑ j, a j * f j y) i x = ∑ j, a j * partialD (f j) i x := by
  rw [partialD_sum _ (fun j _ => (hf j).const_mul (a j))]
  simp only [partialD_scale]

private theorem norm_sum_le_uniform {ι : Type*} [Fintype ι] (f : ι → ℝ) {A : ℝ}
    (hf : ∀ j, ‖f j‖ ≤ A) : ‖∑ j, f j‖ ≤ (Fintype.card ι : ℝ) * A :=
  ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hf j)).trans_eq
    (by simp [nsmul_eq_mul])

private theorem exists_commutedCoefficient_bounds (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : ValueCoordinates, ‖z‖ < δ →
      (∀ l, AnalyticAt ℝ (valueCoefficientAt c l) z ∧ ‖valueCoefficientAt c l z‖ ≤ K ∧
        ‖fderiv ℝ (valueCoefficientAt c l) z‖ ≤ K) ∧
      (∀ l, AnalyticAt ℝ (fluxCoefficientAt c l) z ∧ ‖fluxCoefficientAt c l z‖ ≤ K * ‖z‖ ∧
        ‖fderiv ℝ (fluxCoefficientAt c l) z‖ ≤ K ∧
        ‖iteratedFDeriv ℝ 2 (fluxCoefficientAt c l) z‖ ≤ K) := by
  obtain ⟨δ₀,K₀,hδ₀,hK₀,h₀⟩ := finite_analytic_family_jet_bounds (valueCoefficientAt c)
    (fun l => analyticAt_valueCoefficient c l.1 l.2.1 l.2.2)
  obtain ⟨δ₁,K₁,hδ₁,hK₁,h₁⟩ := finite_analytic_family_jet_bounds (fluxCoefficientAt c)
    (fun l => analyticAt_fluxCoefficient c l.1 l.2)
  obtain ⟨δ₂,K₂,hδ₂,hK₂,h₂⟩ := exists_value_and_flux_bounds c
  let K := K₀ + K₁ + K₂
  have hK₀' : K₀ ≤ K := by dsimp [K]; linarith
  have hK₁' : K₁ ≤ K := by dsimp [K]; linarith
  have hK₂' : K₂ ≤ K := by dsimp [K]; linarith
  refine ⟨min δ₀ (min δ₁ δ₂),K,lt_min hδ₀ (lt_min hδ₁ hδ₂),hK₀.trans hK₀',fun z hz => ?_⟩
  have hz₀ := hz.trans_le (min_le_left _ _)
  have hz₁ := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz₂ := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun l => ?_,fun l => ?_⟩
  · obtain ⟨hh,hV,hD,_⟩ := h₀ z hz₀ l
    exact ⟨hh,hV.trans hK₀',hD.trans hK₀'⟩
  · obtain ⟨hh,_,hD,hD₂⟩ := h₁ z hz₁ l
    have hV := ((h₂ z hz₂).2 l).2.1
    exact ⟨hh,hV.trans (mul_le_mul_of_nonneg_right hK₂' (norm_nonneg _)),hD.trans hK₁',hD₂.trans hK₁'⟩


open private norm_partialD_comp_le from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound

/-- One derivative of the exact nonlinear load preserves the factor
`‖Z x‖` on second derivatives of the rates. Here `G` bounds rates and
first value-coordinate derivatives, and `H` bounds first rate and second
value-coordinate derivatives. -/
theorem exists_commutedNewtonLoad_size_le (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (Z : Space3 → ValueCoordinates) (D : Space3 → DensityRates)
      (j : AuxiliarySlot) (k : Axis) (x : Space3) {G H J : ℝ}, 0 ≤ G → 0 ≤ H → 0 ≤ J →
      ‖Z x‖ < δ → ContDiff ℝ 2 Z → (∀ i, ContDiff ℝ 2 (fun p => (D p).entry i)) →
      (∀ i, ‖(D x).entry i‖ ≤ G) →
      (∀ i l, ‖partialD (fun p => (D p).entry i) l x‖ ≤ H) →
      (∀ i l, ‖partialD (partialD (fun p => (D p).entry i) l) k x‖ ≤ J) →
      (∀ l : Axis, ‖fderiv ℝ Z x (axis l)‖ ≤ G) →
      (∀ l m : Axis, ‖fderiv ℝ (fun p => fderiv ℝ Z p (axis l)) x (axis m)‖ ≤ H) →
      ‖partialD (fun p => valueSource c (perturbValues (Z p)) (D p) (D p) j -
        divergence (fun i q => fluxSource c (perturbValues (Z q)) (D q) (j,i)) p) k x‖ ≤
        C * (G ^ 3 + G * H + ‖Z x‖ * J) := by
  obtain ⟨δ,K,hδ,hK,hCoeff⟩ := exists_commutedCoefficient_bounds c
  let N : ℝ := Fintype.card RateIndex
  let A : ℝ := Fintype.card Axis
  let M : ℝ := ∑ p : (AuxiliarySlot × Axis) × RateIndex, ‖rateGradientEntry p.1 p.2‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 ≤ A := by unfold A; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨δ, N ^ 2 * K * (2 + 6 * A * M), hδ, by positivity, ?_⟩
  intro Z D j k x G H J hG hH hJ hz hZ hD hRates hRate₁ hRate₂ hZ₁ hZ₂
  obtain ⟨hV,hF⟩ := hCoeff (Z x) hz
  let d (i : RateIndex) : Function3 := fun p => (D p).entry i
  have hd₁ (i : RateIndex) (p : Space3) : DifferentiableAt ℝ (d i) p :=
    ((hD i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero p
  have hZd : DifferentiableAt ℝ Z x :=
    (hZ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x
  let v (i l : RateIndex) : Function3 := valueCoefficientAt c (j,i,l) ∘ Z
  let b (i l : RateIndex) : Function3 := fluxCoefficientAt c (i,l) ∘ Z
  let e (a : Axis) (i l : RateIndex) : Function3 := fun y =>
    rateGradientEntry (j,a) i * d l y + d i y * rateGradientEntry (j,a) l
  have hv (i l : RateIndex) : DifferentiableAt ℝ (v i l) x := (hV (j,i,l)).1.differentiableAt.comp x hZd
  have hb (i l : RateIndex) : ContDiffAt ℝ 2 (b i l) x :=
    (hF (i,l)).1.contDiffAt.comp x hZ.contDiffAt
  have he (a : Axis) (i l : RateIndex) : ContDiff ℝ 2 (e a i l) :=
    (contDiff_const.mul (hD l)).add ((hD i).mul contDiff_const)
  have hBN (i l : RateIndex) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (b i l) y := by
    filter_upwards [hZ.continuous.continuousAt.eventually (hF (i,l)).1.eventually_analyticAt] with y hy
    exact hy.differentiableAt.comp y ((hZ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero y)
  have hb₀ (i l : RateIndex) : ‖b i l x‖ ≤ K * ‖Z x‖ := (hF (i,l)).2.1
  have hb₁ (i l : RateIndex) (a : Axis) : ‖partialD (b i l) a x‖ ≤ K * G :=
    (norm_partialD_comp_le hZd (hF (i,l)).1.differentiableAt a).trans
      (mul_le_mul ((hF (i,l)).2.2.1) (hZ₁ a) (norm_nonneg _) hK)
  have hb₂ (i l : RateIndex) (a : Axis) : ‖partialD (partialD (b i l) a) k x‖ ≤ K * (H + G ^ 2) := by
    refine (norm_partialD₂_comp_le hZ (hF (i,l)).1 a k).trans ?_
    exact (add_le_add (mul_le_mul ((hF (i,l)).2.2.1) (hZ₂ a k) (norm_nonneg _) hK)
      (mul_le_mul (mul_le_mul ((hF (i,l)).2.2.2) (hZ₁ k) (norm_nonneg _) hK)
        (hZ₁ a) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hv₁ (i l : RateIndex) : ‖partialD (v i l) k x‖ ≤ K * G :=
    (norm_partialD_comp_le hZd (hV (j,i,l)).1.differentiableAt k).trans
      (mul_le_mul ((hV (j,i,l)).2.2) (hZ₁ k) (norm_nonneg _) hK)
  have hMC (a : Axis) (i : RateIndex) : ‖rateGradientEntry (j,a) i‖ ≤ M :=
    Finset.single_le_sum (fun p _ => norm_nonneg (rateGradientEntry p.1 p.2))
      (Finset.mem_univ ((j,a),i))
  have heBound (a : Axis) (i l : RateIndex) {p q P : ℝ} (hP : 0 ≤ P)
      (hp : ‖p‖ ≤ P) (hq : ‖q‖ ≤ P) :
      ‖rateGradientEntry (j,a) i * q + p * rateGradientEntry (j,a) l‖ ≤ 2 * M * P := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul (hMC a i) hq (norm_nonneg _) hM)
      (mul_le_mul hp (hMC a l) (norm_nonneg _) hP)).trans_eq (by ring)
  have he₀ (a : Axis) (i l : RateIndex) : ‖e a i l x‖ ≤ 2 * M * G :=
    heBound a i l hG (hRates i) (hRates l)
  have heD (a : Axis) (i l : RateIndex) (m : Axis) :
      partialD (e a i l) m =
        fun y => rateGradientEntry (j,a) i * partialD (d l) m y +
          partialD (d i) m y * rateGradientEntry (j,a) l := by
    funext y
    have hleft : DifferentiableAt ℝ (fun p => rateGradientEntry (j,a) i * d l p) y :=
      (hd₁ l y).const_mul _
    have hright : DifferentiableAt ℝ (fun p => d i p * rateGradientEntry (j,a) l) y :=
      (hd₁ i y).mul_const _
    unfold e
    rw [partialD_add_at hleft hright, partialD_scale]
    have hrightEq : (fun p => d i p * rateGradientEntry (j,a) l) =
        fun p => rateGradientEntry (j,a) l * d i p := funext fun _ => mul_comm _ _
    rw [hrightEq, partialD_scale]
    ring
  have he₁ (a : Axis) (i l : RateIndex) (m : Axis) : ‖partialD (e a i l) m x‖ ≤ 2 * M * H := by
    rw [heD]
    exact heBound a i l hH (hRate₁ i m) (hRate₁ l m)
  have he₂ (a : Axis) (i l : RateIndex) : ‖partialD (partialD (e a i l) a) k x‖ ≤ 2 * M * J := by
    rw [heD a i l a]
    have hleft : DifferentiableAt ℝ (fun p => rateGradientEntry (j,a) i * partialD (d l) a p) x :=
      (partialD_differentiableAt_of_contDiffAt (hD l).contDiffAt a).const_mul _
    have hright : DifferentiableAt ℝ (fun p => partialD (d i) a p * rateGradientEntry (j,a) l) x :=
      (partialD_differentiableAt_of_contDiffAt (hD i).contDiffAt a).mul_const _
    rw [partialD_add_at hleft hright, partialD_scale]
    have hrightEq : (fun p => partialD (d i) a p * rateGradientEntry (j,a) l) =
        fun p => rateGradientEntry (j,a) l * partialD (d i) a p := funext fun _ => mul_comm _ _
    rw [hrightEq, partialD_scale]
    dsimp only
    rw [mul_comm (rateGradientEntry (j,a) l)]
    exact heBound a i l hJ (hRate₂ i a) (hRate₂ l a)
  let P := G ^ 3 + G * H + ‖Z x‖ * J
  have hValueEach (i l : RateIndex) :
      ‖partialD (fun y => v i l y * d i y * d l y) k x‖ ≤ (2 * K) * P := by
    have hprod : DifferentiableAt ℝ (fun y => v i l y * d i y) x := (hv i l).mul (hd₁ i x)
    rw [partialD_mul hprod (hd₁ l x) k, partialD_mul (hv i l) (hd₁ i x) k]
    rw [show v i l x * d i x * partialD (d l) k x + d l x *
        (v i l x * partialD (d i) k x + d i x * partialD (v i l) k x) =
        v i l x * d i x * partialD (d l) k x +
          (v i l x * partialD (d i) k x * d l x + d l x * (d i x * partialD (v i l) k x)) by ring]
    have ht : ‖v i l x‖ ≤ K := (hV (j,i,l)).2.1
    have h₁ : ‖v i l x * d i x * partialD (d l) k x‖ ≤ (K * G) * H := by
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul ht (hRates i) (norm_nonneg _) hK) (hRate₁ l k)
        (norm_nonneg _) (by positivity)
    have h₂ : ‖v i l x * partialD (d i) k x * d l x‖ ≤ (K * H) * G := by
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul ht (hRate₁ i k) (norm_nonneg _) hK) (hRates l)
        (norm_nonneg _) (by positivity)
    have h₃ : ‖d l x * (d i x * partialD (v i l) k x)‖ ≤ G * (G * (K * G)) := by
      simp only [norm_mul]
      exact mul_le_mul (hRates l) (mul_le_mul (hRates i) (hv₁ i l) (norm_nonneg _) hG)
        (by positivity) hG
    refine ((norm_add_le _ _).trans (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₂ h₃)))).trans ?_
    dsimp [P]
    nlinarith [mul_nonneg hK (pow_nonneg hG 3), mul_nonneg hK (mul_nonneg (norm_nonneg (Z x)) hJ)]
  have hFluxEach (a : Axis) (i l : RateIndex) :
      ‖partialD (partialD (fun y => b i l y * e a i l y) a) k x‖ ≤ (6 * K * M) * P := by
    rw [partialD₂_mul (hb i l) (he a i l).contDiffAt (hBN i l)
      (.of_forall (((he a i l).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero)) a k]
    have h₁ : ‖b i l x * partialD (partialD (e a i l) a) k x‖ ≤ (K * ‖Z x‖) * (2 * M * J) := by
      rw [norm_mul]
      exact mul_le_mul (hb₀ i l) (he₂ a i l) (norm_nonneg _) (by positivity)
    have h₂ : ‖partialD (b i l) k x * partialD (e a i l) a x‖ ≤ (K * G) * (2 * M * H) := by
      rw [norm_mul]
      exact mul_le_mul (hb₁ i l k) (he₁ a i l a) (norm_nonneg _) (by positivity)
    have h₃ : ‖partialD (b i l) a x * partialD (e a i l) k x‖ ≤ (K * G) * (2 * M * H) := by
      rw [norm_mul]
      exact mul_le_mul (hb₁ i l a) (he₁ a i l k) (norm_nonneg _) (by positivity)
    have h₄ : ‖partialD (partialD (b i l) a) k x * e a i l x‖ ≤ (K * (H + G ^ 2)) * (2 * M * G) := by
      rw [norm_mul]
      exact mul_le_mul (hb₂ i l a) (he₀ a i l) (norm_nonneg _) (by positivity)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
      ((norm_add_le _ _).trans (add_le_add h₃ h₄)))).trans ?_
    dsimp [P]
    have h₀ : 0 ≤ K * M * (‖Z x‖ * J) := by positivity
    have h₁' : 0 ≤ K * M * G ^ 3 := by positivity
    nlinarith
  have hValueEq : (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j) =
      fun y => ∑ i, ∑ l, v i l y * d i y * d l y := rfl
  have hValueD (i l : RateIndex) : DifferentiableAt ℝ (fun y => v i l y * d i y * d l y) x :=
    ((hv i l).mul (hd₁ i x)).mul (hd₁ l x)
  have hValueBound : ‖partialD (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j) k x‖ ≤
      N ^ 2 * (2 * K * P) := by
    rw [hValueEq, partialD_sum _ (fun i _ => DifferentiableAt.fun_sum fun l _ => hValueD i l)]
    have hs (i : RateIndex) := partialD_sum Finset.univ (fun l _ => hValueD i l) k
    simp_rw [hs]
    exact (norm_sum_le_uniform _ (fun i => norm_sum_le_uniform _ (hValueEach i))).trans_eq
      (by dsimp [N]; ring)
  let Q (a : Axis) : Function3 := fun y => fluxSource c (perturbValues (Z y)) (D y) (j,a)
  have hQ (a : Axis) : Q a = fun y => ∑ i, ∑ l, b i l y * e a i l y := rfl
  have hFluxC (a : Axis) (i l : RateIndex) : ContDiffAt ℝ 2 (fun y => b i l y * e a i l y) x :=
    (hb i l).mul (he a i l).contDiffAt
  have hFluxN (a : Axis) : ∀ᶠ y in 𝓝 x, ∀ i l, DifferentiableAt ℝ (fun p => b i l p * e a i l p) y := by
    have hAll := eventually_all.mpr (fun i => eventually_all.mpr (hBN i))
    filter_upwards [hAll] with y hy i l
    exact (hy i l).mul (((he a i l).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero y)
  have hFlux₂ (a : Axis) : ‖partialD (partialD (Q a) a) k x‖ ≤ N ^ 2 * (6 * K * M * P) := by
    rw [hQ a, partialD₂_sum (fun i => ContDiffAt.sum fun l _ => hFluxC a i l)
      ((hFluxN a).mono fun _ hy _ => DifferentiableAt.fun_sum fun _ _ => hy _ _) a k]
    have hs (i : RateIndex) := partialD₂_sum (hFluxC a i) ((hFluxN a).mono fun _ hy => hy i) a k
    simp_rw [hs]
    exact (norm_sum_le_uniform _ (fun i => norm_sum_le_uniform _ (hFluxEach a i))).trans_eq
      (by dsimp [N]; ring)
  have hQ₂ (a : Axis) : ContDiffAt ℝ 2 (Q a) x := by
    rw [hQ a]
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ => hFluxC a i l
  have hQDiv : DifferentiableAt ℝ (divergence Q) x :=
    DifferentiableAt.fun_sum fun a _ => partialD_differentiableAt_of_contDiffAt (hQ₂ a) a
  have hValueDiff : DifferentiableAt ℝ (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j) x := by
    rw [hValueEq]
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun l _ => hValueD i l
  change ‖partialD (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j - divergence Q y) k x‖ ≤ _
  rw [partialD_sub_at hValueDiff hQDiv]
  have hDivBound : ‖partialD (divergence Q) k x‖ ≤ A * (N ^ 2 * (6 * K * M * P)) := by
    unfold divergence
    rw [partialD_sum _ (fun a _ => partialD_differentiableAt_of_contDiffAt (hQ₂ a) a)]
    exact norm_sum_le_uniform _ hFlux₂
  exact ((norm_sub_le _ _).trans (add_le_add hValueBound hDivBound)).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
