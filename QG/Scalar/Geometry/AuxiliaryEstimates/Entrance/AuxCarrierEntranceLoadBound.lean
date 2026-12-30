import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientGerm
import QG.Geometry.Constraints.Gauge

/-! Pointwise size of the physical nonlinear source near flat values. -/

noncomputable section
open Filter Metric QG.ScalarModel QG.Geometry
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem finite_analytic_family_local_bounds {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (f : ι → E → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : E, ‖z‖ < δ → ∀ i,
      DifferentiableAt ℝ (f i) z ∧ ‖f i z‖ ≤ K ∧ ‖fderiv ℝ (f i) z‖ ≤ K := by
  classical
  let J (i : ι) := ‖f i 0‖ + ‖fderiv ℝ (f i) 0‖ + 1
  let K := ∑ i, J i
  have hJ i : 0 ≤ J i := by dsimp [J]; positivity
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hJ i
  have hBound i : J i ≤ K := Finset.single_le_sum (fun j _ => hJ j) (Finset.mem_univ i)
  have hNear i : ∀ᶠ z : E in 𝓝 0,
      DifferentiableAt ℝ (f i) z ∧ ‖f i z‖ ≤ K ∧ ‖fderiv ℝ (f i) z‖ ≤ K := by
    have h : ContDiffAt ℝ 2 (f i) 0 := (hf i).contDiffAt
    have h₁ : ‖f i 0‖ < J i := by dsimp [J]; linarith [norm_nonneg (fderiv ℝ (f i) 0)]
    have h₂ : ‖fderiv ℝ (f i) 0‖ < J i := by dsimp [J]; linarith [abs_nonneg (f i 0)]
    have hc := ((h.fderiv_right (m := 1) (by decide)).continuousAt).norm
    filter_upwards [(hf i).eventually_analyticAt, h.continuousAt.norm.eventually (gt_mem_nhds h₁),
      hc.eventually (gt_mem_nhds h₂)] with z hz hv hd
    exact ⟨hz.differentiableAt, hv.le.trans (hBound i), hd.le.trans (hBound i)⟩
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hNear)
  exact ⟨δ,K,hδ,hK,fun z hz => hBall (by simpa only [mem_ball,dist_zero_right] using hz)⟩

private def valueCoefficientAt (c : Constants) (i : AuxiliarySlot × RateIndex × RateIndex)
    (z : ValueCoordinates) : ℝ := rateEntryVariation c (perturbValues z) i.1 i.2.1 i.2.2

private def fluxCoefficientAt (c : Constants) (i : RateIndex × RateIndex) (z : ValueCoordinates) : ℝ :=
  rateEntry c (perturbValues z) i.1 i.2 - rateEntry c flatValues i.1 i.2

private theorem exists_value_and_flux_bounds (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : ValueCoordinates, ‖z‖ < δ →
      (∀ i, ‖valueCoefficientAt c i z‖ ≤ K) ∧
      ∀ i, DifferentiableAt ℝ (fluxCoefficientAt c i) z ∧ ‖fluxCoefficientAt c i z‖ ≤ K * ‖z‖ ∧
        ‖fderiv ℝ (fluxCoefficientAt c i) z‖ ≤ K := by
  obtain ⟨δ₀,K₀,hδ₀,hK₀,h₀⟩ := finite_analytic_family_local_bounds (valueCoefficientAt c)
    (fun i => analyticAt_valueCoefficient c i.1 i.2.1 i.2.2)
  obtain ⟨δ₁,K₁,hδ₁,hK₁,h₁⟩ := finite_analytic_family_local_bounds (fluxCoefficientAt c)
    (fun i => analyticAt_fluxCoefficient c i.1 i.2)
  refine ⟨min δ₀ δ₁, K₀ + K₁, lt_min hδ₀ hδ₁, add_nonneg hK₀ hK₁, fun z hz => ?_⟩
  have hz₀ := hz.trans_le (min_le_left _ _)
  have hz₁ := hz.trans_le (min_le_right _ _)
  refine ⟨fun i => (h₀ z hz₀ i).2.1.trans (le_add_of_nonneg_right hK₁), fun i => ⟨(h₁ z hz₁ i).1, ?_,
    (h₁ z hz₁ i).2.2.trans (le_add_of_nonneg_left hK₀)⟩⟩
  have hIn (v : ValueCoordinates) (hv : v ∈ ball (0 : ValueCoordinates) δ₁) :=
    h₁ v (by simpa only [mem_ball, dist_zero_right] using hv) i
  have hL := (convex_ball (0 : ValueCoordinates) δ₁).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (hIn v hv).1) (fun v hv => (hIn v hv).2.2) (mem_ball_self hδ₁)
    (show z ∈ ball (0 : ValueCoordinates) δ₁ by simpa only [mem_ball,dist_zero_right] using hz₁)
  have he : fluxCoefficientAt c i 0 = 0 := by simp [fluxCoefficientAt]
  rw [he, sub_zero, sub_zero] at hL
  exact hL.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₀) (norm_nonneg _))

private theorem norm_partialD_comp_le {Z : Space3 → ValueCoordinates} {F : ValueCoordinates → ℝ}
    {x : Space3} (hZ : DifferentiableAt ℝ Z x) (hF : DifferentiableAt ℝ F (Z x)) (i : Axis) :
    ‖partialD (F ∘ Z) i x‖ ≤ ‖fderiv ℝ F (Z x)‖ * ‖fderiv ℝ Z x (axis i)‖ := by
  rw [partialD, fderiv_comp x hF hZ, ContinuousLinearMap.comp_apply]
  exact (fderiv ℝ F (Z x)).le_opNorm _

/-- The exact nonlinear load has a small coefficient on rate derivatives,
and a quadratic cost in the rates and first derivatives of the values. -/
theorem exists_newtonLoad_size_le (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (Z : Space3 → ValueCoordinates) (D : Space3 → DensityRates)
      (j : AuxiliarySlot) (x : Space3) {U W G : ℝ}, 0 ≤ U → 0 ≤ W → 0 ≤ G →
      ‖Z x‖ < δ → DifferentiableAt ℝ Z x →
      (∀ i, DifferentiableAt ℝ (fun p => (D p).entry i) x) →
      (∀ i, ‖(D x).entry i‖ ≤ U) →
      (∀ k i, ‖partialD (fun p => (D p).entry i) k x‖ ≤ W) →
      (∀ k : Axis, ‖fderiv ℝ Z x (axis k)‖ ≤ G) →
      ‖valueSource c (perturbValues (Z x)) (D x) (D x) j -
        divergence (fun i p => fluxSource c (perturbValues (Z p)) (D p) (j,i)) x‖ ≤
        C * (U ^ 2 + G * U + ‖Z x‖ * W) := by
  obtain ⟨δ,K,hδ,hK,hCoeff⟩ := exists_value_and_flux_bounds c
  let N : ℝ := Fintype.card RateIndex ^ 2
  let M : ℝ := ∑ p : (AuxiliarySlot × Axis) × RateIndex, ‖rateGradientEntry p.1 p.2‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let A : ℝ := Fintype.card Axis
  refine ⟨δ, (1 + 2 * A * M) * (N * K), hδ, by dsimp only [N, A]; positivity, ?_⟩
  intro Z D j x U W G hU hW hG hz hZ hD hR hRd hZd
  obtain ⟨hVal,hFlux⟩ := hCoeff (Z x) hz
  let V := U ^ 2
  let R := G * U + ‖Z x‖ * W
  have hV : 0 ≤ V := sq_nonneg _
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hValue : ‖valueSource c (perturbValues (Z x)) (D x) (D x) j‖ ≤ N * (K * V) := by
    have hi (i l : RateIndex) :
        ‖valueCoefficientAt c (j,i,l) (Z x) * (D x).entry i * (D x).entry l‖ ≤ K * V := by
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul (hVal (j,i,l)) (hR i) (norm_nonneg _) hK) (hR l)
        (norm_nonneg _) (mul_nonneg hK hU)).trans_eq (by dsimp [V]; ring)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => hi i l)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    ring
  have hn (d : AuxiliarySlot × Axis) (i : RateIndex) : ‖rateGradientEntry d i‖ ≤ M :=
    Finset.single_le_sum (fun p _ => norm_nonneg (rateGradientEntry p.1 p.2)) (Finset.mem_univ (d,i))
  have hFluxPoint (k : Axis) :
      ‖partialD (fun p => fluxSource c (perturbValues (Z p)) (D p) (j,k)) k x‖ ≤ N * ((2 * K * M) * R) := by
    let B (i l : RateIndex) : Function3 := fluxCoefficientAt c (i,l) ∘ Z
    let E (i l : RateIndex) : Function3 := fun p => rateGradientEntry (j,k) i * (D p).entry l +
      (D p).entry i * rateGradientEntry (j,k) l
    have hB (i l : RateIndex) : DifferentiableAt ℝ (B i l) x := (hFlux (i,l)).1.comp x hZ
    have hE (i l : RateIndex) : DifferentiableAt ℝ (E i l) x :=
      ((hD l).const_mul _).add ((hD i).mul_const _)
    have hBnorm (i l : RateIndex) : ‖partialD (B i l) k x‖ ≤ K * G :=
      (norm_partialD_comp_le hZ (hFlux (i,l)).1 k).trans
        (mul_le_mul (hFlux (i,l)).2.2 (hZd k) (norm_nonneg _) hK)
    have hEnorm (i l : RateIndex) : ‖E i l x‖ ≤ 2 * M * U := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact (add_le_add (mul_le_mul (hn _ _) (hR l) (norm_nonneg _) hM)
        (mul_le_mul (hR i) (hn _ _) (norm_nonneg _) hU)).trans_eq (by ring)
    have hEdnorm (i l : RateIndex) : ‖partialD (E i l) k x‖ ≤ 2 * M * W := by
      have he : partialD (E i l) k x = rateGradientEntry (j,k) i * partialD (fun p => (D p).entry l) k x +
          partialD (fun p => (D p).entry i) k x * rateGradientEntry (j,k) l := by
        dsimp only [E, partialD]
        rw [fderiv_fun_add ((hD l).const_mul _) ((hD i).mul_const _), add_apply,
          fderiv_const_mul (hD l), fderiv_mul_const (hD i), smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          mul_comm (rateGradientEntry (j,k) l)]
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact (add_le_add (mul_le_mul (hn _ _) (hRd k l) (norm_nonneg _) hM)
        (mul_le_mul (hRd k i) (hn _ _) (norm_nonneg _) hW)).trans_eq (by ring)
    have hEach (i l : RateIndex) : ‖partialD (fun p => B i l p * E i l p) k x‖ ≤ (2 * K * M) * R := by
      rw [partialD_mul (hB i l) (hE i l)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      refine (add_le_add (mul_le_mul (hFlux (i,l)).2.1 (hEdnorm i l) (norm_nonneg _) (by positivity))
        (mul_le_mul (hEnorm i l) (hBnorm i l) (norm_nonneg _) (by positivity))).trans_eq ?_
      dsimp [R]
      ring
    have he : (fun p => fluxSource c (perturbValues (Z p)) (D p) (j,k)) =
        fun p => ∑ i, ∑ l, B i l p * E i l p := rfl
    have hdSum (i : RateIndex) : partialD (fun p => ∑ l, B i l p * E i l p) k x =
        ∑ l, partialD (fun p => B i l p * E i l p) k x :=
      partialD_sum (f := fun l p => B i l p * E i l p) _ (fun l _ => (hB i l).mul (hE i l)) k
    rw [he, partialD_sum (f := fun i p => ∑ l, B i l p * E i l p) _
      (fun i _ => DifferentiableAt.fun_sum fun l _ => (hB i l).mul (hE i l)), ]
    simp_rw [hdSum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => hEach i l)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    ring
  have hDiv : ‖divergence (fun i p => fluxSource c (perturbValues (Z p)) (D p) (j,i)) x‖ ≤
      A * (N * ((2 * K * M) * R)) := by
    unfold divergence
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hFluxPoint i).trans_eq
      (by simp only [A, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  refine (norm_sub_le _ _).trans ((add_le_add hValue hDiv).trans ?_)
  rw [show U ^ 2 + G * U + ‖Z x‖ * W = V + R by dsimp [V, R]; ring]
  change N * (K * V) + A * (N * ((2 * K * M) * R)) ≤ (1 + 2 * A * M) * (N * K) * (V + R)
  have hn₀ : 0 ≤ N := by dsimp [N]; positivity
  have ha₀ : 0 ≤ A := by dsimp [A]; positivity
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha₀ hM) (mul_nonneg hn₀ hK)) hV,
    mul_nonneg (mul_nonneg hn₀ hK) hR₀]

end QG.Scalar.Geometry.AuxiliaryPrice
