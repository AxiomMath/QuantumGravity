import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferFourthDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePhysicalWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedJetConstraints

/-! The analytic Cauchy readout on the actual changed stationary slice. -/

noncomputable section
open Filter Metric Set MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private analytic_family_fderiv_bounds fderiv_norm_le_words word_product_uniform
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceTameWords
open private finite_analytic_comp_word_tame finite_analytic_comp_word_bound from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferWordLoad
open private word_clm from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferHigherDecay
open private entranceSpatial_finset_sum from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordLoad
open private configReadout analyticAt_configReadout configReadout_zero configReadMap
  readPerturbation readPerturbation_densityValuePerturbation
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePhysicalWords
open private covariantValue from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues
open private AuxiliaryPrice.densityJetCoefficient analyticAt_densityJetCoefficient densityJetCoefficient_sum
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierChart

set_option maxHeartbeats 1500000

private theorem finite_value_words {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (F : I → E → ℝ) (hF : ∀ i, AnalyticAt ℝ (F i) 0) (hF₀ : ∀ i, F i 0 = 0)
    (n : ℕ) : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (Z : Space3 → E) (x : Space3), ContDiff ℝ n Z →
      ∀ {G : ℝ}, 0 < G → (3 : ℝ)^n * G ≤ 1 → ‖Z x‖ < δ →
      (∀ w : List Axis, w.length ≤ n → ‖spatialDifferentialWord Z w x‖ ≤ G) →
      ∀ i (w : List Axis), w.length ≤ n →
        ‖spatialDifferentialWord (F i ∘ Z) w x‖ ≤ K*G := by
  obtain ⟨δ,B,hδ,hB,hFn,hJet⟩ := analytic_family_fderiv_bounds F hF (max 1 n)
  let K := (n.factorial : ℝ) * B * 3^n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨δ,K,hδ,hK,fun Z x hZ G hG hSmall hx hWords i w hw => ?_⟩
  have hx' : Z x ∈ ball 0 δ := by simpa only [mem_ball,dist_zero_right]
  have h3 (k : ℕ) (hk : k ≤ n) : (3 : ℝ)^k ≤ 3^n :=
    pow_le_pow_right₀ (by norm_num) hk
  cases w with
  | nil =>
    have h := (convex_ball (0 : E) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hFn i z hz).differentiableAt)
      (fun z hz => by
        simpa only [norm_iteratedFDeriv_one] using hJet z hz i 1 (le_max_left 1 n))
      (mem_ball_self hδ) hx'
    rw [hF₀, sub_zero, sub_zero] at h
    have hBk : B ≤ K := by
      calc
        _ ≤ (n.factorial : ℝ) * B := le_mul_of_one_le_left hB (by exact_mod_cast Nat.factorial_pos n)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
    change ‖F i (Z x)‖ ≤ K*G
    exact h.trans (mul_le_mul hBk (hWords [] (by simp)) (norm_nonneg _) hK)
  | cons j w =>
    let l := j :: w
    have hL : l.length ≤ n := hw
    have hBound := finite_analytic_comp_word_tame hx' (hFn i) l
      (hZ.of_le (by exact_mod_cast hL)) (by simp [l]) hG le_rfl
      ((mul_le_mul_of_nonneg_right (h3 _ hL) hG.le).trans hSmall)
      (fun m hm => hJet _ hx' i m (hm.trans (hL.trans (le_max_right _ _))))
      (fun s hs => hWords s (hs.le.trans hL))
      (fun s hs => hWords s (hs ▸ hL))
    refine hBound.trans ?_
    have hFact : (l.length.factorial : ℝ) ≤ n.factorial := by exact_mod_cast (Nat.factorial_le hL)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hFact hB) (h3 _ hL) (by positivity) (by positivity)) hG.le

private theorem finite_rate_words
    {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
    (F : I → J → E → ℝ) (hF : ∀ i j, AnalyticAt ℝ (F i j) 0)
    (n : ℕ) : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (Z : Space3 → E) (D : J → Function3) (x : Space3), ContDiff ℝ n Z →
      (∀ j, ContDiff ℝ n (D j)) → ∀ {G : ℝ}, 0 < G → (3 : ℝ)^n * G ≤ 1 → ‖Z x‖ < δ →
      (∀ w : List Axis, w.length ≤ n → ‖spatialDifferentialWord Z w x‖ ≤ G) →
      (∀ j (w : List Axis), w.length ≤ n → ‖spatialDifferentialWord (D j) w x‖ ≤ G) →
      ∀ i (w : List Axis), w.length ≤ n →
        ‖spatialDifferentialWord (fun y => ∑ j, F i j (Z y) * D j y) w x‖ ≤ K*G := by
  obtain ⟨δ,B,hδ,hB,hFn,hJet⟩ := analytic_family_fderiv_bounds (fun ij : I × J => F ij.1 ij.2)
    (fun ij => hF ij.1 ij.2) n
  let K := (Fintype.card J : ℝ) * (2^n * (n.factorial : ℝ) * B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨δ,K,hδ,hK,fun Z D x hZ hD G hG hSmall hx hWords hRates i w hw => ?_⟩
  let O := Z ⁻¹' ball 0 δ
  have hO : IsOpen O := isOpen_ball.preimage hZ.continuous
  have hx' : Z x ∈ ball 0 δ := by simpa only [mem_ball,dist_zero_right]
  have hOx : x ∈ O := hx'
  have hCd (j : J) : ContDiffOn ℝ (w.length : ℕ∞ω) (F i j ∘ Z) O :=
    ((hFn (i,j)).contDiffOn_of_completeSpace).comp (hZ.of_le (by exact_mod_cast hw)).contDiffOn (fun _ hz => hz)
  have hDd (j : J) : ContDiffOn ℝ (w.length : ℕ∞ω) (D j) O := (hD j).of_le (by exact_mod_cast hw) |>.contDiffOn
  have hBnd (j : J) (l : List Axis) (hl : l.length ≤ n) :
      ‖spatialDifferentialWord (F i j ∘ Z) l x‖ ≤ (n.factorial : ℝ) * B := by
    have h := finite_analytic_comp_word_bound (D := 1) hx' (hFn (i,j)) l
      (hZ.of_le (by exact_mod_cast hl))
      (fun m hm => hJet _ hx' (i,j) m (hm.trans hl)) ?_
    · simp only [one_pow,mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hl) hB)
    · intro m _ hm
      rw [one_pow]
      exact (fderiv_norm_le_words (hZ.of_le (by exact_mod_cast hm.trans hl)) hG.le
        (fun l' hl' => hWords l' (hl' ▸ hm.trans hl))).trans
          ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
            (hm.trans hl)) hG.le).trans hSmall)
  change ‖spatialDifferentialWord (fun y => ∑ j, (F i j ∘ Z) y * D j y) w x‖ ≤ K*G
  rw [entranceSpatial_finset_sum Finset.univ hO w _ (fun j _ => (hCd j).mul (hDd j)) hOx]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : J, (2 : ℝ)^n * ((n.factorial : ℝ)*B*G) := by
      apply Finset.sum_le_sum
      intro j _
      refine (word_product_uniform hO w (hCd j) (hDd j) x hOx (A := (n.factorial : ℝ)*B*G) ?_).trans ?_
      · intro p hp
        have hp' := (productLists_spec hp).2.2
        rw [norm_mul]
        exact mul_le_mul (hBnd j p.1 (by omega)) (hRates j p.2 (by omega)) (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity)
    _ = K*G := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,K]; ring

private def changedTimeCoefficient (c : Constants) (j : ReducedComponent) (i : RateIndex) :
    ValueCoordinates → ℝ :=
  AuxiliaryPrice.densityJetCoefficient c (0,j) i ∘ readPerturbation

private theorem changedTimeCoefficient_analytic (c : Constants) (j : ReducedComponent) (i : RateIndex) :
    AnalyticAt ℝ (changedTimeCoefficient c j i) 0 :=
  (analyticAt_densityJetCoefficient c (0,j) i).comp_of_eq
    (readPerturbation.analyticAt _) readPerturbation.map_zero

private theorem changedConfig_eq {c : Constants} {H D φ τ F}
    (h : HasDensityCauchyJet c H D φ τ F) (j : ReducedComponent) (x : Space3) :
    configReadout j (densityValuePerturbation (H x),φ x) = carrierField F j (τ,x) := by
  have he := (h.reduced_readouts x).1 j
  cases j with
  | inl ij =>
    have hval : (fun i => configReadMap (densityValuePerturbation (H x),φ x) (.inl i)) =
        densityValueOffset (H x) := readPerturbation_densityValuePerturbation _
    rw [he]
    dsimp only [configReadout, Function.comp_apply, covariantValue, Sum.elim_inl]
    rw [hval, perturbValues_densityValueOffset]
    rfl
  | inr u => exact (he.trans (by rfl)).symm

private theorem changedTime_eq {c : Constants} {H D φ τ F}
    (h : HasDensityCauchyJet c H D φ τ F) (j : ReducedComponent) (x : Space3) :
    ∑ i, changedTimeCoefficient c j i (densityValuePerturbation (H x)) * (D x).entry i =
      d4 (carrierField F j) 0 (τ,x) := by
  simp only [changedTimeCoefficient, Function.comp_apply, readPerturbation_densityValuePerturbation]
  rw [densityJetCoefficient_sum]
  exact ((h.reduced_readouts x).2 (0,j)).symm

/-- The literal metric and scalar Cauchy profiles are read by the analytic
configuration and velocity maps on the rescaled changed densities. -/
theorem exists_changedCauchy_rescaled_readout (c : Constants) (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {H D φ τ F}, HasDensityCauchyJet c H D φ τ F → ∀ (r : ℝ) (x : Space3),
        let Z := fun y => densityValuePerturbation (H (r • y))
        let U := fun y => (Z y,φ (r • y))
        let W := fun i y => (scaleRates r (D (r • y))).entry i
        ContDiff ℝ (↑(n+1) : ℕ∞ω) U →
        (∀ i, ContDiff ℝ n (W i)) →
        ∀ {G : ℝ}, 0 < G → (3 : ℝ)^(n+1) * G ≤ 1 → G < δ →
          (∀ l : List Axis, l.length ≤ n+1 → ‖spatialDifferentialWord U l x‖ ≤ G) →
          (∀ i (l : List Axis), l.length ≤ n → ‖spatialDifferentialWord (W i) l x‖ ≤ G) →
          ∀ j, (∀ l : List Axis, l.length ≤ n+1 →
            ‖spatialDifferentialWord (fun y => carrierField F j (τ,r • y)) l x‖ ≤ K*G) ∧
            ∀ l : List Axis, l.length ≤ n →
              ‖spatialDifferentialWord (fun y => r * d4 (carrierField F j) 0 (τ,r • y)) l x‖ ≤ K*G := by
  obtain ⟨δ₀,K₀,hδ₀,hK₀,hValue⟩ :=
    finite_value_words configReadout analyticAt_configReadout configReadout_zero (n+1)
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hRate⟩ :=
    finite_rate_words (changedTimeCoefficient c) (changedTimeCoefficient_analytic c) n
  refine ⟨min δ₀ δ₁,max K₀ K₁,lt_min hδ₀ hδ₁,hK₀.trans (le_max_left _ _),?_⟩
  intro H D φ τ F h r x Z U W hU hW G hG hSmall hδ hUwords hWwords j
  have hz : ‖U x‖ ≤ G := hUwords [] (by simp)
  have hSmall' : (3 : ℝ)^n * G ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hG.le).trans hSmall
  let P : ValueCoordinates × ℝ →L[ℝ] ValueCoordinates := ContinuousLinearMap.fst ℝ _ _
  have hPU : P ∘ U = Z := rfl
  have hZ : ContDiff ℝ n Z := by
    rw [← hPU]
    exact (P.contDiff.comp hU).of_le (by exact_mod_cast Nat.le_succ n)
  have hZwords (l : List Axis) (hl : l.length ≤ n) : ‖spatialDifferentialWord Z l x‖ ≤ G := by
    rw [← hPU, word_clm P hU l (hl.trans (Nat.le_succ _))]
    exact (norm_fst_le _).trans (hUwords l (hl.trans (Nat.le_succ _)))
  constructor
  · intro l hl
    rw [show (fun y => carrierField F j (τ,r • y)) = configReadout j ∘ U from
      funext fun y => (changedConfig_eq h j (r • y)).symm]
    exact (hValue U x hU hG hSmall (hz.trans_lt (hδ.trans_le (min_le_left _ _))) hUwords j l hl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hG.le)
  · intro l hl
    have he : (fun y => r * d4 (carrierField F j) 0 (τ,r • y)) =
        fun y => ∑ i, changedTimeCoefficient c j i (Z y) * W i y := by
      funext y
      rw [← changedTime_eq h j (r • y), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [Z,W]
      rw [DensityRates.entry_scaleRates]
      ring
    rw [he]
    exact (hRate Z W x hZ hW hG hSmall'
      ((hZwords [] (by simp)).trans_lt (hδ.trans_le (min_le_right _ _)))
      hZwords hWwords j l hl).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hG.le)

end QG.Scalar.Geometry.AuxiliaryPrice
