import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferWordEquation

/-! Finite-order estimates of the ordered Newton load. -/

noncomputable section
open Filter Set Metric QG.Geometry QG.ScalarModel QG.Canonical QG.Scalar.Geometry.Dirichlet
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reopenedNewtonLoad from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOfferCommutedLoad

open private word_norm_le_fderiv fderiv_norm_le_words analytic_family_fderiv_bounds
  word_product_uniform flux_family_analyticAt pow_card_monotone
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceTameWords
open private valueCoefficientAt from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound
open private entranceSpatial_finset_sum entranceSpatial_sub exists_valueCoefficient_analyticOnNhd
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordLoad

set_option maxHeartbeats 2300000

private theorem finite_analytic_comp_word_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ B D : ℝ} {F : E → ℝ} {Z : Space3 → E} {x : Space3}
    (hx : Z x ∈ ball 0 δ) (hF : AnalyticOnNhd ℝ F (ball 0 δ))
    (w : List Axis) (hZ : ContDiff ℝ (↑w.length : ℕ∞ω) Z)
    (hB : ∀ m, m ≤ w.length → ‖iteratedFDeriv ℝ m F (Z x)‖ ≤ B)
    (hD : ∀ m, 1 ≤ m → m ≤ w.length → ‖iteratedFDeriv ℝ m Z x‖ ≤ D ^ m) :
    ‖spatialDifferentialWord (F ∘ Z) w x‖ ≤ w.length.factorial * B * D ^ w.length := by
  let O := Z ⁻¹' ball 0 δ
  have hO : IsOpen O := isOpen_ball.preimage hZ.continuous
  have hxO : x ∈ O := hx
  have hFo : ContDiffOn ℝ (w.length : ℕ∞ω) F (ball 0 δ) :=
    hF.contDiffOn_of_completeSpace
  have hZo : ContDiffOn ℝ (w.length : ℕ∞ω) Z O := hZ.contDiffOn
  have hMaps : MapsTo Z O (ball 0 δ) := fun _ hy => hy
  have hComp := hFo.comp hZo hMaps
  refine (word_norm_le_fderiv hO w hComp hxO).trans ?_
  rw [← iteratedFDerivWithin_of_isOpen _ hO hxO]
  apply norm_iteratedFDerivWithin_comp_le hFo hZo le_rfl isOpen_ball.uniqueDiffOn
    hO.uniqueDiffOn hMaps hxO
  · intro m hm
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
    exact hB m hm
  · intro m hm hmn
    rw [iteratedFDerivWithin_of_isOpen _ hO hxO]
    exact hD m hm hmn

private theorem finite_analytic_comp_word_tame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ B G H : ℝ} {F : E → ℝ} {Z : Space3 → E} {x : Space3}
    (hx : Z x ∈ ball 0 δ) (hF : AnalyticOnNhd ℝ F (ball 0 δ))
    (w : List Axis) (hZ : ContDiff ℝ (↑w.length : ℕ∞ω) Z) (hw : w ≠ []) (hG : 0 < G) (hGH : G ≤ H) (hsmall : 3 ^ w.length * G ≤ 1)
    (hB : ∀ m, m ≤ w.length → ‖iteratedFDeriv ℝ m F (Z x)‖ ≤ B)
    (hLow : ∀ s : List Axis, s.length < w.length → ‖spatialDifferentialWord Z s x‖ ≤ G)
    (hTop : ∀ s : List Axis, s.length = w.length → ‖spatialDifferentialWord Z s x‖ ≤ H) :
    ‖spatialDifferentialWord (F ∘ Z) w x‖ ≤ w.length.factorial * B * (3 ^ w.length * H) := by
  let n := w.length
  have hn : 0 < n := List.length_pos_iff.mpr hw
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let A : ℝ := 3 ^ n * H
  have hH : 0 < H := hG.trans_le hGH
  have hA : 0 < A := by dsimp [A]; positivity
  let D : ℝ := A ^ ((n : ℝ)⁻¹)
  have hpow (m : ℕ) : D ^ m = A ^ ((n : ℝ)⁻¹ * (m : ℝ)) :=
    (Real.rpow_mul_natCast hA.le _ _).symm
  have hDn : D ^ n = A := by rw [hpow, inv_mul_cancel₀ hnR.ne', Real.rpow_one]
  rw [show 3 ^ w.length * H = D ^ w.length from hDn.symm]
  apply finite_analytic_comp_word_bound hx hF w hZ hB
  intro m hm hmn
  rcases lt_or_eq_of_le hmn with hlt | heq
  · have hdim : (3 : ℝ)^m ≤ 3^n := pow_le_pow_right₀ (by norm_num) hmn
    have hM : ‖iteratedFDeriv ℝ m Z x‖ ≤ 3 ^ n * G :=
      (fderiv_norm_le_words (hZ.of_le (by exact_mod_cast hmn)) hG.le (fun s hs => hLow s (hs ▸ hlt))).trans
        (mul_le_mul_of_nonneg_right hdim hG.le)
    by_cases hA₁ : A ≤ 1
    · have hexp : (n : ℝ)⁻¹ * (m : ℝ) ≤ 1 := by
        rw [← inv_mul_cancel₀ hnR.ne']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (inv_nonneg.mpr hnR.le)
      exact hM.trans ((mul_le_mul_of_nonneg_left hGH (by positivity : 0 ≤ (3 : ℝ)^n)).trans
        (by
          change A ≤ D ^ m
          rw [hpow]
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hA hA₁ hexp))
    · refine hM.trans (hsmall.trans ?_)
      rw [hpow]
      exact Real.one_le_rpow (le_of_not_ge hA₁) (by positivity)
  · subst m
    rw [hDn]
    exact fderiv_norm_le_words hZ (hG.le.trans hGH) hTop

/-- The commuted value source and all proper nonlinear flux products
are bounded by the product of the lower pointwise envelope and the
highest lower-order derivative envelope. -/
theorem exists_reopenedOfferWord_tame (c : Constants) (n : ℕ) (hn : 0 < n) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (Z : Space3 → ValueCoordinates) (D : Space3 → DensityRates) (x : Space3)
      (_hZ : ContDiff ℝ (↑(n+1) : ℕ∞ω) Z) (_hD : ∀ i, ContDiff ℝ (↑(n+1) : ℕ∞ω) (fun y => (D y).entry i))
      (w : List Axis) (_hw : w.length = n) {G H : ℝ}, 0 < G → G ≤ H →
      (3 : ℝ) ^ (n+1) * G ≤ 1 → ‖Z x‖ < δ →
      (∀ l : List Axis, l.length ≤ n → ‖spatialDifferentialWord Z l x‖ ≤ G) →
      (∀ l : List Axis, l.length = n+1 → ‖spatialDifferentialWord Z l x‖ ≤ H) →
      (∀ i l, l.length < n → ‖spatialDifferentialWord (fun y => (D y).entry i) l x‖ ≤ G) →
      (∀ i l, l.length ≤ n → ‖spatialDifferentialWord (fun y => (D y).entry i) l x‖ ≤ H) →
      (∀ j, ‖spatialDifferentialWord
        (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j) w x‖ ≤ K * G * H) ∧
      ∀ j k i p, p ∈ productLists (w ++ [k]) → p.1 ≠ [] →
        ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) p.1 x *
          spatialDifferentialWord (fun y => (D y).entry i) p.2 x‖ ≤ K * G * H := by
  obtain ⟨δ₀,C₀,hδ₀,hC₀,hValAn,hVal⟩ := analytic_family_fderiv_bounds (valueCoefficientAt c)
    (fun i => analyticAt_valueCoefficient c i.1 i.2.1 i.2.2) n
  let F (i : AuxiliarySlot × Axis × RateIndex) := entranceNewtonFluxCoeff c i.1 i.2.1 i.2.2
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hFluxAn,hFlux⟩ := analytic_family_fderiv_bounds F (flux_family_analyticAt c) (n+1)
  let B : ℝ := (n+1).factorial * (C₀ + C₁) * 3 ^ (n+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let N : ℝ := Fintype.card RateIndex
  let K := (1 + N^2 * (2 : ℝ)^(n+n)) * B
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBK : B ≤ K := by dsimp [K]; nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg N)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n+n))) hB]
  refine ⟨min δ₀ δ₁, K, lt_min hδ₀ hδ₁, hK, ?_⟩
  intro Z D x hZ hD w hw G H hG hGH hsmall hx hZlow hZhigh hDlow hDhigh
  have hH : 0 < H := hG.trans_le hGH
  have hG₁ : G ≤ 1 := (le_mul_of_one_le_left hG.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans hsmall
  have hx₀ : Z x ∈ ball (0 : ValueCoordinates) δ₀ := by
    rw [mem_ball, dist_zero_right]
    exact hx.trans_le (min_le_left _ _)
  have hx₁ : Z x ∈ ball (0 : ValueCoordinates) δ₁ := by
    rw [mem_ball, dist_zero_right]
    exact hx.trans_le (min_le_right _ _)
  have factor {m : ℕ} {C : ℝ} (hm : m ≤ n+1) (hC : 0 ≤ C) (hCB : C ≤ C₀+C₁) :
      (m.factorial : ℝ) * C * 3^m ≤ B := by
    dsimp [B]
    gcongr
    norm_num
  have lowCoeff {δ C : ℝ} {f : ValueCoordinates → ℝ} (hδx : Z x ∈ ball 0 δ)
      (hAn : AnalyticOnNhd ℝ f (ball 0 δ)) (hF : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f (Z x)‖ ≤ C)
      (hC : 0 ≤ C) (hCB : C ≤ C₀ + C₁) :
      ∀ l : List Axis, l ≠ [] → l.length ≤ n → ‖spatialDifferentialWord (f ∘ Z) l x‖ ≤ B * G := by
    intro l hl hlen
    have hl' : l.length ≤ n+1 := hlen.trans (Nat.le_succ n)
    have hgs := (mul_le_mul_of_nonneg_right (pow_card_monotone hl') hG.le).trans hsmall
    refine (finite_analytic_comp_word_tame hδx hAn l (hZ.of_le (by exact_mod_cast hl')) hl hG le_rfl hgs
      (fun i hi => hF i (hi.trans hlen)) (fun s hs => hZlow s (hs.le.trans hlen))
      (fun s hs => hZlow s (hs ▸ hlen))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor hl' hC hCB) hG.le
  have hValWord (p : AuxiliarySlot × RateIndex × RateIndex) (l : List Axis) (hl : l.length ≤ n) :
      ‖spatialDifferentialWord (valueCoefficientAt c p ∘ Z) l x‖ ≤ B := by
    by_cases he : l = []
    · subst l
      have hzero := hVal (Z x) hx₀ p 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at hzero
      have hfac := factor (m := 0) (Nat.zero_le _) hC₀ (le_add_of_nonneg_right hC₁)
      simpa using hzero.trans (by simpa using hfac)
    · exact (lowCoeff hx₀ (hValAn p) (hVal (Z x) hx₀ p)
        hC₀ (le_add_of_nonneg_right hC₁) l he hl).trans
        ((mul_le_mul_of_nonneg_left hG₁ hB).trans_eq (mul_one B))
  let O := Z ⁻¹' ball 0 δ₀
  have hO : IsOpen O := isOpen_ball.preimage hZ.continuous
  have hxO : x ∈ O := hx₀
  let d (i : RateIndex) : Function3 := fun y => (D y).entry i
  have hd (i : RateIndex) (l : List Axis) (hl : l.length ≤ n) :
      ContDiffOn ℝ (l.length : ℕ∞ω) (d i) O :=
    ((hD i).of_le (by exact_mod_cast hl.trans (Nat.le_succ n))).contDiffOn
  have hRatePair (i j : RateIndex) (l : List Axis) (hl : l.length ≤ n) :
      ‖spatialDifferentialWord (fun y => d i y * d j y) l x‖ ≤ (2 : ℝ)^n * G * H := by
    have hp : ∀ p ∈ productLists l,
        ‖spatialDifferentialWord (d i) p.1 x * spatialDifferentialWord (d j) p.2 x‖ ≤ G * H := by
      intro p hp
      have hlen := (productLists_spec hp).2.2
      rw [norm_mul]
      by_cases hi : p.1.length < n
      · exact mul_le_mul (hDlow i p.1 hi) (hDhigh j p.2 (by omega)) (norm_nonneg _) hG.le
      · rw [mul_comm G H]
        exact mul_le_mul (hDhigh i p.1 (by omega)) (hDlow j p.2 (by omega)) (norm_nonneg _) hH.le
    calc
      _ ≤ (2 : ℝ)^l.length * (G * H) := word_product_uniform hO l (hd i l hl) (hd j l hl) x hxO hp
      _ ≤ (2 : ℝ)^n * (G * H) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
      _ = _ := by ring
  refine ⟨fun j => ?_, ?_⟩
  · let v (i l : RateIndex) : Function3 := valueCoefficientAt c (j,i,l) ∘ Z
    have hv (i l : RateIndex) : ContDiffOn ℝ (w.length : ℕ∞ω) (v i l) O :=
      (hValAn (j,i,l)).contDiffOn_of_completeSpace.comp ((hZ.of_le (by exact_mod_cast hw.le.trans (Nat.le_succ n))).contDiffOn) fun _ hy => hy
    have hterm (i l : RateIndex) :
        ‖spatialDifferentialWord (fun y => v i l y * (d i y * d l y)) w x‖ ≤
          B * (2 : ℝ)^(n+n) * G * H := by
      refine (word_product_uniform hO w (hv i l) ((hd i w hw.le).mul (hd l w hw.le)) x hxO
        (A := B * ((2 : ℝ)^n * G * H)) (fun p hp => ?_)).trans_eq ?_
      · have hlen := (productLists_spec hp).2.2
        rw [norm_mul]
        exact mul_le_mul (hValWord (j,i,l) p.1 (by omega)) (hRatePair i l p.2 (by omega))
          (norm_nonneg _) hB
      · rw [hw, pow_add]
        ring
    have he : (fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j) =
        fun y => ∑ i, ∑ l, v i l y * (d i y * d l y) := by
      funext y
      unfold valueSource
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      change v i l y * d i y * d l y = _
      ring
    have hs (i : RateIndex) : ContDiffOn ℝ (w.length : ℕ∞ω)
        (fun y => ∑ l, v i l y * (d i y * d l y)) O :=
      ContDiffOn.sum fun l _ => (hv i l).mul ((hd i w hw.le).mul (hd l w hw.le))
    have hlin (i : RateIndex) : spatialDifferentialWord
        (fun y => ∑ l, v i l y * (d i y * d l y)) w x =
          ∑ l, spatialDifferentialWord (fun y => v i l y * (d i y * d l y)) w x :=
      entranceSpatial_finset_sum Finset.univ hO w _
        (fun l _ => (hv i l).mul ((hd i w hw.le).mul (hd l w hw.le))) hxO
    rw [he, entranceSpatial_finset_sum Finset.univ hO w _ (fun i _ => hs i) hxO]
    simp_rw [hlin]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => N * (B * (2 : ℝ)^(n+n) * G * H)) fun i _ => ?_).trans ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ => hterm i l)).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← show
        (Fintype.card RateIndex : ℝ) = N from rfl]
      dsimp [K]
      nlinarith only [mul_nonneg (mul_nonneg hB hG.le) hH.le]
  · intro j k i p hp hne
    let l := (j,k,i)
    have hlen := (productLists_spec hp).2.2
    simp only [List.length_append,List.length_singleton,hw] at hlen
    have hl₁ : 0 < p.1.length := List.length_pos_iff.mpr hne
    rw [norm_mul]
    change ‖spatialDifferentialWord (F l ∘ Z) p.1 x‖ * _ ≤ _
    by_cases hfull : p.1.length = n+1
    · have hhigh : ‖spatialDifferentialWord (F l ∘ Z) p.1 x‖ ≤ B * H := by
        refine (finite_analytic_comp_word_tame hx₁ (hFluxAn l) p.1 (hZ.of_le (by rw [hfull])) hne hG hGH
          (by rwa [hfull]) (fun m hm => hFlux (Z x) hx₁ l m (hm.trans_eq hfull))
          (fun s hs => hZlow s (by omega)) (fun s hs => hZhigh s (hs.trans hfull))).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (factor hfull.le hC₁ (le_add_of_nonneg_left hC₀)) hH.le
      refine (mul_le_mul hhigh (hDlow i p.2 (by omega)) (norm_nonneg _) (by positivity)).trans ?_
      rw [show B * H * G = B * G * H by ring]
      gcongr
    · have hlow : ‖spatialDifferentialWord (F l ∘ Z) p.1 x‖ ≤ B * G :=
        lowCoeff hx₁ (hFluxAn l) (fun m hm => hFlux (Z x) hx₁ l m (hm.trans (Nat.le_succ n)))
          hC₁ (le_add_of_nonneg_left hC₀) p.1 hne (by omega)
      exact (mul_le_mul hlow (hDhigh i p.2 (by omega)) (norm_nonneg _) (by positivity)).trans
        (by gcongr)


/-- A single Newton load has a small coefficient on the highest rate
word and a tame bound on all its other terms. -/
theorem exists_reopenedOfferWord_load_bound (c : Constants) (n : ℕ) (hn : 0 < n) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (Z : Space3 → ValueCoordinates) (D : Space3 → DensityRates)
        (_hZ : ContDiff ℝ (↑(n+1) : ℕ∞ω) Z)
        (_hD : ∀ i, ContDiff ℝ (↑(n+1) : ℕ∞ω) (fun y => (D y).entry i))
        (w : List Axis) (_hw : w.length = n) (x : Space3) {G H J : ℝ},
        0 < G → G ≤ H → (3 : ℝ)^(n+1) * G ≤ 1 → G < δ →
        (∀ l : List Axis, l.length ≤ n → ‖spatialDifferentialWord Z l x‖ ≤ G) →
        (∀ l : List Axis, l.length = n+1 → ‖spatialDifferentialWord Z l x‖ ≤ H) →
        (∀ i l, l.length < n → ‖spatialDifferentialWord (fun y => (D y).entry i) l x‖ ≤ G) →
        (∀ i l, l.length ≤ n → ‖spatialDifferentialWord (fun y => (D y).entry i) l x‖ ≤ H) →
        (∀ k i, ‖spatialDifferentialWord (fun y => (D y).entry i) (w ++ [k]) x‖ ≤ J) →
        ∀ j, ContDiffAt ℝ n (reopenedNewtonLoad c Z D j) x ∧
          ‖spatialDifferentialWord (reopenedNewtonLoad c Z D j) w x‖ ≤ K * G * (H + J) := by
  obtain ⟨δ₀,K₀,hδ₀,hK₀,hCoeff⟩ := exists_entranceNewtonFluxCoeff_bound c
  obtain ⟨δ₁,hδ₁,hAnalytic⟩ := entranceNewtonFluxCoeff_analyticOnNhd c
  obtain ⟨δ₂,hδ₂,hAnalyticV⟩ := exists_valueCoefficient_analyticOnNhd c
  obtain ⟨δ₃,K₃,hδ₃,hK₃,hTame⟩ := exists_reopenedOfferWord_tame c n hn
  let N : ℝ := (Fintype.card Axis : ℝ) * (Fintype.card RateIndex : ℝ)
  let K := K₃ + N * (K₀ + (2 : ℝ)^(n+1) * K₃)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min (min δ₀ (min δ₁ δ₂)) δ₃, K,
    lt_min (lt_min hδ₀ (lt_min hδ₁ hδ₂)) hδ₃, hK, ?_⟩
  intro Z D hZ hD w hw x G H J hG hGH hSmall hGδ hZlow hZhigh hDlow hDhigh hTop j
  have hH : 0 ≤ H := hG.le.trans hGH
  have hJ : 0 ≤ J := (norm_nonneg _).trans (hTop 0 (.inr (.inr (.inl ()))))
  have hx : ‖Z x‖ ≤ G := hZlow [] (by simp)
  obtain ⟨hValue,hProper⟩ := hTame Z D x hZ hD w hw hG hGH hSmall
    (hx.trans_lt (hGδ.trans_le (min_le_right _ _))) hZlow hZhigh hDlow hDhigh
  let O := Z ⁻¹' ball 0 (min δ₀ (min δ₁ δ₂))
  have hO : IsOpen O := isOpen_ball.preimage hZ.continuous
  have hxO : x ∈ O := mem_ball_zero_iff.mpr (hx.trans_lt (hGδ.trans_le (min_le_left _ _)))
  have hLow : (n : ℕ∞ω) ≤ ↑(n+1) := by exact_mod_cast Nat.le_succ n
  let V := fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j
  have hB (k : Axis) (i : RateIndex) : ContDiffOn ℝ (↑(n+1) : ℕ∞ω)
      (entranceNewtonFluxCoeff c j k i ∘ Z) O := by
    apply ((hAnalytic j k i).contDiffOn isOpen_ball.uniqueDiffOn).comp hZ.contDiffOn
    intro y hy
    exact ball_subset_ball ((min_le_right δ₀ _).trans (min_le_left δ₁ δ₂)) hy
  have hVcoeff (i l : RateIndex) : ContDiffOn ℝ n (valueCoefficientAt c (j,i,l) ∘ Z) O := by
    apply ((hAnalyticV (j,i,l)).contDiffOn isOpen_ball.uniqueDiffOn).comp (hZ.of_le hLow).contDiffOn
    intro y hy
    exact ball_subset_ball ((min_le_right δ₀ _).trans (min_le_right δ₁ δ₂)) hy
  have hV : ContDiffOn ℝ n V O := by
    change ContDiffOn ℝ n (fun y => ∑ i, ∑ l,
      valueCoefficientAt c (j,i,l) (Z y) * (D y).entry i * (D y).entry l) O
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
      ((hVcoeff i l).mul ((hD i).of_le hLow).contDiffOn).mul ((hD l).of_le hLow).contDiffOn
  let F (k : Axis) : Function3 := fun y => fluxSource c (perturbValues (Z y)) (D y) (j,k)
  have hF (k : Axis) : ContDiffOn ℝ (↑(n+1) : ℕ∞ω) (F k) O := by
    simp_rw [F, fluxSource_eq_rate_sum c j k]
    exact ContDiffOn.sum fun i _ => (hB k i).mul (hD i).contDiffOn
  have hF' (k : Axis) : ContDiffOn ℝ n (partialD (F k) k) O :=
    ((hF k).fderiv_of_isOpen hO (m := n) (by norm_cast)).clm_apply contDiffOn_const
  have hDiv : ContDiffOn ℝ n (fun y => ∑ k, partialD (F k) k y) O :=
    ContDiffOn.sum fun k _ => hF' k
  refine ⟨(hV.sub hDiv).contDiffAt (hO.mem_nhds hxO),?_⟩
  have hVw : ContDiffOn ℝ (↑w.length : ℕ∞ω) V O := hw ▸ hV
  have hDivw : ContDiffOn ℝ (↑w.length : ℕ∞ω) (fun y => ∑ k, partialD (F k) k y) O := hw ▸ hDiv
  change ‖spatialDifferentialWord (fun y => V y - ∑ k, partialD (F k) k y) w x‖ ≤ _
  rw [entranceSpatial_sub hO w hVw hDivw hxO,
    entranceSpatial_finset_sum Finset.univ hO w _ (fun k _ => by rw [hw]; exact hF' k) hxO]
  have hFlux (k : Axis) := entranceNewtonFlux_word_bound hO w j k Z D
    (fun i => by rw [hw]; exact hB k i)
    (fun i => by rw [hw]; exact (hD i).contDiffOn) hxO
    (show 0 ≤ K₃ * G * H by positivity) (hProper j k)
  have hBound (k : Axis) :
      ‖spatialDifferentialWord (partialD (F k) k) w x‖ ≤
        (Fintype.card RateIndex : ℝ) * (K₀ * G * J + (2 : ℝ)^(n+1) * (K₃*G*H)) := by
    refine (hFlux k).trans ((Finset.sum_le_sum
      (g := fun _ => K₀ * G * J + (2 : ℝ)^(n+1) * (K₃*G*H)) fun i _ => ?_).trans_eq ?_)
    · rw [hw]
      refine add_le_add (mul_le_mul ?_ (hTop k i) (norm_nonneg _) (by positivity)) le_rfl
      exact (hCoeff (Z x)
        (hx.trans_lt (hGδ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))) j k i).trans
          (mul_le_mul_of_nonneg_left hx hK₀)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ K₃*G*H + ∑ k : Axis, ‖spatialDifferentialWord (partialD (F k) k) w x‖ :=
      (norm_sub_le _ _).trans (add_le_add (hValue j) (norm_sum_le _ _))
    _ ≤ K₃*G*H + N * (K₀ * G * J + (2 : ℝ)^(n+1) * (K₃*G*H)) := by
      apply add_le_add_right
      exact (Finset.sum_le_sum fun k _ => hBound k).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, mul_assoc])
    _ ≤ _ := by
      dsimp [K]
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hN hK₀) hG.le) hH,
        mul_nonneg (mul_nonneg hK₃ hG.le) hJ,
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN (by positivity : 0 ≤ (2 : ℝ)^(n+1))) hK₃)
          hG.le) hJ]

end QG.Scalar.Geometry.AuxiliaryPrice
