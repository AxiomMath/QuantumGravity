import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordInterior
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Bounds for ordered Cartesian derivatives of the original coefficient maps. -/

noncomputable section
open Filter Set Metric QG.Geometry QG.ScalarModel QG.Canonical QG.Scalar.Geometry.Dirichlet
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem word_ofFn_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {O : Set Space3} {f : Space3 → E}
    (hO : IsOpen O) (hf : ContDiffOn ℝ n f O) (w : Fin n → Axis)
    {x : Space3} (hx : x ∈ O) :
    spatialDifferentialWord f (List.ofFn w) x = iteratedFDeriv ℝ n f x (axis ∘ w) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hLow : ContDiffOn ℝ n f O := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have he : spatialDifferentialWord f (List.ofFn (fun i => w i.succ)) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ n f y (fun i => axis (w i.succ)) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hx).mono fun y hy =>
        ih hLow (fun i => w i.succ) hy
    rw [List.ofFn_succ, spatialDifferentialWord_cons]
    change fderiv ℝ (spatialDifferentialWord f (List.ofFn (fun i => w i.succ))) x (axis (w 0)) = _
    rw [he.fderiv_eq]
    have hDerivative := (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv (m := n) (by
      exact_mod_cast Nat.lt_succ_self n)
    simpa only [Function.comp_apply, Fin.tail_def] using
      (hDerivative.iteratedFDeriv_succ_apply_left' (m := axis ∘ w)).symm

private theorem word_norm_le_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set Space3} {f : Space3 → E}
    (hO : IsOpen O) (w : List Axis) (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f O)
    {x : Space3} (hx : x ∈ O) : ‖spatialDifferentialWord f w x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  nth_rw 1 [← List.ofFn_get w]
  rw [word_ofFn_eq_fderiv hO hf _ hx]
  simpa only [Function.comp_apply, axis, EuclideanSpace.single, PiLp.norm_single, norm_one,
    Finset.prod_const_one, mul_one] using (iteratedFDeriv ℝ w.length f x).le_opNorm (axis ∘ w.get)

private theorem fderiv_norm_le_words {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} {n : ℕ} (hf : ContDiff ℝ n f) {x : Space3} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : List Axis, w.length = n → ‖spatialDifferentialWord f w x‖ ≤ A) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ 3 ^ n * A := by
  classical
  let L := iteratedFDeriv ℝ n f x
  apply L.opNorm_le_bound (by positivity)
  intro v
  have hcoord (j : Fin n) (i : Axis) : ‖v j i‖ ≤ ‖v j‖ := by
    exact PiLp.norm_apply_le (v j) i
  have hword (w : Fin n → Axis) : ‖L (axis ∘ w)‖ ≤ A := by
    rw [← word_ofFn_eq_fderiv isOpen_univ hf.contDiffOn w (mem_univ x)]
    exact h (List.ofFn w) List.length_ofFn
  have he : L v = ∑ w : Fin n → Axis, (∏ j, v j (w j)) • L (axis ∘ w) := by
    calc
      L v = L.toMultilinearMap (fun j => ∑ i, v j i • axis i) :=
        congrArg L (funext (fun j => (axis_sum (v j)).symm))
      _ = ∑ w : Fin n → Axis, L.toMultilinearMap (fun j => v j (w j) • axis (w j)) :=
        L.toMultilinearMap.map_sum (fun j i => v j i • axis i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        exact L.toMultilinearMap.map_smul_univ (fun j => v j (w j)) (axis ∘ w)
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (∏ j, ‖v j‖) * A) fun w _ => ?_).trans_eq ?_)
  · rw [norm_smul, norm_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (f := fun j => ‖v j (w j)‖) (g := fun j => ‖v j‖)
      (fun _ _ => norm_nonneg _) (fun j _ => hcoord j (w j)))
      (hword w) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Axis]
    ring

private theorem analytic_family_fderiv_bounds {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (F : I → E → ℝ) (hF : ∀ i, AnalyticAt ℝ (F i) 0) (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧
      (∀ i, AnalyticOnNhd ℝ (F i) (ball 0 δ)) ∧
      ∀ y ∈ ball (0 : E) δ, ∀ i m, m ≤ n → ‖iteratedFDeriv ℝ m (F i) y‖ ≤ B := by
  let A (i : I) (m : Fin (n+1)) := ‖iteratedFDeriv ℝ (m : ℕ) (F i) 0‖ + 1
  let B := ∑ i, ∑ m, A i m
  have hA (i : I) (m : Fin (n+1)) : 0 ≤ A i m := by dsimp [A]; positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => hA i m
  have hAB (i : I) (m : Fin (n+1)) : A i m ≤ B :=
    (Finset.single_le_sum (fun l _ => hA i l) (Finset.mem_univ m)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => hA j l) (Finset.mem_univ i))
  have hnear : ∀ᶠ y in 𝓝 (0 : E), ∀ i, AnalyticAt ℝ (F i) y ∧
      ∀ m : Fin (n+1), ‖iteratedFDeriv ℝ (m : ℕ) (F i) y‖ ≤ B := by
    apply eventually_all.mpr
    intro i
    refine (hF i).eventually_analyticAt.and (eventually_all.mpr fun m => ?_)
    have hc := ((hF i).contDiffAt (n := (m : ℕ))).continuousAt_iteratedFDeriv
      (by simp : ((m : ℕ) : ℕ∞ω) ≤ (m : ℕ))
    have hlt : ‖iteratedFDeriv ℝ (m : ℕ) (F i) 0‖ < A i m := by dsimp [A]; linarith
    exact (hc.norm.eventually (gt_mem_nhds hlt)).mono fun _ hy => hy.le.trans (hAB i m)
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨δ,B,hδ,hB,fun i y hy => (hδB hy i).1,fun y hy i m hm =>
    (hδB hy i).2 ⟨m, Nat.lt_succ_of_le hm⟩⟩

private theorem analytic_comp_word_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ B D : ℝ} {F : E → ℝ} {Z : Space3 → E} {x : Space3} (hZ : ContDiff ℝ ∞ Z)
    (hx : Z x ∈ ball 0 δ) (hF : AnalyticOnNhd ℝ F (ball 0 δ))
    (w : List Axis)
    (hB : ∀ m, m ≤ w.length → ‖iteratedFDeriv ℝ m F (Z x)‖ ≤ B)
    (hD : ∀ m, 1 ≤ m → m ≤ w.length → ‖iteratedFDeriv ℝ m Z x‖ ≤ D ^ m) :
    ‖spatialDifferentialWord (F ∘ Z) w x‖ ≤ w.length.factorial * B * D ^ w.length := by
  let O := Z ⁻¹' ball 0 δ
  have hO : IsOpen O := isOpen_ball.preimage hZ.continuous
  have hxO : x ∈ O := hx
  have hFo : ContDiffOn ℝ (w.length : ℕ∞ω) F (ball 0 δ) :=
    hF.contDiffOn_of_completeSpace
  have hZo : ContDiffOn ℝ (w.length : ℕ∞ω) Z O := (hZ.of_le (by simp)).contDiffOn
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

private theorem analytic_comp_word_tame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ B G H : ℝ} {F : E → ℝ} {Z : Space3 → E} {x : Space3} (hZ : ContDiff ℝ ∞ Z)
    (hx : Z x ∈ ball 0 δ) (hF : AnalyticOnNhd ℝ F (ball 0 δ))
    (w : List Axis) (hw : w ≠ []) (hG : 0 < G) (hGH : G ≤ H) (hsmall : 3 ^ w.length * G ≤ 1)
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
  apply analytic_comp_word_bound hZ hx hF w hB
  intro m hm hmn
  rcases lt_or_eq_of_le hmn with hlt | heq
  · have hdim : (3 : ℝ)^m ≤ 3^n := pow_le_pow_right₀ (by norm_num) hmn
    have hM : ‖iteratedFDeriv ℝ m Z x‖ ≤ 3 ^ n * G :=
      (fderiv_norm_le_words (hZ.of_le (by simp)) hG.le (fun s hs => hLow s (hs ▸ hlt))).trans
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
    exact fderiv_norm_le_words (hZ.of_le (by simp)) (hG.le.trans hGH) hTop

open private fluxCoefficientAt valueCoefficientAt from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound

open private entranceSpatial_finset_sum from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordLoad

private theorem word_product_uniform {O : Set Space3} (hO : IsOpen O) (w : List Axis)
    {f g : Function3} (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f O)
    (hg : ContDiffOn ℝ (w.length : ℕ∞ω) g O) (x : Space3) (hx : x ∈ O)
    {A : ℝ} (hA : ∀ p ∈ productLists w,
      ‖spatialDifferentialWord f p.1 x * spatialDifferentialWord g p.2 x‖ ≤ A) :
    ‖spatialDifferentialWord (fun y => f y * g y) w x‖ ≤ (2 : ℝ) ^ w.length * A := by
  rw [entranceSpatial_product hO w hf hg x hx, sum_map_eq_finset]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => A) fun i _ =>
    hA (productLists w)[i.val] (List.getElem_mem _)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, productLists_length]
  norm_cast

private theorem flux_family_analyticAt (c : Constants) (i : AuxiliarySlot × Axis × RateIndex) :
    AnalyticAt ℝ (entranceNewtonFluxCoeff c i.1 i.2.1 i.2.2) 0 := by
  obtain ⟨δ,hδ,hAn⟩ := entranceNewtonFluxCoeff_analyticOnNhd c
  exact hAn i.1 i.2.1 i.2.2 0 (mem_ball_self hδ)

private theorem pow_card_monotone {m n : ℕ} (hm : m ≤ n) : (3 : ℝ)^m ≤ 3^n :=
  pow_le_pow_right₀ (by norm_num) hm

/-- The commuted value source and all proper nonlinear flux products
are bounded by the product of the lower pointwise envelope and the
highest lower-order derivative envelope. -/
theorem exists_entranceNewtonWord_tame (c : Constants) (n : ℕ) (hn : 0 < n) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (Z : Space3 → ValueCoordinates) (D : Space3 → DensityRates) (x : Space3)
      (_hZ : ContDiff ℝ ∞ Z) (_hD : ∀ i, ContDiff ℝ ∞ (fun y => (D y).entry i))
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
    refine (analytic_comp_word_tame hZ hδx hAn l hl hG le_rfl hgs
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
  have hd (i : RateIndex) (l : List Axis) : ContDiffOn ℝ (l.length : ℕ∞ω) (d i) O :=
    ((hD i).of_le (by simp)).contDiffOn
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
      _ ≤ (2 : ℝ)^l.length * (G * H) := word_product_uniform hO l (hd i l) (hd j l) x hxO hp
      _ ≤ (2 : ℝ)^n * (G * H) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
      _ = _ := by ring
  refine ⟨fun j => ?_, ?_⟩
  · let v (i l : RateIndex) : Function3 := valueCoefficientAt c (j,i,l) ∘ Z
    have hv (i l : RateIndex) : ContDiffOn ℝ (w.length : ℕ∞ω) (v i l) O :=
      (hValAn (j,i,l)).contDiffOn_of_completeSpace.comp ((hZ.of_le (by simp)).contDiffOn) fun _ hy => hy
    have hterm (i l : RateIndex) :
        ‖spatialDifferentialWord (fun y => v i l y * (d i y * d l y)) w x‖ ≤
          B * (2 : ℝ)^(n+n) * G * H := by
      refine (word_product_uniform hO w (hv i l) ((hd i w).mul (hd l w)) x hxO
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
      ContDiffOn.sum fun l _ => (hv i l).mul ((hd i w).mul (hd l w))
    have hlin (i : RateIndex) : spatialDifferentialWord
        (fun y => ∑ l, v i l y * (d i y * d l y)) w x =
          ∑ l, spatialDifferentialWord (fun y => v i l y * (d i y * d l y)) w x :=
      entranceSpatial_finset_sum Finset.univ hO w _
        (fun l _ => (hv i l).mul ((hd i w).mul (hd l w))) hxO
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
        refine (analytic_comp_word_tame hZ hx₁ (hFluxAn l) p.1 hne hG hGH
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

end QG.Scalar.Geometry.AuxiliaryPrice
