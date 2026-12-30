import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentComparison

/-! Comparison with a positive zero-energy solution on a retained forbidden arc. -/

noncomputable section
open Set

namespace QG.Scalar.Barriers

private theorem lower_derivative_increment {f f' : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Icc a b, K ≤ f' x) :
    K*(b-a) ≤ f b-f a := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
    hdiff.differentiableOn (fun x hx => by rw [(hd x).deriv]; exact hle x (interior_subset hx))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- A positive zero-energy reference solution gives a derivative lower bound
across the actual turning points. The upper bounds `D` and `P` control the
length of the retained arc and the reference value times its initial derivative. -/
theorem zeroEnergy_transfer_lower {V y v φ ψ : ℝ → ℝ} {z z₂ L a b R D P : ℝ}
    (hL : L ≤ a) (hab : a ≤ b) (hR : b ≤ R)
    (hz₂ : z^2 ≤ z₂^2) (hD : b-a ≤ D) (hP : φ a*ψ a ≤ P)
    (hforbidden : ∀ t ∈ Icc L R, z^2 ≤ V t)
    (hφ₁ : ∀ t, 1 ≤ φ t) (hψ₀ : ∀ t, 0 ≤ ψ t)
    (hφ : ∀ t, HasDerivAt φ (ψ t) t) (hψ : ∀ t, HasDerivAt ψ (V t*φ t) t)
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v ((V t-z^2)*y t) t)
    (hyL : y L = 1) (hvL : v L = 0) :
    (1/φ a - (P+z₂^2*D)*D)*ψ b - (P+z₂^2*(φ b)^2*D)/φ b ≤ v R := by
  let W : ℝ → ℝ := fun t => v t*φ t-y t*ψ t
  let ratio : ℝ → ℝ := fun t => y t/φ t
  have hLR := hL.trans (hab.trans hR)
  have ha : a ∈ Icc L R := ⟨hL, hab.trans hR⟩
  have hb : b ∈ Icc L R := ⟨hL.trans hab, hR⟩
  have hD₀ : 0 ≤ D := (sub_nonneg.mpr hab).trans hD
  have hφ₀ (t : ℝ) : 0 < φ t := zero_lt_one.trans_le (hφ₁ t)
  have hP₀ : 0 ≤ P := (mul_nonneg (hφ₀ a).le (hψ₀ a)).trans hP
  have hφdiff : Differentiable ℝ φ := fun t => (hφ t).differentiableAt
  have hφmono : Monotone φ :=
    monotone_of_deriv_nonneg hφdiff (fun t => by rw [(hφ t).deriv]; exact hψ₀ t)
  obtain ⟨hypos, hvmono⟩ := forbidden_nondecreasing hLR hy hv hyL hvL
    (fun t ht => sub_nonneg.mpr (hforbidden t ht))
  have hYpos (t : ℝ) (ht : t ∈ Icc L R) : 0 ≤ y t := zero_le_one.trans (hypos t ht)
  have hVpos (t : ℝ) (ht : t ∈ Icc L R) : 0 ≤ v t := by
    rw [← hvL]
    exact hvmono ⟨le_rfl, hLR⟩ ht ht.1
  have hW (t : ℝ) : HasDerivAt W (-(z^2*(y t*φ t))) t := by
    convert ((hv t).mul (hφ t)).sub ((hy t).mul (hψ t)) using 1
    ring
  have hratio (t : ℝ) : HasDerivAt ratio (W t/(φ t)^2) t :=
    (hy t).div (hφ t) (hφ₀ t).ne'
  have hWdiff : Differentiable ℝ W := fun t => (hW t).differentiableAt
  have hRdiff : Differentiable ℝ ratio := fun t => (hratio t).differentiableAt
  have hWL : W L ≤ 0 := by
    simpa [W, hyL, hvL] using hψ₀ L
  have hWdec : AntitoneOn W (Icc L R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hWdiff.continuous.continuousOn
      hWdiff.differentiableOn (fun t ht => ?_)
    rw [(hW t).deriv]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (mul_nonneg
      (hYpos t (interior_subset ht)) (hφ₀ t).le))
  have hWnonpos (t : ℝ) (ht : t ∈ Icc L R) : W t ≤ 0 :=
    (hWdec ⟨le_rfl, hLR⟩ ht ht.1).trans hWL
  have hratioDec : AntitoneOn ratio (Icc L R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hRdiff.continuous.continuousOn
      hRdiff.differentiableOn (fun t ht => ?_)
    rw [(hratio t).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hWnonpos t (interior_subset ht)) (sq_nonneg _)
  have hYle (t : ℝ) (ht : t ∈ Icc L R) : y t ≤ φ t := by
    have hratioL : ratio L ≤ 1 := (div_le_one (hφ₀ L)).mpr (by rw [hyL]; exact hφ₁ L)
    exact (div_le_one (hφ₀ t)).mp ((hratioDec ⟨le_rfl, hLR⟩ ht ht.1).trans hratioL)
  have hWa : -P ≤ W a := by
    have hYψ := mul_le_mul_of_nonneg_right (hYle a ha) (hψ₀ a)
    have hVφ := mul_nonneg (hVpos a ha) (hφ₀ a).le
    dsimp only [W]
    linarith
  have hWlower (t : ℝ) (ht : t ∈ Icc a b) :
      -P-z^2*(φ t)^2*(t-a) ≤ W t := by
    have h := lower_derivative_increment ht.1 hW
      (K := -(z^2*(φ t)^2)) (fun u hu => ?_)
    · linarith only [h, hWa]
    · have hu' : u ∈ Icc L R := ⟨hL.trans hu.1, (hu.2.trans ht.2).trans hR⟩
      have htφ := hφmono hu.2
      have hprod : y u * φ u ≤ (φ t)^2 := by
        rw [pow_two]
        exact mul_le_mul ((hYle u hu').trans htφ) htφ (hφ₀ u).le (hφ₀ t).le
      exact neg_le_neg (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))
  have hWratio (t : ℝ) (ht : t ∈ Icc a b) : -(P+z₂^2*D) ≤ W t/(φ t)^2 := by
    have hs : 1 ≤ (φ t)^2 := by nlinarith [hφ₁ t]
    have htime : z^2*(t-a) ≤ z₂^2*D :=
      mul_le_mul hz₂ (by linarith only [ht.2, hD]) (sub_nonneg.mpr ht.1) (sq_nonneg _)
    apply (le_div_iff₀ (by positivity : 0 < (φ t)^2)).mpr
    calc
      _ ≤ (-P-z^2*(t-a))*(φ t)^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [htime]) (sq_nonneg _)
      _ = (-P)*(φ t)^2 - z^2*(φ t)^2*(t-a) := by ring
      _ ≤ -P - z^2*(φ t)^2*(t-a) := by
        linarith only [mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hP₀)]
      _ ≤ _ := hWlower t ht
  have hratioA : 1/φ a ≤ ratio a := div_le_div_of_nonneg_right (hypos a ha) (hφ₀ a).le
  have hratioB : 1/φ a - (P+z₂^2*D)*D ≤ ratio b := by
    have h := lower_derivative_increment hab hratio hWratio
    have hspan := mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr
      (add_nonneg hP₀ (mul_nonneg (sq_nonneg z₂) hD₀)))
    linarith only [h, hratioA, hspan]
  have hWb : -(P+z₂^2*(φ b)^2*D) ≤ W b := by
    have hprod := mul_le_mul hz₂ hD (sub_nonneg.mpr hab) (sq_nonneg z₂)
    have hprod' := mul_le_mul_of_nonneg_right hprod (sq_nonneg (φ b))
    linarith only [hWlower b ⟨hab, le_rfl⟩, hprod']
  have hψratio := mul_le_mul_of_nonneg_right hratioB (hψ₀ b)
  have hWb' := div_le_div_of_nonneg_right hWb (hφ₀ b).le
  have he : ratio b*ψ b+W b/φ b = v b := by
    dsimp only [ratio, W]
    field_simp [(hφ₀ b).ne']
    ring
  have hC : _ ≤ v b := (add_le_add hψratio hWb').trans_eq he
  rw [neg_div] at hC
  exact hC.trans (hvmono hb ⟨hLR, le_rfl⟩ hR)

end QG.Scalar.Barriers
