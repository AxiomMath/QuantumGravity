import QG.Scalar.BlackHoles.Barriers.Apertures.ForbiddenMesh
import QG.Scalar.BlackHoles.Barriers.Apertures.LowCell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Monopole transmission and power below frequency 1/16000. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal Topology

namespace QG.Scalar.Barriers

private def monopoleInner : ℝ := 2 + 1/1000000
private def monopoleLeft : ℝ := tortoise monopoleInner
private def monopoleRight : ℝ := tortoise 100
private def monopolePotential (x : ℝ) : ℝ := radialV .scalar 0 (radius x)

private theorem monopoleLeft_radius : radius monopoleLeft = monopoleInner :=
  radius_tortoise (by norm_num [monopoleInner])

private theorem monopoleRight_radius : radius monopoleRight = 100 :=
  radius_tortoise (by norm_num)

private theorem monopoleLeft_le_right : monopoleLeft ≤ monopoleRight :=
  strictMonoOn_tortoise.monotoneOn (by norm_num [monopoleInner]) (by norm_num)
    (by norm_num [monopoleInner])

private theorem monopoleComparison_length : monopoleRight-monopoleLeft ≤ 150 := by
  have hexp : (98000000 : ℝ) ≤ Real.exp 25 := calc
    _ ≤ (5/2 : ℝ)^25 := by norm_num
    _ ≤ (Real.exp 1)^25 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hlog : Real.log 98000000 ≤ 25 :=
    Real.exp_le_exp.mp (by simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 98000000)] using hexp)
  have hratio : Real.log (100/2-1) - Real.log ((2+1/1000000)/2-1) = Real.log 98000000 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  unfold monopoleRight monopoleLeft monopoleInner tortoise
  linarith only [hlog, hratio]

private theorem lower_derivative_increment {f f' : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Icc a b, K ≤ f' x) :
    K*(b-a) ≤ f b-f a := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
    hdiff.differentiableOn (fun x hx => by rw [(hd x).deriv]; exact hle x (interior_subset hx))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

/-- On the forbidden arc the zero-energy solution `radius/2` controls the
positive-frequency solution from `(1,0)` by the Wronskian of the pair. -/
private theorem monopole_derivative_lower {y v : ℝ → ℝ} {z L R : ℝ}
    (hz : 0 < z) (hzhi : z ≤ 1/16000)
    (hL : L ≤ monopoleLeft) (hR : monopoleRight ≤ R)
    (hforbidden : ∀ t ∈ Icc L R, z^2 ≤ monopolePotential t)
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v ((monopolePotential t-z^2)*y t) t)
    (hyL : y L = 1) (hvL : v L = 0) :
    (12/25 : ℝ) ≤ v R := by
  let a := monopoleLeft
  let b := monopoleRight
  let φ : ℝ → ℝ := fun t => radius t/2
  let ψ : ℝ → ℝ := fun t => (1-2/radius t)/2
  let W : ℝ → ℝ := fun t => v t*φ t-y t*ψ t
  let ratio : ℝ → ℝ := fun t => y t/φ t
  have hab : a ≤ b := monopoleLeft_le_right
  have hLR := hL.trans (hab.trans hR)
  have ha : a ∈ Icc L R := ⟨hL, hab.trans hR⟩
  have hb : b ∈ Icc L R := ⟨hL.trans hab, hR⟩
  have hlen : b-a ≤ 150 := monopoleComparison_length
  have hz2 : z^2 ≤ (1/16000 : ℝ)^2 := pow_le_pow_left₀ hz.le hzhi 2
  have hφ₁ (t : ℝ) : 1 ≤ φ t := by dsimp only [φ]; linarith [radius_gt t]
  have hφ₀ (t : ℝ) : 0 < φ t := zero_lt_one.trans_le (hφ₁ t)
  have hφmono : Monotone φ := fun _ _ h => div_le_div_of_nonneg_right
    (strictMono_radius.monotone h) (by norm_num)
  have hψ₀ (t : ℝ) : 0 ≤ ψ t := by
    have hr := radius_gt t
    exact div_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hr.le)) (by norm_num)
  have hφ (t : ℝ) : HasDerivAt φ (ψ t) t := (hasDerivAt_radius t).div_const 2
  have hψ (t : ℝ) : HasDerivAt ψ (monopolePotential t * φ t) t := by
    have hr := (by norm_num : (0 : ℝ) < 2).trans (radius_gt t)
    have hi := (hasDerivAt_radius t).inv hr.ne'
    convert (((hi.const_mul 2).const_sub 1).div_const 2) using 1
    · ext x
      simp [ψ, div_eq_mul_inv]
    · simp [monopolePotential, radialV, φ]
      field_simp [hr.ne']
      ring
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
  have hWa : -(1/1000000 : ℝ) ≤ W a := by
    have hφψ : φ a * ψ a = (1/4000000 : ℝ) := by
      dsimp only [φ, ψ, a]
      rw [monopoleLeft_radius]
      norm_num [monopoleInner]
    have hYψ := mul_le_mul_of_nonneg_right (hYle a ha) (hψ₀ a)
    have hVφ := mul_nonneg (hVpos a ha) (hφ₀ a).le
    dsimp only [W]
    linarith
  have hWlower (t : ℝ) (ht : t ∈ Icc a b) :
      -(1/1000000 : ℝ)-z^2*(φ t)^2*(t-a) ≤ W t := by
    have h := lower_derivative_increment ht.1 hW
      (K := -(z^2*(φ t)^2)) (fun u hu => ?_)
    · linarith only [h, hWa]
    · have hu' : u ∈ Icc L R := ⟨hL.trans hu.1, (hu.2.trans ht.2).trans hR⟩
      have htφ := hφmono hu.2
      have hprod : y u * φ u ≤ (φ t)^2 := by
        rw [pow_two]
        exact mul_le_mul ((hYle u hu').trans htφ) htφ (hφ₀ u).le (hφ₀ t).le
      exact neg_le_neg (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))
  have hWratio (t : ℝ) (ht : t ∈ Icc a b) :
      -(1/500000 : ℝ) ≤ W t/(φ t)^2 := by
    have hs : 1 ≤ (φ t)^2 := by nlinarith [hφ₁ t]
    have htime : z^2*(t-a) ≤ (1/16000 : ℝ)^2*150 :=
      mul_le_mul hz2 (by linarith only [ht.2, hlen]) (sub_nonneg.mpr ht.1) (by positivity)
    apply (le_div_iff₀ (by positivity : 0 < (φ t)^2)).mpr
    calc
      _ ≤ (-(1/1000000 : ℝ) - z^2*(t-a))*(φ t)^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [htime]) (sq_nonneg _)
      _ = -(1/1000000 : ℝ)*(φ t)^2 - z^2*(φ t)^2*(t-a) := by ring
      _ ≤ -(1/1000000 : ℝ) - z^2*(φ t)^2*(t-a) := by
        linarith only [mul_le_mul_of_nonpos_left hs (by norm_num : -(1/1000000 : ℝ) ≤ 0)]
      _ ≤ _ := hWlower t ht
  have hran : (999/1000 : ℝ) ≤ ratio a := by
    apply (le_div_iff₀ (hφ₀ a)).mpr
    have hpa : φ a = monopoleInner/2 := by dsimp only [φ, a]; rw [monopoleLeft_radius]
    rw [hpa]
    have := hypos a ha
    norm_num [monopoleInner]
    linarith
  have hrbn : (99/100 : ℝ) ≤ ratio b := by
    have h := lower_derivative_increment hab hratio hWratio
    linarith only [h, hlen, hran]
  have hφb : φ b = 50 := by dsimp only [φ, b]; rw [monopoleRight_radius]; norm_num
  have hψb : ψ b = 49/100 := by dsimp only [ψ, b]; rw [monopoleRight_radius]; norm_num
  have hYb := (le_div_iff₀ (hφ₀ b)).mp hrbn
  rw [hφb] at hYb
  have hWb : -(1/500 : ℝ) ≤ W b := by
    have h := hWlower b ⟨hab, le_rfl⟩
    rw [hφb] at h
    have hd := mul_le_mul hz2 hlen (sub_nonneg.mpr hab) (by positivity)
    linarith only [h, hd]
  have hvb : (12/25 : ℝ) ≤ v b := by
    dsimp only [W] at hWb
    rw [hφb, hψb] at hWb
    linarith
  exact hvb.trans (hvmono hb ⟨hLR, le_rfl⟩ hR)

/-- The monopole transmission is bounded by `40 z²` throughout the discarded low cell. -/
theorem gamma_monopole_low_le (F : Barrier) {z : ℝ} (hz : 0 < z) (hzhi : z ≤ 1/16000) :
    Γ F .scalar 0 z ≤ 40*z^2 := by
  have hm : validMode .scalar 0 := fun h => (h rfl).elim
  have hV : Differentiable ℝ monopolePotential :=
    (contDiff_radialV .scalar 0 hm).differentiable (by simp)
  have hVL := tendsto_radialV_atBot .scalar 0 hm
  have hVR := tendsto_radialV_atTop .scalar 0 hm
  obtain ⟨M, hmono, hanti⟩ := radialV_scalar_unimodal 0
  have hz2 : z^2 ≤ (1/16000 : ℝ)^2 := pow_le_pow_left₀ hz.le hzhi 2
  have ha : z^2 < monopolePotential monopoleLeft := by
    unfold monopolePotential
    rw [monopoleLeft_radius]
    norm_num [radialV, monopoleInner]
    linarith
  have hb : z^2 < monopolePotential monopoleRight := by
    unfold monopolePotential
    rw [monopoleRight_radius]
    norm_num [radialV]
    linarith
  obtain ⟨L,R,hL,hR,hLa,hbR,hmL,haR,hforbidden⟩ :=
    exists_turning_points hV.continuous hVL hVR hmono hanti (sq_pos_of_pos hz) ha hb
  obtain ⟨f, hA, _⟩ := F.solutions .scalar 0 hm z hz
  have hEq (u : ℝ) : -iteratedDeriv 2 f.χ u + monopolePotential u * f.χ u =
      (z : ℂ)^2 * f.χ u := by
    simpa only [monopolePotential, tortoise_radius] using f.equation.2 (radius u) (radius_gt u)
  have hg := transmission_le_of_transfer hz (by norm_num : 0 < (12/25 : ℝ))
    f.equation.1 hV hEq hVL hVR f.inWave f.outWave hmL haR hL hR
    (fun _ _ hy hv hyL hvL => monopole_derivative_lower hz hzhi hLa hbR hforbidden hy hv hyL hvL)
  unfold Γ
  rw [hA]
  refine hg.trans ?_
  calc
    _ = (8/(12/25)^2)*z^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem monopole_low_power_density_le (F : Barrier) {z : ℝ}
    (hz : 0 < z) (hzz : z ≤ 1/16000) :
    z*occupation F monopole z/(2*Real.pi) ≤ (40/157)*z^2 := by
  have hβ : (25 : ℝ) ≤ 8*Real.pi := by linarith [Real.pi_gt_d2]
  have hnorm : (157/25 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  have hthermal : z*thermal z ≤ (1/25 : ℝ) := calc
    _ ≤ (8*Real.pi)⁻¹ := by
      simpa [lowThermalRatio, hz.ne'] using
        lowThermalRatio_antitone (a := 0) (b := z) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz.le
    _ ≤ _ := by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 25) hβ
  have hΓ := gamma_monopole_low_le F hz hzz
  have hnum : Γ F .scalar 0 z*(z*thermal z) ≤ (40*z^2)*(1/25) :=
    mul_le_mul hΓ hthermal (mul_nonneg hz.le (thermal_pos hz).le) (by positivity)
  change z*(Γ F .scalar 0 z*thermal z)/(2*Real.pi) ≤ _
  calc
    _ = (Γ F .scalar 0 z*(z*thermal z))/(2*Real.pi) := by ring
    _ ≤ ((40*z^2)*(1/25))/(2*Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((40*z^2)*(1/25))/(157/25) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnorm
    _ = _ := by ring

/-- Normalized Lebesgue power of the monopole on the discarded low cell. -/
theorem monopole_low_power_lt (F : Barrier) :
    (∫⁻ z : ℝ in Ioc 0 (1/16000), ENNReal.ofReal (z*occupation F monopole z/(2*Real.pi))) <
      ENNReal.ofReal (21/10^15) := by
  let h : ℝ := 1/16000
  let P : ℝ → ℝ := fun z => (40/157)*z^2
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hi : IntegrableOn P (Ioc 0 h) := (hP.intervalIntegrable 0 h).1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] P :=
    Filter.Eventually.of_forall (fun _ => by dsimp only [P]; positivity)
  have hIntegral : (∫ z : ℝ in Ioc 0 h, P z) = (40/157)*(h^3/3) := by
    rw [← intervalIntegral.integral_of_le (by norm_num [h] : 0 ≤ h)]
    dsimp only [P]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  calc
    _ ≤ ∫⁻ z : ℝ in Ioc 0 h, ENNReal.ofReal (P z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := h))]
        with z hz
      exact ENNReal.ofReal_le_ofReal (monopole_low_power_density_le F hz.1 hz.2)
    _ = ENNReal.ofReal ((40/157)*(h^3/3)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hpos, hIntegral]
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num [h])

open scoped Classical in
/-- The same bound in the total-power convention with the monopole selected. -/
theorem integrated_monopole_low_power_lt (F : Barrier) :
    integrated (fun i z => if i = monopole ∧ z ≤ 1/16000 then z*occupation F i z else 0) <
      ENNReal.ofReal (21/10^15) := by
  classical
  unfold integrated
  rw [tsum_eq_single monopole]
  · have hind :
        (fun z : ℝ => ENNReal.ofReal
          ((if monopole = monopole ∧ z ≤ 1/16000 then z*occupation F monopole z else 0)/
            (2*Real.pi))) =
        (Iic (1/16000 : ℝ)).indicator
          (fun z => ENNReal.ofReal (z*occupation F monopole z/(2*Real.pi))) := by
      funext z
      by_cases hz : z ≤ (16000 : ℝ)⁻¹ <;> simp [hz]
    have hs : Iic (1/16000 : ℝ) ∩ Ioi 0 = Ioc 0 (1/16000) := by
      ext z
      simp [and_comm]
    rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hs]
    exact monopole_low_power_lt F
  · intro i hi
    simp [hi]

end QG.Scalar.Barriers
