import QG.Scalar.BlackHoles.Barriers.Apertures.QuadrupoleTailComparison
import QG.Scalar.BlackHoles.Barriers.Apertures.ForbiddenMesh
import QG.Scalar.BlackHoles.Barriers.Apertures.LowCell
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Transmission and normalized low-band power from the odd quadrupole subsolution. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal Topology Classical

namespace QG.Scalar.Barriers

private def quadrupoleInner : ℝ := 2 + 1/100000
private def quadrupoleLeft : ℝ := tortoise quadrupoleInner
private def quadrupoleRight : ℝ := tortoise 300
private def quadrupolePotential (s : Species) (l : ℕ) (x : ℝ) : ℝ := radialV s l (radius x)
private def quadrupolePhi (x : ℝ) : ℝ := (radius x)^3/8
private def quadrupolePsi (x : ℝ) : ℝ := 3*radius x*(radius x-2)/8

private theorem quadrupoleLeft_radius : radius quadrupoleLeft = quadrupoleInner :=
  radius_tortoise (by norm_num [quadrupoleInner])

private theorem quadrupoleRight_radius : radius quadrupoleRight = 300 :=
  radius_tortoise (by norm_num)

private theorem quadrupoleLeft_le_right : quadrupoleLeft ≤ quadrupoleRight :=
  strictMonoOn_tortoise.monotoneOn (by norm_num [quadrupoleInner]) (by norm_num)
    (by norm_num [quadrupoleInner])

private theorem quadrupoleComparison_length : quadrupoleRight-quadrupoleLeft ≤ 350 := by
  have hexp : (29800000 : ℝ) ≤ Real.exp 25 := calc
    _ ≤ (5/2 : ℝ)^25 := by norm_num
    _ ≤ (Real.exp 1)^25 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hlog : Real.log 29800000 ≤ 25 :=
    Real.exp_le_exp.mp (by simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 29800000)] using hexp)
  have hratio : Real.log (300/2-1) - Real.log ((2+1/100000)/2-1) = Real.log 29800000 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  unfold quadrupoleRight quadrupoleLeft quadrupoleInner tortoise
  linarith only [hlog, hratio]

private theorem quadrupolePhi_pos (t : ℝ) : 0 < quadrupolePhi t := by
  have hr := radius_gt t
  unfold quadrupolePhi
  positivity

private theorem quadrupolePsi_nonneg (t : ℝ) : 0 ≤ quadrupolePsi t := by
  have hr := radius_gt t
  unfold quadrupolePsi
  positivity

private theorem hasDerivAt_quadrupolePhi (t : ℝ) : HasDerivAt quadrupolePhi (quadrupolePsi t) t := by
  have hr := (by norm_num : (0 : ℝ) < 2).trans (radius_gt t)
  convert ((hasDerivAt_radius t).pow 3).div_const 8 using 1
  · rfl
  · norm_num [quadrupolePsi]
    field_simp [hr.ne']

private theorem hasDerivAt_quadrupolePsi (t : ℝ) :
    HasDerivAt quadrupolePsi (quadrupolePotential .odd 2 t*quadrupolePhi t) t := by
  have hr := (by norm_num : (0 : ℝ) < 2).trans (radius_gt t)
  have hd := hasDerivAt_radius t
  convert ((hd.const_mul 3).mul (hd.sub_const 2)).div_const 8 using 1
  · rfl
  · norm_num [quadrupolePotential, quadrupolePhi, radialV, Pi.sub_apply]
    field_simp [hr.ne']
    ring

private theorem quadrupolePotential_le {s : Species} {l : ℕ} (hs : s ≠ .polar)
    (hl : 2 ≤ l) (t : ℝ) : quadrupolePotential .odd 2 t ≤ quadrupolePotential s l t := by
  let r := radius t
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 2).trans (radius_gt t)
  have hb : 0 ≤ 1-2/r := sub_nonneg.mpr ((div_le_one hr).mpr (radius_gt t).le)
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hA : (6 : ℝ) ≤ (l : ℝ)*(l+1) := by nlinarith [sq_nonneg ((l : ℝ)-2)]
  have hdiv := div_le_div_of_nonneg_right hA (sq_nonneg r)
  have hquad : (2 : ℝ)*(2+1) = 6 := by norm_num
  cases s with
  | scalar =>
    have hC : -6/r^3 ≤ 2/r^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    simpa [quadrupolePotential, radialV, r, hquad, sub_eq_add_neg, neg_div] using
      mul_le_mul_of_nonneg_left (add_le_add hdiv hC) hb
  | odd =>
    simpa [quadrupolePotential, radialV, r, hquad] using
      mul_le_mul_of_nonneg_left (sub_le_sub_right hdiv (6/r^3)) hb
  | polar => exact (hs rfl).elim

private theorem quadrupole_derivative_lower {s : Species} {l : ℕ} (hs : s ≠ .polar) (hl : 2 ≤ l)
    {y v : ℝ → ℝ} {z L R : ℝ} (hz : 0 < z) (hzz : z ≤ 1/1024)
    (hL : L ≤ quadrupoleLeft) (hR : quadrupoleRight ≤ R)
    (hforbidden : ∀ t ∈ Icc L R, z^2 ≤ quadrupolePotential s l t)
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v ((quadrupolePotential s l t-z^2)*y t) t)
    (hyL : y L = 1) (hvL : v L = 0) : (20000 : ℝ) ≤ v R := by
  let a := quadrupoleLeft
  let b := quadrupoleRight
  let K : ℝ := (1/1024)^2
  let g (t : ℝ) := 1-(t-a)/10000-K*(t-a)^2/2
  let g' (t : ℝ) := -(1/10000 : ℝ)-K*(t-a)
  let f (t : ℝ) := (99/100)*quadrupolePhi t*g t
  let f' (t : ℝ) := (99/100)*(quadrupolePsi t*g t+quadrupolePhi t*g' t)
  let f'' (t : ℝ) := (99/100)*(quadrupolePotential .odd 2 t*quadrupolePhi t*g t+
    2*quadrupolePsi t*g' t-quadrupolePhi t*K)
  have hK : 0 ≤ K := sq_nonneg _
  have hzK : z^2 ≤ K := pow_le_pow_left₀ hz.le hzz 2
  have hab : a ≤ b := quadrupoleLeft_le_right
  have hlen : b-a ≤ 350 := quadrupoleComparison_length
  have hLR := hL.trans (hab.trans hR)
  have ha : a ∈ Icc L R := ⟨hL, hab.trans hR⟩
  have hb : b ∈ Icc L R := ⟨hL.trans hab, hR⟩
  have hArc {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Icc L R :=
    ⟨hL.trans ht.1, ht.2.trans hR⟩
  have hG (t : ℝ) (ht : t ∈ Icc a b) : (9/10 : ℝ) ≤ g t ∧ g t ≤ 1 := by
    have hδ₀ : 0 ≤ t-a := sub_nonneg.mpr ht.1
    have hδ₁ : t-a ≤ 350 := (sub_le_sub_right ht.2 _).trans hlen
    have hδ₂ := pow_le_pow_left₀ hδ₀ hδ₁ 2
    have hδ₃ := sq_nonneg (t-a)
    dsimp only [g, K]
    constructor <;> linarith only [hδ₀, hδ₁, hδ₂, hδ₃]
  have hG' (t : ℝ) (ht : t ∈ Icc a b) : -(1/2000 : ℝ) ≤ g' t ∧ g' t ≤ 0 := by
    have hδ₀ : 0 ≤ t-a := sub_nonneg.mpr ht.1
    have hδ₁ : t-a ≤ 350 := (sub_le_sub_right ht.2 _).trans hlen
    dsimp only [g', K]
    constructor <;> linarith only [hδ₀, hδ₁]
  have hdG (t : ℝ) : HasDerivAt g (g' t) t := by
    have hd := (hasDerivAt_id t).sub_const a
    convert (((hd.div_const 10000).const_sub 1).sub (((hd.pow 2).const_mul K).div_const 2)) using 1
    · rfl
    · norm_num [g', id_eq]
      ring
  have hdG' (t : ℝ) : HasDerivAt g' (-K) t := by
    simpa only [g', id_eq, mul_one, zero_sub] using
      (((hasDerivAt_id t).sub_const a).const_mul K).const_sub (-(1/10000 : ℝ))
  have hF (t : ℝ) : HasDerivAt f (f' t) t := by
    convert ((hasDerivAt_quadrupolePhi t).mul (hdG t)).const_mul (99/100) using 1
    ext x
    simp [f, mul_assoc]
  have hF' (t : ℝ) : HasDerivAt f' (f'' t) t := by
    convert (((hasDerivAt_quadrupolePsi t).mul (hdG t)).add
      ((hasDerivAt_quadrupolePhi t).mul (hdG' t))).const_mul (99/100) using 1
    unfold f''
    ring
  have hSub (t : ℝ) (ht : t ∈ Icc a b) : f'' t ≤ (quadrupolePotential s l t-z^2)*f t := by
    obtain ⟨hg₀, hg₁⟩ := hG t ht
    have hgt : 0 ≤ g t := (by norm_num : (0 : ℝ) ≤ 9/10).trans hg₀
    have hφ := (quadrupolePhi_pos t).le
    have hpot := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (quadrupolePotential_le hs hl t) hφ) hgt
    have hcross := mul_nonpos_of_nonneg_of_nonpos (quadrupolePsi_nonneg t) (hG' t ht).2
    have hfreq : z^2*(quadrupolePhi t*g t) ≤ K*quadrupolePhi t :=
      (mul_le_mul_of_nonneg_right hzK (mul_nonneg hφ hgt)).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hφ hg₁) hK)
    have hcross' : 2*quadrupolePsi t*g' t ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hcross
    have hfreq' : z^2*(quadrupolePhi t*g t) ≤ quadrupolePhi t*K := by
      rwa [mul_comm (quadrupolePhi t) K]
    have hpre : quadrupolePotential .odd 2 t*quadrupolePhi t*g t+
        2*quadrupolePsi t*g' t-quadrupolePhi t*K ≤
        quadrupolePotential s l t*quadrupolePhi t*g t+0-z^2*(quadrupolePhi t*g t) :=
      sub_le_sub (add_le_add hpot hcross') hfreq'
    calc
      _ ≤ (99/100)*(quadrupolePotential s l t*quadrupolePhi t*g t+0-
          z^2*(quadrupolePhi t*g t)) := mul_le_mul_of_nonneg_left hpre (by norm_num)
      _ = _ := by dsimp only [f]; ring
  obtain ⟨hypos, hvmono⟩ := forbidden_nondecreasing hLR hy hv hyL hvL
    (fun t ht => sub_nonneg.mpr (hforbidden t ht))
  have hFa : f a < 1 := by norm_num [f, g, a, quadrupolePhi, quadrupoleLeft_radius, quadrupoleInner]
  have hF'a : f' a ≤ 0 := by
    norm_num [f', g, g', a, quadrupolePhi, quadrupolePsi, quadrupoleLeft_radius, quadrupoleInner]
  have hva : 0 ≤ v a := by simpa only [hvL] using hvmono ⟨le_rfl, hLR⟩ ha hL
  have hcomp := forbidden_derivative_le_of_subsolution hab
    (fun t ht => sub_nonneg.mpr (hforbidden t (hArc ht))) hy hv hF hF' hSub
    (hFa.trans_le (hypos a ha)) (hF'a.trans hva)
  have hF'b : (20000 : ℝ) ≤ f' b := by
    have hg := (hG b ⟨hab, le_rfl⟩).1
    have hg' := (hG' b ⟨hab, le_rfl⟩).1
    have hφ : quadrupolePhi b = 3375000 := by norm_num [quadrupolePhi, b, quadrupoleRight_radius]
    have hψ : quadrupolePsi b = 33525 := by norm_num [quadrupolePsi, b, quadrupoleRight_radius]
    dsimp only [f']
    rw [hφ, hψ]
    linarith only [hg, hg']
  exact hF'b.trans (hcomp.trans (hvmono hb ⟨hLR, le_rfl⟩ hR))

private theorem gamma_quadrupole_low_le_axial (F : Barrier) {s : Species} {l : ℕ}
    (hs : s ≠ .polar) (hl : 2 ≤ l) {z : ℝ} (hz : 0 < z) (hzz : z ≤ 1/1024) :
    Γ F s l z ≤ z^2/10^7 := by
  have hm : validMode s l := fun _ => hl
  have hV : Differentiable ℝ (quadrupolePotential s l) :=
    (contDiff_radialV s l hm).differentiable (by simp)
  have hVL := tendsto_radialV_atBot s l hm
  have hVR := tendsto_radialV_atTop s l hm
  obtain ⟨M, hmono, hanti⟩ := radialV_unimodal hs hl
  have hz2 : z^2 ≤ (1/1024 : ℝ)^2 := pow_le_pow_left₀ hz.le hzz 2
  have ha : z^2 < quadrupolePotential .odd 2 quadrupoleLeft := by
    unfold quadrupolePotential
    rw [quadrupoleLeft_radius]
    norm_num [radialV, quadrupoleInner]
    linarith
  have hb : z^2 < quadrupolePotential .odd 2 quadrupoleRight := by
    unfold quadrupolePotential
    rw [quadrupoleRight_radius]
    norm_num [radialV]
    linarith
  obtain ⟨L,R,hL,hR,hLa,hbR,hmL,haR,hforbidden⟩ :=
    exists_turning_points hV.continuous hVL hVR hmono hanti (sq_pos_of_pos hz)
      (ha.trans_le (quadrupolePotential_le hs hl _)) (hb.trans_le (quadrupolePotential_le hs hl _))
  obtain ⟨f, hA, _⟩ := F.solutions s l hm z hz
  have hEq (u : ℝ) : -iteratedDeriv 2 f.χ u + quadrupolePotential s l u * f.χ u =
      (z : ℂ)^2 * f.χ u := by
    simpa only [quadrupolePotential, tortoise_radius] using f.equation.2 (radius u) (radius_gt u)
  have hg := transmission_le_of_transfer hz (by norm_num : 0 < (20000 : ℝ))
    f.equation.1 hV hEq hVL hVR f.inWave f.outWave hmL haR hL hR
    (fun _ _ hy hv hyL hvL =>
      quadrupole_derivative_lower hs hl hz hzz hLa hbR hforbidden hy hv hyL hvL)
  unfold Γ
  rw [hA]
  refine hg.trans ?_
  calc
    _ = (8/20000^2)*z^2 := by ring
    _ ≤ (1/10^7)*z^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := by ring

/-- Every species and degree at least two satisfies the common low-frequency transmission bound. -/
theorem gamma_quadrupole_low_le (F : Barrier) (s : Species) {l : ℕ} (hl : 2 ≤ l)
    {z : ℝ} (hz : 0 < z) (hzz : z ≤ 1/1024) : Γ F s l z ≤ z^2/10^7 := by
  by_cases hs : s = .polar
  · subst s
    exact (bothSpins F l hl z hz).trans_le (gamma_quadrupole_low_le_axial F (by decide) hl hz hzz)
  · exact gamma_quadrupole_low_le_axial F hs hl hz hzz

private theorem quadrupole_low_power_density_le (F : Barrier) (s : Species) {l : ℕ}
    (hl : 2 ≤ l) {z : ℝ}
    (hz : 0 < z) (hzz : z ≤ 1/1024) :
    z*(Γ F s l z*thermal z)/(2*Real.pi) ≤ (1/(10^7*157))*z^2 := by
  have hβ : (25 : ℝ) ≤ 8*Real.pi := by linarith [Real.pi_gt_d2]
  have hnorm : (157/25 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  have hthermal : z*thermal z ≤ (1/25 : ℝ) := calc
    _ ≤ (8*Real.pi)⁻¹ := by
      simpa [lowThermalRatio, hz.ne'] using
        lowThermalRatio_antitone (a := 0) (b := z) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz.le
    _ ≤ _ := by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 25) hβ
  have hΓ := gamma_quadrupole_low_le F s hl hz hzz
  have hnum : Γ F s l z*(z*thermal z) ≤ (z^2/10^7)*(1/25) :=
    mul_le_mul hΓ hthermal (mul_nonneg hz.le (thermal_pos hz).le) (by positivity)
  calc
    _ = (Γ F s l z*(z*thermal z))/(2*Real.pi) := by ring
    _ ≤ ((z^2/10^7)*(1/25))/(2*Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((z^2/10^7)*(1/25))/(157/25) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnorm
    _ = _ := by ring

private def quadrupolePowerCap : ℝ≥0∞ :=
  ENNReal.ofReal ((1/(10^7*157))*((1/1024)^3/3))

private theorem quadrupole_low_power_le (F : Barrier) (s : Species) {l : ℕ} (hl : 2 ≤ l) :
    (∫⁻ z : ℝ in Ioc 0 (1/1024), ENNReal.ofReal (z*(Γ F s l z*thermal z)/(2*Real.pi))) ≤
      quadrupolePowerCap := by
  let h : ℝ := 1/1024
  let P : ℝ → ℝ := fun z => (1/(10^7*157))*z^2
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hi : IntegrableOn P (Ioc 0 h) := (hP.intervalIntegrable 0 h).1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] P :=
    Filter.Eventually.of_forall (fun _ => by dsimp only [P]; positivity)
  have hIntegral : (∫ z : ℝ in Ioc 0 h, P z) = (1/(10^7*157))*(h^3/3) := by
    rw [← intervalIntegral.integral_of_le (by norm_num [h] : 0 ≤ h)]
    dsimp only [P]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  calc
    _ ≤ ∫⁻ z : ℝ in Ioc 0 h, ENNReal.ofReal (P z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := h))]
        with z hz
      exact ENNReal.ofReal_le_ofReal (quadrupole_low_power_density_le F s hl hz.1 hz.2)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hpos, hIntegral]
      rfl

/-- The normalized power below `1/1024` over degrees two through seventeen and all species. -/
theorem integrated_quadrupole_low_power_lt (F : Barrier) :
    integrated (fun i z => if 2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ 1/1024 then
      z*occupation F i z else 0) < ENNReal.ofReal (2/10^16) := by
  let cap (l : ℕ) := if 2 ≤ l ∧ l ≤ 17 then quadrupolePowerCap else 0
  have hm (i : ModeIndex) :
      (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal
        ((if 2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ 1/1024 then z*occupation F i z else 0)/(2*Real.pi))) ≤
        cap i.degree := by
    by_cases hi : 2 ≤ i.degree ∧ i.degree ≤ 17
    · have hind :
        (fun z : ℝ => ENNReal.ofReal
          ((if 2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ 1/1024 then z*occupation F i z else 0)/
            (2*Real.pi))) =
        (Iic (1/1024 : ℝ)).indicator
          (fun z => ENNReal.ofReal (z*(Γ F i.type i.degree z*thermal z)/(2*Real.pi))) := by
        funext z
        by_cases hz : z ≤ (1024 : ℝ)⁻¹ <;> simp [hi.1, hi.2, hz, occupation]
      have hs : Iic (1/1024 : ℝ) ∩ Ioi 0 = Ioc 0 (1/1024) := by
        ext z
        simp [and_comm]
      rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hs]
      simpa [cap, hi] using quadrupole_low_power_le F i.type hi.1
    · have he (z : ℝ) : ¬(2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ 1/1024) :=
        fun h => hi ⟨h.1, h.2.1⟩
      simp only [cap, hi, he, ite_false, zero_div, ENNReal.ofReal_zero, lintegral_zero, le_refl]
  let A (l : ℕ) := if 2 ≤ l ∧ l ≤ 17 then (↑(2*l+1) : ℝ≥0∞)*quadrupolePowerCap else 0
  have hsum : (∑' l : ℕ, A l) = 320*quadrupolePowerCap := by
    rw [tsum_eq_sum (s := Finset.Icc (2 : ℕ) 17) (fun l hl => by
      have h : ¬(2 ≤ l ∧ l ≤ 17) := fun h => hl (Finset.mem_Icc.mpr h)
      simp [A, h])]
    have hnum : (∑ l ∈ Finset.Icc (2 : ℕ) 17, (2*l+1)) = 320 := by decide
    calc
      _ = ∑ l ∈ Finset.Icc (2 : ℕ) 17, (↑(2*l+1) : ℝ≥0∞)*quadrupolePowerCap := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [A, Finset.mem_Icc.mp hl]
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, hnum]; norm_num
  have hrow (s : Species) :
      (∑' n : ℕ, (↑(2*(n+start s)+1) : ℝ≥0∞)*cap (n+start s)) ≤ 320*quadrupolePowerCap := by
    have hinj : (fun n : ℕ => n+start s).Injective := fun _ _ e => Nat.add_right_cancel e
    calc
      _ = ∑' n, A (n+start s) := by
        apply tsum_congr
        intro n
        by_cases h : 2 ≤ n+start s ∧ n+start s ≤ 17 <;> simp [A, cap, h]
      _ ≤ ∑' l, A l := ENNReal.tsum_comp_le_tsum_of_injective hinj A
      _ = _ := hsum
  unfold integrated
  refine (ENNReal.tsum_le_tsum hm).trans_lt ?_
  rw [tsum_multiplicities (fun _ l => cap l), tsum_species]
  calc
    _ ≤ 320*quadrupolePowerCap + 320*quadrupolePowerCap + 320*quadrupolePowerCap :=
      add_le_add (add_le_add (hrow .scalar) (hrow .odd)) (hrow .polar)
    _ = 960*quadrupolePowerCap := by ring
    _ = ENNReal.ofReal (960*((1/(10^7*157))*((1/1024)^3/3))) := by
      unfold quadrupolePowerCap
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 960)]
      norm_num
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end QG.Scalar.Barriers
