import QG.Scalar.BlackHoles.Barriers.Apertures.DipoleTailComparison
import QG.Scalar.BlackHoles.Barriers.Apertures.ForbiddenMesh
import QG.Scalar.BlackHoles.Barriers.Apertures.LowCell
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Scalar dipole transmission and the three-component power below 1/1600. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal Topology Classical

namespace QG.Scalar.Barriers

private def dipoleInner : ℝ := 2 + 1/100000
private def dipoleLeft : ℝ := tortoise dipoleInner
private def dipoleRight : ℝ := tortoise 200
private def dipolePotential (x : ℝ) : ℝ := radialV .scalar 1 (radius x)
private def dipolePhi (x : ℝ) : ℝ := radius x*(radius x-1)/2
private def dipolePsi (x : ℝ) : ℝ := (2*radius x-1)*(1-2/radius x)/2

private theorem dipoleLeft_radius : radius dipoleLeft = dipoleInner :=
  radius_tortoise (by norm_num [dipoleInner])

private theorem dipoleRight_radius : radius dipoleRight = 200 :=
  radius_tortoise (by norm_num)

private theorem dipoleLeft_le_right : dipoleLeft ≤ dipoleRight :=
  strictMonoOn_tortoise.monotoneOn (by norm_num [dipoleInner]) (by norm_num)
    (by norm_num [dipoleInner])

private theorem dipoleComparison_length : dipoleRight-dipoleLeft ≤ 250 := by
  have hexp : (19800000 : ℝ) ≤ Real.exp 25 := calc
    _ ≤ (5/2 : ℝ)^25 := by norm_num
    _ ≤ (Real.exp 1)^25 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hlog : Real.log 19800000 ≤ 25 :=
    Real.exp_le_exp.mp (by simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 19800000)] using hexp)
  have hratio : Real.log (200/2-1) - Real.log ((2+1/100000)/2-1) = Real.log 19800000 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  unfold dipoleRight dipoleLeft dipoleInner tortoise
  linarith only [hlog, hratio]

private theorem dipolePhi_ge_one (t : ℝ) : 1 ≤ dipolePhi t := by
  have hr := radius_gt t
  unfold dipolePhi
  nlinarith only [hr, sq_nonneg (radius t-2)]

private theorem dipolePsi_nonneg (t : ℝ) : 0 ≤ dipolePsi t := by
  have hr := radius_gt t
  have hb : 0 ≤ 1-2/radius t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hr.le)
  exact div_nonneg (mul_nonneg (by linarith) hb) (by norm_num)

private theorem hasDerivAt_dipolePhi (t : ℝ) : HasDerivAt dipolePhi (dipolePsi t) t := by
  have hd := hasDerivAt_radius t
  convert (hd.mul (hd.sub_const 1)).div_const 2 using 1
  · rfl
  · unfold dipolePsi
    ring

private theorem hasDerivAt_dipolePsi (t : ℝ) :
    HasDerivAt dipolePsi (dipolePotential t*dipolePhi t) t := by
  have hr := (by norm_num : (0 : ℝ) < 2).trans (radius_gt t)
  have hd := hasDerivAt_radius t
  have h₁ := (hd.const_mul 2).sub_const 1
  have h₂ := (((hd.inv hr.ne').const_mul 2).const_sub 1)
  convert (h₁.mul h₂).div_const 2 using 1
  · ext x
    simp [dipolePsi, div_eq_mul_inv]
  · norm_num [dipolePotential, dipolePhi, radialV, Pi.sub_apply]
    field_simp [hr.ne']
    ring

private theorem dipole_derivative_lower {y v : ℝ → ℝ} {z L R : ℝ}
    (hz : 0 < z) (hzz : z ≤ 1/1600)
    (hL : L ≤ dipoleLeft) (hR : dipoleRight ≤ R)
    (hforbidden : ∀ t ∈ Icc L R, z^2 ≤ dipolePotential t)
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v ((dipolePotential t-z^2)*y t) t)
    (hyL : y L = 1) (hvL : v L = 0) : (150 : ℝ) ≤ v R := by
  have hP : dipolePhi dipoleLeft*dipolePsi dipoleLeft ≤ 1/100000 := by
    norm_num [dipolePhi, dipolePsi, dipoleLeft_radius, dipoleInner]
  have h := zeroEnergy_transfer_lower hL dipoleLeft_le_right hR
    (pow_le_pow_left₀ hz.le hzz 2) dipoleComparison_length hP hforbidden
    dipolePhi_ge_one dipolePsi_nonneg hasDerivAt_dipolePhi hasDerivAt_dipolePsi hy hv hyL hvL
  refine le_trans ?_ h
  norm_num [dipolePhi, dipolePsi, dipoleLeft_radius, dipoleRight_radius, dipoleInner]

/-- Positive scalar dipole frequencies through `1/1600` have transmission at most `z²/2000`. -/
theorem gamma_dipole_low_le (F : Barrier) {z : ℝ} (hz : 0 < z) (hzz : z ≤ 1/1600) :
    Γ F .scalar 1 z ≤ z^2/2000 := by
  have hm : validMode .scalar 1 := fun h => (h rfl).elim
  have hV : Differentiable ℝ dipolePotential :=
    (contDiff_radialV .scalar 1 hm).differentiable (by simp)
  have hVL := tendsto_radialV_atBot .scalar 1 hm
  have hVR := tendsto_radialV_atTop .scalar 1 hm
  obtain ⟨M, hmono, hanti⟩ := radialV_scalar_unimodal 1
  have hz2 : z^2 ≤ (1/1600 : ℝ)^2 := pow_le_pow_left₀ hz.le hzz 2
  have ha : z^2 < dipolePotential dipoleLeft := by
    unfold dipolePotential
    rw [dipoleLeft_radius]
    norm_num [radialV, dipoleInner]
    linarith
  have hb : z^2 < dipolePotential dipoleRight := by
    unfold dipolePotential
    rw [dipoleRight_radius]
    norm_num [radialV]
    linarith
  obtain ⟨L,R,hL,hR,hLa,hbR,hmL,haR,hforbidden⟩ :=
    exists_turning_points hV.continuous hVL hVR hmono hanti (sq_pos_of_pos hz) ha hb
  obtain ⟨f, hA, _⟩ := F.solutions .scalar 1 hm z hz
  have hEq (u : ℝ) : -iteratedDeriv 2 f.χ u + dipolePotential u * f.χ u =
      (z : ℂ)^2 * f.χ u := by
    simpa only [dipolePotential, tortoise_radius] using f.equation.2 (radius u) (radius_gt u)
  have hg := transmission_le_of_transfer hz (by norm_num : 0 < (150 : ℝ))
    f.equation.1 hV hEq hVL hVR f.inWave f.outWave hmL haR hL hR
    (fun _ _ hy hv hyL hvL => dipole_derivative_lower hz hzz hLa hbR hforbidden hy hv hyL hvL)
  unfold Γ
  rw [hA]
  refine hg.trans ?_
  calc
    _ = (8/150^2)*z^2 := by ring
    _ ≤ (1/2000)*z^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := by ring

private theorem dipole_low_power_density_le (F : Barrier) {z : ℝ}
    (hz : 0 < z) (hzz : z ≤ 1/1600) :
    z*(Γ F .scalar 1 z*thermal z)/(2*Real.pi) ≤ (1/(2000*157))*z^2 := by
  have hβ : (25 : ℝ) ≤ 8*Real.pi := by linarith [Real.pi_gt_d2]
  have hnorm : (157/25 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  have hthermal : z*thermal z ≤ (1/25 : ℝ) := calc
    _ ≤ (8*Real.pi)⁻¹ := by
      simpa [lowThermalRatio, hz.ne'] using
        lowThermalRatio_antitone (a := 0) (b := z) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz.le
    _ ≤ _ := by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 25) hβ
  have hΓ := gamma_dipole_low_le F hz hzz
  have hnum : Γ F .scalar 1 z*(z*thermal z) ≤ (z^2/2000)*(1/25) :=
    mul_le_mul hΓ hthermal (mul_nonneg hz.le (thermal_pos hz).le) (by positivity)
  calc
    _ = (Γ F .scalar 1 z*(z*thermal z))/(2*Real.pi) := by ring
    _ ≤ ((z^2/2000)*(1/25))/(2*Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((z^2/2000)*(1/25))/(157/25) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnorm
    _ = _ := by ring

private def dipoleLowPower (F : Barrier) : ℝ≥0∞ :=
  ∫⁻ z : ℝ in Ioc 0 (1/1600), ENNReal.ofReal (z*(Γ F .scalar 1 z*thermal z)/(2*Real.pi))

private theorem dipole_low_power_le (F : Barrier) :
    dipoleLowPower F ≤ ENNReal.ofReal ((1/(2000*157))*((1/1600)^3/3)) := by
  let h : ℝ := 1/1600
  let P : ℝ → ℝ := fun z => (1/(2000*157))*z^2
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hi : IntegrableOn P (Ioc 0 h) := (hP.intervalIntegrable 0 h).1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] P :=
    Filter.Eventually.of_forall (fun _ => by dsimp only [P]; positivity)
  have hIntegral : (∫ z : ℝ in Ioc 0 h, P z) = (1/(2000*157))*(h^3/3) := by
    rw [← intervalIntegral.integral_of_le (by norm_num [h] : 0 ≤ h)]
    dsimp only [P]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  calc
    _ ≤ ∫⁻ z : ℝ in Ioc 0 h, ENNReal.ofReal (P z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := h))]
        with z hz
      exact ENNReal.ofReal_le_ofReal (dipole_low_power_density_le F hz.1 hz.2)
    _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hi hpos, hIntegral]

/-- Normalized power of all three scalar dipole modes on the discarded low cell. -/
theorem integrated_dipole_low_power_lt (F : Barrier) :
    integrated (fun i z => if i.type = .scalar ∧ i.degree = 1 ∧ z ≤ 1/1600 then
      z*occupation F i z else 0) < ENNReal.ofReal (1/10^15) := by
  let M (s : Species) (l : ℕ) := if s = .scalar ∧ l = 1 then dipoleLowPower F else 0
  have hm (i : ModeIndex) :
      (∫⁻ z : ℝ in Ioi 0, ENNReal.ofReal
        ((if i.type = .scalar ∧ i.degree = 1 ∧ z ≤ 1/1600 then z*occupation F i z else 0)/(2*Real.pi))) =
        M i.type i.degree := by
    by_cases hi : i.type = .scalar ∧ i.degree = 1
    · have hind :
        (fun z : ℝ => ENNReal.ofReal
          ((if i.type = .scalar ∧ i.degree = 1 ∧ z ≤ 1/1600 then z*occupation F i z else 0)/
            (2*Real.pi))) =
        (Iic (1/1600 : ℝ)).indicator
          (fun z => ENNReal.ofReal (z*(Γ F .scalar 1 z*thermal z)/(2*Real.pi))) := by
        funext z
        by_cases hz : z ≤ (1600 : ℝ)⁻¹ <;> simp [hi.1, hi.2, hz, occupation]
      have hs : Iic (1/1600 : ℝ) ∩ Ioi 0 = Ioc 0 (1/1600) := by
        ext z
        simp [and_comm]
      rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hs]
      simp [M, hi, dipoleLowPower]
    · have he (z : ℝ) : ¬(i.type = .scalar ∧ i.degree = 1 ∧ z ≤ 1/1600) :=
        fun h => hi ⟨h.1, h.2.1⟩
      simp only [M, hi, he, ite_false, zero_div, ENNReal.ofReal_zero, lintegral_zero]
  have hs : (∑' i : ModeIndex, M i.type i.degree) = 3*dipoleLowPower F := by
    rw [tsum_multiplicities, tsum_species]
    have hscalar : (∑' n : ℕ, (↑(2*(n+start .scalar)+1) : ℝ≥0∞)*M .scalar (n+start .scalar)) =
        3*dipoleLowPower F := by
      rw [tsum_eq_single 1]
      · norm_num [M, start]
      · intro n hn
        simp [M, start, hn]
    rw [hscalar]
    simp [M]
  unfold integrated
  rw [tsum_congr hm, hs]
  calc
    _ ≤ 3*ENNReal.ofReal ((1/(2000*157))*((1/1600)^3/3)) := by gcongr; exact dipole_low_power_le F
    _ = ENNReal.ofReal (3*((1/(2000*157))*((1/1600)^3/3))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end QG.Scalar.Barriers
