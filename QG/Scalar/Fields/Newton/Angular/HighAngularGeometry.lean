import QG.Scalar.Fields.Newton.Angular.HighAngularLone
import QG.Scalar.Fields.Newton.Angular.HighAngularMass
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier

/-! Fixed-stage angular tube. On the whole normalized ball the same
direction controls the angular reading and four localized wave slots. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg weakNorm_physical symmetric_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private realMultiplier realMultiplier_norm_le realMultiplier_symmetric
  realMultiplier_physical weighted_X from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem angular_mul {w : Space3 → ℝ} {C : ℝ} (hw : Measurable w)
    (hC : ∀ k, |w k| ≤ C) (z : E) :
    weakNorm (realMultiplier hw hC z) ≤ C * weakNorm z :=
  symmetric_weakNorm _ ((abs_nonneg _).trans (hC 0)) (realMultiplier_norm_le hw hC)
    (realMultiplier_symmetric hw hC) z

private theorem angular_tube {x z : E} {M r u : ℝ} (hr : |r| ≤ 12)
    (hz : weakNorm (z - r • x) ≤ M * u^5) {T : E →L[ℝ] E} {K : ℝ}
    (hK : 0 ≤ K) (hT : ∀ v, weakNorm (T v) ≤ K * weakNorm v) :
    weakNorm (T z) ≤ K * (M*u^5) + 12 * weakNorm (T x) := by
  calc
    _ = ‖weakHilbert (T (z - r • x)) + r • weakHilbert (T x)‖ := by
      rw [map_sub,map_smul,map_sub,map_smul,sub_add_cancel]
      rfl
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((hT _).trans (mul_le_mul_of_nonneg_left hz hK))
      (by rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hr (weakNorm_nonneg _)))

private theorem angular_initial {f : Amp} (hf : Amplitude f)
    {b H u : ℝ} (hb : 0 < b) (hH : 0 < H) (hu : 0 < u)
    (hFloor : b ≤ normAmp f ^ 2) (hAngle : normAmp f ^ 4 - ‖flux f‖ ^ 2 ≤ H * u^10) :
    ∃ ν, ‖ν‖ = 1 ∧ normAmp (weightAmp (highConeAngle ν) f) ≤ Real.sqrt (H/b) * u^5 := by
  obtain ⟨ν,hν,h⟩ := high_cone_angle_attains_defect hf
  refine ⟨ν,hν,?_⟩
  apply (sq_le_sq₀ (Real.sqrt_nonneg _ : 0 ≤ normAmp (weightAmp (highConeAngle ν) f))
    (show 0 ≤ Real.sqrt (H/b) * u^5 by positivity)).mp
  change normAmp (weightAmp (highConeAngle ν) f) ^ 2 ≤ (Real.sqrt (H/b) * u^5)^2
  rw [← h,mul_pow,Real.sq_sqrt (div_pos hH hb).le,div_mul_eq_mul_div]
  apply (le_div_iff₀ hb).mpr
  have hNonneg : 0 ≤ trialOrderedPhysicalDefect f := by rw [h]; positivity
  calc
    _ ≤ trialOrderedPhysicalDefect f * (normAmp f ^ 2 + ‖flux f‖) :=
      mul_le_mul_of_nonneg_left (hFloor.trans (le_add_of_nonneg_right (norm_nonneg _))) hNonneg
    _ = normAmp f ^ 4 - ‖flux f‖ ^ 2 := by unfold trialOrderedPhysicalDefect; ring
    _ ≤ _ := hAngle.trans_eq (by ring)

private theorem angular_end {ν : Space3} {f : Amp} (hν : ‖ν‖ = 1) (hf : Amplitude f)
    {B u : ℝ} (_hB : 0 < B) (hSize : normAmp f ≤ B)
    (hAngle : normAmp (weightAmp (highConeAngle ν) f) ≤ B * u^5) :
    |normAmp f ^ 4 - ‖flux f‖ ^ 2| ≤ (2*B^4) * u^10 := by
  obtain ⟨_,_,h⟩ := high_cone_angle_attains_defect hf
  have hNonneg : 0 ≤ trialOrderedPhysicalDefect f := by rw [h]; positivity
  have hLe : ‖flux f‖ ≤ normAmp f ^ 2 := sub_nonneg.mp hNonneg
  have hE : normAmp f ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _ : 0 ≤ normAmp f) hSize 2
  have hS : normAmp f ^ 2 + ‖flux f‖ ≤ 2*B^2 := by linarith only [hLe,hE]
  rw [show normAmp f ^ 4 - ‖flux f‖ ^ 2 =
    trialOrderedPhysicalDefect f * (normAmp f ^ 2 + ‖flux f‖) by unfold trialOrderedPhysicalDefect; ring,
    abs_of_nonneg (mul_nonneg hNonneg (by positivity))]
  calc
    _ ≤ (B*u^5)^2 * (2*B^2) := mul_le_mul
      ((high_cone_angle_defect_le hν hf).trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hAngle 2)) hS (by positivity) (by positivity)
    _ = _ := by ring

/-- With the lambda floor and angular cutoff at the centre, both bounds
hold throughout the tube. The constants can depend on the fixed windows
and on the shell, and are uniform in the Taylor degree. -/
theorem high_angular_geometry (c : Constants) (β : ℝ) {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (Z : TrialEinsteinCenterOperators η θ θ' A R)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) {B b H M : ℝ}
    (hB : 0 < B) (hb : 0 < b) (hH : 0 < H) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ {x : Amp} (hx : X 2 x),
      normAmp x ≤ B → b ≤ normAmp (weightAmp θ x) ^ 2 →
      normAmp (weightAmp θ x) ^ 4 - ‖flux (weightAmp θ x)‖ ^ 2 ≤ H * u^10 →
      ∀ {z : Amp} (hz : X 2 z) {r : ℝ}, |r| ≤ 12 →
      weakNorm (trialStrongPoint hz - r • trialStrongPoint hx) ≤ M*u^5 →
        |normAmp (weightAmp θ z) ^ 4 - ‖flux (weightAmp θ z)‖ ^ 2| ≤ D*u^10 ∧
        ∀ N, |trialEinsteinCenterMass Z c N β (trialStrongPoint hz)| ≤ C*u^16 := by
  let K := (M + 12*B) + (2*M + 12*Real.sqrt (H/b))
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨L,hL,hLone⟩ := high_angular_lone R K
  obtain ⟨C,hC,hMass⟩ := high_angular_mass c β Z hθ hθ₁ hθR hθ' hK hL
  refine ⟨C,hC,2*K^4,by positivity,?_⟩
  filter_upwards [hMass.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hMass hu hu₁
  intro x hx hX hFloor hAngle z hz r hr hNear
  have hu' : 0 < u := hu
  let T := realMultiplier hθ (taper_abs hθ₁)
  have hT (v : E) : weakNorm (T v) ≤ weakNorm v := by
    simpa only [one_mul] using angular_mul hθ (taper_abs hθ₁) v
  have hZ : normAmp z ≤ K := by
    have h := angular_tube hr hNear (T := ContinuousLinearMap.id ℝ E)
      zero_le_one (fun v => by simp)
    simp only [ContinuousLinearMap.id_apply,weakNorm_physical,one_mul] at h
    have hPow := mul_le_of_le_one_right hM.le (pow_le_one₀ hu'.le hu₁.le (n := 5))
    exact h.trans (by dsimp only [K]; linarith only [hX,hPow,hM,Real.sqrt_nonneg (H/b)])
  have hF : normAmp (weightAmp θ z) ≤ K := by
    have h := hT (trialStrongPoint hz)
    dsimp only [T] at h
    rw [realMultiplier_physical,weakNorm_physical,weakNorm_physical] at h
    exact h.trans hZ
  have hx' := weighted_X hθ (taper_abs hθ₁) hx
  have hz' := weighted_X hθ (taper_abs hθ₁) hz
  have hValid := (amplitude_norm_of_X hz').1
  obtain ⟨ν,hν,hInitial⟩ := angular_initial (amplitude_norm_of_X hx').1 hb hH hu' hFloor hAngle
  let U := realMultiplier (high_cone_angle_measurable ν) (high_cone_angle_abs_le hν)
  have hU (v : E) : weakNorm ((U.comp T) v) ≤ 2 * weakNorm v :=
    (angular_mul (high_cone_angle_measurable ν) (high_cone_angle_abs_le hν) (T v)).trans (mul_le_mul_of_nonneg_left (hT v) (by norm_num))
  have hTube := angular_tube hr hNear (by norm_num) hU
  simp only [ContinuousLinearMap.comp_apply,U,T,realMultiplier_physical,weakNorm_physical] at hTube
  have hSmall : normAmp (weightAmp (highConeAngle ν) (weightAmp θ z)) ≤ K*u^5 := by
    calc
      _ ≤ _ := hTube
      _ ≤ 2*(M*u^5) + 12*(Real.sqrt (H/b)*u^5) := by gcongr
      _ = (2*M + 12*Real.sqrt (H/b))*u^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hSupp : ∀ᵐ k ∂volume, R < ‖k‖ → (weightAmp θ z) k = 0 := by
    refine .of_forall fun k hk => ?_
    have hOut : k ∉ Metric.closedBall (0 : Space3) R := by
      simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hk
    simp [weightAmp,hθR k hOut]
  exact ⟨angular_end hν hValid hK hF hSmall,
    hMass hz hZ (hLone hν hValid hSupp hu' hu₁.le hF hSmall)⟩

end QG.Scalar.Fields
