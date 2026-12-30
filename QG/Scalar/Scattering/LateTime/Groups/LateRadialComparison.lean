import QG.Scalar.Scattering.LateTime.Groups.LateRadialLinear
import QG.Scalar.Scattering.LateTime.Groups.LateRadialTail
import QG.Scalar.Scattering.LateTime.Groups.LateRadialPlane

/-! A principal value with rapidly oscillating input agrees, to an error
uniform in the band width, with multiplication by the Fourier symbol at
the local frequency. Both possible signs of the date are included. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private theorem late_arm_integrable (ϑ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (h x t : ℝ) {f : ℝ → ℂ} {φ : ℝ → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) :
    IntervalIntegrable (fun r : ℝ => (ϑ.value r / (Real.pi * r) : ℝ) •
      (cis (t * φ (x + h*r)) * f (x + h*r))) volume δ 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hδ₁]
  have hp (r : ℝ) (hr : r ∈ Icc δ 1) : Real.pi * r ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (hδ.trans_le hr.1).ne'
  refine ((ϑ.smooth 0).continuous.continuousOn.div
    (continuous_const.mul continuous_id).continuousOn hp).smul ?_
  apply Continuous.continuousOn
  unfold cis
  fun_prop

private theorem late_affine {x M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    {ψ : ℝ → ℝ} {z : ℂ} (hz : ‖z‖ ≤ M) (A B : ℝ) (hp : 1 ≤ L * |B|)
    (hψ : ∀ y, ψ y = A + B * (y-x)) :
    ∀ y ∈ Icc (x-1) (x+1), ‖z‖ ≤ M ∧ ‖deriv (fun _ : ℝ => z) y‖ ≤ M ∧
      1 ≤ L * |deriv ψ y| ∧ |deriv (deriv ψ) y| ≤ L := by
  have hψ' : deriv ψ = fun _ => B := by
    rw [funext hψ]
    funext y
    simpa only [mul_one] using
      ((((hasDerivAt_id' y).sub_const x).const_mul B).const_add A).deriv
  intro y _
  rw [hψ',deriv_const,deriv_const,norm_zero,abs_zero]
  exact ⟨hz,hM,hp,hL⟩

private theorem late_outer_sub {δ K M L N : ℝ} {F G H : ℝ → ℂ}
    (hiF : IntervalIntegrable F volume δ 1) (hiG : IntervalIntegrable G volume δ 1)
    (hsub : ∀ r, H r = F r - G r)
    (hF : ‖∫ r in δ..1, F r‖ ≤ 12 * K * M * L^3 / N)
    (hG : ‖∫ r in δ..1, G r‖ ≤ 12 * K * M * L^3 / N) :
    IntervalIntegrable H volume δ 1 ∧ ‖∫ r in δ..1, H r‖ ≤ 24 * K * M * L^3 / N := by
  rw [funext hsub]
  refine ⟨hiF.sub hiG,?_⟩
  rw [intervalIntegral.integral_sub hiF hiG]
  exact ((norm_sub_le _ _).trans (add_le_add hF hG)).trans_eq (by ring)

set_option maxHeartbeats 320000 in
private theorem late_radial_outer (ϑ : Cutoff) {x M L K h t N : ℝ}
    (hM : 0 ≤ M) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hh : h ≠ 0) (hh₁ : |h| ≤ 1) (hN : 1 ≤ N) (ht' : t ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (he : δ < 1 → |t| * |h| * δ = N)
    {f : ℝ → ℂ} {φ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hb : ∀ y ∈ Icc (x-1) (x+1), ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M ∧
      1 ≤ L * |deriv φ y| ∧ |deriv (deriv φ) y| ≤ L) :
    let F := fun y => cis (t * φ y) * f y
    let G := fun y => cis (t * (φ x + deriv φ x * (y-x))) * f x
    let H := fun r : ℝ => (ϑ.value r / (Real.pi * r) : ℝ) •
      (F (x + h*r) - G (x + h*r))
    IntervalIntegrable H volume δ 1 ∧
      ‖∫ r in δ..1, H r‖ ≤ 24 * K * M * L^3 / N := by
  intro F G H
  have hL₀ := zero_le_one.trans hL
  let ψ (y : ℝ) := φ x + deriv φ x * (y-x)
  have hψ : ContDiff ℝ 2 ψ := by unfold ψ; fun_prop
  have hx := hb x ⟨by linarith,by linarith⟩
  let g := fun _ : ℝ => f x
  have hg : ContDiff ℝ 1 g := contDiff_const
  have hbg := late_affine (x := x) (ψ := ψ) hM hL₀ hx.1 (φ x) (deriv φ x) hx.2.2.1
    (fun _ => rfl)
  rcases eq_or_lt_of_le hδ₁ with heq | hlt
  · rw [heq,intervalIntegral.integral_same,norm_zero]
    exact ⟨IntervalIntegrable.refl,by positivity⟩
  have hF := late_radial_tail ϑ (x := x) hδ hδ₁ hM hL hK hh hh₁ ht' hf hφ hc hb
  have hG := late_radial_tail ϑ (x := x) hδ hδ₁ hM hL hK hh hh₁ ht' hg hψ hc hbg
  rw [he hlt] at hF hG
  exact late_outer_sub
    (late_arm_integrable ϑ hδ hδ₁ h x t hf.continuous hφ.continuous)
    (late_arm_integrable ϑ hδ hδ₁ h x t hg.continuous hψ.continuous)
    (fun r => smul_sub (ϑ.value r / (Real.pi * r) : ℝ) (F (x+h*r)) (G (x+h*r))) hF hG

private theorem late_radial_arm (ϑ : Cutoff) {x M L K h t N : ℝ}
    (hM : 0 ≤ M) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hh : h ≠ 0) (hh₁ : |h| ≤ 1) (hN : 1 ≤ N) (ht : N^3 ≤ |t|)
    {f : ℝ → ℂ} {φ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hb : ∀ y ∈ Icc (x-1) (x+1), ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M ∧
      1 ≤ L * |deriv φ y| ∧ |deriv (deriv φ) y| ≤ L) :
    let F := fun y => cis (t * φ y) * f y
    let G := fun y => cis (t * (φ x + deriv φ x * (y-x))) * f x
    let H := fun r : ℝ => (ϑ.value r / (Real.pi * r) : ℝ) •
      (F (x + h*r) - G (x + h*r))
    IntervalIntegrable H volume 0 1 ∧
      ‖∫ r in (0 : ℝ)..1, H r‖ ≤ 26 * K * M * L^3 / N := by
  intro F G H
  have hL₀ := zero_le_one.trans hL
  have hN₀ := one_pos.trans_le hN
  have ht₀ := (pow_pos hN₀ _).trans_le ht
  have hth := mul_pos ht₀ (abs_pos.mpr hh)
  let δ := min 1 (N/(|t| * |h|))
  have hδ : 0 < δ := lt_min one_pos (div_pos hN₀ hth)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hlen : |t| * |h| * δ ≤ N := (le_div_iff₀' hth).mp (min_le_right _ _)
  obtain ⟨hi,hnear⟩ := late_radial_center ϑ (x := x) (h := h) (t := t) (N := N) hδ hδ₁ hM hL hK hh₁ hN ht hlen hf hφ hc hb
  have he (hlt : δ < 1) : |t| * |h| * δ = N := by
    have hle : N/(|t| * |h|) ≤ 1 := le_of_not_ge fun h => hlt.ne (min_eq_left h)
    unfold δ
    rw [min_eq_right hle, mul_div_cancel₀ _ hth.ne']
  obtain ⟨hi',htail⟩ := late_radial_outer ϑ (x := x) hM hL hK hh hh₁ hN (abs_pos.mp ht₀)
    hδ hδ₁ he hf hφ hc hb
  change IntervalIntegrable H volume δ 1 at hi'
  change IntervalIntegrable H volume 0 δ at hi
  refine ⟨hi.trans hi',?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi']
  refine ((norm_add_le _ _).trans (add_le_add hnear htail)).trans ?_
  have hL₃ : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have hp : 1 + L ≤ 2 * L^3 := by linarith
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hN₀.le
  calc
    _ ≤ K*M*(2*L^3) + 24*K*M*L^3 := by gcongr
    _ = _ := by ring

/-- The parameter N may be chosen before the width w. In particular this
keeps the multiplier on arbitrarily narrow forward quartic bands. -/
theorem late_radial_comparison (ϑ : Cutoff) {x M L K w t N : ℝ}
    (hM : 0 ≤ M) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hw : 0 < w) (hw₁ : w ≤ 1) (hN : 1 ≤ N) (ht : N^3 ≤ |t|)
    {f : ℝ → ℂ} {φ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hb : ∀ y ∈ Icc (x-1) (x+1), ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M ∧
      1 ≤ L * |deriv φ y| ∧ |deriv (deriv φ) y| ≤ L) :
    let F := fun y => cis (t * φ y) * f y
    ‖(∫ r in (0 : ℝ)..1, (ϑ.value r / (Real.pi * r) : ℝ) •
        (F (x - w*r) - F (x + w*r))) -
      radialMultiplier ϑ w (t * deriv φ x / (2*Real.pi)) * F x‖ ≤ 52 * K * M * L^3 / N := by
  intro F
  let G := fun y => cis (t * (φ x + deriv φ x * (y-x))) * f x
  let A := fun (h r : ℝ) => (ϑ.value r / (Real.pi * r) : ℝ) •
    (F (x + h*r) - G (x + h*r))
  let B := fun (f : ℝ → ℂ) (r : ℝ) => (ϑ.value r / (Real.pi * r) : ℝ) •
    (f (x - w*r) - f (x + w*r))
  have h (h : ℝ) (hh : h ≠ 0) (hh₁ : |h| ≤ 1) :
      IntervalIntegrable (A h) volume 0 1 ∧
      ‖∫ r in (0 : ℝ)..1, A h r‖ ≤ 26 * K * M * L^3 / N :=
    late_radial_arm ϑ hM hL hK hh hh₁ hN ht hf hφ hc hb
  obtain ⟨hi₁,h₁⟩ := h (-w) (neg_ne_zero.mpr hw.ne') (by rwa [abs_neg,abs_of_pos hw])
  obtain ⟨hi₂,h₂⟩ := h w hw.ne' (by rwa [abs_of_pos hw])
  have hg : IntervalIntegrable (B G) volume 0 1 ∧
      (∫ r in (0 : ℝ)..1, B G r) =
        radialMultiplier ϑ w (t * deriv φ x / (2*Real.pi)) * F x :=
    late_radial_plane ϑ w x (φ x) (deriv φ x) t (f x)
  have he : B F = fun r => A (-w) r - A w r + B G r := by
    funext r
    dsimp only [A,B]
    rw [neg_mul,← sub_eq_add_neg,← smul_sub,← smul_add]
    congr 1
    abel
  change ‖(∫ r in (0 : ℝ)..1, B F r) - _‖ ≤ _
  rw [← hg.2, he, intervalIntegral.integral_add (hi₁.sub hi₂) hg.1,
    intervalIntegral.integral_sub hi₁ hi₂, add_sub_cancel_right]
  exact ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end QG.Scalar.Scattering
