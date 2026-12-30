import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchInfraEstimate
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

/-! One and two inverse-energy weights on the physical normalized launch. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Filter MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

open private fourierFactor from QG.Boson.Labels.Fourier
open private launch_infra_fourier_bound launch_infra_component
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchInfraEstimate
open private integral_sq from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem launch_norm_toAmp_sq (C : Constants) (z : Amp) (k : Space3) (d : Component) :
    ‖toAmp C z k d‖^2 = (C.hbar * ‖k‖)⁻¹ * ‖z k d‖^2 := by
  simp only [toAmp, weightedAmp, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inv_pow, Real.sq_sqrt (mul_nonneg C.quantum.le (norm_nonneg k))]

private theorem launch_norm_twice_sq (C : Constants) (z : Amp) (k : Space3) (d : Component) :
    ‖toAmp C (toAmp C z) k d‖^2 = C.hbar⁻¹ ^ 2 * (‖k‖⁻¹ ^ 2 * ‖z k d‖^2) := by
  rw [launch_norm_toAmp_sq, launch_norm_toAmp_sq, mul_inv]
  ring

private theorem launch_toAmp_screen (C : Constants) {z : Amp} {k : Space3} (h : Screen k (z k)) :
    Screen k (toAmp C z k) :=
  screen_smul (((Real.sqrt (C.hbar * ‖k‖))⁻¹ : ℝ) : ℂ) h

private theorem launch_toAmp_meas (C : Constants) {z : Amp} (d : Component)
    (h : AEStronglyMeasurable (fun k => z k d) volume) :
    AEStronglyMeasurable (fun k => toAmp C z k d) volume := by
  have hW : Measurable (fun k : Space3 => (Real.sqrt (C.hbar * ‖k‖))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul continuous_norm.measurable)).inv
  exact hW.aestronglyMeasurable.smul h

private theorem launch_toAmp_pair (C : Constants) (z : Amp) :
    pairAmp (toAmp C z) (toAmp C z) = pairAmp z (toAmp C (toAmp C z)) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun d _ => ?_
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- Compact support and the exterior spectrum bound give both inverse-energy
estimates on the actual normalized launch. -/
theorem pilotGrazingLaunchInfra (C : Constants) (D : Set Space3) (hD : IsCompact D)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    ∃ R ≥ (1:ℝ), ∀ l ≥ (1:ℝ), ∀ (p : Space3), c ≤ ‖p‖ →
    ∀ (g : Axis × Axis → 𝓢(Space3, ℂ)),
      (∀ d x, x ∉ D → g d x = 0) →
      (∑ i, ∑ j, ∫ x, ‖g (i,j) x‖^2) = 1 →
    ∀ z : Amp, (∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k) →
      SmoothEnergy z → Amplitude z → normAmp z = 1 →
      (∀ d, (∫ u in {u : Space3 | c/2*l^2 ≤ ‖u-l^2 • p‖}, ‖z u d‖^2) ≤ (T*(l⁻¹)^6)^2) →
      AmpCore C z ∧ normAmp (toAmp C z) ≤ R*l⁻¹ ∧
        Amplitude (toAmp C (toAmp C z)) ∧ normAmp (toAmp C (toAmp C z)) ≤ R*(l⁻¹)^2 := by
  let B := ‖(fourierFactor : ℂ)‖ * Real.sqrt (volume.real D)
  let A := B^2*(4*Real.pi)+T^2+(c/2)⁻¹ ^ 2
  let N := (Fintype.card Component : ℝ) * (C.hbar⁻¹ ^ 2 * A)
  have hN : 0 ≤ N := by dsimp [N, A]; positivity
  let R := 1+N
  have hR : 1 ≤ R := le_add_of_nonneg_right hN
  have hN₂ : N ≤ R^2 := by dsimp [R]; nlinarith only [sq_nonneg N, hN]
  have hR₂ : R ≤ R^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (zero_le_one.trans hR)]
  refine ⟨R, hR, fun l hl p hp g hg hMass z hz hs hAmp hNorm hTail => ?_⟩
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hB₀ : 0 ≤ B := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hBox (i j : Axis) : (∫ x, ‖g (i,j) x‖^2) ≤ 1 := by
    have hNonneg (u v : Axis) : 0 ≤ ∫ x : Space3, ‖g (u,v) x‖^2 :=
      integral_nonneg fun _ => sq_nonneg _
    calc
      _ ≤ ∑ v : Axis, ∫ x, ‖g (i,v) x‖^2 :=
        Finset.single_le_sum (fun v _ => hNonneg i v) (Finset.mem_univ j)
      _ ≤ ∑ u : Axis, ∑ v : Axis, ∫ x, ‖g (u,v) x‖^2 :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg (fun v _ => hNonneg u v)) (Finset.mem_univ i)
      _ = _ := hMass
  have hBound (d : Component) (k : Space3) : ‖z k d‖ ≤ B := by
    rcases d with ⟨i,j⟩ | ⟨⟩
    · change ‖z k (tt i j)‖ ≤ _
      rw [(hz k).2 i j]
      exact launch_infra_fourier_bound D hD (g (i,j)) (hg (i,j)) (hBox i j) k
    · change ‖z k sc‖ ≤ _
      rwa [(hz k).1, norm_zero]
  have hInt (d : Component) := launch_infra_component hc hl p hp (fun k => z k d) (hAmp.1 d)
    (by simpa only [hNorm, one_pow] using component_sq_le d hAmp) (hBound d) (hTail d)
  let z₁ := toAmp C z
  let z₂ := toAmp C z₁
  have hInt₂ (d : Component) : Integrable (fun k => ‖z₂ k d‖^2) := by
    simp_rw [z₂, z₁, launch_norm_twice_sq]
    exact (hInt d).1.const_mul _
  have h₂ : Amplitude z₂ := by
    refine ⟨fun d => ?_, hAmp.2.mono fun _ hk => launch_toAmp_screen C (launch_toAmp_screen C hk)⟩
    have hm := launch_toAmp_meas C d (launch_toAmp_meas C d ((hAmp.1 d).aestronglyMeasurable))
    exact (memLp_two_iff_integrable_sq_norm hm).2 (hInt₂ d)
  have h₁ : Amplitude z₁ := by
    refine ⟨fun d => ?_, hAmp.2.mono fun _ hk => launch_toAmp_screen C hk⟩
    have hm := launch_toAmp_meas C d ((hAmp.1 d).aestronglyMeasurable)
    apply (memLp_two_iff_integrable_sq_norm hm).2
    have hMajor := ((hAmp.1 d).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).fun_add (hInt₂ d)
    refine hMajor.mono' (hm.norm.pow 2) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [z₂, z₁]
    rw [launch_norm_toAmp_sq, launch_norm_toAmp_sq, launch_norm_toAmp_sq]
    let t := (C.hbar * ‖k‖)⁻¹
    have ht : t ≤ 1+t^2 := by nlinarith only [sq_nonneg (t-1)]
    calc
      t * ‖z k d‖^2 ≤ (1+t^2) * ‖z k d‖^2 :=
        mul_le_mul_of_nonneg_right ht (sq_nonneg _)
      _ = _ := by dsimp only [t]; ring
  have h₂sq : normAmp z₂ ^ 2 ≤ N*(l⁻¹)^4 := by
    rw [← integral_sq h₂]
    unfold ScalarModel.sq
    rw [integral_finsetSum _ (fun d _ => hInt₂ d)]
    have hBound₂ (d : Component) :
        (∫ k, ‖z₂ k d‖^2) ≤ (C.hbar⁻¹ ^ 2 * A)*(l⁻¹)^4 := by
      simp_rw [z₂, z₁, launch_norm_twice_sq]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hInt d).2 (sq_nonneg _)
    calc
      _ ≤ ∑ _ : Component, (C.hbar⁻¹ ^ 2 * A)*(l⁻¹)^4 := Finset.sum_le_sum fun d _ => hBound₂ d
      _ = _ := by simp [N, nsmul_eq_mul, mul_assoc]
  have h₂norm : normAmp z₂ ≤ R*(l⁻¹)^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    calc
      _ ≤ N*(l⁻¹)^4 := h₂sq
      _ ≤ R^2*(l⁻¹)^4 := mul_le_mul_of_nonneg_right hN₂ (by positivity)
      _ = _ := by ring
  have h₁sq : normAmp z₁ ^ 2 ≤ normAmp z₂ := by
    calc
      _ = ‖pairAmp z₁ z₁‖ := by
        rw [pair_norm_sq h₁, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ normAmp z₁ from Real.sqrt_nonneg _)]
      _ = ‖pairAmp z z₂‖ := congrArg norm (launch_toAmp_pair C z)
      _ ≤ _ := by simpa only [hNorm, one_mul] using pair_bound hAmp h₂
  refine ⟨⟨hs, h₁⟩, ?_, h₂, h₂norm⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ normAmp z₂ := h₁sq
    _ ≤ R*(l⁻¹)^2 := h₂norm
    _ ≤ R^2*(l⁻¹)^2 := mul_le_mul_of_nonneg_right hR₂ (sq_nonneg _)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
