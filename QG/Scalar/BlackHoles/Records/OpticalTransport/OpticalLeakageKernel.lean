import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureNormalizedFlow
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalPhaseFamilies

/-! Off-band Fourier matrix elements of the exact half-density pullback. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private normalizedApertureJacobian_fixed from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureNormalizedFlow
open private plateauCut plateauCut_spec from QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture

variable {d : Mesh} {R : ℝ}

private def leakageCut := plateauCut (0.3 : ℝ) 0.6 5.4 5.7

private theorem leakageCut_spec : positivePlateau leakageCut 0.3 0.6 5.4 5.7 :=
  plateauCut_spec (by norm_num) (by norm_num)

/-- The Fourier kernel of the difference of the exact transport and
the identity, in the unit distance coordinate. Compact support comes
from the slit itself. -/
def opticalLeakageKernel (a : Aperture d R) (b p q : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..6,
    (Real.sqrt (normalizedApertureJacobian a (b, x)) : ℂ) *
        cis (p * normalizedApertureFlow a (b, x) - q * x) -
      cis ((p - q) * x)

private theorem opticalLeakageKernel_localize (a : Aperture d R) (hR : 0 < R)
    (b p q : ℝ) :
    opticalLeakageKernel a b p q = ∫ x in (0 : ℝ)..6,
      (leakageCut x : ℂ) * (Real.sqrt (normalizedApertureJacobian a (b, x)) : ℂ) *
          cis (p * normalizedApertureFlow a (b, x) - q * x) -
        (leakageCut x : ℂ) * cis ((p - q) * x) := by
  unfold opticalLeakageKernel
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  by_cases hx : x ∈ Icc (0.6 : ℝ) 5.4
  · rw [leakageCut_spec.2.2.1 x hx, Complex.ofReal_one, one_mul, one_mul]
  · rw [normalizedApertureFlow_fixed a hR b x hx, normalizedApertureJacobian_fixed a hR b x hx,
      Real.sqrt_one, Complex.ofReal_one, one_mul, mul_one, ← sub_mul, sub_self, sub_self]

set_option maxHeartbeats 1200000 in
/-- Each off-diagonal element decreases to arbitrary order in total
absolute frequency as long as the frequency difference is a fixed
positive fraction of that total. The constant is uniform in signed
scaled time on a common neighborhood of zero. -/
theorem opticalLeakageKernel_decay (a : Aperture d R) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ σ > 0, ∃ C ≥ 0, ∀ b : ℝ, |b| ≤ σ → ∀ p q : ℝ,
      0 < |p| + |q| → ε * (|p| + |q|) ≤ |p - q| →
      ‖opticalLeakageKernel a b p q‖ ≤ C / (|p| + |q|) ^ n := by
  obtain ⟨s, hs, hJ⟩ := normalizedApertureJacobian_near_one a hR
    (show 0 < ε / 8 by positivity)
  let O : Set (ℝ × ℝ × ℝ) :=
    {z | |z.1| < s ∧ |z.2.1| < 2 ∧ ε / 2 < |z.2.1 - z.2.2|}
  let K : Set (ℝ × ℝ × ℝ) :=
    {z | |z.1| ≤ s / 2 ∧ (|z.2.1| + |z.2.2| = 1 ∧ ε ≤ |z.2.1 - z.2.2|)}
  have hO : IsOpen O :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt continuous_snd.fst.abs continuous_const).inter
        (isOpen_lt continuous_const (continuous_snd.fst.sub continuous_snd.snd).abs))
  have hKbox : K ⊆ Icc (-(s / 2)) (s / 2) ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    have h₁ : |z.2.1| ≤ 1 := by linarith [hz.2.1, abs_nonneg z.2.2]
    have h₂ : |z.2.2| ≤ 1 := by linarith [hz.2.1, abs_nonneg z.2.1]
    exact ⟨abs_le.mp hz.1, abs_le.mp h₁, abs_le.mp h₂⟩
  have hK : IsCompact K := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset _ hKbox
    exact (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_eq (continuous_snd.fst.abs.add continuous_snd.snd.abs) continuous_const).inter
        (isClosed_le continuous_const (continuous_snd.fst.sub continuous_snd.snd).abs))
  have hKO : K ⊆ O := by
    intro z hz
    exact ⟨lt_of_le_of_lt hz.1 (by linarith), lt_of_le_of_lt (show |z.2.1| ≤ 1 by
      linarith [hz.2.1, abs_nonneg z.2.2]) (by norm_num), lt_of_lt_of_le (by linarith) hz.2.2⟩
  let F := fun z : (ℝ × ℝ × ℝ) × ℝ => normalizedApertureFlow a (z.1.1, z.2)
  let J := fun z : (ℝ × ℝ × ℝ) × ℝ => normalizedApertureJacobian a (z.1.1, z.2)
  let φ := fun z => z.1.2.1 * F z - z.1.2.2 * z.2
  let ψ := fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.2.1 - z.1.2.2) * z.2
  let A := fun z => (leakageCut z.2 : ℂ) * (Real.sqrt (J z) : ℂ)
  let B := fun z : (ℝ × ℝ × ℝ) × ℝ => (leakageCut z.2 : ℂ)
  have hF : ContDiff ℝ ∞ F := (normalizedApertureFlow_contDiff a hR).comp (by fun_prop)
  have hJ' : ContDiff ℝ ∞ J := (normalizedApertureJacobian_contDiff a hR).comp (by fun_prop)
  have hφ : ContDiff ℝ ∞ φ := by dsimp only [φ]; fun_prop
  have hψ : ContDiff ℝ ∞ ψ := by dsimp only [ψ]; fun_prop
  have hA : ContDiff ℝ ∞ A := by
    apply ContDiff.mul
    · exact Complex.ofRealCLM.contDiff.comp
        ((contDiff_infty.mpr leakageCut_spec.1).comp contDiff_snd)
    · exact Complex.ofRealCLM.contDiff.comp
        (hJ'.sqrt fun z => (normalizedApertureJacobian_pos a hR z.1.1 z.2).ne')
  have hB : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp
    ((contDiff_infty.mpr leakageCut_spec.1).comp contDiff_snd)
  have hneφ : ∀ z ∈ O, ∀ x, deriv (fun y => φ (z, y)) x ≠ 0 := by
    intro z hz x
    have hd := ((normalizedApertureFlow_contDiff a hR).comp
      ((contDiff_const (c := z.1)).prodMk contDiff_id)).differentiable (by simp) x
    have hD : HasDerivAt (fun y => F (z, y)) (J (z, x)) x := hd.hasDerivAt
    have he : deriv (fun y => φ (z, y)) x = z.2.1 * J (z, x) - z.2.2 := by
      have hfun : (fun y => φ (z, y)) =
          (fun y => z.2.1 * F (z, y)) - (fun y => z.2.2 * y) := by
        funext y
        rfl
      rw [hfun]
      simpa only [mul_one] using ((hD.const_mul z.2.1).sub
        ((hasDerivAt_id' x).const_mul z.2.2)).deriv
    rw [he]
    intro heq
    have ha : z.2.1 - z.2.2 = - (z.2.1 * (J (z, x) - 1)) := by nlinarith only [heq]
    have hb : |z.2.1| * |J (z, x) - 1| ≤ 2 * (ε / 8) :=
      mul_le_mul hz.2.1.le (hJ _ hz.1.le x) (abs_nonneg _) (by norm_num)
    have hl := hz.2.2
    rw [ha, abs_neg, abs_mul] at hl
    linarith
  have hneψ : ∀ z ∈ O, ∀ x, deriv (fun y => ψ (z, y)) x ≠ 0 := by
    intro z hz x
    have he : deriv (fun y => ψ (z, y)) x = z.2.1 - z.2.2 := by
      simpa only [ψ, mul_one] using ((hasDerivAt_id' x).const_mul (z.2.1 - z.2.2)).deriv
    rw [he, ← abs_ne_zero]
    exact (lt_trans (by positivity) hz.2.2).ne'
  have hsupp (f : Wave) : tsupport (fun x => (leakageCut x : ℂ) * f x) ⊆ Ioo (0 : ℝ) 6 := by
    apply (closure_mono (show Function.support (fun x => (leakageCut x : ℂ) * f x) ⊆
      Function.support leakageCut from fun x hx h => hx (by simp [h]))).trans
    exact leakageCut_spec.2.2.2.trans (Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨C₁, hC₁, hb₁⟩ := optical_phase_family_integral_bound hO hK hKO
    (by norm_num : (0 : ℝ) < 6) hφ.contDiffOn hA.contDiffOn hneφ
    (fun z _ => hsupp _) n
  obtain ⟨C₂, hC₂, hb₂⟩ := optical_phase_family_integral_bound hO hK hKO
    (by norm_num : (0 : ℝ) < 6) hψ.contDiffOn hB.contDiffOn hneψ
    (fun z _ => by simpa only [mul_one] using hsupp (fun _ => 1)) n
  refine ⟨s / 2, by positivity, C₁ + C₂, add_nonneg hC₁ hC₂, fun b hb p q hk hpq => ?_⟩
  let k := |p| + |q|
  have hk0 : k ≠ 0 := ne_of_gt hk
  let z : ℝ × ℝ × ℝ := (b, p / k, q / k)
  have hz : z ∈ K := by
    refine ⟨hb, ?_, ?_⟩
    · change |p / k| + |q / k| = 1
      rw [abs_div, abs_div, abs_of_pos hk, ← add_div, div_self hk.ne']
    · change ε ≤ |p / k - q / k|
      rw [← sub_div, abs_div, abs_of_pos hk]
      exact (le_div_iff₀ hk).mpr hpq
  have heφ (x : ℝ) : k * φ (z, x) = p * F (z, x) - q * x := by
    dsimp only [φ, z]
    field_simp [hk0]
  have heψ (x : ℝ) : k * ψ (z, x) = (p - q) * x := by
    dsimp only [ψ, z]
    field_simp [hk0]
  have h₁ := hb₁ z hz k hk
  have h₂ := hb₂ z hz k hk
  simp only [heφ, heψ, A, B, F, J, z] at h₁ h₂
  have hcis : Continuous cis :=
    ((continuous_const (y := Complex.I)).mul Complex.continuous_ofReal).cexp
  have hleft : Continuous (fun x => A (z, x) * cis (k * φ (z, x))) :=
    (hA.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hcis.comp (continuous_const.mul (hφ.continuous.comp (continuous_const.prodMk continuous_id))))
  have hright : Continuous (fun x => B (z, x) * cis (k * ψ (z, x))) :=
    (hB.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hcis.comp (continuous_const.mul (hψ.continuous.comp (continuous_const.prodMk continuous_id))))
  simp only [heφ, heψ, A, B, F, J, z] at hleft hright
  rw [opticalLeakageKernel_localize a hR,
    intervalIntegral.integral_sub (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _), add_div]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

end QG.Scalar.Records
