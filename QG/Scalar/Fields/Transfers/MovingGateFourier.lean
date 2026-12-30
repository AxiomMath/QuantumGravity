import QG.Spectral.Translations
import QG.Spectral.Displacement
import Mathlib.MeasureTheory.Integral.Prod

/-! Fourier synthesis of a bounded gate on a spectral carrier and propagation
of its graph bound from the corresponding phases. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert}

private theorem spectral_wave_continuous (A : Spectrum H) {q : ℝ → ℝ} (hq : Measurable q)
    (v : H.E) : Continuous (fun s : ℝ => A.bounded (wave s ∘ q) v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine boundedTendsto A (fun s => ⟨(waveBB s).1.comp hq, 1, fun e => (waveNorm s (q e)).le⟩)
    ⟨(waveBB t).1.comp hq, 1, fun e => (waveNorm t (q e)).le⟩ v (C := 1)
    (.of_forall fun s => ae_of_all _ fun e => (waveNorm s (q e)).le) ?_
  refine ae_of_all _ fun e => (show Continuous (fun s => wave s (q e)) from ?_).tendsto t
  unfold wave
  fun_prop

/-- A Fourier integral of scalar multipliers acts by the corresponding
Bochner integral on every vector in the original Hilbert space. -/
theorem moving_spectral_fourier_integral {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] (A : Spectrum H) {q : ℝ → ℝ} (hq : Measurable q)
    {τ : Y → ℝ} (hτ : Measurable τ)
    {b : Y → ℂ} (hb : Integrable b ν) {χ : ℝ → ℂ}
    (hχ : IsBoundedBorel (χ ∘ q)) (hFourier : ∀ e, χ e = ∫ t, b t * wave (τ t) e ∂ν)
    (v : H.E) :
    A.bounded (χ ∘ q) v = ∫ t, b t • A.bounded (wave (τ t) ∘ q) v ∂ν := by
  let V (t : Y) := A.bounded (wave (τ t) ∘ q)
  have hV (t : Y) : IsBoundedBorel (wave (τ t) ∘ q) :=
    ⟨(waveBB (τ t)).1.comp hq, 1, fun e => (waveNorm (τ t) (q e)).le⟩
  have hn (t : Y) (w : H.E) : ‖V t w‖ ≤ ‖w‖ := by
    have h := (V t).le_opNorm w
    exact h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (boundedNorm A (hV t) zero_le_one
        (fun e => (waveNorm (τ t) (q e)).le)) (norm_nonneg w))
  have hI (w : H.E) : Integrable (fun t => b t • V t w) ν := by
    apply (hb.norm.mul_const ‖w‖).mono'
      (hb.aestronglyMeasurable.smul ((spectral_wave_continuous A hq w).stronglyMeasurable.comp_measurable hτ).aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      change ‖b t • V t w‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hn t w) (norm_nonneg _)
  let W : H.E →ₗ[ℂ] H.E :=
    { toFun := fun w => ∫ t, b t • V t w ∂ν
      map_add' := by intro u w; simp only [map_add, smul_add, integral_add (hI u) (hI w)]
      map_smul' := by
        intro c w
        simp only [map_smul, RingHom.id_apply, smul_comm (b _) c, integral_smul] }
  have hW (w : H.E) : ‖W w‖ ≤ (∫ t, ‖b t‖ ∂ν) * ‖w‖ := by
    calc
      _ ≤ ∫ t, ‖b t • V t w‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖b t‖ * ‖w‖ ∂ν := integral_mono_ae (hI w).norm (hb.norm.mul_const _)
        (ae_of_all _ fun t => by
          change ‖b t • V t w‖ ≤ _
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hn t w) (norm_nonneg _))
      _ = _ := integral_mul_const _ _
  let T : Op H := W.mkContinuous (∫ t, ‖b t‖ ∂ν) hW
  have hEq : A.bounded (χ ∘ q) = T := by
    apply operatorDiag
    intro w
    let μ := A.law w
    let : IsFiniteMeasure μ := A.finite w
    rw [boundedDiag A hχ]
    change (∫ e, χ (q e) ∂μ) = ⟪w, ∫ t, b t • V t w ∂ν⟫_ℂ
    rw [← integral_inner (hI w)]
    simp only [hFourier]
    have hi :
        Integrable (fun p : Y × ℝ => b p.1 * wave (τ p.1) (q p.2)) (ν.prod μ) := by
      apply (hb.comp_fst μ).norm.mono'
      · apply (hb.aestronglyMeasurable.comp_fst).mul
        apply Measurable.aestronglyMeasurable
        unfold wave
        exact Complex.measurable_exp.comp
          (((hτ.comp measurable_fst).mul (hq.comp measurable_snd)).complex_ofReal.const_mul _)
      · exact ae_of_all _ fun p => by simp [waveNorm]
    rw [← integral_integral_swap hi]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      change (∫ e, b t * wave (τ t) (q e) ∂μ) = ⟪w, b t • V t w⟫_ℂ
      rw [inner_smul_right, integral_const_mul]
      change _ = b t * ⟪w, A.bounded (wave (τ t) ∘ q) w⟫_ℂ
      rw [boundedDiag A (hV t)]
      rfl
  exact DFunLike.congr_fun hEq v

/-- A bounded Fourier multiplier inherits a common polynomial graph estimate
from its phases. The synthesis takes place on the original carrier. -/
theorem moving_spectral_fourier_weight_graph {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] (A E : Spectrum H) (hE : E.nonnegative)
    (D : Unitary H H) {m : ℝ} (hm : 0 ≤ m) {q : ℝ → ℝ} (hq : Measurable q)
    {τ : Y → ℝ} (hτ : Measurable τ)
    {b : Y → ℂ} (hb : Integrable b ν) {χ : ℝ → ℂ}
    (hχ : IsBoundedBorel (χ ∘ q)) (hFourier : ∀ e, χ e = ∫ t, b t * wave (τ t) e ∂ν)
    {v : H.E} {M : Y → ℝ} (hM : Integrable (fun t => ‖b t‖ * M t) ν)
    (hPhase : ∀ t, E.graphBound m (D.symm (A.bounded (wave (τ t) ∘ q) (D v))) (M t)) :
    E.graphBound m (D.symm (A.bounded (χ ∘ q) (D v))) (∫ t, ‖b t‖ * M t ∂ν) := by
  let U (t : Y) := D.symm (A.bounded (wave (τ t) ∘ q) (D v))
  let F (t : Y) := b t • U t
  have hU : StronglyMeasurable U :=
    (D.symm.continuous.comp (spectral_wave_continuous A hq (D v))).stronglyMeasurable.comp_measurable hτ
  have hF : Integrable F ν := by
    apply (hb.norm.mul_const ‖v‖).mono' (hb.aestronglyMeasurable.smul hU.aestronglyMeasurable)
    refine ae_of_all _ fun t => ?_
    change ‖b t • U t‖ ≤ _
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hV : IsBoundedBorel (wave (τ t) ∘ q) :=
      ⟨(waveBB (τ t)).1.comp hq, 1, fun e => (waveNorm (τ t) (q e)).le⟩
    have h := (A.bounded (wave (τ t) ∘ q)).le_opNorm (D v)
    rw [D.norm_map] at h
    change ‖D.symm (A.bounded (wave (τ t) ∘ q) (D v))‖ ≤ _
    rw [D.symm.norm_map]
    exact h.trans (by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right
        (boundedNorm A hV zero_le_one (fun e => (waveNorm (τ t) (q e)).le)) (norm_nonneg v)))
  have hIntegral : D.symm (A.bounded (χ ∘ q) (D v)) = ∫ t, F t ∂ν := by
    let T' := ((unitaryOp D.symm).restrictScalars ℝ)
    have hi : Integrable (fun t => b t • A.bounded (wave (τ t) ∘ q) (D v)) ν := by
      have hi' := ((unitaryOp D).restrictScalars ℝ).integrable_comp hF
      change Integrable (fun t => D (b t • U t)) ν at hi'
      simpa only [U, map_smul, LinearIsometryEquiv.apply_symm_apply] using hi'
    rw [moving_spectral_fourier_integral A hq hτ hb hχ hFourier]
    change T' (∫ t, b t • A.bounded (wave (τ t) ∘ q) (D v) ∂ν) = _
    rw [← T'.integral_comp_comm hi]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      change D.symm (b t • A.bounded (wave (τ t) ∘ q) (D v)) = _
      rw [map_smul]
  apply graphBound_of_displacementPowerCuts E hE hm
  intro n _
  let K := displacementPowerCut E m n
  change ‖K (D.symm (A.bounded (χ ∘ q) (D v)))‖ ≤ _
  rw [hIntegral]
  change ‖(K.restrictScalars ℝ) (∫ t, F t ∂ν)‖ ≤ _
  rw [← (K.restrictScalars ℝ).integral_comp_comm hF]
  change ‖∫ t, K (F t) ∂ν‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  have hKF : Integrable (fun t => K (F t)) ν := (K.restrictScalars ℝ).integrable_comp hF
  apply integral_mono_ae hKF.norm hM
  exact ae_of_all _ fun t => by
    obtain ⟨u,hu,huN⟩ := hPhase t
    change ‖K (b t • U t)‖ ≤ _
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((displacementPowerCut_norm_le E hE hm n hu).trans huN) (norm_nonneg _)

/-- Fourier synthesis with the multiplier and graph from the same
spectral resolution. -/
theorem moving_spectral_fourier_graph {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] (A : Spectrum H) (hA : A.nonnegative)
    (D : Unitary H H) {m : ℝ} (hm : 0 ≤ m) {q : ℝ → ℝ} (hq : Measurable q)
    {τ : Y → ℝ} (hτ : Measurable τ)
    {b : Y → ℂ} (hb : Integrable b ν) {χ : ℝ → ℂ}
    (hχ : IsBoundedBorel (χ ∘ q)) (hFourier : ∀ e, χ e = ∫ t, b t * wave (τ t) e ∂ν)
    {v : H.E} {M : Y → ℝ} (hM : Integrable (fun t => ‖b t‖ * M t) ν)
    (hPhase : ∀ t, A.graphBound m (D.symm (A.bounded (wave (τ t) ∘ q) (D v))) (M t)) :
    A.graphBound m (D.symm (A.bounded (χ ∘ q) (D v))) (∫ t, ‖b t‖ * M t ∂ν) :=
  moving_spectral_fourier_weight_graph A A hA D hm hq hτ hb hχ hFourier hM hPhase

end QG.Scalar.Fields
