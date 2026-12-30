import QG.Scalar.Fields.Reconstruction.WaveSmoothSystem
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent
import Mathlib.Analysis.Calculus.MeanValue

/-! Real compactly supported smooth spacetime coefficients as time-continuous
Lebesgue L∞ multipliers, with their exact spatial derivatives. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel

private theorem jet4_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) (w : List Index) :
    ContDiff ℝ ∞ (jet4 f w) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem jet4_compact {f : Function4} (hf : HasCompactSupport f) (w : List Index) :
    HasCompactSupport (jet4 f w) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.fderiv_apply ℝ (unit4 j)

private theorem waveCoefficient_norm_of_bound {v : WaveCoefficient} {D : ℝ≥0}
    (h : ∀ᵐ x ∂volume, ‖v x‖ ≤ D) : ‖v‖ ≤ D := by
  rw [Lp.norm_def]
  have hv : eLpNorm v ∞ volume ≤ (D : ℝ≥0∞) := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
    exact eLpNormEssSup_le_of_ae_nnnorm_bound (h.mono (fun _ hx => by exact_mod_cast hx))
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top v) ENNReal.coe_ne_top).mpr hv

private theorem compact_waveCoeff_bounds {f : Function4} (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) :
    ∃ C D : ℝ≥0, (∀ p, ‖f p‖ ≤ C) ∧ LipschitzWith D f := by
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hK
  obtain ⟨D, hD⟩ := (hf.fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
    (hK.fderiv (𝕜 := ℝ))
  refine ⟨C.toNNReal, D.toNNReal, fun p => (hC p).trans C.le_coe_toNNReal, ?_⟩
  exact lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) fun p =>
    by exact_mod_cast (hD p).trans D.le_coe_toNNReal

/-- Real smooth compact spacetime coefficients supply every multiplier
and its true coordinate derivatives in the wave solve. -/
def WaveSmoothMultiplier.ofCompact (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) : WaveSmoothMultiplier := by
  let point (w : List Axis) := jet4 f (w.map Fin.succ)
  have hb (w : List Axis) :
      ∃ C D : ℝ≥0, (∀ p, ‖point w p‖ ≤ C) ∧ LipschitzWith D (point w) :=
    compact_waveCoeff_bounds (jet4_smooth hf _) (jet4_compact hK _)
  choose C D hC hD using hb
  have hcts (w : List Axis) (t : ℝ) : ContDiff ℝ ∞ (fun x : Space3 => point w (t,x)) :=
    (jet4_smooth hf _).comp (contDiff_const.prodMk contDiff_id)
  have hLp (w : List Axis) (t : ℝ) : MemLp (fun x => (point w (t,x) : ℂ)) ∞ volume :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp (hcts w t).continuous).aestronglyMeasurable
      (C w) (Eventually.of_forall fun x => by simpa only [Complex.norm_real] using hC w (t,x))
  let lp (w : List Axis) (t : ℝ) := (hLp w t).toLp _
  have he (w : List Axis) (t : ℝ) : ⇑(lp w t) =ᵐ[volume] fun x => (point w (t,x) : ℂ) :=
    (hLp w t).coeFn_toLp
  refine {
    point := fun w t x => point w (t,x)
    lp := lp
    repr := he
    smooth := fun w t => (hcts w t).of_le (by simp)
    spatialDerivative := ?_
    time := ?_
    bound := ?_ }
  · intro w t j x
    change partialD (fun r => point w (t,r)) j x = d4 (point w) j.succ (t,x)
    exact (QG.Scalar.Geometry.ADM.d4_space ((jet4_smooth hf _).differentiable (by simp) (t,x)) j).symm
  · intro w
    apply LipschitzWith.continuous (K := D w)
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm]
    apply waveCoefficient_norm_of_bound (D := D w * ⟨dist s t, dist_nonneg⟩)
    filter_upwards [Lp.coeFn_sub (lp w s) (lp w t), he w s, he w t] with x hsub hs ht
    rw [hsub]
    change ‖lp w s x - lp w t x‖ ≤ _
    rw [hs, ht, ← Complex.ofReal_sub, Complex.norm_real]
    change ‖point w (s,x) - point w (t,x)‖ ≤ (D w : ℝ) * dist s t
    calc
      _ = dist (point w (s,x)) (point w (t,x)) := (dist_eq_norm _ _).symm
      _ ≤ (D w : ℝ) * dist (s,x) (t,x) := (hD w).dist_le_mul _ _
      _ = _ := by simp [Prod.dist_eq]
  · intro w
    refine ⟨C w, fun t => waveCoefficient_norm_of_bound ?_, fun t x => hC w (t,x)⟩
    filter_upwards [he w t] with x hx
    rw [hx, Complex.norm_real]
    exact hC w (t,x)

@[simp]
theorem WaveSmoothMultiplier.ofCompact_point (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) (t : ℝ) (x : Space3) :
    (WaveSmoothMultiplier.ofCompact f hf hK).point [] t x = f (t,x) := rfl

private theorem compactSlice_zero {f : Function4} {t : ℝ} {x : Space3}
    (hx : x ∉ Prod.snd '' tsupport f) : f (t,x) = 0 := by
  by_contra hn
  exact hx ⟨(t,x), subset_tsupport f hn, rfl⟩

private theorem compactSlice_memLp (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) (t : ℝ) :
    MemLp (fun x : Space3 => (f (t,x) : ℂ)) 2 volume := by
  let K := Prod.snd '' tsupport f
  have hk : IsCompact K := hK.image continuous_snd
  obtain ⟨C,_,hC,_⟩ := compact_waveCoeff_bounds hf hK
  have hm := memLp_indicator_const (μ := (volume : Measure Space3)) 2
    hk.measurableSet.nullMeasurableSet (C : ℝ) (Or.inr hk.measure_ne_top)
  have hcont : Continuous (fun x : Space3 => (f (t,x) : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_const.prodMk continuous_id))
  refine hm.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simpa [Set.indicator_of_mem hx] using hC (t,x)
  · rw [Set.indicator_of_notMem hx, compactSlice_zero hx]
    simp

/-- A real compact smooth spacetime function restricted to a time slice,
viewed in complex spatial Lebesgue L². -/
def waveCompactSlice (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) (t : ℝ) : WaveFourierL2 :=
  (compactSlice_memLp f hf hK t).toLp _

theorem waveCompactSlice_ae (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) (t : ℝ) :
    ⇑(waveCompactSlice f hf hK t) =ᵐ[volume] fun x => (f (t,x) : ℂ) :=
  (compactSlice_memLp f hf hK t).coeFn_toLp

theorem waveCompactSlice_time (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) :
    Continuous (waveCompactSlice f hf hK) ∧ ∃ C : ℝ≥0, ∀ t, ‖waveCompactSlice f hf hK t‖ ≤ C := by
  let K := Prod.snd '' tsupport f
  have hk : IsCompact K := hK.image continuous_snd
  let z : WaveFourierL2 := indicatorConstLp 2 hk.measurableSet hk.measure_ne_top (1 : ℂ)
  have hz : ⇑z =ᵐ[volume] K.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  obtain ⟨C,D,hC,hD⟩ := compact_waveCoeff_bounds hf hK
  let u := waveCompactSlice f hf hK
  refine ⟨?_, C * ‖z‖₊, fun t => ?_⟩
  · apply LipschitzWith.continuous (K := D * ‖z‖₊)
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_eq_norm]
    change ‖u s - u t‖ ≤ (D : ℝ) * ‖z‖ * dist s t
    calc
      _ ≤ ((D : ℝ) * dist s t) * ‖z‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
        filter_upwards [Lp.coeFn_sub (u s) (u t), waveCompactSlice_ae f hf hK s,
          waveCompactSlice_ae f hf hK t, hz] with x hsub hs ht hzx
        change z x = K.indicator (fun _ => (1 : ℂ)) x at hzx
        rw [hsub]
        change ‖u s x - u t x‖ ≤ _
        rw [hs, ht, hzx, ← Complex.ofReal_sub, Complex.norm_real]
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, norm_one, mul_one, ← dist_eq_norm]
          simpa [Prod.dist_eq] using hD.dist_le_mul (s,x) (t,x)
        · rw [compactSlice_zero (t := s) hx, compactSlice_zero (t := t) hx, sub_self, norm_zero,
            Set.indicator_of_notMem hx, norm_zero, mul_zero])
      _ = _ := by ring
  · change ‖u t‖ ≤ (C : ℝ) * ‖z‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [waveCompactSlice_ae f hf hK t, hz] with x ht hzx
    change z x = K.indicator (fun _ => (1 : ℂ)) x at hzx
    change u t x = _ at ht
    rw [ht, hzx, Complex.norm_real]
    by_cases hx : x ∈ K
    · simpa [Set.indicator_of_mem hx] using hC (t,x)
    · rw [compactSlice_zero hx, norm_zero, Set.indicator_of_notMem hx, norm_zero, mul_zero]

private def waveCompactJet (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) (w : List Axis) : ℝ → WaveFourierL2 :=
  waveCompactSlice (jet4 f (w.map Fin.succ)) (jet4_smooth hf _) (jet4_compact hK _)

private theorem waveCompactJet_spatialCut (f : Function4) (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) (w : List Axis) (n : ℕ) (j : Axis) (t : ℝ) :
    spatialWaveCutDerivative n j (waveCompactJet f hf hK w t) =
      spatialWaveCutoff n (waveCompactJet f hf hK (j :: w) t) := by
  let g := jet4 f (w.map Fin.succ)
  have hs : ContDiff ℝ ∞ (fun x : Space3 => g (t,x)) :=
    (jet4_smooth hf _).comp (contDiff_const.prodMk contDiff_id)
  apply (spatialWaveCutoff_derivative n j _ _ (fun x => (g (t,x) : ℂ))
    (Complex.ofRealCLM.differentiable.comp (hs.differentiable (by simp)))
      (waveCompactSlice_ae g (jet4_smooth hf _) (jet4_compact hK _) t) ?_).symm
  refine (waveCompactSlice_ae (jet4 f ((j :: w).map Fin.succ)) (jet4_smooth hf _) (jet4_compact hK _) t).mono fun x hx => ?_
  change waveCompactJet f hf hK (j :: w) t x = _ at hx
  rw [hx]
  have h := Complex.ofRealCLM.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)
  change (d4 g j.succ (t,x) : ℂ) =
    (fderiv ℝ (Complex.ofRealCLM ∘ fun y => g (t,y)) x) (axis j)
  rw [h.fderiv]
  change (d4 g j.succ (t,x) : ℂ) = (partialD (fun y => g (t,y)) j x : ℂ)
  rw [QG.Scalar.Geometry.ADM.d4_space ((jet4_smooth hf _).differentiable (by simp) (t,x)) j]

/-- Both the data at the initial time and the full forcing are actual
compact smooth spacetime functions, with derivative compatibility on
every radius and at every time. -/
def WaveSmoothData.ofCompact {ι : Type*} [Fintype ι] (a : ℝ)
    (g f : ι → Function4) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hKg : ∀ i, HasCompactSupport (g i)) (hKf : ∀ i, HasCompactSupport (f i)) :
    WaveSmoothData ι where
  initial := fun w i => waveCompactJet (g i) (hg i) (hKg i) w a
  forcing := fun w t i => waveCompactJet (f i) (hf i) (hKf i) w t
  initial_derivative := fun n w j => funext fun i =>
    waveCompactJet_spatialCut (g i) (hg i) (hKg i) w n j a
  forcing_derivative := fun n w j t => funext fun i =>
    waveCompactJet_spatialCut (f i) (hf i) (hKf i) w n j t
  forcing_continuous := fun w => continuous_pi fun i => (waveCompactSlice_time _ _ _).1
  forcing_bound := fun w => by
    choose C hC using fun i => (waveCompactSlice_time (jet4 (f i) (w.map Fin.succ))
      (jet4_smooth (hf i) _) (jet4_compact (hKf i) _)).2
    let D : ℝ≥0 := ∑ i, C i
    refine ⟨D, fun t => (pi_norm_le_iff_of_nonneg D.coe_nonneg).2 fun i => (hC i t).trans ?_⟩
    exact_mod_cast (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i) : C i ≤ D)

theorem WaveSmoothData.ofCompact_initial_ae {ι : Type*} [Fintype ι] (a : ℝ)
    (g f : ι → Function4) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hKg : ∀ i, HasCompactSupport (g i)) (hKf : ∀ i, HasCompactSupport (f i)) (i : ι) :
    ⇑((WaveSmoothData.ofCompact a g f hg hf hKg hKf).initial [] i) =ᵐ[volume]
      fun x => (g i (a,x) : ℂ) :=
  waveCompactSlice_ae (g i) (hg i) (hKg i) a

theorem WaveSmoothData.ofCompact_forcing_ae {ι : Type*} [Fintype ι] (a : ℝ)
    (g f : ι → Function4) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hKg : ∀ i, HasCompactSupport (g i)) (hKf : ∀ i, HasCompactSupport (f i)) (t : ℝ) (i : ι) :
    ⇑((WaveSmoothData.ofCompact a g f hg hf hKg hKf).forcing [] t i) =ᵐ[volume]
      fun x => (f i (t,x) : ℂ) :=
  waveCompactSlice_ae (f i) (hf i) (hKf i) t

end QG.Scalar.Fields
