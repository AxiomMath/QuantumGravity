import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-! Solve the wave system with the two sharp Fourier projections inserted. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace QG.Scalar.Fields

open ScalarModel

abbrev WaveCoefficient := Lp ℂ ∞ (volume : Measure Space3)

def waveCoefficientMul : WaveCoefficient →L[ℂ] WaveFourierL2 →L[ℂ] WaveFourierL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2

theorem waveCoefficientMul_ae (a : WaveCoefficient) (v : WaveFourierL2) :
    ⇑(waveCoefficientMul a v) =ᵐ[volume] fun x => a x * v x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder a v

theorem waveCoefficientMul_norm (a : WaveCoefficient) (v : WaveFourierL2) :
    ‖waveCoefficientMul a v‖ ≤ ‖a‖ * ‖v‖ := by
  have hm : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    simp
  have h := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (p := ∞) (q := 2) (r := 2) a v
  exact h.trans (by simpa only [one_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right hm (mul_nonneg (norm_nonneg a) (norm_nonneg v)))

/-- The same physical Fourier projection on each wave component. -/
def waveProject {ι : Type*} [Fintype ι] (n : ℕ) :
    (ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2) :=
  ContinuousLinearMap.pi (fun j => spatialWaveCutoff n ∘L ContinuousLinearMap.proj j)

theorem waveProject_idem {ι : Type*} [Fintype ι] (n : ℕ) (v : ι → WaveFourierL2) :
    waveProject n (waveProject n v) = waveProject n v := by
  funext i
  exact spatialWaveCutoff_idem n (v i)

theorem waveProject_apply_norm {ι : Type*} [Fintype ι] (n : ℕ) (v : ι → WaveFourierL2) :
    ‖waveProject n v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  change ‖spatialWaveCutoff n (v i)‖ ≤ ‖v‖
  calc
    _ ≤ ‖spatialWaveCutoff n‖ * ‖v i‖ := (spatialWaveCutoff n).le_opNorm _
    _ ≤ 1 * ‖v i‖ := mul_le_mul_of_nonneg_right (spatialWaveCutoff_norm n) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact norm_le_pi_norm _ _

/-- The spatial operator on an already projected state, before the
outer projection. -/
def waveCutCore {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient) :
    (ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2) :=
  ContinuousLinearMap.pi (fun i =>
    (∑ k, ∑ j, waveCoefficientMul (A k i j) ∘L spatialWaveCutDerivative n k ∘L
      ContinuousLinearMap.proj j) +
    ∑ j, waveCoefficientMul (B i j) ∘L spatialWaveCutoff n ∘L ContinuousLinearMap.proj j)

theorem waveCutCore_apply {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient)
    (v : ι → WaveFourierL2) (i : ι) :
    waveCutCore n A B v i =
      (∑ k, ∑ j, waveCoefficientMul (A k i j) (spatialWaveCutDerivative n k (v j))) +
        ∑ j, waveCoefficientMul (B i j) (spatialWaveCutoff n (v j)) := by
  simp [waveCutCore, ContinuousLinearMap.pi_apply]

/-- The spatial operator with the outer sharp Fourier projection. -/
def waveCutGenerator {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient) :
    (ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2) :=
  waveProject n ∘L waveCutCore n A B

/-- Strong continuity of the cut generator follows directly from joint
continuity of the bounded multiplication on Lebesgue L². -/
theorem waveCutGenerator_strong_continuous {ι : Type*} [Fintype ι] (n : ℕ)
    {A : ℝ → Axis → ι → ι → WaveCoefficient} {B : ℝ → ι → ι → WaveCoefficient}
    (hA : ∀ k i j, Continuous (fun t => A t k i j))
    (hB : ∀ i j, Continuous (fun t => B t i j)) (v : ι → WaveFourierL2) :
    Continuous (fun t => waveCutGenerator n (A t) (B t) v) := by
  change Continuous (fun t => waveProject n (waveCutCore n (A t) (B t) v))
  apply (waveProject n).continuous.comp
  apply continuous_pi fun i => ?_
  simp only [waveCutCore_apply]
  apply Continuous.add
  · exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
      (waveCoefficientMul.continuous.comp (hA k i j)).clm_apply continuous_const
  · exact continuous_finsetSum _ fun j _ =>
      (waveCoefficientMul.continuous.comp (hB i j)).clm_apply continuous_const

/-- Uniform operator norm of the cut generator, including its dependence
on the Fourier radius. -/
theorem waveCutGenerator_norm {ι : Type*} [Fintype ι] (n : ℕ)
    {A : Axis → ι → ι → WaveCoefficient} {B : ι → ι → WaveCoefficient}
    {M N : ℝ≥0} (hA : ∀ k i j, ‖A k i j‖ ≤ M) (hB : ∀ i j, ‖B i j‖ ≤ N) :
    ‖waveCutGenerator n A B‖ ≤ (Fintype.card ι : ℝ) * (3 * (2 * Real.pi * n) * M + N) := by
  let C : ℝ := (Fintype.card ι : ℝ) * (3 * (2 * Real.pi * n) * M + N)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  change ‖waveProject n (waveCutCore n A B v)‖ ≤ C * ‖v‖
  apply (waveProject_apply_norm n _).trans
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr fun i => ?_
  simp only [waveCutCore_apply]
  have hpa (k : Axis) (j : ι) :
      ‖waveCoefficientMul (A k i j) (spatialWaveCutDerivative n k (v j))‖ ≤
        M * ((2 * Real.pi * n) * ‖v‖) := by
    have hp : ‖spatialWaveCutDerivative n k (v j)‖ ≤ (2 * Real.pi * n) * ‖v‖ :=
      ((spatialWaveCutDerivative n k).le_opNorm _).trans
        (mul_le_mul (spatialWaveCutDerivative_norm n k) (norm_le_pi_norm v j)
          (norm_nonneg _) (by positivity))
    exact (waveCoefficientMul_norm _ _).trans
      (mul_le_mul (hA k i j) hp (norm_nonneg _) M.coe_nonneg)
  have hpb (j : ι) : ‖waveCoefficientMul (B i j) (spatialWaveCutoff n (v j))‖ ≤ N * ‖v‖ := by
    have hp : ‖spatialWaveCutoff n (v j)‖ ≤ ‖v‖ :=
      ((spatialWaveCutoff n).le_opNorm _).trans (by
        rw [← one_mul ‖v‖]
        exact mul_le_mul (spatialWaveCutoff_norm n) (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one)
    exact (waveCoefficientMul_norm _ _).trans
      (mul_le_mul (hB i j) hp (norm_nonneg _) N.coe_nonneg)
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (∑ _k : Axis, ∑ _j : ι, M * ((2 * Real.pi * n) * ‖v‖)) + ∑ _j : ι, N * ‖v‖ := by
      apply add_le_add
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpa k j)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpb j)
    _ = _ := by
      simp only [C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

/-- The Fourier-projected initial value problem has a strongly
differentiable solution in the range of the same projection for every
time in the closed interval. -/
theorem waveCut_evolution {ι : Type*} [Fintype ι] (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → Axis → ι → ι → WaveCoefficient) (B : ℝ → ι → ι → WaveCoefficient)
    (source : ℝ → ι → WaveFourierL2) (u : ι → WaveFourierL2)
    (hAc : ∀ k i j, Continuous (fun t => A t k i j))
    (hBc : ∀ i j, Continuous (fun t => B t i j))
    (hs : Continuous source) (M N S : ℝ≥0)
    (hA : ∀ t k i j, ‖A t k i j‖ ≤ M) (hB : ∀ t i j, ‖B t i j‖ ≤ N)
    (hS : ∀ t, ‖source t‖ ≤ S) :
    ∃ v : ℝ → ι → WaveFourierL2, v a = waveProject n u ∧
      ∀ t ∈ Icc a b, waveProject n (v t) = v t ∧
        HasDerivAt v (waveCutGenerator n (A t) (B t) (v t) + waveProject n (source t)) t := by
  let C : ℝ≥0 := ⟨(Fintype.card ι : ℝ) * (3 * (2 * Real.pi * n) * M + N),by positivity⟩
  let D (t : ℝ) := (waveCutGenerator n (A t) (B t)).restrictScalars ℝ
  let f (t : ℝ) := waveProject n (source t)
  obtain ⟨v,hv,hv',_⟩ := boundedLinearODE_on_Icc D f hab (waveProject n u) C S
    (fun w => waveCutGenerator_strong_continuous n hAc hBc w)
    ((waveProject n).continuous.comp hs)
    (fun t => waveCutGenerator_norm n (hA t) (hB t))
    (fun t => (waveProject_apply_norm n (source t)).trans (hS t))
  refine ⟨v,hv,fun t ht => ⟨?_,hv' t ht⟩⟩
  let w (s : ℝ) := v s - waveProject n (v s)
  have hw (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt w 0 s := by
    have hd := hv' s hs
    have hw' := hd.sub (((waveProject n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd)
    refine hw'.congr_deriv ?_
    change waveCutGenerator n (A s) (B s) (v s) + waveProject n (source s) -
      waveProject n (waveCutGenerator n (A s) (B s) (v s) + waveProject n (source s)) = 0
    simp only [waveCutGenerator, ContinuousLinearMap.comp_apply, map_add,
      waveProject_idem, sub_self]
  have hw0 : w a = 0 := by simp [w,hv,waveProject_idem]
  have hwt := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
    (fun s hs => (hw s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hw s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hw0
    (fun _ _ => by simp) t ht
  exact (sub_eq_zero.mp hwt).symm

end QG.Scalar.Fields
