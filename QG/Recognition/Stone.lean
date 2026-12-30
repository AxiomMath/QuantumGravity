import QG.Recognition.Fourier
import QG.Recognition.Uniform

/-! The maximal derivative criterion for a character group and the
punctured finite-liminf test on a single vector. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert}

def freq (e : ℝ) : ℂ := e

theorem freqMeas : Measurable freq := Complex.measurable_ofReal

def quotientWave (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • (wave t - 1)

theorem quotientBB (t : ℝ) : IsBoundedBorel (quotientWave t) := by
  have hm : IsBoundedBorel (wave t - 1) := by
    rw [sub_eq_add_neg]
    exact bbAdd (waveBB t) (bbConst (-1))
  exact bbSmul _ hm

theorem quotientLimit (e : ℝ) :
    Tendsto (fun t => quotientWave t e) (𝓝[≠] (0 : ℝ)) (𝓝 ((Complex.I • freq) e)) := by
  have hd := (((((hasDerivAt_id' (0 : ℝ)).mul_const e).ofReal_comp).const_mul Complex.I).cexp)
  simpa [quotientWave, wave, freq, Complex.real_smul, smul_eq_mul] using hd.tendsto_slope_zero

theorem quotientBound (t e : ℝ) : ‖quotientWave t e‖ ≤ ‖freq e‖ := by
  by_cases h : t = 0
  · simp [h, quotientWave]
  simp only [quotientWave, Pi.smul_apply, norm_smul, Complex.norm_real, Pi.sub_apply,
    Pi.one_apply, norm_inv, freq]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr h), ← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem freqMem {μ : Measure ℝ} :
    MemLp (Complex.I • freq) 2 μ ↔ MemLp freq 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm
    (freqMeas.const_smul Complex.I).aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm freqMeas.aestronglyMeasurable]
  simp

theorem quotientL2 {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : MemLp freq 2 μ) :
    Tendsto (fun t => sqRep μ (quotientWave t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (sqRep μ (Complex.I • freq))) := by
  apply sqDominated (fun t => bbLp _ (quotientBB t)) (freqMem.mpr hf)
    ((sqInt hf).const_mul 4) _ (ae_of_all _ quotientLimit)
  refine Eventually.of_forall fun t => ae_of_all _ fun e => ?_
  have hb : ‖quotientWave t e - (Complex.I • freq) e‖ ≤ 2 * ‖freq e‖ := by
    apply (norm_sub_le _ _).trans
    simp only [Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]
    linarith [quotientBound t e]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)

variable (B : Spectrum H) {U : ℝ → Unitary H H}
    (hu : ∀ t v, U t v = B.bounded (wave t) v)

include hu in
theorem quotientVector (t : ℝ) (v : H.E) :
    t⁻¹ • (U t v - v) = ((fromSpectral B).repr v).vec (quotientWave t) := by
  let := B.finite v
  let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  have hs : h.vec (wave t - 1) = h.vec (wave t) - h.vec 1 := by
    unfold Represents.vec
    rw [sqSub (bbLp (B.law v) (waveBB _)) (bbLp (B.law v) bbOne), map_sub]
  change _ = h.vec _
  rw [quotientWave, h.smul _ ((bbLp (B.law v) (waveBB t)).sub (bbLp _ bbOne)),
    hs, h.one, hu, boundedEval _ (waveBB _)]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

include hu in
theorem derivativeDomain (v : H.E) :
    v ∈ B.operator.domain ↔
      ∃ C : ℝ, ∃ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (U t v - v)‖ ^ 2 ≤ C := by
  let := B.finite v
  rw [show B.operator = B.mult freq from rfl, multMem _ freqMeas]
  simp only [quotientVector B hu, Represents.vec, LinearIsometry.norm_map]
  constructor
  · intro hf
    have hl := (quotientL2 hf).norm.pow 2
    exact ⟨_, ((hl.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le).frequently⟩
  rintro ⟨C, h⟩
  exact freqMem.mp (sqFatou (fun t => bbLp _ (quotientBB t)) (freqMeas.const_smul Complex.I)
    (ae_of_all _ quotientLimit) h)

include hu in
theorem derivGraph (v w : H.E) (h : Graph B.operator v w) :
    HasDerivAt (fun t => U t v) (Complex.I • w) 0 := by
  let := B.finite v
  obtain ⟨hf, rfl⟩ := (graphSpectral B freqMeas).mp h
  have hz : U 0 v = v := by rw [hu, waveZero, boundedOne]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, hz, quotientVector B hu]
  have hm := quotientL2 hf
  let k : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
  have hl := (k.iso.continuous.tendsto _).comp hm
  rw [sqSmul _ hf, map_smul] at hl
  exact hl

include hu in
theorem stoneOfGroup : Stone B U := by
  refine ⟨hu, fun v w => ⟨?_, derivGraph B hu v w⟩⟩
  intro h
  have hz : U 0 v = v := by rw [hu, waveZero, boundedOne]
  have hl := h.tendsto_slope_zero
  simp only [zero_add, hz] at hl
  have hd : v ∈ B.operator.domain :=
    (derivativeDomain B hu v).mpr ⟨_, (((hl.norm.pow 2).eventually_lt_const (lt_add_one _)).mono
      fun _ h => h.le).frequently⟩
  exact ⟨hd, (smul_right_injective H.E Complex.I_ne_zero)
    ((derivGraph B hu v _ ⟨hd, rfl⟩).unique h)⟩

end QG.Recognition
