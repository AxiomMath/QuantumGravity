import QG.Scalar.BlackHoles.Microscopic.Residence.DensityMoments
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathMoments

/-! One-word variance after a strict random prefix, including zero incoming mass. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic

/-- At a single source, the variance for a positive, unnormalized input
scales by its squared incoming mass. -/
theorem mixerHaarPositiveWordVariance_le {n : ℕ} (hn : 2 ≤ n)
    {F ρ : Matrix (Fin n) (Fin n) ℂ} (hF : F.PosSemidef) (hFone : (1 - F).PosSemidef)
    (hρ : ρ.PosSemidef) :
    let p := (Matrix.trace F).re / (n : ℝ)
    let m := (Matrix.trace ρ).re
    (∫ u : LevelMixer n, ((Matrix.trace (u.valᴴ * F * u.val * ρ)).re - p * m) ^ 2
      ∂levelMixerHaar n) ≤ (2 * p / (n : ℝ)) * m ^ 2 := by
  let p := (Matrix.trace F).re / (n : ℝ)
  let m := (Matrix.trace ρ).re
  change (∫ u : LevelMixer n, ((Matrix.trace (u.valᴴ * F * u.val * ρ)).re - p * m) ^ 2
    ∂levelMixerHaar n) ≤ (2 * p / (n : ℝ)) * m ^ 2
  obtain ⟨hm, him⟩ := Complex.nonneg_iff.mp hρ.trace_nonneg
  have htrace : Matrix.trace ρ = (m : ℂ) := Complex.ext (by simp [m]) (by simpa using him.symm)
  by_cases hzero : m = 0
  · have hρzero : ρ = 0 := hρ.trace_eq_zero_iff.mp (by rw [htrace, hzero, Complex.ofReal_zero])
    simp [hρzero, hzero]
  · let σ : Matrix (Fin n) (Fin n) ℂ := m⁻¹ • ρ
    have hσ : σ.PosSemidef := hρ.smul (inv_nonneg.mpr hm)
    have hσTrace : Matrix.trace σ = 1 := by
      change Matrix.trace (m⁻¹ • ρ) = 1
      rw [Matrix.trace_smul, htrace, Algebra.smul_def]
      change ((m⁻¹ : ℝ) : ℂ) * (m : ℂ) = 1
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hzero, Complex.ofReal_one]
    have hρscale : m • σ = ρ := by
      change m • (m⁻¹ • ρ) = ρ
      rw [smul_smul, mul_inv_cancel₀ hzero, one_smul]
    have hpoint (u : LevelMixer n) :
        ((Matrix.trace (u.valᴴ * F * u.val * ρ)).re - p * m) ^ 2 =
          m ^ 2 * ((Matrix.trace (u.valᴴ * F * u.val * σ)).re - p) ^ 2 := by
      rw [← hρscale, Matrix.mul_smul, Matrix.trace_smul]
      change (RCLike.re (m • Matrix.trace (u.valᴴ * F * u.val * σ)) - p * m) ^ 2 = _
      rw [RCLike.smul_re]
      change (m * (Matrix.trace (u.valᴴ * F * u.val * σ)).re - p * m) ^ 2 = _
      ring
    simp_rw [hpoint]
    rw [integral_const_mul, mul_comm (2 * p / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left (mixerHaarDensityWordVariance_le hn hF hFone hσ hσTrace)
      (sq_nonneg m)

namespace StrictMixerPath

/-- The strict prefix fixes the incoming density before the independent
Haar draw at its endpoint. The estimate is integrated against the same
product Haar law as the final walk, with its actual squared prefix mass. -/
theorem endpoint_wordVariance_le {Level : Type*} [Preorder Level] [Fintype Level]
    {Edge : Level → Level → Type*} {dimension : Level → ℕ} {start s : Level}
    (A : ∀ j k, Edge j k → Matrix (Fin (dimension k)) (Fin (dimension j)) ℂ)
    (path : StrictMixerPath Edge start s) (hn : 2 ≤ dimension s)
    {ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ} (hρ : ρ.PosSemidef)
    {F : Matrix (Fin (dimension s)) (Fin (dimension s)) ℂ}
    (hF : F.PosSemidef) (hFone : (1 - F).PosSemidef) :
    let incoming (z : MixerTuple dimension) := amplitude A path z * ρ * (amplitude A path z)ᴴ
    let p := (Matrix.trace F).re / (dimension s : ℝ)
    (∫ z, ((Matrix.trace ((z s).valᴴ * F * (z s).val * incoming z)).re -
      p * (Matrix.trace (incoming z)).re) ^ 2 ∂mixerTupleHaar dimension) ≤
        (2 * p / (dimension s : ℝ)) *
        ∫ z, ((Matrix.trace (incoming z)).re) ^ 2 ∂mixerTupleHaar dimension := by
  let incoming (z : MixerTuple dimension) := amplitude A path z * ρ * (amplitude A path z)ᴴ
  let p := (Matrix.trace F).re / (dimension s : ℝ)
  let test (z : MixerTuple dimension) :=
    ((Matrix.trace ((z s).valᴴ * F * (z s).val * incoming z)).re -
      p * (Matrix.trace (incoming z)).re) ^ 2
  have hA := continuous_amplitude A path
  have hi : Continuous incoming := (hA.matrix_mul continuous_const).matrix_mul hA.matrix_conjTranspose
  have hm : Continuous (fun z => (Matrix.trace (incoming z)).re) :=
    Complex.continuous_re.comp hi.matrix_trace
  have hu : Continuous (fun z : MixerTuple dimension => (z s).val) :=
    continuous_subtype_val.comp (continuous_apply s)
  have hword : Continuous (fun z => (Matrix.trace ((z s).valᴴ * F * (z s).val * incoming z)).re) :=
    Complex.continuous_re.comp
      (((hu.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hu).matrix_mul hi).matrix_trace
  have htest : Continuous test :=
    (hword.sub (continuous_const.mul hm)).pow 2
  change (∫ z, test z ∂mixerTupleHaar dimension) ≤ _
  rw [mixerTupleHaar_integral_update htest s, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => integral_nonneg fun u => sq_nonneg _)
    (((hm.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [test, incoming, Function.update_self, amplitude_update_of_le A path le_rfl]
  exact mixerHaarPositiveWordVariance_le hn hF hFone (hρ.mul_mul_conjTranspose_same _)

end StrictMixerPath
end QG.Scalar.Microscopic
