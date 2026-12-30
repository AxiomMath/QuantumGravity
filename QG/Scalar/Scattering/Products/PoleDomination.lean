import QG.ScalarModel.Amplitudes
import QG.Boson.AmpSpace
import QG.Recognition.Events
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Pointwise domination for a bounded residue commuting with momentum cutoffs. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

private theorem sq_integrable {f : Amp} (hf : Amplitude f) : Integrable (ScalarModel.sq f) volume :=
  integrable_finsetSum _ fun i _ => (hf.1 i).integrable_norm_pow (by decide)

private theorem integral_sq_eq {f : Amp} (hf : Amplitude f) :
    (∫ k, ScalarModel.sq f k) = normAmp f ^ 2 := by
  have h := congrArg Complex.re (pair_norm_sq hf)
  simpa only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re] using h

/-- An amplitude norm bound for a residue commuting with bounded momentum
multipliers bounds its squared fibre norm almost everywhere. -/
theorem residue_pointwise_bound (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hm : ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
      z (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z g k)
    {C : ℝ} (hb : ∀ g, Amplitude g → normAmp (z g) ≤ C * normAmp g)
    (g : Amp) (hg : Amplitude g) :
    ∀ᵐ k ∂volume, (∑ i, ‖z g k i‖^2) ≤ C^2 * ∑ i, ‖g k i‖^2 := by
  change ScalarModel.sq (z g) ≤ᵐ[volume] (fun k => C^2 * ScalarModel.sq g k)
  refine ae_le_of_forall_setIntegral_le (sq_integrable (hz g hg))
    ((sq_integrable hg).const_mul (C^2)) ?_
  intro s hs _
  have hsAmp {f : Amp} (hf : Amplitude f) : Amplitude (fun k => ind s k • f k) :=
    ⟨fun i => bbTimes (indBB hs) (hf.1 i), hf.2.mono fun k hk => screen_smul (ind s k) hk⟩
  have hsNorm {f : Amp} (hf : Amplitude f) :
      normAmp (fun k => ind s k • f k)^2 = ∫ k in s, ScalarModel.sq f k := by
    rw [← integral_sq_eq (hsAmp hf), ← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    by_cases hk : k ∈ s <;> simp [ScalarModel.sq, ind, hk]
  let g' : Amp := fun k => ind s k • g k
  have hloc := hm g hg (ind s) (indBB hs)
  have he : normAmp (z g') = normAmp (fun k => ind s k • z g k) := by
    unfold normAmp
    rw [realFrame_pair_congr hloc hloc]
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb g' (hsAmp hg)) 2
  change normAmp (z g')^2 ≤ (C * normAmp (fun k => ind s k • g k))^2 at hSq
  rw [he, mul_pow, hsNorm (hz g hg), hsNorm hg] at hSq
  simpa only [integral_const_mul] using hSq

/-- The pointwise squared norm controls the residual of any fixed linear
relation among three amplitudes and their images. -/
theorem residue_pointwise_relation (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hm : ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
      z (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z g k)
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      z (a • g + h) =ᵐ[volume] a • z g + z h)
    {C : ℝ} (hb : ∀ g, Amplitude g → normAmp (z g) ≤ C * normAmp g) :
    ∀ g u v : Amp, Amplitude g → Amplitude u → Amplitude v → ∀ a b : ℂ, ∀ᵐ k ∂volume,
      (∑ i, ‖z g k i - (a * z u k i + b * z v k i)‖^2) ≤
        C^2 * ∑ i, ‖g k i - (a * u k i + b * v k i)‖^2 := by
  intro g u v hg hu hv a b
  let f := (-a) • u + ((-b) • v + g)
  have hw : Amplitude ((-b) • v + g) := amplitude_add (amplitude_smul _ hv) hg
  have hf : Amplitude f := amplitude_add (amplitude_smul _ hu) hw
  have hLin : z f =ᵐ[volume] (-a) • z u + ((-b) • z v + z g) :=
    (hl u _ hu hw (-a)).trans (EventuallyEq.rfl.add (hl v g hv hg (-b)))
  filter_upwards [residue_pointwise_bound z hz hm hb f hf, hLin] with k hk hkLin
  have hsub (g₀ u₀ v₀ : ℂ) :
      (-a) * u₀ + ((-b) * v₀ + g₀) = g₀ - (a * u₀ + b * v₀) := by ring
  rw [hkLin] at hk
  simpa only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsub] using hk

end QG.Scalar.Scattering
