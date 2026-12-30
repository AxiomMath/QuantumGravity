import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens

/-! A finite menu of band-supported detectors for a totally bounded
family of physical amplitudes. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private annulus_indicator_valid annulus_indicator_pair
  from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private hitScreens_pair_error from QG.Scalar.Laboratory.Newton.Probes.NewtonHitScreens

set_option autoImplicit false

/-- A finite family of normalized band restrictions detects every member
whose restricted norm is at least twice the prescribed margin. -/
theorem broad_compact_modes {V : Set Space3} (hV : MeasurableSet V)
    {C : Set RealFrameAmbient} (hC : TotallyBounded C) {η : ℝ} (hη : 0 < η) :
    ∃ E : Finset Amp,
      (∀ e ∈ E, Amplitude e ∧ pairAmp e e = 1 ∧ ∀ᵐ k ∂volume, k ∉ V → e k = 0) ∧
      ∀ f : Amp, Amplitude f → ampLp f ∈ C → 2*η ≤ normAmp (V.indicator f) →
        ∃ e ∈ E, η ≤ |(pairAmp f e).re| := by
  classical
  let A : Set RealFrameAmbient := {x | x ∈ C ∧
    ∃ f : Amp, Amplitude f ∧ ampLp f = x ∧ 2*η ≤ normAmp (V.indicator f)}
  have hA : TotallyBounded A := hC.subset fun _ hx => hx.1
  obtain ⟨T, hTA, hT, hCover⟩ := Metric.finite_approx_of_totallyBounded hA η hη
  have hCentre (x : T) : ∃ g : Amp, Amplitude g ∧ ampLp g = x.val ∧
      2*η ≤ normAmp (V.indicator g) := (hTA x.property).2
  choose g hg hgEq hgMass using hCentre
  let u (x : T) := V.indicator (g x)
  let d (x : T) := normAmp (u x)
  let e (x : T) : Amp := (↑((d x)⁻¹) : ℂ) • u x
  have hu (x : T) : Amplitude (u x) := annulus_indicator_valid hV (hg x)
  have hd (x : T) : 0 < d x := (mul_pos (by norm_num) hη).trans_le (hgMass x)
  have he (x : T) : Amplitude (e x) := amplitude_smul _ (hu x)
  have heUnit (x : T) : normAmp (e x) = 1 := by
    rw [← ampLp_norm (he x)]
    change ‖ampLp ((↑((d x)⁻¹) : ℂ) • u x)‖ = 1
    rw [ampLp_smul _ (hu x), norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hd x).le), ampLp_norm (hu x)]
    exact inv_mul_cancel₀ (hd x).ne'
  have hRead (x : T) : (pairAmp (g x) (e x)).re = d x := by
    change (pairAmp (g x) ((↑((d x)⁻¹) : ℂ) • u x)).re = d x
    rw [pair_smul_right, show pairAmp (g x) (u x) = pairAmp (u x) (u x) from
      annulus_indicator_pair V (g x), pair_norm_sq (hu x)]
    change ((↑((d x)⁻¹) : ℂ) * ((d x : ℝ) : ℂ)^2).re = d x
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      pow_two, ← mul_assoc, inv_mul_cancel₀ (hd x).ne', one_mul]
  let : Fintype T := hT.fintype
  refine ⟨Finset.univ.image e, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨he x, ?_, ae_of_all _ fun k hk => ?_⟩
    · rw [pair_norm_sq (he x), heUnit x]
      norm_num
    · simp only [e, u, Pi.smul_apply, indicator_of_notMem hk, smul_zero]
  · intro f hf hfC hfMass
    have hfA : ampLp f ∈ A := ⟨hfC, f, hf, rfl, hfMass⟩
    obtain ⟨z, hz, hDist⟩ := mem_iUnion₂.mp (hCover hfA)
    let x : T := ⟨z, hz⟩
    have hNear : dist (ampLp f) x.val < η := Metric.mem_ball.mp hDist
    have hSwap (a b : Amp) : (pairAmp a b).re = (pairAmp b a).re := by
      rw [← pair_conj a b, Complex.conj_re]
    have hError := hitScreens_pair_error (he x) hf (hg x)
    rw [hSwap (e x) f, hSwap (e x) (g x), hRead x, heUnit x, one_mul, hgEq x] at hError
    have hMass : 2*η ≤ d x := hgMass x
    have hMargin : η ≤ (pairAmp f (e x)).re := by
      linarith only [(abs_le.mp hError).1, hNear, hMass]
    exact ⟨e x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      hMargin.trans (le_abs_self _)⟩

end QG.Scalar.Dynamics.Radiation
