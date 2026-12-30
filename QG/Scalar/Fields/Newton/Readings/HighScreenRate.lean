import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadDifferentialScreen
import QG.Scalar.Laboratory.Communication.Apertures.ApertureLow
import QG.Scalar.Geometry.Flow.ReadingFirst
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel

/-! A bounded screened differential cannot change the leading signed rate
by more than the relative error of the energy map. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Dynamics.Radiation Canonical.BH.RegularFlow
open private exists_nonzero_annular dilate_annular
  from QG.Scalar.Laboratory.Communication.Apertures.ApertureLow
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private pairAmp_im_real_smul from QG.Scalar.Fields.Newton.Readings.NewtonJetLine
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem screen_bound_at {I : Set ℝ} {s : ℝ} (hs : s ∈ I)
    {R : ℝ → ValidAmp → Amp} (hR : BroadDifferential I R) :
    ∃ M ≥ (0 : ℝ), ∀ v : ValidAmp, Amplitude (R s v) ∧
      normAmp (R s v) ≤ M * normAmp v.1 := by
  have hSingle : BroadDifferential {s} R := by
    constructor
    · intro z _
      have h := hR.curve (fun _ => z s) continuousOn_const
      refine ⟨?_, ?_, continuousOn_singleton _ _, fun _ => continuousOn_singleton _ _⟩
      · intro t ht
        have ht' : t = s := mem_singleton_iff.mp ht
        subst t
        exact h.valid s hs
      · intro t ht m
        have ht' : t = s := mem_singleton_iff.mp ht
        subst t
        exact h.weighted s hs m
    · intro t ht
      have ht' : t = s := mem_singleton_iff.mp ht
      subst t
      exact hR.symmetry s hs
  obtain ⟨K, M, hM, hBound, _, hRep, _⟩ := hSingle.screen isCompact_singleton
  refine ⟨M, hM, fun v => ?_⟩
  have hv := (hR.curve (fun _ => v) continuousOn_const).valid s hs
  have hRep' := hRep s (mem_singleton s) v
  refine ⟨hv, ?_⟩
  calc
    normAmp (R s v) = ‖K s (amplitudePoint v.2)‖ := by
      change normAmp (R s v) = ‖(K s (amplitudePoint v.2)).1‖
      rw [hRep', ampLp_norm hv]
    _ ≤ ‖K s‖ * ‖amplitudePoint v.2‖ := (K s).le_opNorm _
    _ ≤ M * normAmp v.1 := by
      change ‖K s‖ * ‖ampLp v.1‖ ≤ _
      rw [ampLp_norm v.2]
      exact mul_le_mul_of_nonneg_right (hBound s (mem_singleton s)) (Real.sqrt_nonneg _)

private theorem toAmp_dilate_eq (c : Constants) {ρ : ℝ} (hρ : 0 < ρ) (f : Amp) :
    toAmp c (dilate ρ f) = Real.sqrt ρ • dilate ρ (toAmp c f) := by
  funext k i
  have hWeight : (Real.sqrt (c.hbar * ‖k‖))⁻¹ =
      Real.sqrt ρ * (Real.sqrt (c.hbar * ‖ρ • k‖))⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le,
      show c.hbar * (ρ * ‖k‖) = ρ * (c.hbar * ‖k‖) by ring,
      Real.sqrt_mul hρ.le, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hρ).ne', one_mul]
  simp only [toAmp, weightedAmp, dilate, Pi.smul_apply, Complex.real_smul, hWeight,
    Complex.ofReal_mul]
  ring

private theorem exists_small_amp_ratio (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : Amp, AmpCore c x ∧ 0 < normAmp x ∧
      normAmp (toAmp c x) ^ 2 ≤ δ * normAmp x ^ 2 := by
  obtain ⟨f, hf, hfPos⟩ := exists_nonzero_annular c
  let D := 1 + normAmp (toAmp c f) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let ρ := δ * normAmp f ^ 2 / D
  have hρ : 0 < ρ := div_pos (mul_pos hδ (pow_pos hfPos 2)) hD
  have hAnn := dilate_annular hρ hf
  refine ⟨dilate ρ f, ⟨xWeight_annular_amp hAnn, annular_toAmp hAnn⟩, ?_, ?_⟩
  · rwa [normAmp_dilate hρ]
  · rw [toAmp_dilate_eq c hρ, normAmp_real_smul _ (dilate_valid hρ (annular_toAmp hf)),
      abs_of_nonneg (Real.sqrt_nonneg _), normAmp_dilate hρ, normAmp_dilate hρ, mul_pow,
      Real.sq_sqrt hρ.le]
    calc
      ρ * normAmp (toAmp c f) ^ 2 ≤ ρ * D :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hρ.le
      _ = δ * normAmp f ^ 2 := div_mul_cancel₀ _ hD.ne'

private theorem signed_pair_energy (c : Constants) (z x : Amp) :
    (pairAmp (newtonSignedLabel c z) (toAmp c x)).im = -(pairAmp z x).re := by
  have he : pairAmp z (toEnergy c (toAmp c x)) = pairAmp z x := by
    rw [← pair_conj, ← pair_conj x z, pair_congr_left (toEnergy_toAmp c x)]
  linarith only [newton_signed_label_pair c z (toAmp c x), congrArg Complex.re he]

/-- The relative energy norm error bounds the change in the leading signed rate. -/
theorem high_screen_rate {I : Set ℝ} {s : ℝ} (hs : s ∈ I)
    {R : ℝ → ValidAmp → Amp} (hR : BroadDifferential I R)
    (c : Constants) {r ε : ℝ} {S : Amp → Amp}
    (hS : ∀ x, SmoothEnergy x → SmoothEnergy (S x))
    (hEq : ∀ x, ∀ hx : AmpCore c x,
      newtonSignedLabel c (S x) =ᵐ[volume]
        r • newtonSignedLabel c x + R s ⟨toAmp c x, hx.2⟩)
    (hNear : ∀ x, SmoothEnergy x →
      normAmp (S x - x) ≤ ε * normAmp x) :
    |r - 1| ≤ ε := by
  obtain ⟨M, hM, hRBound⟩ := screen_bound_at hs hR
  by_contra! hRate
  let δ := (|r - 1| - ε) / (M + 1)
  have hDenom : 0 < M + 1 := by linarith
  have hδ : 0 < δ := div_pos (sub_pos.mpr hRate) hDenom
  obtain ⟨x, hx, hxPos, hSmall⟩ := exists_small_amp_ratio c hδ
  let v : ValidAmp := ⟨toAmp c x, hx.2⟩
  obtain ⟨hv, hvBound⟩ := hRBound v
  have hxAmp := (Dirichlet.amplitude_norm_of_X (hx.1 2)).1
  have hSxAmp := (Dirichlet.amplitude_norm_of_X (hS x hx.1 2)).1
  have hLabel : Amplitude (newtonSignedLabel c x) :=
    amplitude_smul Complex.I (toEnergy_X_two c (hx.1 2)).1
  have hDiag := congrArg Complex.im (pair_congr_left (hEq x hx) v.1)
  change (pairAmp (newtonSignedLabel c (S x)) (toAmp c x)).im =
    (pairAmp (r • newtonSignedLabel c x + R s v) (toAmp c x)).im at hDiag
  rw [pair_add_left (line_valid hLabel r) hv hx.2, Complex.add_im, pairAmp_im_real_smul,
    signed_pair_energy, signed_pair_energy, pair_norm_sq hxAmp,
    ← Complex.ofReal_pow, Complex.ofReal_re] at hDiag
  have hDiff : (pairAmp (S x - x) x).re = (pairAmp (S x) x).re - normAmp x ^ 2 := by
    rw [Dirichlet.pair_sub_left hSxAmp hxAmp hxAmp, Complex.sub_re, pair_norm_sq hxAmp,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hId : (r - 1) * normAmp x ^ 2 =
      (pairAmp (S x - x) x).re + (pairAmp (R s v) (toAmp c x)).im := by
    linarith only [hDiag, hDiff]
  have hError : |(pairAmp (S x - x) x).re| ≤ ε * normAmp x ^ 2 := by
    calc
      _ ≤ ‖pairAmp (S x - x) x‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp (S x - x) * normAmp x := pair_bound (amplitude_sub hSxAmp hxAmp) hxAmp
      _ ≤ (ε * normAmp x) * normAmp x := mul_le_mul_of_nonneg_right (hNear x hx.1) hxPos.le
      _ = _ := by ring
  have hScreen : |(pairAmp (R s v) (toAmp c x)).im| ≤ M * (δ * normAmp x ^ 2) := by
    calc
      _ ≤ ‖pairAmp (R s v) (toAmp c x)‖ := Complex.abs_im_le_norm _
      _ ≤ normAmp (R s v) * normAmp (toAmp c x) := pair_bound hv hx.2
      _ ≤ (M * normAmp (toAmp c x)) * normAmp (toAmp c x) :=
        mul_le_mul_of_nonneg_right hvBound (Real.sqrt_nonneg _)
      _ = M * normAmp (toAmp c x) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSmall hM
  have hEstimate : |r - 1| ≤ ε + M * δ := by
    apply (mul_le_mul_iff_left₀ (pow_pos hxPos 2)).mp
    calc
      |r - 1| * normAmp x ^ 2 = |(r - 1) * normAmp x ^ 2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (normAmp x))]
      _ ≤ |(pairAmp (S x - x) x).re| + |(pairAmp (R s v) (toAmp c x)).im| := by
        rw [hId]
        exact abs_add_le _ _
      _ ≤ ε * normAmp x ^ 2 + M * (δ * normAmp x ^ 2) := add_le_add hError hScreen
      _ = (ε + M * δ) * normAmp x ^ 2 := by ring
  have hGap : δ * (M + 1) = |r - 1| - ε := div_mul_cancel₀ _ hDenom.ne'
  linarith only [hEstimate, hGap, hδ]

end QG.Scalar.Fields
