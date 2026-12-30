import QG.Scalar.Dynamics.Radiation.Counting.PulseJetEndpoint
import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn

/-! A single comparison of the quadratic coefficient, before the choice
of count regime, suffices for the full fitted-endpoint estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting
open private strength_tendsto_zero from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFittedCentre
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private centre_sub_bound from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn

variable {c : Constants} {x : Realized c} {N : ℕ} {w : SplittingWindows N c}
    {S : Sectors x.H} {B : ℕ → Op x.H} {A : Shear c} {T : ℝ}
    {z : Label} {L b : ℕ → ℝ} {M : ℕ → ℝ} {F : ℝ} {G : ℝ → ℝ}

/-- Compare the explicit signed shear and colour sum at leading order
with the classical energy coefficient of the same closed history. -/
def PulseCoefficientLimit (e : Canonical.Background x) (w : SplittingWindows N c)
    (S : Sectors x.H) (B : ℕ → Op x.H) (A : Shear c) : Prop :=
  ∀ T z (hz : Annular (amplitude c.hbar z)) {r : Amp},
    Canonical.ReturnWave e (closingPulse c T z hz) r →
    ∀ m, let δ l := toEnergy c r - pulseCoefficient w S B A T (amplitude c.hbar z) l
         (∀ᶠ l in atTop, Amplitude (toAmp c (δ l)) ∧ X m (δ l)) ∧
         Tendsto (fun l => normAmp (toAmp c (δ l)) + xNorm m (δ l)) atTop (𝓝 0)

theorem PulseSamples.fitted {e : Canonical.Background x} {X : ℕ → Amp}
    {f : ∀ n, PulseFrames A T (amplitude c.hbar z) (L n) (b n) (dilate (L n)⁻¹ (X n))}
    (h : PulseSamples w S B M F G X f) (hL : Tendsto L atTop atTop)
    (hb : BoundedCounts L b) (hz : Annular (amplitude c.hbar z))
    (hC : PulseCoefficientLimit e w S B A) :
    FittedReturn e (closingPulse c T z hz) b (fun n => pulseEnergy c (L n) (X n)) := by
  obtain ⟨r,hr⟩ := returnWave_of_closing e _ (closingPulse_closing c T z hz)
  refine ⟨fun n => (h.2.2.1 n).1,?_⟩
  intro m
  let d := closingPulse c T z hz
  let a := amplitude c.hbar z
  let u l := pulseCoefficient w S B A T a l
  let δ l := toEnergy c r - u l
  let ε l := normAmp (toAmp c (δ l)) + xNorm m (δ l)
  obtain ⟨hValid,hε⟩ := hC T z hz hr m
  obtain ⟨C,_,hCanon⟩ := closing_canonical_remainder hr m
  have hSmall := strength_tendsto_zero hL hb
  have h₀ : Tendsto (fun n => (L n)^(-1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hL
  refine ⟨fun n => (L n)^(-1/4:ℝ) + ε (L n) + C*|b n|,?_,?_⟩
  · simpa only [Function.comp_apply,abs_zero,mul_zero,add_zero] using
      (h₀.add (hε.comp hL)).add (hSmall.abs.const_mul C)
  filter_upwards [h.energy hL hb m,hL.eventually hValid,hSmall.eventually hCanon]
    with n hY hV hCanon
  have hScale : Amplitude (toAmp c (b n^2 • δ (L n))) ∧ ScalarModel.X m (b n^2 • δ (L n)) ∧
      normAmp (toAmp c (b n^2 • δ (L n))) + xNorm m (b n^2 • δ (L n)) ≤
        b n^2 * ε (L n) := by
    rw [toAmp_smul_eq,normAmp_real_smul _ hV.1,Geometry.xNorm_smul _ hV.2,
      abs_of_nonneg (sq_nonneg _),← mul_add]
    exact ⟨line_valid hV.1 _,Geometry.x_smul _ hV.2,le_rfl⟩
  have hDiff := centre_sub_bound m (centre_sub_bound m hY hScale) hCanon
  have hEq : pulseEnergy c (L n) (X n) - b n^2 • u (L n) - b n^2 • δ (L n) -
      (Canonical.follow e (scaled (b n) d) - b n^2 • toEnergy c r) =
        pulseEnergy c (L n) (X n) - Canonical.follow e (scaled (b n) d) := by
    dsimp only [δ]
    rw [smul_sub]
    abel
  have hPrice : b n^2 * (L n)^(-1/4:ℝ) + b n^2 * ε (L n) + C*|b n|^3 =
      b n^2 * ((L n)^(-1/4:ℝ) + ε (L n) + C*|b n|) := by
    rw [← sq_abs (b n)]
    ring
  dsimp only
  rw [← hEq,← hPrice]
  exact hDiff

end QG.Scalar.Dynamics.Radiation
