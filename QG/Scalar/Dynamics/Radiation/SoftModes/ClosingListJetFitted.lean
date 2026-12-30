import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

/-! The signed list jet controls the fitted endpoint with the canonical return. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private centre_sub_bound from QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ} {w : SplittingWindows N c}
  {S : Sectors x.H} {B : ℕ → Op x.H} {A : Shear c} {e : Canonical.Background x}
  {d : History} {r : Amp} {L b : ℕ → ℝ} {y : ℕ → Amp}

/-- A weighted signed jet error at the recursive coefficient gives the
fitted comparison to the canonical trajectory at the same strength. -/
theorem fittedReturn_of_closingListCoefficient
    (hC : PulseCoefficientLimit e w S B A) (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (hSignal : SmallSignal L b) (hy : ∀ n, SmoothEnergy (y n))
    (hJet : ∀ m, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let δ := y n - b n ^ 2 • closingListCoefficient c w S B A (L n) 0 d
      Amplitude (toAmp c δ) ∧ X m δ ∧ normAmp (toAmp c δ) + xNorm m δ ≤ b n ^ 2 * ε n) :
    FittedReturn e d b y := by
  refine ⟨hy, fun m => ?_⟩
  let u (l : ℝ) := closingListCoefficient c w S B A l 0 d
  let δ (l : ℝ) := toEnergy c r - u l
  let εC (l : ℝ) := normAmp (toAmp c (δ l)) + xNorm m (δ l)
  obtain ⟨hValid, hεC⟩ := closingListCoefficient_limit hC hd hr m
  obtain ⟨ε, hε, hJet⟩ := hJet m
  obtain ⟨C, _, hCanon⟩ := closing_canonical_remainder hr m
  have hb : Tendsto b atTop (𝓝 (0 : ℝ)) := hSignal.2.mono_right nhdsWithin_le_nhds
  refine ⟨fun n => ε n + εC (L n) + C * |b n|, ?_, ?_⟩
  · simpa only [Function.comp_apply, abs_zero, mul_zero, add_zero] using
      (hε.add (hεC.comp hSignal.1)).add (hb.abs.const_mul C)
  filter_upwards [hJet, hSignal.1.eventually hValid, hb.eventually hCanon] with n hJ hV hR
  have hScale :
      Amplitude (toAmp c (b n ^ 2 • δ (L n))) ∧ X m (b n ^ 2 • δ (L n)) ∧
      normAmp (toAmp c (b n ^ 2 • δ (L n))) + xNorm m (b n ^ 2 • δ (L n)) ≤
        b n ^ 2 * εC (L n) := by
    rw [toAmp_smul_eq, normAmp_real_smul _ hV.1, Geometry.xNorm_smul _ hV.2,
      abs_of_nonneg (sq_nonneg _), ← mul_add]
    exact ⟨line_valid hV.1 _, Geometry.x_smul _ hV.2, le_rfl⟩
  have hDiff := centre_sub_bound m (centre_sub_bound m hJ hScale) hR
  have hEq : y n - b n ^ 2 • u (L n) - b n ^ 2 • δ (L n) -
      (Canonical.follow e (scaled (b n) d) - b n ^ 2 • toEnergy c r) =
        y n - Canonical.follow e (scaled (b n) d) := by
    dsimp only [δ]
    rw [smul_sub]
    abel
  have hPrice : b n ^ 2 * ε n + b n ^ 2 * εC (L n) + C * |b n| ^ 3 =
      b n ^ 2 * (ε n + εC (L n) + C * |b n|) := by
    rw [← sq_abs (b n)]
    ring
  dsimp only
  rw [← hEq, ← hPrice]
  exact hDiff

end QG.Scalar.Dynamics.Radiation
