import QG.Scalar.Fields.Flight.Grazing.FlightFrameImpulse

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_priced {M : ℝ} (hM : 1 ≤ M) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ {B P : FrameOp} {m G : amplitudeSpace} {q : ℝ},
    ‖B‖ ≤ M → ‖P‖ ≤ M → ‖m‖ ≤ M → |q| ≤ M → ‖G - (l^2*q) • m‖ ≤ δ*l^2 →
    ∀ {e v : Amp}, ∀ he : Amplitude e, amplitudePoint he = P (-Complex.I • m) →
    Amplitude v → normAmp (e-v) ≤ δ →
    {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator ((l^2*q) • v) = (l^2*q) • v →
    let w := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator
      (frameRep (B m + P (-Complex.I • G)).val)
    Amplitude w ∧ normAmp (w - (l^2*q) • v) ≤ ε*l^2 := by

  intro ε hε
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hDen : 0 < 2 * M := mul_pos (by norm_num) hMpos
  let δ := (ε / 2) / (2 * M)
  have hδ : 0 < δ := div_pos (half_pos hε) hDen
  have hδEq : 2 * M * δ = ε / 2 := mul_div_cancel₀ _ hDen.ne'
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.sqrt (2 * M^2 / ε))] with l hl
  have hScale : M*M ≤ (ε/2)*l^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
    rw [Real.sq_sqrt (div_nonneg (by positivity) hε.le)] at h
    have hLarge := (div_le_iff₀ hε).mp h
    nlinarith only [hLarge]
  intro B P m G q hB hP hm hq hG e v he he' hv hFit hCut w
  obtain ⟨hw, hImpulse⟩ := flight_frame_impulse l (l^2*q) B P m G he he' hv hCut
  have hCarrier : |l^2*q| ≤ M*l^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg l)]
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg l)).trans_eq (mul_comm _ _)
  have hInverse : ‖B‖ * ‖m‖ ≤ M*M := mul_le_mul hB hm (norm_nonneg _) hMpos.le
  have hSymbol : ‖P‖ * ‖G - (l^2*q) • m‖ ≤ M*(δ*l^2) :=
    mul_le_mul hP hG (norm_nonneg _) hMpos.le
  have hRead : |l^2*q| * normAmp (e-v) ≤ (M*l^2)*δ :=
    mul_le_mul hCarrier hFit (Real.sqrt_nonneg _) (mul_nonneg hMpos.le (sq_nonneg l))
  refine ⟨hw, hImpulse.trans ?_⟩
  calc
    _ ≤ M*M + M*(δ*l^2) + (M*l^2)*δ := add_le_add (add_le_add hInverse hSymbol) hRead
    _ = M*M + (2*M*δ)*l^2 := by ring
    _ ≤ ε*l^2 := by
      rw [hδEq]
      linarith only [hScale]

end QG.Scalar.Fields
