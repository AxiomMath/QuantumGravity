import QG.Scalar.Dynamics.Einstein.Transport.OrbitSpeedBound
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadFrequencyForce

/-! Relative physical force bounds on a fixed bounded set of orbit labels. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private orbit_unit_input from QG.Scalar.Dynamics.Einstein.Transport.OrbitSpeedBound
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- The frequency and energy weights have arbitrarily small relative force on a bounded orbit. -/
theorem orbit_physical_force {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} {δ a A R ε : ℝ}
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    {ω : Space3 → ℝ} (hω : Measurable ω)
    (hKind : ω = (fun k => ‖k‖) ∨ ω = (fun k => Real.sqrt (c.hbar * ‖k‖)))
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {j : ℕ} {z : Bool} {M T : Finset ℕ},
      OpeningRetained w.d j z L M T → r j ≤ A*L →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        Amplitude (weightAmp ω f) → normAmp (weightAmp (labelWeight 2) f) ≤ R →
        let u := openingForce C w δ a j M T hL hf
        Amplitude (weightAmp ω u) ∧
          normAmp (weightAmp ω u) ≤ L*ε*normAmp (weightAmp ω f) := by
  filter_upwards [broad_physical_force C hw hω hKind (div_pos hδ hR) ha hA (div_pos hε hR)]
    with L hForce hL j z M T hRet hTop f hf hfW hfω hn
  obtain ⟨g,hg,hgW,hg₀,rfl⟩ := orbit_unit_input hR hf hfW hn
  have hgω : Amplitude (weightAmp ω g) := by
    have hInv := line_valid hfω R⁻¹
    rwa [weightAmp_real_smul, inv_smul_smul₀ hR.ne'] at hInv
  let u := openingForce C w (δ/R) a j M T hL hg
  obtain ⟨hu,hBound⟩ := hForce hL hRet hTop hg hgW hgω hg₀
  have he : weightAmp ω (openingForce C w δ a j M T hL (line_valid hg R)) =ᵐ[volume]
      weightAmp ω (R^2 • u) :=
    (orbit_speed_scale C w δ a j M T hR hL hg).1.mono fun k hk => by
      simp only [weightAmp, hk, u]
  refine ⟨(amplitude_congr he).mpr ?_, ?_⟩
  · rw [weightAmp_real_smul]
    exact line_valid hu _
  · rw [normAmp_congr he, weightAmp_real_smul, weightAmp_real_smul,
      normAmp_real_smul _ hu, normAmp_real_smul _ hgω, abs_of_nonneg (sq_nonneg _), abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left hBound (sq_nonneg R)).trans_eq (by field_simp)

end QG.Scalar.Dynamics.Einstein
