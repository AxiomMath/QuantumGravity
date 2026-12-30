import QG.Scalar.Fields.Flight.Screen.FlightFrameMiddle
import QG.Scalar.Fields.Flight.Screen.FlightFrameHessian

/-! The two graph estimates suffice on the whole compact set of physical inputs. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution

theorem flight_frame_exchange {c : Constants} (F : EinsteinFlow c)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    {z : (ℝ × ℝ) × ℝ → Amp}
    (hBall : ∀ q ∈ K, inBall F.gradient.radius (z q))
    (hZ : ContinuousOn (coordinates 2 ∘ z) K) :
    ∀ M ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ ε > (0:ℝ), ∀ {l : ℝ}, 1 ≤ l →
    ∀ {v w : Amp}, AmpCore c v → AmpCore c w →
      xNorm 1 v ≤ M*l^3 → xNorm 1 w ≤ M*l^3 →
      normAmp (toAmp c v - toAmp c w) ≤ ε →
      ∀ q ∈ K, normAmp (F.gradient.linearization (z q) v - F.gradient.linearization (z q) w) ≤ η*l := by
  obtain ⟨K',hK',hWeak⟩ := flight_frame_hessian F hK hBall hZ
  have hK₀ := zero_lt_one.trans_le hK'
  intro M hM η hη
  have hM₂ : 1 ≤ 2 * M := by linarith only [hM]
  obtain ⟨ε, hε, hMiddle⟩ := flight_frame_middle c hM₂ (η / K') (div_pos hη hK₀)
  refine ⟨ε, hε, ?_⟩
  intro l hl v w hv hw hvNorm hwNorm hClose
  let d := v - w
  have hdBound : xNorm 1 d ≤ (2 * M) * l ^ 3 := by
    calc
      _ ≤ xNorm 1 v + xNorm 1 w := xNorm_sub_le_add (hv.1 1) (hw.1 1)
      _ ≤ M * l ^ 3 + M * l ^ 3 := add_le_add hvNorm hwNorm
      _ = _ := by ring
  have hToAmp : toAmp c d = toAmp c v - toAmp c w := toAmp_sub_eq c v w
  have hdAmp : Amplitude (toAmp c d) := hToAmp.symm ▸ amplitude_sub hv.2 hw.2
  have hdClose : normAmp (toAmp c d) ≤ ε := by rwa [hToAmp]
  have hdSmall := hMiddle hl (x_sub (hv.1 1) (hw.1 1)) hdAmp hdBound hdClose
  intro q hq
  refine ((hWeak q hq).2 (hv.1 2) (hw.1 2)).trans
    ((mul_le_mul_of_nonneg_left hdSmall hK₀.le).trans_eq ?_)
  rw [← mul_assoc,mul_div_cancel₀ η hK₀.ne']

end QG.Scalar.Fields
