import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolScale
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

/-! The physical Fourier action on the full grazing series. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

set_option autoImplicit false

open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

private theorem grazingSymbolAction_fourier (g : 𝓢(Space3, ℂ)) :
    faceFlatComplexFourier g = grazingComplexFourier g := by
  ext1 z
  exact (grazingComplexFourier_eq_faceFlat g z).symm

theorem pilotGrazingSymbolAction {l : ℝ} (hl : 0 < l) (y p : Space3)
    (F : Space3 × Space3 → ℂ) (G : Component → Component → Space3 × Space3 → ℂ)
    (hF : F.HasTemperateGrowth) (hG : ∀ a b, (G a b).HasTemperateGrowth)
    (k : ℕ) (g : ℕ → Component → 𝓢(Space3, ℂ)) (f : Component → 𝓢(Space3, ℂ))
    (hf : ∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p)))
    (a : Component) (x : Space3) :
    let R := fun b (v : Space3 × Space3) => l^2 • (if a = b then F v else 0) + G a b v
    (∑ b, faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
        (fun z : Space3 => R b (x-y,(l^2)⁻¹ • z-p)) (faceFlatComplexFourier (f b))) (-x)) =
      ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (x-y) *
        ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
          pilotGrazingEnvelopeAction l F G (g i) a (l • (x-y)) := by
  let X := l • (x-y)
  let phase := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (x-y)
  let R (b : Component) (v : Space3 × Space3) := l^2 • (if a = b then F v else 0) + G a b v
  let coeff (i : ℕ) := ((l⁻¹ : ℝ) : ℂ)^i
  let envelope (b : Component) := ∑ i ∈ Finset.range (k+1), coeff i • g i b
  let action (b : Component) : 𝓢(Space3, ℂ) →L[ℂ] 𝓢(Space3, ℂ) :=
    grazingComplexFourier ∘L SchwartzMap.smulLeftCLM ℂ
      (fun z => pilotGrazingScaledSymbol l 0 (R b) (X,z)) ∘L grazingComplexFourier
  have hR (b : Component) : (R b).HasTemperateGrowth := by
    by_cases hab : a = b
    · simpa only [R, ite_eq_left hab] using!
        ((Function.HasTemperateGrowth.const (l^2)).smul hF).add (hG a b)
    · simpa [R, hab] using hG a b
  have hScaled (b : Component) :
      (fun z : Space3 => pilotGrazingScaledSymbol l 0 (R b) (X,z)) =
        fun z => pilotGrazingScaledSymbol l 2 (if a = b then F else 0) (X,z) +
          pilotGrazingScaledSymbol l 0 (G a b) (X,z) := by
    funext z
    by_cases hab : a = b <;> simp [R, hab, pilotGrazingScaledSymbol]
  have hProfile (b : Component) (z : Space3) :
      faceFlatComplexFourier (f b) z =
        (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
          faceFlatComplexFourier (envelope b) (l⁻¹ • (z-l^2 • p)) := by
    rw [hf]
    simp only [envelope, grazingSymbolAction_fourier, map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, coeff]
  have hEach (b : Component) :
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
        (fun z : Space3 => R b (x-y,(l^2)⁻¹ • z-p)) (faceFlatComplexFourier (f b))) (-x) =
        phase * action b (envelope b) (-X) := by
    simpa only [X, phase, action, ContinuousLinearMap.comp_apply, grazingSymbolAction_fourier] using
      pilotGrazingSymbolScale hl y p (envelope b) (f b) (hProfile b) (R b) (hR b) x
  change (∑ b, faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
    (fun z : Space3 => R b (x-y,(l^2)⁻¹ • z-p)) (faceFlatComplexFourier (f b))) (-x)) =
      phase * ∑ i ∈ Finset.range (k+1), coeff i * pilotGrazingEnvelopeAction l F G (g i) a X
  simp_rw [hEach]
  rw [← Finset.mul_sum]
  congr 1
  simp only [envelope, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, pilotGrazingEnvelopeAction]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [action, ContinuousLinearMap.comp_apply, hScaled, grazingSymbolAction_fourier]

end QG.Scalar.Measurements.Stations
