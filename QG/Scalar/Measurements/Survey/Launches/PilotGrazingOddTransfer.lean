import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddMultiplier
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

/-! An envelope multiplier centered at the carrier induces radial multiplication
on the physical Fourier transform. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff InnerProductSpace SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private grazingWave_phase_growth from QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
open private grazingComplexFourier_profile grazingComplexFourier_eq_faceFlat
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private chart_partial from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev Aperture := 𝓢(Space3, ℂ)

private def modulatedSchwartz {l : ℝ} (hl : 0 < l) (y p : Space3) (e : Aperture) :
    Aperture :=
  let scale : Space3 ≃L[ℝ] Space3 :=
    (LinearEquiv.smulOfNeZero ℝ Space3 l hl.ne').toContinuousLinearEquiv
  SchwartzMap.compSubConstCLM ℂ y
    (SchwartzMap.smulLeftCLM ℂ (grazingCarrierPhase (l^2 • p))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale e))

private theorem modulatedSchwartz_apply {l : ℝ} (hl : 0 < l) (y p : Space3)
    (e : Aperture) (x : Space3) : modulatedSchwartz hl y p e x = pilotGrazingModulate l y p e x := by
  simp only [modulatedSchwartz, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (grazingWave_phase_growth _), smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, pilotGrazingModulate]
  rfl

private theorem phase_translate (ξ y x : Space3) :
    grazingCarrierPhase ξ (x-y) = grazingCarrierPhase (-ξ) y * grazingCarrierPhase ξ x := by
  unfold grazingCarrierPhase
  rw [← Complex.exp_add, inner_sub_right, inner_neg_left]
  push_cast
  ring_nf

private theorem modulatedSchwartz_fourier {l : ℝ} (hl : 0 < l) (y p : Space3)
    (e : Aperture) (k : Space3) :
    let ξ := l^2 • p
    grazingComplexFourier (modulatedSchwartz hl y p e) k =
      (l⁻¹^3 : ℝ) • (grazingCarrierPhase (-ξ) y * grazingCarrierPhase (ξ-k) y *
        grazingComplexFourier e (l⁻¹ • (k-ξ))) := by
  intro ξ
  have hProfile (X : Space3) :
      modulatedSchwartz hl y p e (y+l⁻¹ • X) =
        grazingCarrierPhase (-ξ) y * grazingCarrierPhase ξ (y+l⁻¹ • X) * e X := by
    rw [modulatedSchwartz_apply]
    change grazingCarrierPhase ξ ((y+l⁻¹ • X)-y) * e (l • ((y+l⁻¹ • X)-y)) = _
    rw [phase_translate, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [grazingComplexFourier_profile _ _ y ξ (inv_pos.mpr hl) _ hProfile,
    grazingComplexFourier_eq_faceFlat]

private theorem physical_radial (c : ℝ) (m : Space3 → ℂ) (hm : ContDiff ℝ ∞ m)
    (hrad : ∀ k : Space3, ∃ a : ℂ, ∀ i, grazingD i m k = a * (k i : ℂ)) (k : Space3) :
    ∃ a : ℂ, ∀ i, grazingD i (fun z => m (c • z)) k = a * (k i : ℂ) := by
  obtain ⟨a, ha⟩ := hrad (c • k)
  refine ⟨(c : ℂ) * a * (c : ℂ), fun i => ?_⟩
  have h := chart_partial (hm.differentiable (by simp)) 0 k c i
  simp only [zero_add] at h
  change grazingD i (fun z => m (c • z)) k = (c : ℂ) * grazingD i m (c • k) at h
  rw [h, ha i]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem pilotGrazingOddTransfer {l : ℝ} (hl : 0 < l) (y p : Space3)
    (H G : Axis → Axis → 𝓢(Space3, ℂ))
    (hH : PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H i j)))
    (m : Space3 → ℂ) (hm : ContDiff ℝ ∞ m)
    (hrad : ∀ k : Space3, ∃ a : ℂ, ∀ i, grazingD i m k = a * (k i : ℂ))
    (hF : ∀ i j k, grazingComplexFourier (G i j) k =
      m (p + l⁻¹ • k) * grazingComplexFourier (H i j) k) :
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (G i j)) := by
  let physical (T : Axis → Axis → Aperture) (i j : Axis) := modulatedSchwartz hl y p (T i j)
  have hphysical (T : Axis → Axis → Aperture) :
      (fun i j => ⇑(physical T i j)) = fun i j => pilotGrazingModulate l y p (T i j) := by
    funext i j x
    exact modulatedSchwartz_apply hl y p (T i j) x
  let c := (l^2)⁻¹
  let M (k : Space3) := m (c • k)
  have hM : ContDiff ℝ ∞ M := hm.comp (contDiff_id.const_smul c)
  have hScale (k : Space3) : p+l⁻¹ • (l⁻¹ • (k-l^2 • p)) = c • k := by
    rw [smul_smul, ← pow_two, inv_pow]
    change p+c • (k-l^2 • p) = c • k
    rw [smul_sub, smul_smul, show c*l^2 = 1 from inv_mul_cancel₀ (pow_ne_zero 2 hl.ne'), one_smul]
    abel
  have hFphysical (i j : Axis) (k : Space3) : grazingComplexFourier (physical G i j) k =
      M k * grazingComplexFourier (physical H i j) k := by
    change grazingComplexFourier (modulatedSchwartz hl y p (G i j)) k =
      M k * grazingComplexFourier (modulatedSchwartz hl y p (H i j)) k
    rw [modulatedSchwartz_fourier, modulatedSchwartz_fourier, hF, hScale]
    simp only [Complex.real_smul, M]
    ring
  have hG := pilotGrazingOddMultiplier (physical H) (physical G) ((hphysical H).symm ▸ hH)
    M hM (physical_radial c m hm hrad) hFphysical
  rwa [hphysical] at hG

end QG.Scalar.Measurements.Stations
