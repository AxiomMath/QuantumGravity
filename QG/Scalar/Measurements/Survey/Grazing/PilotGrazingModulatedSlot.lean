import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTensor
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

/-! The real tensor slot and its Fourier spectrum in terms of a modulated envelope. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ComplexConjugate ContDiff SchwartzMap

set_option autoImplicit false

open private physical_complex_fourier from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical
open private grazingWave_phase_growth from QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
open private grazingComplexFourier_profile grazingComplexFourier_eq_faceFlat from
  QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private carrierPhase_add from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank
open private phase_circle from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

theorem pilotGrazingModulatedSlot {l : ℝ} (hl : 0 < l) (y p : Space3)
    (H : Axis → Axis → 𝓢(Space3, ℂ))
    (h : PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H i j))) (a : ℂ) :
    let Z := fun (k : Space3) (i j : Axis) =>
      ((l⁻¹ ^ 3 : ℝ) : ℂ) * a * grazingCarrierPhase (-k) y *
        faceFlatComplexFourier (H i j) (l⁻¹ • (k-l^2 • p))
    ∃ U : TT, (∀ i j x, U.val i j x = (a * pilotGrazingModulate l y p (H i j) x).re) ∧
      ∀ k, fourierSlice (U,0) k sc = 0 ∧ ∀ i j,
        fourierSlice (U,0) k (tt i j) = (Z k i j + conj (Z (-k) i j))/2 := by
  intro Z
  let ξ := l^2 • p
  let scale : Space3 ≃L[ℝ] Space3 :=
    (LinearEquiv.smulOfNeZero ℝ Space3 l hl.ne').toContinuousLinearEquiv
  let F (i j : Axis) : 𝓢(Space3, ℂ) := a • SchwartzMap.compSubConstCLM ℂ y
    (SchwartzMap.smulLeftCLM ℂ (grazingCarrierPhase ξ)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale (H i j)))
  have hF (i j : Axis) (x : Space3) : F i j x = a * pilotGrazingModulate l y p (H i j) x := by
    simp only [F, smul_apply, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (grazingWave_phase_growth ξ), smul_eq_mul,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  have hOdd : PilotGrazingOddTensor (fun i j => (F i j : Space3 → ℂ)) := by
    rw [show (fun i j => (F i j : Space3 → ℂ)) =
        (fun i j x => a * pilotGrazingModulate l y p (H i j) x) from
      funext fun i => funext fun j => funext (hF i j)]
    exact h.mul a
  let T : TensorTest := fun i j => SchwartzMap.postcompCLM Complex.reCLM (F i j)
  let V (i j : Axis) : Test := SchwartzMap.postcompCLM Complex.imCLM (F i j)
  let U : TT := by
    refine ⟨T, Submodule.subset_span ⟨?_, ?_, ?_⟩⟩
    · intro i j
      ext x
      change (F i j x).re = (F j i x).re
      exact congrArg Complex.re (congrFun (hOdd.symm i j) x)
    · intro x
      change (∑ i : Axis, Complex.reCLM (F i i x)) = 0
      rw [← map_sum, hOdd.trace, map_zero]
    · intro j x
      have hD (i : Axis) : partialD (T i j) i x = Complex.reCLM (grazingD i (F i j) x) := by
        change fderiv ℝ (Complex.reCLM ∘ (F i j : Space3 → ℂ)) x (axis i) = _
        rw [(Complex.reCLM.hasFDerivAt.comp x ((F i j).hasFDerivAt x)).fderiv]
        rfl
      simp_rw [hD]
      rw [← map_sum, hOdd.div, map_zero]
  have hProfile (i j : Axis) (u : Space3) :
      F i j (y + l⁻¹ • u) =
        (a * grazingCarrierPhase (-ξ) y) * grazingCarrierPhase ξ (y + l⁻¹ • u) * H i j u := by
    have hPhase : grazingCarrierPhase (-ξ) y * grazingCarrierPhase ξ (y + l⁻¹ • u) =
        grazingCarrierPhase ξ (l⁻¹ • u) := by
      rw [carrierPhase_add, ← mul_assoc, phase_circle, sub_self]
      simp [grazingCarrierPhase]
    rw [hF, pilotGrazingModulate, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hl.ne', one_smul,
      mul_assoc a, hPhase, mul_assoc]
  have hSpectrum (k : Space3) (i j : Axis) : faceFlatComplexFourier (F i j) k = Z k i j := by
    have hPhase : grazingCarrierPhase (-ξ) y * grazingCarrierPhase (ξ-k) y =
        grazingCarrierPhase (-k) y := by
      rw [phase_circle]
      congr 1
      abel
    rw [← grazingComplexFourier_eq_faceFlat,
      grazingComplexFourier_profile (F i j) (H i j) y ξ (inv_pos.mpr hl)
        (a * grazingCarrierPhase (-ξ) y) (hProfile i j) k, Complex.real_smul]
    rw [mul_assoc a, hPhase]
    dsimp only [Z, ξ]
    ring
  refine ⟨U, fun i j x => congrArg Complex.re (hF i j x), fun k => ⟨?_, ?_⟩⟩
  · change transform 0 k = 0
    simp [transform]
  · intro i j
    have hParts (x : Space3) : F i j x = (T i j x : ℂ) + Complex.I * (V i j x : ℂ) := by
      change F i j x = ((F i j x).re : ℂ) + Complex.I * ((F i j x).im : ℂ)
      simpa only [mul_comm Complex.I] using (Complex.re_add_im (F i j x)).symm
    have hFourier (u : Space3) :
        Z u i j = transform (T i j) u + Complex.I * transform (V i j) u :=
      (hSpectrum u i j).symm.trans (physical_complex_fourier (T i j) (V i j) (F i j) hParts u)
    have hMateT : conj (transform (T i j) (-k)) = transform (T i j) k :=
      congrFun (congrFun (fourierSlice_mate (U,0)) k) (tt i j)
    have hMateV : conj (transform (V i j) (-k)) = transform (V i j) k :=
      congrFun (congrFun (fourierSlice_mate ((0, V i j) : Slice)) k) sc
    change transform (T i j) k = _
    rw [hFourier k, hFourier (-k), map_add, map_mul, Complex.conj_I, hMateT, hMateV]
    ring

end QG.Scalar.Measurements.Stations
