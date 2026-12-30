import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
import QG.Approximation.Symbols.Reality

/-! The radial constraint is meaningful on ordinary L² amplitudes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open QG.Approximation (conjugate conjugate_apply)
open scoped ComplexConjugate InnerProductSpace SchwartzMap

open private spectrumRepair_frame_norm from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

set_option autoImplicit false

/-- Fourier test of the contraction with two copies of the spatial position. -/
def pilotGrazingRadialTest (φ : 𝓢(Space3, ℂ)) : Amp :=
  fun k => Sum.elim (fun d => grazingComplexFourier
    (grazingSchwartzX d.1 (grazingSchwartzX d.2 φ)) k) (fun _ => 0)

/-- Vanishing weak double divergence of the tensor spectrum. -/
def PilotGrazingWeakOdd (f : Amp) : Prop :=
  ∀ φ : 𝓢(Space3, ℂ), pairAmp f (pilotGrazingRadialTest φ) = 0

private theorem radialTest_memLp (φ : 𝓢(Space3, ℂ)) (d : Component) :
    MemLp (fun k => pilotGrazingRadialTest φ k d) 2 volume := by
  rcases d with ⟨i,j⟩ | ⟨⟩
  · exact (grazingComplexFourier (grazingSchwartzX i (grazingSchwartzX j φ))).memLp 2 volume
  · exact MemLp.zero

private theorem radialTest_inner (φ : 𝓢(Space3, ℂ)) :
    ∃ g : RealFrameAmbient, ‖g‖ = normAmp (pilotGrazingRadialTest φ) ∧
      ∀ f : Amp, Amplitude f → pairAmp f (pilotGrazingRadialTest φ) = ⟪ampLp f,g⟫_ℂ := by
  let u := pilotGrazingRadialTest φ
  have hu : MemLp (packFrame u) 2 volume :=
    (EuclideanSpace.equiv Component ℂ).symm.toContinuousLinearMap.comp_memLp'
      (MemLp.of_eval (radialTest_memLp φ))
  let g := hu.toLp (packFrame u)
  have hg : frameRep g =ᵐ[volume] u := by
    filter_upwards [hu.coeFn_toLp] with k hk
    exact congrArg WithLp.ofLp hk
  refine ⟨g,spectrumRepair_frame_norm hg,?_⟩
  intro f hf
  rw [← realFrame_pair_congr (frameRep_ampLp hf) hg]
  simp only [frameRep, pairAmp, L2.inner_def, PiLp.inner_apply, RCLike.inner_apply']

private theorem radialTest_mate (φ : 𝓢(Space3, ℂ)) :
    pilotGrazingRadialTest (conjugate φ) = realMate (pilotGrazingRadialTest φ) := by
  funext k d
  rcases d with ⟨a,b⟩ | ⟨⟩
  · simp only [pilotGrazingRadialTest, Sum.elim_inl, realMate,
      grazingComplexFourier_eq_faceFlat, faceFlatComplexFourier_apply,
      map_mul, Complex.conj_ofReal, ← integral_conj]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [grazingSchwartzX_apply, grazingCoordinate, conjugate_apply, inner_neg_left,
      Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    ring_nf
  · exact (map_zero (starRingEnd ℂ)).symm

theorem PilotGrazingWeakOdd.mate {f : Amp} (h : PilotGrazingWeakOdd f) :
    PilotGrazingWeakOdd (realMate f) := by
  intro φ
  have he := h (conjugate φ)
  rw [radialTest_mate] at he
  rw [← mate_involutive (pilotGrazingRadialTest φ), mate_pair, he, map_zero]

/-- A comparison in ordinary amplitude tests the constraint with the
unprojected Hessian. Only the comparison waves need satisfy the screen. -/
theorem PilotGrazingWeakOdd.bound {f m : Amp} (h : PilotGrazingWeakOdd f)
    (hf : Amplitude f) (hm : Amplitude m) (φ : 𝓢(Space3, ℂ)) :
    ‖pairAmp m (pilotGrazingRadialTest φ)‖ ≤
      normAmp (f - m) * normAmp (pilotGrazingRadialTest φ) := by
  obtain ⟨g,hg,inner⟩ := radialTest_inner φ
  have hZero := h φ
  rw [inner _ hf] at hZero
  have hSub := norm_inner_le_norm (𝕜 := ℂ) (ampLp f - ampLp m) g
  rw [inner_sub_left, hZero, zero_sub, norm_neg, ← ampLp_sub hf hm,
    ampLp_norm (amplitude_sub hf hm), hg, ← inner _ hm] at hSub
  exact hSub

end QG.Scalar.Measurements.Stations
