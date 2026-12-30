import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlane

/-! Restore physical energy after the moving inverse. The sharp cutoff
is fixed throughout the flight. Its price for the differentiation error
is a factor l² in energy, independently of the Sobolev coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

def flightFrameRestore (c : Constants) (l : ℝ) (u : amplitudeSpace) : Amp :=
  toEnergy c ({k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator (frameRep u.val))

theorem flight_frame_restore (c : Constants) {l : ℝ} (hl : 1 ≤ l) :
    (∀ u, SmoothEnergy (flightFrameRestore c l u)) ∧
    (∀ u v, normAmp (flightFrameRestore c l u - flightFrameRestore c l v) ≤
      Real.sqrt c.hbar * l^2 * ‖u-v‖) ∧
    ∀ {t : ℝ} {T : ℝ → Tangent} {P : ℝ → FrameOp} {B : FrameOp}
      {m : ℝ → amplitudeSpace} {w : amplitudeSpace} (a : ℂ),
      HasDerivAt P B t → HasDerivAt m w t →
      (∀ᶠ s in 𝓝 t, ∃ h : Amplitude ((T s).inverse (a • frameRep (m s).val)),
        amplitudePoint h = P s (a • m s)) →
      let v := fun s => flightFrameSeed c (T s) l (a • frameRep (m s).val)
      let dv := flightFrameRestore c l (B (a • m t) + P t (a • w))
      SmoothEnergy (v t) ∧ ∀ j, HasDerivAt (coordinates j ∘ v) (coordinates j dv) t := by
  obtain ⟨hCut,hCoord⟩ := flight_frame_plane c hl
  have hSmooth (u : amplitudeSpace) : SmoothEnergy (flightFrameRestore c l u) := by
    obtain ⟨hu,_⟩ := flight_frame_rep u
    exact (hCut hu).1
  refine ⟨hSmooth,?_,?_⟩
  · intro u v
    obtain ⟨hu,he⟩ := flight_frame_rep (u-v)
    have hNorm : normAmp (frameRep (u-v).val) = ‖u-v‖ :=
      (ampLp_norm hu).symm.trans (congrArg norm (congrArg Subtype.val he))
    have hAe : flightFrameRestore c l u - flightFrameRestore c l v =ᵐ[volume]
        flightFrameRestore c l (u-v) := by
      have hRep : frameRep (u-v).val =ᵐ[volume] frameRep u.val - frameRep v.val := by
        obtain ⟨hu',eu⟩ := flight_frame_rep u
        obtain ⟨hv',ev⟩ := flight_frame_rep v
        have hPointEq : amplitudePoint (amplitude_sub hu' hv') = u-v :=
          (Subtype.ext (ampLp_sub hu' hv') :
            amplitudePoint (amplitude_sub hu' hv') = amplitudePoint hu' - amplitudePoint hv').trans
              (by rw [eu,ev])
        rw [← hPointEq]
        exact frameRep_ampLp (amplitude_sub hu' hv')
      filter_upwards [hRep] with k hk
      by_cases h : k ∈ {p : Space3 | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ l^4}
      · simp only [flightFrameRestore,toEnergy,weightedAmp,Pi.sub_apply,indicator_of_mem h,hk,smul_sub]
      · simp only [flightFrameRestore,toEnergy,weightedAmp,Pi.sub_apply,indicator_of_notMem h,
          smul_zero,sub_zero]
    rw [Geometry.DifferenceProof.normCongr hAe,← hNorm]
    exact (hCut hu).2
  intro t T P B m w a hP hm hInv v dv
  obtain ⟨ht,_⟩ := hInv.self_of_nhds
  refine ⟨(hCut ht).1,?_⟩
  intro j
  obtain ⟨U,hU⟩ := hCoord j
  have hEq (z : amplitudeSpace) : U z = coordinates j (flightFrameRestore c l z) := by
    obtain ⟨hz,hz'⟩ := flight_frame_rep z
    exact (congrArg U hz'.symm).trans (hU hz)
  dsimp only [dv]
  rw [← hEq]
  refine (U.hasFDerivAt.comp_hasDerivAt t (hP.clm_apply (hm.const_smul a))).congr_of_eventuallyEq ?_
  filter_upwards [hInv] with s hs
  obtain ⟨hv,he⟩ := hs
  exact (hU hv).symm.trans (congrArg U he)

end QG.Scalar.Fields
