import QG.Scalar.Geometry.Dirichlet.SymplecticPair
import QG.Scalar.Geometry.Flow.TangentAmplitude
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The Hamiltonian Hessian preserves the tangent pairing in the physical
infrared amplitude space. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- Once both tangents are represented and differentiated in the infrared
amplitude space, Hessian symmetry preserves their imaginary pairing. -/
theorem tangent_symplectic_of_transport {r T : ℝ} {x : Amp} {y v w : ℝ → Amp}
    (hr : r ≤ G.radius) (hy : solves r G.grad x y T) (hv : G.Tangent y v T) (hw : G.Tangent y w T)
    (hvA : ∀ t, |t| ≤ T → Amplitude (toAmp c (v t)))
    (hwA : ∀ t, |t| ≤ T → Amplitude (toAmp c (w t)))
    (hvC : ContinuousOn (fun t => ampLp (toAmp c (v t))) (Icc (-T) T))
    (hwC : ContinuousOn (fun t => ampLp (toAmp c (w t))) (Icc (-T) T))
    (hvJ : ∀ t ∈ Ioo (-T) T, Amplitude (toAmp c (vectorField (G.linearization (y t) (v t)))))
    (hwJ : ∀ t ∈ Ioo (-T) T, Amplitude (toAmp c (vectorField (G.linearization (y t) (w t)))))
    (hvD : ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => ampLp (toAmp c (v s)))
      (ampLp (toAmp c (vectorField (G.linearization (y t) (v t))))) t)
    (hwD : ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => ampLp (toAmp c (w s)))
      (ampLp (toAmp c (vectorField (G.linearization (y t) (w t))))) t) :
    ∀ t, |t| ≤ T →
      (pairAmp (toAmp c (v t)) (toAmp c (w t))).im =
        (pairAmp (toAmp c (v 0)) (toAmp c (w 0))).im := by
  intro t ht
  by_cases hT : 0 < T
  · have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT, hT⟩
    let V (s : ℝ) := ampLp (toAmp c (v s))
    let W (s : ℝ) := ampLp (toAmp c (w s))
    let F (s : ℝ) := (⟪V s, W s⟫_ℂ).im
    have hC : ContinuousOn F (Icc (-T) T) :=
      Complex.continuous_im.comp_continuousOn (hvC.inner hwC)
    have hD (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt F 0 s := by
      have hsT := (abs_lt.mpr hs).le
      have hys := (hy.2 s (Ioo_subset_Icc_self hs)).1
      have hysG : inBall G.radius (y s) := ⟨hys.1, hys.2.trans_le hr⟩
      have hsym := G.symmetric hysG ((hv s hsT).1 2) ((hw s hsT).1 2)
      have hinner := HasDerivAt.inner ℂ (hvD s hs) (hwD s hs)
      have hder := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hinner
      rw [Complex.imCLM_apply, Complex.add_im, ampLp_inner (hvA s hsT) (hwJ s hs),
        ampLp_inner (hvJ s hs) (hwA s hsT), toAmp_pair_vectorField_im, toAmp_vectorField_pair_im,
        hsym, neg_add_cancel] at hder
      exact hder
    have hconst : EqOn F (fun _ => F 0) (Ioo (-T) T) := by
      intro s hs
      have hn := (convex_Ioo (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (f' := fun _ => 0) (fun u hu => (hD u hu).hasDerivWithinAt) (fun _ _ => by simp) h0 hs
      rw [zero_mul] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp (hn.antisymm (norm_nonneg _)))
    have hclosure : Icc (-T) T ⊆ closure (Ioo (-T) T) := by
      rw [closure_Ioo (by linarith : -T ≠ T)]
    have hF := hconst.of_subset_closure hC continuousOn_const Ioo_subset_Icc_self hclosure (abs_le.mp ht)
    change (⟪V t, W t⟫_ℂ).im = (⟪V 0, W 0⟫_ℂ).im at hF
    simpa only [V, W, ampLp_inner (hvA t ht) (hwA t ht),
      ampLp_inner (hvA 0 (abs_lt.mpr h0).le) (hwA 0 (abs_lt.mpr h0).le)] using hF
  · have ht0 : t = 0 := abs_eq_zero.mp ((ht.trans (le_of_not_gt hT)).antisymm (abs_nonneg _))
    rw [ht0]

/-- The homogeneous variations of a solved path preserve the canonical
symplectic pairing at every signed date of the solved interval. -/
theorem tangent_symplectic {r T : ℝ} {x : Amp} {y v w : ℝ → Amp}
    (hr : r ≤ G.radius) (hy : solves r G.grad x y T) (hv : G.Tangent y v T) (hw : G.Tangent y w T)
    (hv0 : Amplitude (toAmp c (v 0))) (hw0 : Amplitude (toAmp c (w 0))) :
    ∀ t, |t| ≤ T →
      (pairAmp (toAmp c (v t)) (toAmp c (w t))).im =
        (pairAmp (toAmp c (v 0)) (toAmp c (w 0))).im := by
  obtain ⟨hvA, hvC, hvD⟩ := G.tangent_amplitude hr hy hv hv0
  obtain ⟨hwA, hwC, hwD⟩ := G.tangent_amplitude hr hy hw hw0
  exact G.tangent_symplectic_of_transport hr hy hv hw hvA hwA hvC hwC
    (fun t _ => amplitude_velocity c (G.linearization_X (y t) (v t)))
    (fun t _ => amplitude_velocity c (G.linearization_X (y t) (w t))) hvD hwD

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
