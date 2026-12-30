import QG.Scalar.Dynamics.Einstein.Transport.OrbitDriftPair
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPolar
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! `sp:II:dy:fit-theorem`. Comparing two laboratory cutoffs on annular amplitudes removes
the primitive before taking the norm. Polarization then gives strong convergence on fixed
annular tests. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory
open QG.Scalar.Geometry (normAmp_le_of_annular_im_bound)
open QG.Scalar.Geometry.Dirichlet (pair_sub_left)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private annular_add from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private response_drift_polar_tangent from QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPolar
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hl : ∀ n, 0 < L n)

private theorem orbit_drift_valid {l : ℝ} (h : 0 < l) (v : Amp) :
    Amplitude (scaleKickCentre A l v - v) := by
  rw [scaleKickCentre,dite_eq_left h,responseLargeKickCenterLabel,add_sub_cancel_left]
  exact amplitude_smul _ (config_valid _)

include hL hl

theorem orbit_drift_cauchy {f : Amp} (hf : Annular f) :
    CauchySeq (fun n => ampLp (scaleKickCentre A (L n) f - f)) := by
  obtain ⟨ε,hε,hPrice⟩ := orbit_drift_removal A hf
  let D (n : ℕ) := scaleKickCentre A (L n) f - f
  have hD (n : ℕ) : Amplitude (D n) := orbit_drift_valid A (hl n) f
  have hbar : 0 < 2 * c.hbar := mul_pos two_pos c.quantum
  apply Metric.cauchySeq_iff.mpr
  intro η hη
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hε.comp hL).eventually_lt_const (half_pos (mul_pos hη hbar)))
  refine ⟨N,fun n hn m hm => ?_⟩
  obtain ⟨hn₀,hnP⟩ := hPrice (L n) (hl n)
  obtain ⟨hm₀,hmP⟩ := hPrice (L m) (hl m)
  have hBudget : (ε (L n) + ε (L m)) / (2*c.hbar) < η :=
    (div_lt_iff₀ hbar).mpr ((add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves _))
  rw [dist_eq_norm,← ampLp_sub (hD n) (hD m),ampLp_norm (amplitude_sub (hD n) (hD m))]
  refine lt_of_le_of_lt (normAmp_le_of_annular_im_bound (amplitude_sub (hD n) (hD m))
    (div_nonneg (add_nonneg hn₀ hm₀) hbar.le) ?_) hBudget
  intro g hg
  let P := pulsePolar (pulsePlaneIntegral (fun _ => 1) (pulseShearVertex c)) f g
  let d (k : ℕ) := (pairAmp (D k) g).im
  rw [pair_sub_left (hD n) (hD m) hg.1, Complex.sub_im, div_mul_eq_mul_div, le_div_iff₀ hbar]
  calc
    _ = |(P - 2*c.hbar*d m) - (P - 2*c.hbar*d n)| := by
      rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos hbar,mul_comm]
    _ ≤ |P - 2*c.hbar*d m| + |P - 2*c.hbar*d n| := abs_sub _ _
    _ ≤ ε (L m)*normAmp g + ε (L n)*normAmp g := add_le_add (hmP g hg) (hnP g hg)
    _ = _ := by rw [add_comm, add_mul]

theorem orbit_kick_fixed (f g : Amp) (hf : Annular f) (hg : Annular g) :
    TotallyBounded (range fun n => ampLp
      ((kickTangent A (hl n) (toAmp c (toEnergy c f))).direct g)) := by
  let v := toAmp c (toEnergy c f)
  have hv : Amplitude v := (amplitude_congr (toAmp_toEnergy c f)).mpr hf.1
  let D (n : ℕ) (u : Amp) := scaleKickCentre A (L n) u - u
  have hD (n : ℕ) (u : Amp) : Amplitude (D n u) := orbit_drift_valid A (hl n) u
  have hEq (n : ℕ) :
      ampLp ((kickTangent A (hl n) v).direct g) =
        ampLp (D n (f+g)) - ampLp (D n f) - ampLp (D n g) + ampLp g := by
    let T := kickTangent A (hl n) v
    have hT := mapValid T.continuous.1 hg.1
    have he : D n (f+g) - D n f - D n g =ᵐ[volume] T.direct g - g := by
      unfold D
      simp only [scaleKickCentre,dite_eq_left (hl n)]
      rw [← response_drift_congr A (hl n) (amplitude_add hv hg.1) (amplitude_add hf.1 hg.1)
        ((toAmp_toEnergy c f).add EventuallyEq.rfl),
        ← response_drift_congr A (hl n) hv hf.1 (toAmp_toEnergy c f)]
      exact response_drift_polar_tangent A (hl n) hv hg.1
    have hAmp := ampLp_congr (amplitude_sub (amplitude_sub (hD n (f+g)) (hD n f)) (hD n g))
      (amplitude_sub hT hg.1) he
    rw [ampLp_sub (amplitude_sub (hD n (f+g)) (hD n f)) (hD n g),
      ampLp_sub (hD n (f+g)) (hD n f),ampLp_sub hT hg.1] at hAmp
    rw [hAmp, sub_add_cancel]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (orbit_drift_cauchy A hL hl (annular_add hf hg))
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (orbit_drift_cauchy A hL hl hf)
  obtain ⟨d,hd⟩ := cauchySeq_tendsto_of_complete (orbit_drift_cauchy A hL hl hg)
  exact ((((ha.sub hb).sub hd).add_const (ampLp g)).congr
    (fun n => (hEq n).symm)).cauchySeq.totallyBounded_range

end QG.Scalar.Dynamics.Einstein
