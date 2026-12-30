import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFlowCurve
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRadialPhase
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRadialDerivative
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinUnit

/-! The phases produced by the normalizer commute with every radial
restriction. The volume gain of the remaining terms persists through the
actual dyadic changes of scale and the full signed motion. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank

variable {c : Constants} {A : Set Space3}

def thinPrice (S : OrbitBank) (c : Constants) : ℝ :=
  ∑ d ∈ S.indices, orbitThinPrice c (S.stage d) (S.width_pos (S.stage d))

theorem thin_price_nonneg (S : OrbitBank) (c : Constants) : 0 ≤ S.thinPrice c :=
  Finset.sum_nonneg fun d _ => orbit_thin_price_nonneg c (S.stage d) (S.width_pos (S.stage d))

theorem radial_price (S : OrbitBank) (c : Constants) {x : Amp}
    (hx : Amplitude x) (hx₂ : X 2 x) (hCap : xNorm 2 x ≤ 1)
    (hA : MeasurableSet A) (hV : volume A < ⊤) (hv : Amplitude (orbitRadialTest A x)) :
    |fderiv ℝ (S.energy c) (orbitPoint hx) (orbitPoint hv)| ≤
      S.thinPrice c * Real.sqrt (volume.real A) := by
  have hz := (amplitude_norm_of_order hx₂).2.trans hCap
  have ht := (orbit_radial_test_bound hA hx₂).2.trans hCap
  have hN : Real.sqrt (volume.real A) * normAmp (orbitRadialTest A x) * ‖orbitPoint hx‖^6 ≤
      Real.sqrt (volume.real A) := by
    rw [orbit_point_norm]
    exact (mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (pow_le_one₀ (Real.sqrt_nonneg _) hz)).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht)
  rw [S.differential,sum_apply,thinPrice,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hB := S.ratio_pos d
  obtain ⟨w,hw,D,hD,hFin,hs,he,hScale⟩ := orbit_thin_scale hB hA hV hv
    (fun _ hk => orbit_radial_test_support x hk) (orbitPoint hx)
  let u := Real.sqrt (S.L / (2:ℝ)^d) • orbitDilate hB (orbitPoint hx)
  let j := S.stage d
  have hClip := orbit_clip_radial_fderiv_zero j hB hx hv
  rw [← he] at hClip
  have h := (orbit_unit_thin c j (S.width_pos j)).choose_spec.2 u hw hD hFin hs hClip
  rw [dyad,orbit_dyad_first,← he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  dsimp only [u]
  rw [mul_left_comm, hScale]
  exact mul_le_mul_of_nonneg_left hN (orbit_thin_price_nonneg _ _ _)

theorem Flow.thin {S : OrbitBank} {x : Amp} {r : ℝ} {y : ℝ → Amp}
    (h : Flow S c r x y) (hA : MeasurableSet A) (hV : volume A < ⊤)
    {t : ℝ} (ht : t ∈ uIcc 0 (-1:ℝ)) :
    normAmp (A.indicator (y t)) ^ 2 ≤
      normAmp (A.indicator x) ^ 2 + S.thinPrice c * Real.sqrt (volume.real A) := by
  let f s := normAmp (A.indicator (y s)) ^ 2
  have hseg : uIcc 0 t ⊆ uIcc 0 (-1:ℝ) := uIcc_subset_uIcc left_mem_uIcc ht
  have hv (s : ℝ) := (orbit_radial_test_bound hA (h.order s 2).1).1
  let D s := fderiv ℝ (S.energy c) (orbitPoint (h.valid s)) (orbitPoint (hv s))
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivWithinAt f (D s) (uIcc 0 t) s :=
    (orbit_radial_derivative h.valid _ (h.drift_valid s) hA (hv s)
      (h.equation s (Flow.inner_time (hseg hs)))).hasDerivWithinAt
  let K := S.thinPrice c * Real.sqrt (volume.real A)
  have hK : 0 ≤ K := mul_nonneg (S.thin_price_nonneg c) (Real.sqrt_nonneg _)
  have hD (s : ℝ) (_ : s ∈ uIcc 0 t) : ‖D s‖ ≤ K := by
    rw [Real.norm_eq_abs]
    exact S.radial_price c _ (h.order s 2).1 ((h.cap s).trans h.small.unit) hA hV _
  have hi := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hD left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at hi
  have hI := (le_abs_self _).trans (hi.trans (mul_le_of_le_one_right hK (Flow.bounded_time ht)))
  dsimp only [f] at hI
  rw [h.initial] at hI
  exact (sub_le_iff_le_add'.mp hI)

end OrbitBank

end QG.Scalar.Dynamics.Einstein
