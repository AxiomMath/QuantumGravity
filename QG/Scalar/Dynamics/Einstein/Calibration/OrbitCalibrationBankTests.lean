import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSystem
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGradientSum
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationHessianSum

/-! The first variation transfers every polynomial output weight.
The second variation is tested with the physical energy multiplier. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

namespace OrbitBank

theorem test_bounds (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) (x w v : E),
      |fderiv ℝ (S.energy c) x v| ≤ C *
        ∑ d ∈ S.indices, Real.sqrt (S.L / (2:ℝ)^d) *
          orbitGradientCost (S.stage d) (orbitDilate (S.ratio_pos d) x)
            (orbitTest (S.ratio_pos d) v) ∧
      |fderiv ℝ (fderiv ℝ (S.energy c)) x w v| ≤ C *
        ∑ d ∈ S.indices, Real.sqrt (S.L / (2:ℝ)^d) *
          orbitHessianCost (S.stage d) (orbitDilate (S.ratio_pos d) x)
            (orbitDilate (S.ratio_pos d) w) (orbitTest (S.ratio_pos d) v) := by
  obtain ⟨C,hC,h⟩ := orbit_dyad_test_bounds c
  refine ⟨C,hC,fun S x w v => ?_⟩
  have hd (d : ℕ) := h (S.stage d) (S.width_pos (S.stage d)) (S.ratio_pos d) x w v
  constructor
  · rw [S.differential,sum_apply,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => (hd d).1)
  · rw [S.second,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => (hd d).2)

theorem gradient_order (c : Constants) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) {x z : Amp} (hx : Amplitude x), X 2 x → X k x →
      Amplitude z → ∀ hv : Amplitude (weightAmp (orbitTestWeight (fun p => bracket p ^ k)) z),
      |fderiv ℝ (S.energy c) (orbitPoint hx) (orbitPoint hv)| ≤
        C * xNorm 2 x * xNorm k x * normAmp z := by
  obtain ⟨K,hK,h⟩ := test_bounds c
  obtain ⟨A,hA,hSum⟩ := orbit_gradient_sum k
  refine ⟨K*A,by positivity,?_⟩
  intro S x z hx hx₂ hxk hz hv
  let m (d : ℕ) := orbitTestWeight (fun p => bracket ((S.L / (2:ℝ)^d) • p)^k)
  have hS := hSum S.positive S.indices S.stage hxk hx₂ hz
    (fun d => orbitDilate (S.ratio_pos d) (orbitPoint hx))
    (fun d => orbitTest (S.ratio_pos d) (orbitPoint hv)) m
    (fun d _ => orbit_dilate_point_rep (S.ratio_pos d) hx)
    (fun d _ => orbit_test_rep (S.ratio_pos d) hv) (fun d _ p =>
      (abs_of_nonneg (mul_nonneg (norm_nonneg p)
        (pow_nonneg (Real.sqrt_nonneg _) k))).le)
  exact (h S (orbitPoint hx) 0 (orbitPoint hv)).1.trans
    ((mul_le_mul_of_nonneg_left hS hK).trans_eq (by ring))

theorem hessian (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (S : OrbitBank) {x w z : Amp} (hx : Amplitude x), X 2 x →
      ∀ hw : Amplitude w, Amplitude z → ∀ hv : Amplitude (weightAmp (fun p => ‖p‖) z),
      |fderiv ℝ (fderiv ℝ (S.energy c)) (orbitPoint hx) (orbitPoint hw) (orbitPoint hv)| ≤
        C * xNorm 2 x * normAmp w * normAmp z := by
  obtain ⟨K,hK,h⟩ := test_bounds c
  obtain ⟨A,hA,hSum⟩ := orbit_hessian_cost_dyadic_sum
  refine ⟨K*A,by positivity,?_⟩
  intro S x w z hx hx₂ hw hz hv
  have hm : orbitTestWeight (fun _ => 1) = fun p => ‖p‖ := by
    funext p
    rw [orbitTestWeight,mul_one]
  have hV : Amplitude (weightAmp (orbitTestWeight (fun _ => 1)) z) := by
    rwa [hm]
  have he : orbitPoint hv = orbitPoint hV := by
    exact Subtype.ext (ampLp_congr hv hV (.of_eq (by rw [hm])))
  have hS := hSum S.positive S.indices S.stage hx₂ hw hz
    (fun d => orbitDilate (S.ratio_pos d) (orbitPoint hx))
    (fun d => orbitDilate (S.ratio_pos d) (orbitPoint hw))
    (fun d => orbitTest (S.ratio_pos d) (orbitPoint hV)) (fun _ => orbitTestWeight (fun _ => 1))
    (fun d _ => orbit_dilate_point_rep (S.ratio_pos d) hx)
    (fun d _ => orbit_dilate_point_rep (S.ratio_pos d) hw)
    (fun d _ => orbit_test_rep (S.ratio_pos d) hV) (fun _ _ p =>
      by rw [orbitTestWeight,mul_one,abs_of_nonneg (norm_nonneg _)])
  rw [he]
  exact (h S (orbitPoint hx) (orbitPoint hw) (orbitPoint hV)).2.trans
    ((mul_le_mul_of_nonneg_left hS hK).trans_eq (by ring))

end OrbitBank

end QG.Scalar.Dynamics.Einstein
