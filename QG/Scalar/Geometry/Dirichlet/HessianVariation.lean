import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Local variation of the reduced Hessian in the physical L² norm. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The physical linearizations are locally Lipschitz in the weighted base
point with respect to the unweighted L² input and output norms. -/
theorem linearization_lipschitz :
    ∃ r > 0, r ≤ G.radius ∧ ∃ C > 0, ∀ y z, inBall r y → inBall r z → ∀ v, X 2 v →
      normAmp (G.linearization y v - G.linearization z v) ≤
        C * ‖coordinates 2 y - coordinates 2 z‖ * normAmp v := by
  let D := fderiv ℝ (physicalRiesz ∘ G.load)
  have hP : AnalyticAt ℝ (physicalRiesz ∘ G.load) 0 :=
    (physicalRiesz.analyticAt _).comp (G.analytic 0 (by simpa using G.positive))
  have hD : ContDiffAt ℝ 1 D 0 := hP.fderiv.contDiffAt
  obtain ⟨K, s, hs, hLip⟩ := hD.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let R := min G.radius r
  have hRG : R ≤ G.radius := min_le_left _ _
  have hrG {u : Amp} (hu : inBall R u) : inBall G.radius u :=
    ⟨hu.1, hu.2.trans_le hRG⟩
  have hrS {u : Amp} (hu : inBall R u) : coordinates 2 u ∈ s := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hu.1).trans_lt (hu.2.trans_le (min_le_right _ _))
  let C := (K : ℝ) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  refine ⟨R, lt_min G.positive hr, hRG, C, hC, ?_⟩
  intro y z hy hz v hv
  have hop : ‖D (coordinates 2 y) - D (coordinates 2 z)‖ ≤
      C * ‖coordinates 2 y - coordinates 2 z‖ :=
    (lipschitzOnWith_iff_norm_sub_le.mp hLip (hrS hy) (hrS hz)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  refine symmetric_X2_bound (fun w => G.linearization y w - G.linearization z w)
    (mul_nonneg hC.le (norm_nonneg (coordinates 2 y - coordinates 2 z))) ?_ ?_ v hv
  · intro w _
    have hwy := G.linearization_X y w
    have hwz := G.linearization_X z w
    refine ⟨x_sub hwy hwz, ?_⟩
    rw [coordinates_sub hwy hwz, G.coordinates_linearization (hrG hy) w,
      G.coordinates_linearization (hrG hz) w]
    change ‖(D (coordinates 2 y) - D (coordinates 2 z)) (coordinates 2 w)‖ ≤ _
    exact ((D (coordinates 2 y) - D (coordinates 2 z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  · intro f g hf hg
    rw [pair_sub_left (amplitude_norm_of_X (G.linearization_X y f)).1
        (amplitude_norm_of_X (G.linearization_X z f)).1 (amplitude_norm_of_X hg).1,
      pair_sub_left (amplitude_norm_of_X (G.linearization_X y g)).1
        (amplitude_norm_of_X (G.linearization_X z g)).1 (amplitude_norm_of_X hf).1,
      Complex.sub_re, Complex.sub_re, G.symmetric (hrG hy) hf hg, G.symmetric (hrG hz) hf hg]

/-- The reduced Hessian varies locally Lipschitz-continuously in the weighted
base point when both directions are measured in physical L². -/
theorem hessian_lipschitz :
    ∃ r > 0, r ≤ G.radius ∧ ∃ C > 0, ∀ y z, inBall r y → inBall r z →
      ∀ v w, X 2 v → X 2 w →
        |fderiv ℝ (fderiv ℝ B.e) (coordinates 2 y) (coordinates 2 v) (coordinates 2 w) -
         fderiv ℝ (fderiv ℝ B.e) (coordinates 2 z) (coordinates 2 v) (coordinates 2 w)| ≤
          C * ‖coordinates 2 y - coordinates 2 z‖ * normAmp v * normAmp w := by
  obtain ⟨r, hr, hrG, C, hC, hLip⟩ := G.linearization_lipschitz
  refine ⟨r, hr, hrG, 2 * C, mul_pos zero_lt_two hC, ?_⟩
  intro y z hy hz v w hv hw
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le hrG⟩
  have hzG : inBall G.radius z := ⟨hz.1, hz.2.trans_le hrG⟩
  have hvy := (amplitude_norm_of_X (G.linearization_X y v)).1
  have hvz := (amplitude_norm_of_X (G.linearization_X z v)).1
  have hwa := (amplitude_norm_of_X hw).1
  rw [G.hessian_eq hyG hv hw, G.hessian_eq hzG hv hw, ← mul_sub, ← Complex.sub_re,
    ← pair_sub_left hvy hvz hwa, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hp := (Complex.abs_re_le_norm _).trans (pair_bound (amplitude_sub hvy hvz) hwa)
  have hb := mul_le_mul_of_nonneg_right (hLip y z hy hz v hv) (show 0 ≤ normAmp w from Real.sqrt_nonneg _)
  calc
    _ ≤ 2 * ((C * ‖coordinates 2 y - coordinates 2 z‖ * normAmp v) * normAmp w) :=
      mul_le_mul_of_nonneg_left (hp.trans hb) zero_le_two
    _ = _ := by ring

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
