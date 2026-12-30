import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Dirichlet.HessianVariation

/-! A common local Hessian variation bound in the physical and weighted energy norms. -/

open QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub physicalRiesz x_sub)

theorem stationVary_hessian {c : Constants} (F : Geometry.EinsteinFlow c) :
    ∃ r > 0, r ≤ F.gradient.radius ∧ ∃ C > 0,
      ∀ y z, inBall r y → inBall r z → ∀ v, X 2 v →
        let g := F.gradient.linearization y v - F.gradient.linearization z v
        let L := C * ‖Canonical.BH.RegularFlow.coordinates 2 y -
          Canonical.BH.RegularFlow.coordinates 2 z‖
        normAmp g ≤ L * normAmp v ∧ xNorm 2 g ≤ L * xNorm 2 v := by
  let G := F.gradient
  obtain ⟨r₀, hr₀, hradius, C₀, hC₀, hOrdinary⟩ := G.linearization_lipschitz
  let D := fderiv ℝ (physicalRiesz ∘ G.load)
  have hAnalytic : AnalyticAt ℝ (physicalRiesz ∘ G.load) 0 :=
    (physicalRiesz.analyticAt _).comp (G.analytic 0 (by simpa using G.positive))
  have hD : ContDiffAt ℝ 1 D 0 := hAnalytic.fderiv.contDiffAt
  obtain ⟨K, s, hs, hLip⟩ := hD.exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hBall⟩ := Metric.mem_nhds_iff.mp hs
  let r := min r₀ r₁
  let M := Real.sqrt (Fintype.card Component)
  let C := max C₀ (M * (K:ℝ))
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨r, lt_min hr₀ hr₁, (min_le_left _ _).trans hradius, C, hC, ?_⟩
  intro y z hy hz v hv g L
  have hLocal {a : Amp} (ha : inBall r a) : inBall r₀ a :=
    ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩
  have hGradient {a : Amp} (ha : inBall r a) : inBall G.radius a :=
    ⟨ha.1, (hLocal ha).2.trans_le hradius⟩
  have hCoord {a : Amp} (ha : inBall r a) : coordinates 2 a ∈ s := by
    apply hBall
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm ha.1).trans_lt (ha.2.trans_le (min_le_right _ _))
  have hOp : ‖D (coordinates 2 y) - D (coordinates 2 z)‖ ≤
      (K:ℝ) * ‖coordinates 2 y - coordinates 2 z‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp hLip (hCoord hy) (hCoord hz)
  have hgy := G.linearization_X y v
  have hgz := G.linearization_X z v
  have hg : X 2 g := x_sub hgy hgz
  have hCoordinate : ‖coordinates 2 g‖ ≤ (K:ℝ) * ‖coordinates 2 y - coordinates 2 z‖ *
      ‖coordinates 2 v‖ := by
    change ‖coordinates 2 (G.linearization y v - G.linearization z v)‖ ≤ _
    rw [coordinates_sub hgy hgz, G.coordinates_linearization (hGradient hy) v,
      G.coordinates_linearization (hGradient hz) v]
    change ‖(D (coordinates 2 y) - D (coordinates 2 z)) (coordinates 2 v)‖ ≤ _
    exact ((D (coordinates 2 y) - D (coordinates 2 z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  refine ⟨(hOrdinary y z (hLocal hy) (hLocal hz) v hv).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (Real.sqrt_nonneg _)
  · calc
      xNorm 2 g ≤ M * ‖coordinates 2 g‖ := xNorm_le_coordinates hg
      _ ≤ M * ((K:ℝ) * ‖coordinates 2 y - coordinates 2 z‖ * ‖coordinates 2 v‖) :=
        mul_le_mul_of_nonneg_left hCoordinate (Real.sqrt_nonneg _)
      _ = (M * (K:ℝ)) * ‖coordinates 2 y - coordinates 2 z‖ * ‖coordinates 2 v‖ := by ring
      _ ≤ L * xNorm 2 v :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
          (coordinates_norm_le_xNorm hv) (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))

end QG.Scalar.Measurements.Stations
